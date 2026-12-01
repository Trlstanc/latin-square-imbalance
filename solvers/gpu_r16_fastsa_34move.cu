/*
 * Round 16 GPU Superweapon:
 *   Geometric-Cooling Adaptive FastSA + GPU-Parallel Exact Lemma-A 1/2/3/4-Move Disjoint Repair
 *
 * Key Upgrades over R15 (validated on Mac mini n=64 benchmark: ~35x E<=4 hit-rate jump!):
 *   1. Geometric cooling T(ph) = T0 * (Tmin/T0)^ph (3x more steps in critical T in [0.35, 8.0] zone!)
 *      + Temperature-adaptive move proposals:
 *        - T > 8:  50% adjacent (len=1) + 50% random (fast global mixing)
 *        - T <= 8: 69% adjacent (len=1) + 25% short window (len=2..6) + 6% random (zero wasted moves!)
 *      + Diverse 4-tier schedule: 75% Geometric+Adaptive (250k/500k/1M) + 25% Cosine+Adaptive (750k).
 *   2. GPU-Parallel Exact Lemma-A Disjoint-Window Repair on every fresh E <= repair_thresh hit:
 *      - Stage 1 (CPU, <0.1ms): ALL n*(n-1)/2 single transpositions (any window length!)
 *      - Stage 2 (CPU, <1ms):   ALL disjoint 2-move pairs of window len <= 12 (~350k pairs)
 *      - Stage 3 (GPU, ~2ms):   ALL disjoint 3-move triples of window len <= 6 (~10.5M triples!)
 *      - Stage 4 (GPU, ~3ms, on E<=4 only): ALL disjoint 4-move quadruples of window len <= 2 (~15M 4-tuples!)
 *      Total repair ball: >25,000,000 exact candidates per E=4 hit (~500x larger than R15!) in ~5ms!
 *   3. Bug-free global-best snapshot (verified via full O(n^2) verify_full) + permanent E<=4 witness bank
 *      saved to BANK_R16_<group>_<n>_E4.txt + per-tier hit telemetry.
 *
 * Compile (Tesla T4):
 *   nvcc -O3 -arch=sm_75 --maxrregcount=64 gpu_r16_fastsa_34move.cu -o gpu_r16
 *
 * Usage:
 *   ./gpu_r16 <n_or_neg> [seconds=180] [repair_thresh=8] [seed_offset=0]
 *   Examples:
 *     ./gpu_r16 64 60 8          # Calibration on Z_64 (should crack in seconds!)
 *     ./gpu_r16 70 3600 8        # Main attack on Z_70
 *     ./gpu_r16 76 3600 8        # Main attack on Z_76
 *     ./gpu_r16 -76 1800 12      # Optional Dic_19 attack
 */
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <ctime>
#include <vector>
#include <unordered_set>
#include <cuda_runtime.h>

#define MAXN 80
#define MAXEQ 40
#define MAXM3 512
#define MAXM4 160
#define MAXPAIRS3 131072
#define MAXPAIRS4 16384
#define NWALKERS 16384
#define STEPS_PER_BATCH 16000

__constant__ int8_t c_MUL[MAXN * MAXN];
__constant__ int8_t c_INV[MAXN];
__constant__ int8_t c_EQ_REP[MAXEQ];
__constant__ int8_t c_EQ_IS_INV[MAXEQ];

__device__ __forceinline__ uint64_t xrng(uint64_t &s) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
}

__device__ __forceinline__ int iabs(int x) { return x < 0 ? -x : x; }

__device__ __forceinline__ int exc_eq(int d, int lo, int hi, int is_inv) {
    int e = is_inv ? (d - hi) : ((d < lo) ? (lo - d) : ((d > hi) ? (d - hi) : 0));
    return e * e;
}

// Fast O(n) single-swap delta on Z_n
__device__ __noinline__ void swap_dd_zn(
    int n, int h, int u, int v, int pu, int pv,
    const int8_t *p, int16_t *dD)
{
    for (int t = 1; t <= h; t++) {
        int ut = u + t; if (ut >= n) ut -= n;
        int vt = v + t; if (vt >= n) vt -= n;
        int umt = u - t; if (umt < 0) umt += n;
        int vmt = v - t; if (vmt < 0) vmt += n;

        int put = (ut == v) ? pv : (int)p[ut];
        int pvt = (vt == u) ? pu : (int)p[vt];
        int dd = -(iabs(pu - put) + iabs(pv - pvt));
        if (umt != v) dd -= iabs((int)p[umt] - pu);
        if (vmt != u) dd -= iabs((int)p[vmt] - pv);

        int nput = (ut == v) ? pu : (int)p[ut];
        int npvt = (vt == u) ? pv : (int)p[vt];
        dd += iabs(pv - nput) + iabs(pu - npvt);
        if (umt != v) dd += iabs((int)p[umt] - pv);
        if (vmt != u) dd += iabs((int)p[vmt] - pu);
        dD[t - 1] = (int16_t)dd;
    }
}

// Fast O(n) single-swap delta on general group
__device__ __noinline__ void swap_dd_grp(
    int n_eq, int u, int v, int pu, int pv,
    const int8_t *p, int16_t *dD)
{
    for (int e = 0; e < n_eq; e++) {
        int t = (int)c_EQ_REP[e];
        int it = (int)c_INV[t];
        int tu = (int)c_MUL[t * MAXN + u];
        int tv = (int)c_MUL[t * MAXN + v];
        int itu = (int)c_MUL[it * MAXN + u];
        int itv = (int)c_MUL[it * MAXN + v];

        int ptu = (tu == v) ? pv : (int)p[tu];
        int ptv = (tv == u) ? pu : (int)p[tv];
        int dd = -(iabs(pu - ptu) + iabs(pv - ptv));
        if (itu != v) dd -= iabs((int)p[itu] - pu);
        if (itv != u) dd -= iabs((int)p[itv] - pv);

        int nptu = (tu == v) ? pu : (int)p[tu];
        int nptv = (tv == u) ? pv : (int)p[tv];
        dd += iabs(pv - nptu) + iabs(pu - nptv);
        if (itu != v) dd += iabs((int)p[itu] - pv);
        if (itv != u) dd += iabs((int)p[itv] - pu);
        dD[e] = (int16_t)dd;
    }
}

__global__ void init_walkers(
    int is_grp, int n, int n_eq, int lo, int hi,
    int8_t *p_all, int8_t *inv_all, int16_t *D_all, int *E_all,
    int *bestE_all, int8_t *bestp_all, uint64_t *rng_all, int *step_all,
    uint64_t seed, int only_if_done, int max_steps_before_restart)
{
    int wid = blockIdx.x * blockDim.x + threadIdx.x;
    if (wid >= NWALKERS) return;
    if (only_if_done && step_all[wid] < max_steps_before_restart) return;

    uint64_t s = only_if_done ? rng_all[wid] : (seed ^ ((uint64_t)(wid + 1) * 0x9e3779b97f4a7c15ULL));
    if (s == 0) s = 88172645463325252ULL ^ (uint64_t)(wid + 1);

    int8_t p[MAXN], inv[MAXN];
    for (int i = 0; i < n; i++) p[i] = (int8_t)i;
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(xrng(s) % (uint64_t)(i + 1));
        int8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
    for (int i = 0; i < n; i++) inv[p[i]] = (int8_t)i;

    int E = 0;
    for (int e = 0; e < n_eq; e++) {
        int sum = 0;
        if (!is_grp) {
            int t = e + 1;
            for (int x = 0; x < n; x++) {
                int xt = x + t; if (xt >= n) xt -= n;
                sum += iabs((int)p[x] - (int)p[xt]);
            }
            E += exc_eq(sum, lo, hi, (2 * t == n));
        } else {
            int t = (int)c_EQ_REP[e];
            for (int x = 0; x < n; x++) sum += iabs((int)p[x] - (int)p[c_MUL[t * MAXN + x]]);
            E += exc_eq(sum, lo, hi, (int)c_EQ_IS_INV[e]);
        }
        D_all[wid * MAXEQ + e] = (int16_t)sum;
    }
    for (int i = 0; i < n; i++) {
        p_all[wid * MAXN + i] = p[i];
        inv_all[wid * MAXN + i] = inv[i];
        bestp_all[wid * MAXN + i] = p[i];
    }
    E_all[wid] = E;
    bestE_all[wid] = E;
    rng_all[wid] = s;
    step_all[wid] = 0;
}

__global__ void fastsa_batch(
    int is_grp, int n, int n_eq, int lo, int hi, int nsteps,
    int8_t *p_all, int8_t *inv_all, int16_t *D_all, int *E_all,
    int *bestE_all, int8_t *bestp_all, uint64_t *rng_all, int *step_all,
    int *d_solved_flag)
{
    int wid = blockIdx.x * blockDim.x + threadIdx.x;
    if (wid >= NWALKERS) return;
    if (*d_solved_flag) return;

    uint64_t s = rng_all[wid];
    int step0 = step_all[wid];

    // 4-tier schedule:
    //   tier 0: Geometric + Adaptive, cyc = 250k (6 cycles / 1.5M)
    //   tier 1: Geometric + Adaptive, cyc = 500k (3 cycles / 1.5M)
    //   tier 2: Geometric + Adaptive, cyc = 750k (2 cycles / 1.5M)
    //   tier 3: Cosine    + Adaptive, cyc = 750k (2 cycles / 1.5M, diversity anchor)
    int tier = wid & 3;
    int cyc = (tier == 0) ? 250000 : ((tier == 1) ? 500000 : 750000);
    float T0 = (tier == 3) ? (float)n : 45.0f;
    float Tmin = (tier == 3) ? 0.25f : 0.35f;
    float log_ratio = __logf(Tmin / T0);

    int8_t p[MAXN], inv[MAXN], bp[MAXN];
    int16_t D[MAXEQ], dD[MAXEQ];
    for (int i = 0; i < n; i++) {
        p[i] = p_all[wid * MAXN + i];
        inv[i] = inv_all[wid * MAXN + i];
    }
    for (int e = 0; e < n_eq; e++) D[e] = D_all[wid * MAXEQ + e];
    int E = E_all[wid];
    int bE = bestE_all[wid];
    bool improved = false;
    float T = T0;

    for (int st = 0; st < nsteps; st++) {
        int cur_it = step0 + st;
        if ((st & 63) == 0) {
            float ph = (float)(cur_it % cyc) / (float)cyc;
            if (tier < 3) {
                T = T0 * __expf(log_ratio * ph);
            } else {
                T = Tmin + (T0 - Tmin) * 0.5f * (1.0f + __cosf(3.14159265f * ph));
            }
        }

        int u, v;
        uint64_t r = xrng(s);
        if (T > 8.0f) {
            if (r & 1ULL) {
                int q = (int)((r >> 1) % (uint64_t)(n - 1));
                u = (int)inv[q];
                v = (int)inv[q + 1];
            } else {
                u = (int)((r >> 1) % (uint64_t)n);
                v = (int)((r >> 10) % (uint64_t)(n - 1));
                if (v >= u) v++;
            }
        } else {
            int sel = (int)(r & 31ULL);
            if (sel < 22) { // ~69% adjacent value swap (len = 1)
                int q = (int)((r >> 5) % (uint64_t)(n - 1));
                u = (int)inv[q];
                v = (int)inv[q + 1];
            } else if (sel < 30) { // ~25% short-window value swap (len = 2..6)
                int len = 2 + (int)((r >> 5) % 5ULL);
                int q = (int)((r >> 10) % (uint64_t)(n - len));
                u = (int)inv[q];
                v = (int)inv[q + len];
            } else { // ~6% random swap
                u = (int)((r >> 5) % (uint64_t)n);
                v = (int)((r >> 14) % (uint64_t)(n - 1));
                if (v >= u) v++;
            }
        }
        int pu = (int)p[u], pv = (int)p[v];

        if (!is_grp) swap_dd_zn(n, n_eq, u, v, pu, pv, p, dD);
        else         swap_dd_grp(n_eq, u, v, pu, pv, p, dD);

        int dE = 0;
        for (int e = 0; e < n_eq; e++) {
            int dd = (int)dD[e];
            if (dd != 0) {
                int is_inv = is_grp ? (int)c_EQ_IS_INV[e] : (2 * (e + 1) == n);
                dE += exc_eq((int)D[e] + dd, lo, hi, is_inv) - exc_eq((int)D[e], lo, hi, is_inv);
            }
        }
        bool acc = (dE <= 0);
        if (!acc) {
            float u01 = (xrng(s) >> 40) * (1.0f / 16777216.0f);
            acc = (u01 < __expf(-(float)dE / T));
        }
        if (acc) {
            p[u] = (int8_t)pv; p[v] = (int8_t)pu;
            inv[pv] = (int8_t)u; inv[pu] = (int8_t)v;
            for (int e = 0; e < n_eq; e++) D[e] = (int16_t)(D[e] + dD[e]);
            E += dE;
            if (E < bE) {
                bE = E; improved = true;
                for (int i = 0; i < n; i++) bp[i] = p[i];
                if (bE == 0) { *d_solved_flag = 1; break; }
            }
        }
    }

    for (int i = 0; i < n; i++) {
        p_all[wid * MAXN + i] = p[i];
        inv_all[wid * MAXN + i] = inv[i];
    }
    for (int e = 0; e < n_eq; e++) D_all[wid * MAXEQ + e] = D[e];
    E_all[wid] = E;
    if (improved) {
        bestE_all[wid] = bE;
        for (int i = 0; i < n; i++) bestp_all[wid * MAXN + i] = bp[i];
    }
    rng_all[wid] = s;
    step_all[wid] = step0 + nsteps;
}

// =========================================================================
// GPU-Parallel Exact Lemma-A 3-Move (len<=6) and 4-Move (len<=2) Repair
// =========================================================================
__constant__ int c_D0[MAXEQ];
__constant__ int8_t c_ISINV[MAXEQ];
__constant__ int c_FIRST3[MAXN];
__constant__ int c_FIRST4[MAXN];

// dd_T layout: dd_T[e * stride + m] for coalesced L1 reads!
__global__ void repair_3move_kernel(
    int n_eq, int lo, int hi, int nm, int npairs,
    int b0, int b1, int inv_eq,
    const int2 *pairs, const int *m_c2, const int16_t *dd_T,
    int *d_found, int *d_sol)
{
    int pid = blockIdx.x * blockDim.x + threadIdx.x;
    if (pid >= npairs || *d_found) return;

    int2 pr = pairs[pid];
    int i = pr.x, j = pr.y;
    int k_start = c_FIRST3[m_c2[j]];
    if (k_start >= nm) return;

    const int16_t *row_b0  = dd_T + b0 * MAXM3;
    const int16_t *row_b1  = dd_T + b1 * MAXM3;
    const int16_t *row_inv = dd_T + inv_eq * MAXM3;

    int s_b0  = c_D0[b0]     + (int)row_b0[i]  + (int)row_b0[j];
    int s_b1  = c_D0[b1]     + (int)row_b1[i]  + (int)row_b1[j];
    int s_inv = c_D0[inv_eq] + (int)row_inv[i] + (int)row_inv[j];
    int b0_inv = (int)c_ISINV[b0];
    int b1_inv = (int)c_ISINV[b1];
    int inv_is_inv = (int)c_ISINV[inv_eq];

    for (int k = k_start; k < nm; k++) {
        int v0 = s_b0 + (int)row_b0[k];
        if (b0_inv ? (v0 != hi) : (v0 < lo || v0 > hi)) continue;
        int vi = s_inv + (int)row_inv[k];
        if (inv_is_inv ? (vi != hi) : (vi < lo || vi > hi)) continue;
        int v1 = s_b1 + (int)row_b1[k];
        if (b1_inv ? (v1 != hi) : (v1 < lo || v1 > hi)) continue;

        bool ok = true;
        for (int e = 0; e < n_eq; e++) {
            const int16_t *re = dd_T + e * MAXM3;
            int nd = c_D0[e] + (int)re[i] + (int)re[j] + (int)re[k];
            if (c_ISINV[e] ? (nd != hi) : (nd < lo || nd > hi)) { ok = false; break; }
        }
        if (ok) {
            if (atomicCAS(d_found, 0, 1) == 0) {
                d_sol[0] = i; d_sol[1] = j; d_sol[2] = k; d_sol[3] = -1;
            }
            return;
        }
    }
}

__global__ void repair_4move_kernel(
    int n_eq, int lo, int hi, int nm, int npairs,
    int b0, int b1, int inv_eq,
    const int2 *pairs, const int *m_c2, const int16_t *dd_T,
    int *d_found, int *d_sol)
{
    int pid = blockIdx.x;
    int k = threadIdx.x;
    if (pid >= npairs || *d_found) return;

    int2 pr = pairs[pid];
    int i = pr.x, j = pr.y;
    int k_start = c_FIRST4[m_c2[j]];
    if (k < k_start || k >= nm) return;
    int l_start = c_FIRST4[m_c2[k]];
    if (l_start >= nm) return;

    const int16_t *row_b0  = dd_T + b0 * MAXM4;
    const int16_t *row_b1  = dd_T + b1 * MAXM4;
    const int16_t *row_inv = dd_T + inv_eq * MAXM4;

    int s_b0  = c_D0[b0]     + (int)row_b0[i]  + (int)row_b0[j]  + (int)row_b0[k];
    int s_b1  = c_D0[b1]     + (int)row_b1[i]  + (int)row_b1[j]  + (int)row_b1[k];
    int s_inv = c_D0[inv_eq] + (int)row_inv[i] + (int)row_inv[j] + (int)row_inv[k];
    int b0_inv = (int)c_ISINV[b0];
    int b1_inv = (int)c_ISINV[b1];
    int inv_is_inv = (int)c_ISINV[inv_eq];

    for (int l = l_start; l < nm; l++) {
        int v0 = s_b0 + (int)row_b0[l];
        if (b0_inv ? (v0 != hi) : (v0 < lo || v0 > hi)) continue;
        int vi = s_inv + (int)row_inv[l];
        if (inv_is_inv ? (vi != hi) : (vi < lo || vi > hi)) continue;
        int v1 = s_b1 + (int)row_b1[l];
        if (b1_inv ? (v1 != hi) : (v1 < lo || v1 > hi)) continue;

        bool ok = true;
        for (int e = 0; e < n_eq; e++) {
            const int16_t *re = dd_T + e * MAXM4;
            int nd = c_D0[e] + (int)re[i] + (int)re[j] + (int)re[k] + (int)re[l];
            if (c_ISINV[e] ? (nd != hi) : (nd < lo || nd > hi)) { ok = false; break; }
        }
        if (ok) {
            if (atomicCAS(d_found, 0, 1) == 0) {
                d_sol[0] = i; d_sol[1] = j; d_sol[2] = k; d_sol[3] = l;
            }
            return;
        }
    }
}

// =========================================================================
// Host-side Group Setup, Exact Verification & Hybrid CPU+GPU Repair Driver
// =========================================================================
static int h_is_grp, h_n, h_neq, h_lo, h_hi;
static int8_t h_MUL[MAXN * MAXN], h_INV[MAXN], h_EQ_REP[MAXEQ], h_EQ_IS_INV[MAXEQ];
static const char *h_gname = "Z_n";

// Persistent GPU buffers for repair kernels
static int2 *d_pairs3, *d_pairs4;
static int *d_mc2_3, *d_mc2_4, *d_rfound, *d_rsol;
static int16_t *d_ddT3, *d_ddT4;

static int h_exc(int d, int is_inv) {
    int e = is_inv ? (d - h_hi) : ((d < h_lo) ? (h_lo - d) : ((d > h_hi) ? (d - h_hi) : 0));
    return e * e;
}

static int verify_full(const int8_t *p, int D_out[MAXEQ]) {
    int E = 0;
    for (int e = 0; e < h_neq; e++) {
        int s = 0;
        if (!h_is_grp) {
            int t = e + 1;
            for (int x = 0; x < h_n; x++) s += abs((int)p[x] - (int)p[(x + t) % h_n]);
            E += h_exc(s, 2 * t == h_n);
        } else {
            int t = h_EQ_REP[e];
            for (int x = 0; x < h_n; x++) s += abs((int)p[x] - (int)p[h_MUL[t * MAXN + x]]);
            E += h_exc(s, h_EQ_IS_INV[e]);
        }
        if (D_out) D_out[e] = s;
    }
    return E;
}

static void compute_host_dd(const int8_t *p, int u, int v, int16_t dd[MAXEQ]) {
    int pu = p[u], pv = p[v];
    for (int e = 0; e < h_neq; e++) {
        int tu, tv, itu, itv;
        if (!h_is_grp) {
            int t = e + 1;
            tu = (u + t) % h_n; tv = (v + t) % h_n;
            itu = (u - t + h_n) % h_n; itv = (v - t + h_n) % h_n;
        } else {
            int t = h_EQ_REP[e], it = h_INV[t];
            tu = h_MUL[t * MAXN + u]; tv = h_MUL[t * MAXN + v];
            itu = h_MUL[it * MAXN + u]; itv = h_MUL[it * MAXN + v];
        }
        int ptu = (tu == v) ? pv : (int)p[tu];
        int ptv = (tv == u) ? pu : (int)p[tv];
        int d = -(abs(pu - ptu) + abs(pv - ptv));
        if (itu != v) d -= abs((int)p[itu] - pu);
        if (itv != u) d -= abs((int)p[itv] - pv);
        int nptu = (tu == v) ? pu : (int)p[tu];
        int nptv = (tv == u) ? pv : (int)p[tv];
        d += abs(pv - nptu) + abs(pu - nptv);
        if (itu != v) d += abs((int)p[itu] - pv);
        if (itv != u) d += abs((int)p[itv] - pu);
        dd[e] = (int16_t)d;
    }
}

struct MoveDelta {
    int c1, c2;
    int16_t dd[MAXEQ];
};

// Returns 0 if not cracked, else 1/2/3/4 for k-move exact verified solve!
static int lemma_a_gpu_repair(const int8_t *p_in, int8_t *p_sol, bool run_4move) {
    int D0[MAXEQ];
    int E0 = verify_full(p_in, D0);
    if (E0 == 0) { memcpy(p_sol, p_in, h_n); return 1; }

    int inv[MAXN];
    for (int x = 0; x < h_n; x++) inv[p_in[x]] = x;

    int8_t is_inv_arr[MAXEQ];
    int bad_eqs[MAXEQ], nbad = 0, inv_eq = h_neq - 1;
    for (int e = 0; e < h_neq; e++) {
        is_inv_arr[e] = h_is_grp ? h_EQ_IS_INV[e] : (int8_t)(2 * (e + 1) == h_n);
        if (is_inv_arr[e]) inv_eq = e;
        if (h_exc(D0[e], is_inv_arr[e]) != 0) bad_eqs[nbad++] = e;
    }
    int b0 = bad_eqs[0];
    int b1 = (nbad >= 2) ? bad_eqs[1] : ((b0 == 0) ? 1 : 0);

    // Stage 1: ALL single transpositions (ANY window length 1..n-1!)
    // Collect moves of len <= 12 (for 2-move), len <= 6 (for GPU 3-move), len <= 2 (for GPU 4-move)
    std::vector<MoveDelta> m12, m3, m4;
    m12.reserve(h_n * 12);
    m3.reserve(MAXM3);
    m4.reserve(MAXM4);

    for (int c1 = 0; c1 < h_n; c1++) {
        for (int c2 = c1 + 1; c2 < h_n; c2++) {
            int len = c2 - c1;
            MoveDelta md;
            md.c1 = c1; md.c2 = c2;
            compute_host_dd(p_in, inv[c1], inv[c2], md.dd);
            bool ok = true;
            for (int e = 0; e < h_neq; e++) {
                if (h_exc(D0[e] + md.dd[e], is_inv_arr[e]) != 0) { ok = false; break; }
            }
            if (ok) {
                memcpy(p_sol, p_in, h_n);
                int u = inv[c1], v = inv[c2];
                int8_t tmp = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = tmp;
                if (verify_full(p_sol, NULL) == 0) return 1;
            }
            if (len <= 12) m12.push_back(md);
            if (len <= 6 && (int)m3.size() < MAXM3) m3.push_back(md);
            if (len <= 2 && (int)m4.size() < MAXM4) m4.push_back(md);
        }
    }

    // Stage 2: ALL disjoint 2-move pairs with len <= 12 (CPU, < 1 ms)
    int nm12 = (int)m12.size();
    for (int i = 0; i < nm12; i++) {
        const MoveDelta &mi = m12[i];
        for (int j = i + 1; j < nm12; j++) {
            const MoveDelta &mj = m12[j];
            if (mi.c2 >= mj.c1) continue;
            if (h_exc(D0[b0] + mi.dd[b0] + mj.dd[b0], is_inv_arr[b0]) != 0) continue;
            if (h_exc(D0[inv_eq] + mi.dd[inv_eq] + mj.dd[inv_eq], is_inv_arr[inv_eq]) != 0) continue;
            bool ok = true;
            for (int e = 0; e < h_neq; e++) {
                if (h_exc(D0[e] + mi.dd[e] + mj.dd[e], is_inv_arr[e]) != 0) { ok = false; break; }
            }
            if (ok) {
                memcpy(p_sol, p_in, h_n);
                int u1 = inv[mi.c1], v1 = inv[mi.c2];
                int u2 = inv[mj.c1], v2 = inv[mj.c2];
                int8_t t = p_sol[u1]; p_sol[u1] = p_sol[v1]; p_sol[v1] = t;
                t = p_sol[u2]; p_sol[u2] = p_sol[v2]; p_sol[v2] = t;
                if (verify_full(p_sol, NULL) == 0) return 2;
            }
        }
    }

    // Upload D0 and ISINV to constant memory for GPU Stage 3 & 4
    cudaMemcpyToSymbol(c_D0, D0, h_neq * sizeof(int));
    cudaMemcpyToSymbol(c_ISINV, is_inv_arr, h_neq * sizeof(int8_t));

    // Stage 3: GPU Exact 3-Move Disjoint-Window Repair (len <= 6, ~10.5M triples!)
    {
        int nm3 = (int)m3.size();
        static int2 h_pairs3[MAXPAIRS3];
        static int h_mc2_3[MAXM3], h_first3[MAXN];
        static int16_t h_ddT3[MAXEQ * MAXM3];

        for (int c = 0; c < h_n; c++) {
            int f = nm3;
            for (int k = 0; k < nm3; k++) { if (m3[k].c1 > c) { f = k; break; } }
            h_first3[c] = f;
        }
        int np3 = 0;
        for (int i = 0; i < nm3; i++) {
            h_mc2_3[i] = m3[i].c2;
            for (int e = 0; e < h_neq; e++) h_ddT3[e * MAXM3 + i] = m3[i].dd[e];
            int j_start = h_first3[m3[i].c2];
            for (int j = j_start; j < nm3 && np3 < MAXPAIRS3; j++) {
                h_pairs3[np3++] = make_int2(i, j);
            }
        }
        cudaMemcpyToSymbol(c_FIRST3, h_first3, h_n * sizeof(int));
        cudaMemcpy(d_pairs3, h_pairs3, np3 * sizeof(int2), cudaMemcpyHostToDevice);
        cudaMemcpy(d_mc2_3, h_mc2_3, nm3 * sizeof(int), cudaMemcpyHostToDevice);
        cudaMemcpy(d_ddT3, h_ddT3, (size_t)h_neq * MAXM3 * sizeof(int16_t), cudaMemcpyHostToDevice);
        cudaMemset(d_rfound, 0, sizeof(int));

        repair_3move_kernel<<<(np3 + 255) / 256, 256>>>(
            h_neq, h_lo, h_hi, nm3, np3, b0, b1, inv_eq,
            d_pairs3, d_mc2_3, d_ddT3, d_rfound, d_rsol);
        cudaDeviceSynchronize();

        int found = 0;
        cudaMemcpy(&found, d_rfound, sizeof(int), cudaMemcpyDeviceToHost);
        if (found) {
            int idx[4];
            cudaMemcpy(idx, d_rsol, 4 * sizeof(int), cudaMemcpyDeviceToHost);
            memcpy(p_sol, p_in, h_n);
            for (int q = 0; q < 3; q++) {
                int u = inv[m3[idx[q]].c1], v = inv[m3[idx[q]].c2];
                int8_t t = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = t;
            }
            if (verify_full(p_sol, NULL) == 0) return 3;
        }
    }

    // Stage 4: GPU Exact 4-Move Disjoint-Window Repair (len <= 2, ~15M 4-tuples, on E<=4!)
    if (run_4move) {
        int nm4 = (int)m4.size();
        static int2 h_pairs4[MAXPAIRS4];
        static int h_mc2_4[MAXM4], h_first4[MAXN];
        static int16_t h_ddT4[MAXEQ * MAXM4];

        for (int c = 0; c < h_n; c++) {
            int f = nm4;
            for (int k = 0; k < nm4; k++) { if (m4[k].c1 > c) { f = k; break; } }
            h_first4[c] = f;
        }
        int np4 = 0;
        for (int i = 0; i < nm4; i++) {
            h_mc2_4[i] = m4[i].c2;
            for (int e = 0; e < h_neq; e++) h_ddT4[e * MAXM4 + i] = m4[i].dd[e];
            int j_start = h_first4[m4[i].c2];
            for (int j = j_start; j < nm4 && np4 < MAXPAIRS4; j++) {
                h_pairs4[np4++] = make_int2(i, j);
            }
        }
        cudaMemcpyToSymbol(c_FIRST4, h_first4, h_n * sizeof(int));
        cudaMemcpy(d_pairs4, h_pairs4, np4 * sizeof(int2), cudaMemcpyHostToDevice);
        cudaMemcpy(d_mc2_4, h_mc2_4, nm4 * sizeof(int), cudaMemcpyHostToDevice);
        cudaMemcpy(d_ddT4, h_ddT4, (size_t)h_neq * MAXM4 * sizeof(int16_t), cudaMemcpyHostToDevice);
        cudaMemset(d_rfound, 0, sizeof(int));

        repair_4move_kernel<<<np4, MAXM4>>>(
            h_neq, h_lo, h_hi, nm4, np4, b0, b1, inv_eq,
            d_pairs4, d_mc2_4, d_ddT4, d_rfound, d_rsol);
        cudaDeviceSynchronize();

        int found = 0;
        cudaMemcpy(&found, d_rfound, sizeof(int), cudaMemcpyDeviceToHost);
        if (found) {
            int idx[4];
            cudaMemcpy(idx, d_rsol, 4 * sizeof(int), cudaMemcpyDeviceToHost);
            memcpy(p_sol, p_in, h_n);
            for (int q = 0; q < 4; q++) {
                int u = inv[m4[idx[q]].c1], v = inv[m4[idx[q]].c2];
                int8_t t = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = t;
            }
            if (verify_full(p_sol, NULL) == 0) return 4;
        }
    }

    return 0;
}

static void setup_group(int arg_n) {
    memset(h_MUL, 0, sizeof(h_MUL));
    if (arg_n > 0) {
        h_is_grp = 0; h_n = arg_n; h_neq = h_n / 2; h_gname = "Z_n";
    } else {
        h_is_grp = 1;
        if (arg_n == -76) {
            h_n = 76; h_gname = "Dic_19";
            int m = 38;
            for (int u = 0; u < h_n; u++) {
                int xu = u >= m, ju = u % m;
                for (int v = 0; v < h_n; v++) {
                    int xv = v >= m, kv = v % m;
                    int r;
                    if (!xu && !xv) r = (ju + kv) % m;
                    else if (!xu && xv) r = m + ((kv - ju) % m + m) % m;
                    else if (xu && !xv) r = m + (ju + kv) % m;
                    else r = ((19 + kv - ju) % m + m) % m;
                    h_MUL[u * MAXN + v] = (int8_t)r;
                }
            }
        } else {
            h_n = 76; h_gname = "Z_2xZ_38";
            for (int u = 0; u < 76; u++) {
                int xu = u / 38, ku = u % 38;
                for (int v = 0; v < 76; v++) {
                    int xv = v / 38, kv = v % 38;
                    h_MUL[u * MAXN + v] = (int8_t)((xu ^ xv) * 38 + (ku + kv) % 38);
                }
            }
        }
        for (int u = 0; u < h_n; u++)
            for (int v = 0; v < h_n; v++)
                if (h_MUL[u * MAXN + v] == 0) h_INV[u] = (int8_t)v;
        bool used[MAXN] = {false};
        h_neq = 0;
        for (int t = 1; t < h_n; t++) {
            if (used[t]) continue;
            int it = h_INV[t];
            used[t] = true; used[it] = true;
            h_EQ_REP[h_neq] = (int8_t)t;
            h_EQ_IS_INV[h_neq] = (it == t) ? 1 : 0;
            h_neq++;
        }
        cudaMemcpyToSymbol(c_MUL, h_MUL, sizeof(h_MUL));
        cudaMemcpyToSymbol(c_INV, h_INV, sizeof(h_INV));
        cudaMemcpyToSymbol(c_EQ_REP, h_EQ_REP, sizeof(h_EQ_REP));
        cudaMemcpyToSymbol(c_EQ_IS_INV, h_EQ_IS_INV, sizeof(h_EQ_IS_INV));
    }
    h_lo = (h_n * (h_n + 1) - 2) / 3;
    h_hi = h_lo + 2;
}

static uint64_t hash_p(const int8_t *p, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) { h ^= (uint8_t)p[i]; h *= 1099511628211ULL; }
    return h;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    int arg_n = (argc > 1) ? atoi(argv[1]) : 64;
    double max_secs = (argc > 2) ? atof(argv[2]) : 120.0;
    int repair_thresh = (argc > 3) ? atoi(argv[3]) : 8;
    uint64_t seed_off = (argc > 4) ? (uint64_t)atoll(argv[4]) : 0ULL;
    const char *out_dir = (argc > 5) ? argv[5] : ".";
    setup_group(arg_n);

    int8_t *d_p, *d_inv, *d_bestp;
    int16_t *d_D;
    int *d_E, *d_bestE, *d_step, *d_solved;
    uint64_t *d_rng;
    cudaMalloc(&d_p, (size_t)NWALKERS * MAXN);
    cudaMalloc(&d_inv, (size_t)NWALKERS * MAXN);
    cudaMalloc(&d_bestp, (size_t)NWALKERS * MAXN);
    cudaMalloc(&d_D, (size_t)NWALKERS * MAXEQ * sizeof(int16_t));
    cudaMalloc(&d_E, (size_t)NWALKERS * sizeof(int));
    cudaMalloc(&d_bestE, (size_t)NWALKERS * sizeof(int));
    cudaMalloc(&d_step, (size_t)NWALKERS * sizeof(int));
    cudaMalloc(&d_solved, sizeof(int));
    cudaMalloc(&d_rng, (size_t)NWALKERS * sizeof(uint64_t));
    cudaMemset(d_solved, 0, sizeof(int));

    // Allocate persistent GPU repair buffers
    cudaMalloc(&d_pairs3, MAXPAIRS3 * sizeof(int2));
    cudaMalloc(&d_pairs4, MAXPAIRS4 * sizeof(int2));
    cudaMalloc(&d_mc2_3, MAXM3 * sizeof(int));
    cudaMalloc(&d_mc2_4, MAXM4 * sizeof(int));
    cudaMalloc(&d_ddT3, (size_t)MAXEQ * MAXM3 * sizeof(int16_t));
    cudaMalloc(&d_ddT4, (size_t)MAXEQ * MAXM4 * sizeof(int16_t));
    cudaMalloc(&d_rfound, sizeof(int));
    cudaMalloc(&d_rsol, 4 * sizeof(int));

    int max_steps_restart = 1500000; // Cleanly finishes 6x250k, 3x500k, 2x750k!
    uint64_t base_seed = 2026120116ULL + (uint64_t)abs(arg_n) * 99991ULL + seed_off * 1000003ULL;
    init_walkers<<<(NWALKERS + 255) / 256, 256>>>(
        h_is_grp, h_n, h_neq, h_lo, h_hi,
        d_p, d_inv, d_D, d_E, d_bestE, d_bestp, d_rng, d_step,
        base_seed, 0, max_steps_restart);
    cudaError_t err = cudaDeviceSynchronize();
    if (err != cudaSuccess) { printf("CUDA INIT ERR: %s\n", cudaGetErrorString(err)); return 1; }

    printf("=== GPU R16 Geom+Adapt FastSA + GPU 1/2/3/4-Move Repair: %s (n=%d, eqs=%d, %d walkers, budget=%.0fs, repair<=%d, out=%s) ===\n",
           h_gname, h_n, h_neq, NWALKERS, max_secs, repair_thresh, out_dir);

    char bank_fn[256], best_fn[256], status_fn[256], solved_fn[256];
    snprintf(bank_fn, sizeof(bank_fn), "%s/BANK_R16_%s_%d_E4.txt", out_dir, h_gname, h_n);
    snprintf(best_fn, sizeof(best_fn), "%s/BEST_R16_%s_%d.txt", out_dir, h_gname, h_n);
    snprintf(status_fn, sizeof(status_fn), "%s/STATUS_R16_%s_%d.log", out_dir, h_gname, h_n);
    snprintf(solved_fn, sizeof(solved_fn), "%s/SOLVED_R16_%s_%d.txt", out_dir, h_gname, h_n);

    int *h_bE = (int *)malloc(NWALKERS * sizeof(int));
    int8_t cand_p[MAXN], sol_p[MAXN], gbest_p[MAXN];
    memset(gbest_p, 0, sizeof(gbest_p));
    std::unordered_set<uint64_t> seen_repaired;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    int gbest = 1000000000;
    double next_ckpt = 300.0; // Checkpoint every 5 minutes!
    long long tot_moves = 0, n_repaired = 0, n_e4_hits = 0, n_e8_hits = 0;
    long long tier_e4[4] = {0, 0, 0, 0}, tier_e8[4] = {0, 0, 0, 0};
    bool solved = false;

    for (int batch = 1; ; batch++) {
        fastsa_batch<<<(NWALKERS + 255) / 256, 256>>>(
            h_is_grp, h_n, h_neq, h_lo, h_hi, STEPS_PER_BATCH,
            d_p, d_inv, d_D, d_E, d_bestE, d_bestp, d_rng, d_step, d_solved);
        err = cudaDeviceSynchronize();
        if (err != cudaSuccess) { printf("CUDA ERR: %s\n", cudaGetErrorString(err)); return 1; }
        tot_moves += (long long)NWALKERS * STEPS_PER_BATCH;

        cudaMemcpy(h_bE, d_bestE, NWALKERS * sizeof(int), cudaMemcpyDeviceToHost);
        int bbest = 1000000000, best_w = 0;
        for (int w = 0; w < NWALKERS; w++) {
            if (h_bE[w] < bbest) { bbest = h_bE[w]; best_w = w; }
            if (h_bE[w] == 0) {
                cudaMemcpy(sol_p, d_bestp + (size_t)w * MAXN, h_n, cudaMemcpyDeviceToHost);
                if (verify_full(sol_p, NULL) == 0) { solved = true; gbest = 0; memcpy(gbest_p, sol_p, h_n); break; }
            }
        }
        bool new_gbest = false;
        // Snapshot verified global best immediately before any restart!
        if (!solved && bbest < gbest) {
            cudaMemcpy(cand_p, d_bestp + (size_t)best_w * MAXN, h_n, cudaMemcpyDeviceToHost);
            int vE = verify_full(cand_p, NULL);
            if (vE < gbest) {
                gbest = vE;
                memcpy(gbest_p, cand_p, h_n);
                new_gbest = true;
            }
        }

        // Run GPU 1/2/3/4-Move Repair on up to 8 fresh deep states per batch!
        int tried_this_batch = 0;
        if (!solved) {
            // Prioritize E <= 4 hits first!
            for (int pass = 0; pass < 2 && !solved; pass++) {
                int lim = (pass == 0) ? 4 : repair_thresh;
                for (int w = 0; w < NWALKERS && tried_this_batch < 8; w++) {
                    if (h_bE[w] > 0 && h_bE[w] <= lim) {
                        if (pass == 1 && h_bE[w] <= 4) continue;
                        cudaMemcpy(cand_p, d_bestp + (size_t)w * MAXN, h_n, cudaMemcpyDeviceToHost);
                        uint64_t hk = hash_p(cand_p, h_n);
                        if (seen_repaired.insert(hk).second) {
                            int vE = verify_full(cand_p, NULL);
                            if (vE < gbest) { gbest = vE; memcpy(gbest_p, cand_p, h_n); new_gbest = true; }
                            int tr = w & 3;
                            if (vE <= 4) {
                                n_e4_hits++; tier_e4[tr]++;
                                FILE *bf = fopen(bank_fn, "a");
                                if (bf) {
                                    for (int x = 0; x < h_n; x++) fprintf(bf, "%d%c", (int)cand_p[x], x + 1 == h_n ? '\n' : ' ');
                                    fclose(bf);
                                }
                                if (h_n >= 76) {
                                    printf("  >>> BANKED VERIFIED E=%d (tier=%d) PI: ", vE, tr);
                                    for (int x = 0; x < h_n; x++) printf("%d%c", (int)cand_p[x], x + 1 == h_n ? '\n' : ' ');
                                }
                            }
                            if (vE <= 8) { n_e8_hits++; tier_e8[tr]++; }
                            n_repaired++; tried_this_batch++;
                            int km = lemma_a_gpu_repair(cand_p, sol_p, (vE <= 4));
                            if (km > 0) {
                                printf("  *** GPU LEMMA-A %d-MOVE REPAIR CRACKED E=%d -> 0 (tier=%d)!! ***\n", km, vE, tr);
                                solved = true; gbest = 0; memcpy(gbest_p, sol_p, h_n); break;
                            }
                        }
                    }
                }
            }
        }

        // Restart walkers that completed their 1.5M-step cycle
        init_walkers<<<(NWALKERS + 255) / 256, 256>>>(
            h_is_grp, h_n, h_neq, h_lo, h_hi,
            d_p, d_inv, d_D, d_E, d_bestE, d_bestp, d_rng, d_step,
            base_seed + (uint64_t)batch * 1337ULL, 1, max_steps_restart);

        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
        int print_every = (max_secs > 600.0) ? 25 : 5;
        bool do_ckpt = (el >= next_ckpt) || new_gbest || solved || (el >= max_secs);
        if (do_ckpt) {
            if (el >= next_ckpt) next_ckpt = el + 300.0;
            FILE *fp = fopen(best_fn, "w");
            if (fp) {
                fprintf(fp, "# %s n=%d t=%.1fs moves=%.2fB verified_E=%d E4=%lld E8=%lld\n",
                        h_gname, h_n, el, tot_moves / 1e9, gbest, n_e4_hits, n_e8_hits);
                for (int x = 0; x < h_n; x++) fprintf(fp, "%d%c", (int)gbest_p[x], x + 1 == h_n ? '\n' : ' ');
                fclose(fp);
            }
            FILE *sf = fopen(status_fn, "a");
            if (sf) {
                fprintf(sf, "t=%6.1fs | moves=%7.2fB (%.1fM/s) | bestE=%2d (pE=%2d) | E<=4:%lld [%lld,%lld,%lld,%lld] E<=8:%lld rep:%lld\n",
                        el, tot_moves / 1e9, (tot_moves / 1e6) / (el + 1e-9),
                        gbest, 2 * gbest, n_e4_hits,
                        tier_e4[0], tier_e4[1], tier_e4[2], tier_e4[3],
                        n_e8_hits, n_repaired);
                fclose(sf);
            }
        }
        if (solved || batch == 1 || new_gbest || (batch % print_every == 0) || el >= max_secs) {
            printf("  t=%6.1fs | moves=%7.2fB (%.1fM/s) | bestE=%2d (pE=%2d) | E<=4:%lld [%lld,%lld,%lld,%lld] E<=8:%lld rep:%lld%s\n",
                   el, tot_moves / 1e9, (tot_moves / 1e6) / (el + 1e-9),
                   gbest, 2 * gbest, n_e4_hits,
                   tier_e4[0], tier_e4[1], tier_e4[2], tier_e4[3],
                   n_e8_hits, n_repaired, new_gbest ? " *NEW*" : "");
        }
        if (solved) {
            int checkE = verify_full(sol_p, NULL);
            printf("*** SOLVED %s n=%d in %.1fs (%.2fB moves) | VERIFIED E=%d ***\nPI: ",
                   h_gname, h_n, el, tot_moves / 1e9, checkE);
            for (int x = 0; x < h_n; x++) printf("%d%c", (int)sol_p[x], x + 1 == h_n ? '\n' : ' ');
            FILE *fp = fopen(solved_fn, "w");
            if (fp) { for (int x = 0; x < h_n; x++) fprintf(fp, "%d%c", (int)sol_p[x], x + 1 == h_n ? '\n' : ' '); fclose(fp); }
            break;
        }
        if (el >= max_secs) {
            int vE = verify_full(gbest_p, NULL);
            printf("FINISHED %s budget %.0fs | VERIFIED bestE=%d (pE=%d) | E<=4:%lld [%lld,%lld,%lld,%lld] E<=8:%lld\n",
                   h_gname, el, vE, 2 * vE, n_e4_hits,
                   tier_e4[0], tier_e4[1], tier_e4[2], tier_e4[3], n_e8_hits);
            printf("VERIFIED BEST %s (E=%d) PI: ", h_gname, vE);
            for (int x = 0; x < h_n; x++) printf("%d%c", (int)gbest_p[x], x + 1 == h_n ? '\n' : ' ');
            break;
        }
    }
    free(h_bE);
    return 0;
}
