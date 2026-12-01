#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

#define MAXN 80
#define MAXEQ 40

static int g_n, g_neq, g_lo, g_hi;
static volatile int g_stop = 0;
static volatile int g_solved = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_e4_hits = 0, g_e8_hits = 0, g_bestE = 1000000000;
static uint64_t g_seen[65536];
static int g_nseen = 0;

static inline uint64_t xrng(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *s = x; return x;
}
static inline int iabs(int x) { return x < 0 ? -x : x; }
static inline int exc_eq(int d, int is_inv) {
    int e = is_inv ? (d - g_hi) : ((d < g_lo) ? (g_lo - d) : ((d > g_hi) ? (d - g_hi) : 0));
    return e * e;
}
static uint64_t hash_p(const int8_t *p) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < g_n; i++) { h ^= (uint8_t)p[i]; h *= 1099511628211ULL; }
    return h;
}
static int verify_full(const int8_t *p, int D_out[MAXEQ]) {
    int E = 0;
    for (int t = 1; t <= g_neq; t++) {
        int s = 0;
        for (int x = 0; x < g_n; x++) {
            int xt = x + t; if (xt >= g_n) xt -= g_n;
            s += iabs((int)p[x] - (int)p[xt]);
        }
        if (D_out) D_out[t - 1] = s;
        E += exc_eq(s, 2 * t == g_n);
    }
    return E;
}
static inline void swap_dd_zn(int u, int v, int pu, int pv, const int8_t *p, int16_t *dD) {
    int n = g_n, h = g_neq;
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

typedef struct { int c1, c2; int16_t dd[MAXEQ]; } Move;

static int deep_repair(const int8_t *p_in, int8_t *p_sol, int max_k) {
    int D0[MAXEQ];
    int E0 = verify_full(p_in, D0);
    if (E0 == 0) { memcpy(p_sol, p_in, g_n); return 1; }
    int inv[MAXN];
    for (int x = 0; x < g_n; x++) inv[p_in[x]] = x;

    int bad_eqs[MAXEQ], nbad = 0;
    for (int e = 0; e < g_neq; e++)
        if (exc_eq(D0[e], 2 * (e + 1) == g_n) != 0) bad_eqs[nbad++] = e;
    int b0 = bad_eqs[0];
    int b1 = (nbad >= 2) ? bad_eqs[1] : ((b0 == 0) ? 1 : 0);
    int inv_eq = g_neq - 1;

    Move m12[1200], m5[450], m2[160];
    int nm12 = 0, nm5 = 0, nm2 = 0;

    for (int c1 = 0; c1 < g_n; c1++) {
        for (int c2 = c1 + 1; c2 < g_n; c2++) {
            int len = c2 - c1;
            Move m; m.c1 = c1; m.c2 = c2;
            swap_dd_zn(inv[c1], inv[c2], c1, c2, p_in, m.dd);
            int ok = 1;
            for (int e = 0; e < g_neq; e++)
                if (exc_eq(D0[e] + m.dd[e], e == inv_eq)) { ok = 0; break; }
            if (ok) {
                memcpy(p_sol, p_in, g_n);
                int u = inv[c1], v = inv[c2];
                int8_t tmp = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = tmp;
                if (verify_full(p_sol, NULL) == 0) return 1;
            }
            if (len <= 12) m12[nm12++] = m;
            if (len <= 5)  m5[nm5++] = m;
            if (len <= 2)  m2[nm2++] = m;
        }
    }
    if (max_k < 2) return 0;

    for (int i = 0; i < nm12; i++) {
        for (int j = i + 1; j < nm12; j++) {
            if (m12[i].c2 >= m12[j].c1) continue;
            if (exc_eq(D0[b0] + m12[i].dd[b0] + m12[j].dd[b0], b0 == inv_eq)) continue;
            if (D0[inv_eq] + m12[i].dd[inv_eq] + m12[j].dd[inv_eq] != g_hi) continue;
            int ok = 1;
            for (int e = 0; e < g_neq; e++)
                if (exc_eq(D0[e] + m12[i].dd[e] + m12[j].dd[e], e == inv_eq)) { ok = 0; break; }
            if (ok) {
                memcpy(p_sol, p_in, g_n);
                int u1 = inv[m12[i].c1], v1 = inv[m12[i].c2];
                int u2 = inv[m12[j].c1], v2 = inv[m12[j].c2];
                int8_t t = p_sol[u1]; p_sol[u1] = p_sol[v1]; p_sol[v1] = t;
                t = p_sol[u2]; p_sol[u2] = p_sol[v2]; p_sol[v2] = t;
                if (verify_full(p_sol, NULL) == 0) return 2;
            }
        }
    }
    if (max_k < 3) return 0;

    for (int i = 0; i < nm5; i++) {
        int c2i = m5[i].c2;
        for (int j = i + 1; j < nm5; j++) {
            if (c2i >= m5[j].c1) continue;
            int c2j = m5[j].c2;
            int s0 = D0[b0] + m5[i].dd[b0] + m5[j].dd[b0];
            int si = D0[inv_eq] + m5[i].dd[inv_eq] + m5[j].dd[inv_eq];
            int s1 = D0[b1] + m5[i].dd[b1] + m5[j].dd[b1];
            for (int k = j + 1; k < nm5; k++) {
                if (c2j >= m5[k].c1) continue;
                if (exc_eq(s0 + m5[k].dd[b0], b0 == inv_eq)) continue;
                if (si + m5[k].dd[inv_eq] != g_hi) continue;
                if (exc_eq(s1 + m5[k].dd[b1], b1 == inv_eq)) continue;
                int ok = 1;
                for (int e = 0; e < g_neq; e++)
                    if (exc_eq(D0[e] + m5[i].dd[e] + m5[j].dd[e] + m5[k].dd[e], e == inv_eq)) { ok = 0; break; }
                if (ok) {
                    memcpy(p_sol, p_in, g_n);
                    int idx[3] = {i, j, k};
                    for (int q = 0; q < 3; q++) {
                        int u = inv[m5[idx[q]].c1], v = inv[m5[idx[q]].c2];
                        int8_t t = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = t;
                    }
                    if (verify_full(p_sol, NULL) == 0) return 3;
                }
            }
        }
    }
    if (max_k < 4) return 0;

    for (int i = 0; i < nm2; i++) {
        int c2i = m2[i].c2;
        for (int j = i + 1; j < nm2; j++) {
            if (c2i >= m2[j].c1) continue;
            int c2j = m2[j].c2;
            int s0_2 = D0[b0] + m2[i].dd[b0] + m2[j].dd[b0];
            int si_2 = D0[inv_eq] + m2[i].dd[inv_eq] + m2[j].dd[inv_eq];
            for (int k = j + 1; k < nm2; k++) {
                if (c2j >= m2[k].c1) continue;
                int c2k = m2[k].c2;
                int s0_3 = s0_2 + m2[k].dd[b0];
                int si_3 = si_2 + m2[k].dd[inv_eq];
                for (int l = k + 1; l < nm2; l++) {
                    if (c2k >= m2[l].c1) continue;
                    if (exc_eq(s0_3 + m2[l].dd[b0], b0 == inv_eq)) continue;
                    if (si_3 + m2[l].dd[inv_eq] != g_hi) continue;
                    int ok = 1;
                    for (int e = 0; e < g_neq; e++)
                        if (exc_eq(D0[e] + m2[i].dd[e] + m2[j].dd[e] + m2[k].dd[e] + m2[l].dd[e], e == inv_eq)) { ok = 0; break; }
                    if (ok) {
                        memcpy(p_sol, p_in, g_n);
                        int idx[4] = {i, j, k, l};
                        for (int q = 0; q < 4; q++) {
                            int u = inv[m2[idx[q]].c1], v = inv[m2[idx[q]].c2];
                            int8_t t = p_sol[u]; p_sol[u] = p_sol[v]; p_sol[v] = t;
                        }
                        if (verify_full(p_sol, NULL) == 0) return 4;
                    }
                }
            }
        }
    }
    return 0;
}

typedef struct { int tid; long long moves; } TArg;

static void *worker(void *arg) {
    TArg *ta = (TArg *)arg;
    uint64_t rng = 0x202612019999ULL ^ ((uint64_t)(ta->tid + 1) * 0x9e3779b97f4a7c15ULL);
    int8_t p[MAXN], inv[MAXN], sol[MAXN];
    int16_t D[MAXEQ], dD[MAXEQ];
    int tier = ta->tid & 3;
    int cyc = (tier == 0) ? 250000 : ((tier == 1) ? 500000 : 750000);
    float T0 = (tier == 3) ? (float)g_n : 45.0f;
    float Tmin = (tier == 3) ? 0.25f : 0.35f;
    float log_ratio = logf(Tmin / T0);

    while (!g_stop && !g_solved) {
        for (int i = 0; i < g_n; i++) p[i] = (int8_t)i;
        for (int i = g_n - 1; i > 0; i--) {
            int j = (int)(xrng(&rng) % (uint64_t)(i + 1));
            int8_t t = p[i]; p[i] = p[j]; p[j] = t;
        }
        for (int i = 0; i < g_n; i++) inv[p[i]] = (int8_t)i;
        int Dtmp[MAXEQ];
        int E = verify_full(p, Dtmp);
        for (int e = 0; e < g_neq; e++) D[e] = (int16_t)Dtmp[e];
        int bE = E;
        float T = T0;
        int max_st = 1500000;
        for (int st = 0; st < max_st && !g_stop && !g_solved; st++) {
            if ((st & 63) == 0) {
                float ph = (float)(st % cyc) / (float)cyc;
                T = (tier < 3) ? (T0 * expf(log_ratio * ph)) : (Tmin + (T0 - Tmin) * 0.5f * (1.0f + cosf(3.14159265f * ph)));
            }
            uint64_t r = xrng(&rng);
            int u, v;
            if (T > 8.0f) {
                if (r & 1ULL) { int q = (int)((r >> 1) % (uint64_t)(g_n - 1)); u = inv[q]; v = inv[q + 1]; }
                else { u = (int)((r >> 1) % (uint64_t)g_n); v = (int)((r >> 10) % (uint64_t)(g_n - 1)); if (v >= u) v++; }
            } else {
                int sel = (int)(r & 31ULL);
                if (sel < 22) { int q = (int)((r >> 5) % (uint64_t)(g_n - 1)); u = inv[q]; v = inv[q + 1]; }
                else if (sel < 30) { int len = 2 + (int)((r >> 5) % 5ULL); int q = (int)((r >> 10) % (uint64_t)(g_n - len)); u = inv[q]; v = inv[q + len]; }
                else { u = (int)((r >> 5) % (uint64_t)g_n); v = (int)((r >> 14) % (uint64_t)(g_n - 1)); if (v >= u) v++; }
            }
            int pu = p[u], pv = p[v];
            swap_dd_zn(u, v, pu, pv, p, dD);
            int dE = 0;
            for (int e = 0; e < g_neq; e++) {
                int dd = dD[e];
                if (dd != 0) dE += exc_eq((int)D[e] + dd, 2 * (e + 1) == g_n) - exc_eq((int)D[e], 2 * (e + 1) == g_n);
            }
            int acc = (dE <= 0);
            if (!acc) {
                float u01 = (xrng(&rng) >> 40) * (1.0f / 16777216.0f);
                acc = (u01 < expf(-(float)dE / T));
            }
            if (acc) {
                p[u] = (int8_t)pv; p[v] = (int8_t)pu;
                inv[pv] = (int8_t)u; inv[pu] = (int8_t)v;
                for (int e = 0; e < g_neq; e++) D[e] = (int16_t)(D[e] + dD[e]);
                E += dE;
                if (E < bE) {
                    bE = E;
                    if (E <= 8) {
                        uint64_t hk = hash_p(p);
                        int fresh = 1;
                        pthread_mutex_lock(&g_mtx);
                        for (int i = 0; i < g_nseen; i++) if (g_seen[i] == hk) { fresh = 0; break; }
                        if (fresh && g_nseen < 65536) g_seen[g_nseen++] = hk;
                        if (fresh) {
                            if (E < g_bestE) g_bestE = E;
                            if (E <= 4) {
                                g_e4_hits++;
                                char fn[128]; snprintf(fn, sizeof(fn), "BANK_MAC_Z%d_E4.txt", g_n);
                                FILE *bf = fopen(fn, "a");
                                if (bf) { for (int x = 0; x < g_n; x++) fprintf(bf, "%d%c", (int)p[x], x+1==g_n?'\n':' '); fclose(bf); }
                            }
                            if (E <= 8) g_e8_hits++;
                        }
                        pthread_mutex_unlock(&g_mtx);
                        if (fresh) {
                            int km = (E == 0) ? 1 : deep_repair(p, sol, (E <= 4) ? 4 : 3);
                            if (E == 0) memcpy(sol, p, g_n);
                            if (km > 0 && verify_full(sol, NULL) == 0) {
                                pthread_mutex_lock(&g_mtx);
                                if (!g_solved) {
                                    g_solved = 1; g_bestE = 0;
                                    char fn[128]; snprintf(fn, sizeof(fn), "SOLVED_MAC_Z%d.txt", g_n);
                                    FILE *sf = fopen(fn, "w");
                                    if (sf) { for (int x = 0; x < g_n; x++) fprintf(sf, "%d%c", (int)sol[x], x+1==g_n?'\n':' '); fclose(sf); }
                                    printf("*** MAC R16 SOLVED Z_%d via %d-move repair (from E=%d)!! ***\n", g_n, km, E);
                                    fflush(stdout);
                                }
                                pthread_mutex_unlock(&g_mtx);
                            }
                        }
                    }
                }
            }
            ta->moves++;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    g_n = (argc > 1) ? atoi(argv[1]) : 70;
    int secs = (argc > 2) ? atoi(argv[2]) : 28800;
    int nthr = (argc > 3) ? atoi(argv[3]) : 8;
    g_neq = g_n / 2;
    g_lo = (g_n * (g_n + 1) - 2) / 3;
    g_hi = g_lo + 2;

    pthread_t th[16]; TArg args[16];
    for (int i = 0; i < nthr; i++) { args[i].tid = i; args[i].moves = 0; pthread_create(&th[i], NULL, worker, &args[i]); }
    printf("=== MAC R16 Overnight: Z_%d, %d threads, budget=%ds ===\n", g_n, nthr, secs);
    for (int elapsed = 0; elapsed < secs && !g_solved; elapsed += 300) {
        int sl = (secs - elapsed < 300) ? (secs - elapsed) : 300;
        struct timespec ts = {sl, 0};
        nanosleep(&ts, NULL);
        long long tot = 0;
        for (int i = 0; i < nthr; i++) tot += args[i].moves;
        printf("  t=%5ds | moves=%7.2fB (%.1fM/s) | bestE=%d | E<=4:%d E<=8:%d | solved=%d\n",
               elapsed + sl, tot/1e9, tot/1e6/(elapsed + sl + 1e-9), g_bestE, g_e4_hits, g_e8_hits, g_solved);
    }
    g_stop = 1;
    for (int i = 0; i < nthr; i++) pthread_join(th[i], NULL);
    printf("DONE MAC R16 Z_%d | bestE=%d | E<=4:%d E<=8:%d | solved=%d\n", g_n, g_bestE, g_e4_hits, g_e8_hits, g_solved);
    return 0;
}
