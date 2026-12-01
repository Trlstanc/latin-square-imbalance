# Latin Square Imbalance ($n \equiv 1 \pmod 3$) — Lean 4 Library, GPU Solvers & Open-Problem Roadmap

A verified Lean 4 library (**20 modules, 19,997 lines, 0 `sorry`, 0 `native_decide`, standard axioms only**), CUDA/C fast-SA + Lemma-A repair solvers, and an exhaustive map of proved obstructions for the open conjecture:

> **Open Problem ([lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3)):**
> For every $n \equiv 1 \pmod 3$, does there exist an $n \times n$ Latin square $L$ attaining the sharp minimum imbalance
> $$I(L) = \sum_{0 \le r_1 < r_2 < n} \left|d(r_1, r_2) - \frac{n(n+1)}{3}\right| = \frac{4n(n-1)}{9},$$
> where $d(r_1, r_2) = \sum_{s=0}^{n-1} |p_{r_1}(s) - p_{r_2}(s)|$?
>
> *Source:* H. Xia, C. P. Gomes, B. Selman, S. Szeider, *Agentic Neurosymbolic Collaboration for Mathematical Discovery: A Case Study in Combinatorial Design* ([arXiv:2603.08322v2](https://arxiv.org/abs/2603.08322v2), 2026).

The lower bound $I(L) \ge 4n(n-1)/9$ is already proved (`aist-latin-square-imbalance-1-mod-3.R1.H1`). The remaining open conjecture (`R1.H2`) asks for existence for all $n \equiv 1 \pmod 3$.

We pushed this problem hard — closing **every finite order $n \le 79$**, proving the **sharpest known all-$n$ and infinite-family upper bounds in Lean 4**, and mapping **~20 dead ends** across algebraic, recursive, matching-rounding, discrepancy, spectral, and Local CLT approaches. We're publishing the entire codebase, Lean proofs, solvers, and research reports openly so anyone else who wants to take a crack at breaking $O(n^3)$ or proving the full conjecture can start from the frontier instead of repeating dead ends.

---

## Highlights

| Milestone | Result | Verification |
|---|---|---|
| **Finite Optimality ($n \le 79$)** | All **27 admissible orders** $n = 1, 4, 7, \dots, 70, 73, 76, 79$ certified optimal (extending the paper's $n \le 52$ and closing the $n = 70, 76$ gaps) | [`LatinImbalance/AllOrdersLe79.lean`](LatinImbalance/AllOrdersLe79.lean), [PR #159004](https://github.com/lefttosolve2/open-math-agents/pull/159004) |
| **Best Infinite-Family Bound ($O(n^3)$)** | Exact $I(L) = \frac{n((n-1)^2 + 3)}{9} \sim \frac{n^3}{9}$ for every prime $p \equiv 2 \pmod 3$, $n = p - 1$ (`FoldUnits3p`) | [`LatinImbalance/FoldUnits3p.lean`](LatinImbalance/FoldUnits3p.lean) |
| **Best All-$n$ Bound ($O(n^{7/2})$)** | **Theorem G:** $I(L) \le \left(\frac{1}{\sqrt{240}} + o(1)\right) n^{7/2}$ for **all $n$** (explicit finite-$n$ bound for all $n \ge 16$), strictly beating uniform cyclic squares | [`LatinImbalance/AllNTwoBandBound.lean`](LatinImbalance/AllNTwoBandBound.lean) |
| **100% of Prime Powers $q \equiv 1 \pmod 3$** | Exact Paley ($240 I^2 \le q^7$) for all odd prime powers $q \ge 11$ + exact zero-drift Menon $(\mathbb{Z}_4)^k$ bound for all $q = 4^k$ | [`PaleyAllPrimePowers.lean`](LatinImbalance/PaleyAllPrimePowers.lean), [`MenonPowerOfFourSecondMoment.lean`](LatinImbalance/MenonPowerOfFourSecondMoment.lean) |
| **Proved Obstructions** | SBLS prolongation ($\ge a^3/3072$), dihedral Cayley impossibility (all $D_m$), $L_a \otimes L_2$ optimality in its 2-twin class, universal column-randomization floor ($2/45$), two-band floor ($1/60$) | See table below |
| **GPU / CPU Solvers** | CUDA Tesla T4 FastSA + GPU Lemma-A 1/2/3/4-move repair (~300M moves/s) cracked $Z_{70}$ in 46.6 min and $Z_{76}$ in 47.5 min; 8-core CPU C solver independently cracked $Z_{70}$ | [`solvers/gpu_r16_fastsa_34move.cu`](solvers/gpu_r16_fastsa_34move.cu), [`solvers/r16_mac_overnight.c`](solvers/r16_mac_overnight.c) |

---

## Verified Lean 4 Library (`LatinImbalance/`)

All modules compile under **Lean 4 `v4.33.1`** (`Mathlib v4.33.1`) with `autoImplicit = false`, **zero `sorry`**, **zero `native_decide`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):

### Core & Certified Finite Witnesses
- [`LatinImbalance/Defs.lean`](LatinImbalance/Defs.lean) — Exact definitions (`IsLatin`, `rowDist`, `imbalance`) matching `lefttosolve2/open-math-agents` (`OMA.S_aist_latin_square_imbalance_1_mod_3`) plus `Conjecture : Prop`.
- [`LatinImbalance/AllOrdersLe79.lean`](LatinImbalance/AllOrdersLe79.lean) — Complete reduction proving optimality for all 27 admissible orders $n \le 79$, splitting $n \ge 82$ by parity.
- [`LatinImbalance/OptimalOrder70.lean`](LatinImbalance/OptimalOrder70.lean) & [`LatinImbalance/OptimalOrder76.lean`](LatinImbalance/OptimalOrder76.lean) — Standalone kernel-verified proofs for the two hard even orders $n = 70$ and $n = 76$.

### Asymptotic Upper Bounds
- [`LatinImbalance/FoldUnits3p.lean`](LatinImbalance/FoldUnits3p.lean) — Exact $I(L) = n((n-1)^2 + 3)/9 \sim n^3/9$ for all primes $p \equiv 2 \pmod 3$, $n = p - 1$.
- [`LatinImbalance/AllNTwoBandBound.lean`](LatinImbalance/AllNTwoBandBound.lean) — **Theorem G**: universal exact per-shift two-band variance identity and $I(L) \le (1/\sqrt{240} + o(1)) n^{7/2}$ for all $n$.
- [`LatinImbalance/PaleySecondMoment.lean`](LatinImbalance/PaleySecondMoment.lean) — **Theorem P**: $240 I^2 \le p^7$ for primes $p \equiv 3 \pmod 4, p \ge 7$ + Dirichlet infinitude for $p \equiv 7 \pmod{12}$.
- [`LatinImbalance/PaleyAllPrimePowers.lean`](LatinImbalance/PaleyAllPrimePowers.lean) — Generalizes Theorem P to every odd prime power $q \ge 11$ (`GaloisField`) and every prime $p \equiv 1 \pmod 3$.
- [`LatinImbalance/MenonPowerOfFourSecondMoment.lean`](LatinImbalance/MenonPowerOfFourSecondMoment.lean) — **Theorem M**: exact zero-drift Menon $(\mathbb{Z}_4)^k$ bound for every $q = 4^k$.
- [`LatinImbalance/CyclicSecondMoment.lean`](LatinImbalance/CyclicSecondMoment.lean) — Exact cyclic second-moment baseline.
- [`LatinImbalance/PaleyTwoBand.lean`](LatinImbalance/PaleyTwoBand.lean) — Paley two-band construction and algebraic groundwork.

### Structural & Impossibility Theorems
- [`LatinImbalance/ProlongationLowerBound.lean`](LatinImbalance/ProlongationLowerBound.lean) — $I(\text{prolong}_1(L)) \ge a^3/3072$ for every SBLS ($a \ge 9$) and transversal.
- [`LatinImbalance/LeBrasProlongation.lean`](LatinImbalance/LeBrasProlongation.lean) — Le Bras SBLS framework and prolongation analysis.
- [`LatinImbalance/SubgroupParityObstruction.lean`](LatinImbalance/SubgroupParityObstruction.lean) — Subgroup parity mod 4, involution pinning, $\#\mathrm{inv} \le (n-1)/3$, and infinite dihedral impossibility (`dihedral_no_optimal_cayley` for all $D_m$, $2m \equiv 1 \pmod 3$).
- [`LatinImbalance/BlockTwinAndQuantization.lean`](LatinImbalance/BlockTwinAndQuantization.lean) — General non-SBLS Kronecker formula, block-twin lower bound, exact optimality of $L_a \otimes L_2$ in its 2-twin coarse class, and coset-twist involution invariance.
- [`LatinImbalance/KroneckerImbalance.lean`](LatinImbalance/KroneckerImbalance.lean) — Exact Kronecker product imbalance formulas.
- [`LatinImbalance/ColumnUniversality.lean`](LatinImbalance/ColumnUniversality.lean) — **Theorem U**: universal variance $\frac{2}{45}(n+1)(n(n-3) + 2k(n-1))$ for uniform column randomization of *any* Latin square.
- [`LatinImbalance/TwoBandOptimality.lean`](LatinImbalance/TwoBandOptimality.lean) — Exact $6\cdot\text{drift} = s^2 - n - (n-1)\cdot\text{corr}$, difference-set zero-drift characterization, and half-shift complement obstruction.
- [`LatinImbalance/BandSecondMomentAndLemmaA.lean`](LatinImbalance/BandSecondMomentAndLemmaA.lean) — **Lemma A** (`disjoint_window_swap_additive`, the algebraic theorem powering our GPU 2-move repair!) and band second-moment reduction.
- [`LatinImbalance/HalfSwitchAndPotential.lean`](LatinImbalance/HalfSwitchAndPotential.lean) — Half-switch identities and potential analysis.

---

## Why This Problem Is Hard (and What's Already Ruled Out)

See [`reports/RESEARCH_SUMMARY.md`](reports/RESEARCH_SUMMARY.md) (plus the raw technical reports [`reports/track26_non_cayley_attack.md`](reports/track26_non_cayley_attack.md) and [`reports/track27_spectral_and_lclt.md`](reports/track27_spectral_and_lclt.md)) for the full map. In short:

1. **Same frontier as Le Bras's 2012 SBLS conjecture:** Even for $n \equiv 0, 2 \pmod 3$ ($I = 0$), the only known infinite SBLS family in the literature is Le Bras–Perrault–Gomes (2012) when $2n+1$ is prime. Here $2(3k+1)+1 = 3(2k+1)$ is always divisible by $3$, and the exact identity
   $$12 \sum_{x=1}^n |x - f(ax)| = q^2 + 1 - \gcd(q, a-1)^2 - \gcd(q, a+1)^2 \qquad (q = 2n+1)$$
   explains precisely why the prime folding trick fails universally for $n \equiv 1 \pmod 3$.
2. **Non-Cayley / recursive / discrepancy / Local CLT walls (Tracks 26–27):**
   - **Coarse-Latin & $b$-lane rigidity:** Any half-set of rows coarse-Latin on column pairs forces $I \ge n^2(n-2)/6$; any $b$-lane coarse-Latin inflation forces $I \ge b^2(b-1)a^3(a-1)/3 = \Theta(n^4)$ even with arbitrary independent inner Latin squares.
   - **Disjoint-switch rank wall:** Any family of cell-disjoint Latin trades has $\le n^2/4$ coins against $n(n-1)/2 - n$ pair constraints (codimension $\ge n^2/4 - 3n/2$), blocking Spencer/Banaszczyk/Lovett–Meka rounding over independent switches.
   - **Non-Gaussian obstruction to naive Local CLT on $S_n$:** For every even $n \ge 4$, the order-2 Fourier power $P_{n/2}(\pi) = -\tfrac{1}{2}\sum_{k=1}^{n-1}(-1)^k d_k(\pi) \ge 0$ satisfies $\mathbb{E}[P_{n/2}] = n(n+1)/6$ and $\operatorname{Var}(P_{n/2}) = n^2(n+1)(n-2)/45$, forcing Kolmogorov distance $\ge \Phi(-\sqrt{45}/6) \approx 0.132$ from any Gaussian as $n \to \infty$ (Cramér–von Mises Brownian-bridge square integral).
   - **Non-group transfer (ChatGPT Astra):** Refactoring the first 3 columns via cubic-bipartite matchings gives $m_n \le g_n \le m_n + 4n$ for all $n \ge 7$, transferring any asymptotic bound outside every group-isotopy class (while at $n = 7$, all 16 optimal reduced squares are strictly cyclic and non-group squares satisfy $I \ge 64/3 > 56/3$; exact non-group optima exist at $n = 10, 13, 16$).

---

## Reproducing & Verifying Everything

### 1. Independently verify all 27 finite witnesses in Python (< 1 second, zero dependencies)
```bash
python3 solvers/verify_witnesses.py
```

### 2. Build & kernel-verify the entire Lean 4 library
Requires [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.33.1`):
```bash
lake exe cache get   # download prebuilt Mathlib v4.33.1 oleans
lake build           # compiles all 20 modules with 0 sorry / 0 native_decide
```

### 3. Run the CUDA or CPU FastSA + Lemma-A Repair solvers
```bash
# NVIDIA GPU (e.g. Colab Tesla T4, ~300M moves/s)
nvcc -O3 -arch=sm_75 solvers/gpu_r16_fastsa_34move.cu -o gpu_r16
./gpu_r16 70 16384 3600 8 42 ./r16_out

# Multi-core CPU (Apple Silicon / Linux)
cc -O3 -pthread solvers/r16_mac_overnight.c -lm -o r16_cpu
./r16_cpu 70 8 3600 42
```

---

## Open Challenges If You Want to Take a Crack at It

1. **First $o(n^3)$ or $O(n^2)$ infinite family** for $n \equiv 1 \pmod 3$ (beating `FoldUnits3p`'s $n^3/9$), e.g. via a nested subset chain $S_0 \subset \dots \subset S_{n-1}$ whose cumulative Fourier power spectrum $P_j = \sum_t |\widehat{\mathbf{1}_{S_t}}(j)|^2$ satisfies $\sum_{j \ne 0} |P_j - \mu/2|^2 = o(n^4)$, or a non-Cayley construction bypassing both coarse-Latin rigidity and the disjoint-switch rank wall.
2. **Exact all-$n$ existence (`R1.H2`):** Either a non-Gaussian Local CLT / second-moment method over a high-entropy Latin-square ensemble, or an iterative absorption theorem for footrule-balanced Latin squares (which would also settle Le Bras's 2012 SBLS conjecture).
3. **Finite witnesses beyond $n = 79$:** Drop the zero-hit cosine schedule tier from `solvers/gpu_r16_fastsa_34move.cu` for an immediate ~33% T4 speedup on $n = 82$, or exploit $H_3$ subgroup structure on $n \in \{85, 97, 103, 109, \dots\}$.

Submit proofs or reductions directly to the open problem at **[lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3)**!

---

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
