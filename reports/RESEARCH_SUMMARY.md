# Research Summary: Latin Square Imbalance for $n \equiv 1 \pmod 3$

This document synthesizes everything learned across 27 research tracks (Lean 4 formalization, GPU/CPU local search, and independent frontier-model attacks) on the open conjecture `aist-latin-square-imbalance-1-mod-3.R1.H2` from Xia–Gomes–Selman–Szeider (`arXiv:2603.08322v2`, 2026).

---

## 1. The Conjecture & Context

For an $n \times n$ Latin square $L$, let $p_r(s) \in \{0, \dots, n-1\}$ be the column of symbol $s$ in row $r$. Define:
$$d(r_1, r_2) = \sum_{s=0}^{n-1} |p_{r_1}(s) - p_{r_2}(s)|, \qquad I(L) = \sum_{0 \le r_1 < r_2 < n} \left|d(r_1, r_2) - \frac{n(n+1)}{3}\right|.$$

- For $n \equiv 0, 2 \pmod 3$, $I(L) = 0$ defines a **Spatially Balanced Latin Square (SBLS)**. Notably, even general all-$n$ existence of SBLSs has remained **open since Le Bras–Perrault–Gomes (2012)**, whose only infinite family requires $2n + 1$ prime.
- For $n \equiv 1 \pmod 3$, $d(r_1, r_2)$ is always even while $\mu = n(n+1)/3 \equiv 2/3 \pmod 1$, forcing the sharp lower bound $I(L) \ge 4n(n-1)/9$, with equality iff every row pair lands in $\{d_{\text{lo}}, d_{\text{hi}}\} = \{(n(n+1)-2)/3, (n(n+1)+4)/3\}$.
- **Conjecture:** For every $n \equiv 1 \pmod 3$, there exists a Latin square of order $n$ attaining $I(L) = 4n(n-1)/9$.

**Is it true?** Overwhelmingly yes. Every parity/integrality condition holds unconditionally, all 27 admissible orders $n \le 79$ (plus $n = 85$) have verified optimal cyclic solutions, and first-moment entropy counts predict $\sim \exp(+\tfrac{1}{4} n \ln n)$ optimal *cyclic* permutations and $\sim \exp(+\tfrac{1}{4} n^2 \ln n)$ optimal general Latin squares.

---

## 2. Verified Positive Results (Lean 4, Zero `sorry`, Standard Axioms Only)

### A. Finite Optimality (Track B)
- **All 27 admissible orders $n \le 79$** certified optimal in Lean 4 (`LatinImbalance/AllOrdersLe79.lean`), closing the previously open gaps at $n = 70$ and $n = 76$ beyond the paper's $n \le 52$ bound.
- **How $n = 70$ and $n = 76$ were cracked:**
  - `solvers/gpu_r16_fastsa_34move.cu` (CUDA Tesla T4, ~300M moves/s) pairs geometric+adaptive fast simulated annealing with **GPU Lemma-A 1/2/3/4-move disjoint window-swap repair** whenever energy hits $E \le 8$.
  - $n = 70$ was solved independently twice: in 46.6 min (`855.9B` moves) on Colab Tesla T4, and in 5.5 hours (`799.4B` moves) on an 8-core Apple Silicon CPU (`solvers/r16_mac_overnight.c`, via Lemma-A 2-move repair $E = 8 \to 0$).
  - $n = 76$ was solved on Colab Tesla T4 in 47.5 min (`782.0B` moves, seed 2) via GPU Lemma-A 2-move repair ($E = 8 \to 0$).
  - Empirical finding: on $Z_{76}$, `13/13` `E = 4` hits came from geometric+adaptive tiers and `0/13` from the cosine schedule tier.

### B. Asymptotic Upper Bounds (Track A)
1. **Best infinite-family bound ($O(n^3)$):** `FoldUnits3p.lean` proves exact
   $$I(L) = \frac{n((n-1)^2 + 3)}{9} \sim \frac{n^3}{9}$$
   for every prime $p \equiv 2 \pmod 3$ with $n = p - 1$, via folded multiplicative units mod $3p$.
2. **Best all-$n$ bound ($O(n^{7/2})$):** `AllNTwoBandBound.lean` (**Theorem G**) proves
   $$\forall \varepsilon > 0,\ \exists N_0,\ \forall n \ge N_0,\quad \exists L \text{ Latin square of order } n,\quad I(L) \le \left(\frac{1}{\sqrt{240}} + \varepsilon\right) n^{7/2}$$
   (with an explicit finite-order bound $I(L) \le n^{7/2}/\sqrt{240} + 4^{\omega(n)} n^3 / 2$ for all $n \ge 16$), strictly beating uniform cyclic squares ($1/\sqrt{120}$ vs $1/\sqrt{240}$).
3. **100% of prime powers $q \equiv 1 \pmod 3$:** Covered explicitly without error terms by `PaleySecondMoment.lean` (primes $p \equiv 3 \pmod 4$, $240 I^2 \le p^7$), `PaleyAllPrimePowers.lean` (all odd prime powers $q \ge 11$), and `MenonPowerOfFourSecondMoment.lean` (all even prime powers $q = 4^k$ via zero-drift Menon $(\mathbb{Z}_4)^k$ difference sets).

---

## 3. Systematic Map of Dead Ends (So Nobody Repeats Them!)

### Formalized in Lean 4 (Zero `sorry`)
| Family / Strategy | Exact Theorem Proved | Lean Module |
|---|---|---|
| Single-transversal SBLS prolongation | $I(\text{prolong}_1(L)) \ge a^3 / 3072$ for every SBLS ($a \ge 9$) | `ProlongationLowerBound.lean` |
| Dihedral Cayley squares $D_m$ | No optimal Cayley square exists for any $D_m$, $2m \equiv 1 \pmod 3$ | `SubgroupParityObstruction.lean` |
| Kronecker $L_a \otimes L_2$ + intercalate flips | $L_a \otimes L_2$ is exact optimum in its 2-twin coarse class ($\Omega(n^3)$) | `BlockTwinAndQuantization.lean` |
| Uniform column randomization (any square) | Universal $\operatorname{Var} = \frac{2}{45}(n+1)(n(n-3) + 2k(n-1))$ ($\Omega(n^{7/2})$) | `ColumnUniversality.lean` |
| Two-band Cayley ensembles | Exact `6·drift = s² - n - (n-1)·corr`; $1/\sqrt{240}$ variance floor | `TwoBandOptimality.lean`, `AllNTwoBandBound.lean` |
| Coset twists / block relabelings on `FoldUnits3p` | Involution invariance preserves the $n/2$ bad pairs ($\ge n^3/9$) | `BlockTwinAndQuantization.lean` |

### Proved / Empirically Killed in Tracks 26 & 27 (Full Details in `reports/`)
- **Generalized Le Bras identity (Track 27):** For every odd $q = 2n+1$ and unit $a \bmod q$,
  $$12 \sum_{x=1}^n |x - f(ax)| = q^2 + 1 - \gcd(q, a-1)^2 - \gcd(q, a+1)^2.$$
  Explains algebraically why $3 \mid (2n+1)$ breaks Le Bras universally for $n \equiv 1 \pmod 3$.
- **Row-by-row fractional matching & discrepancy rounding (Track 26):**
  - *Lemma Z:* $\sum_{r' \ne r}(d(r, r') - \bar{d}) = 0$ in every Latin square.
  - *Lemma U:* Fractional LP feasibility is free (LP $= 0$ down to the last 3–8 rows via the uniform row on $M_r$), so 100% of the obstacle is integer rounding + the $k = 1, 2$ endgame.
  - *Theorem R (Rank wall):* Any family of cell-disjoint Latin trades has $\le n^2/4$ coins against $n(n-1)/2 - n$ constraints (codimension $\ge n^2/4 - 3n/2$), blocking Spencer/Banaszczyk/Lovett–Meka discrepancy rounding over independent switches.
  - *Theorem W (Coarse-Latin wall):* Any half-set of $m = n/2$ rows coarse-Latin on column pairs $\{2j, 2j+1\}$ has exact invariant error sum $m^2(m-1)/3$, forcing $I \ge n^2(n-2)/6$.
- **$b$-lane non-twin inflations (Track 27):** Even with completely arbitrary independent inner Latin squares $A_{ij}$, $b$-lane coarse-Latin inflations satisfy $I \ge b^2(b-1)a^3(a-1)/3 = \Theta(n^4)$.
- **Naive joint-Gaussian Local CLT on $S_n$ (Track 27):** For all even $n \ge 4$, the order-2 Fourier power $P_{n/2}(\pi) = -\frac{1}{2}\sum_{k=1}^{n-1}(-1)^k d_k(\pi) \ge 0$ satisfies $\mathbb{E}[P_{n/2}] = n(n+1)/6$ and $\operatorname{Var}(P_{n/2}) = n^2(n+1)(n-2)/45$, forcing Kolmogorov distance $\ge \Phi(-\sqrt{45}/6) \approx 0.132$ from any Gaussian as $n \to \infty$ (Cramér–von Mises Brownian-bridge square integral, not normal).
- **Non-Cayley 2/3-row trades on `FoldUnits3p` (Track 26):** Every bad pair $(r, u^* r)$ decomposes into $n/2$ intercalates (2-row trades are inert), and `FoldUnits3p` is a strict local optimum against all 3-row Kempe cycles (`0` improving moves for all $p = 17 \dots 71$).
- **Other tested & killed constructions:** Balanced-ternary $\mathbb{F}_{3^k}$, index-2 folded subgroup ($q = 4n+1$), projective nonsplit torus ($q = 2n-1$), $q = 2n+3$ pure deletion, Singer difference-set chains, digit-reversal & Gray orders, $PG(2,q)$ PBD, 3-group frames, odd skew-reflection permutations ($4 \mid d_k$ impossibility), AG(2,q) linear & band-dependent offsets, cyclotomic ($m \ge 3$), Weil bounds, continuum/low-discrepancy maps ($\Theta(n^4)$).

---

## 4. What Still Looks Open for Someone New Taking a Crack

1. **First $o(n^3)$ or $O(n^2)$ infinite family:** Nobody has yet broken the $n^3/9$ cubic barrier for an infinite family of $n \equiv 1 \pmod 3$. Breaking it requires either a genuinely new algebraic identity bypassing $3 \mid (2n+1)$ (or constructing a nested subset chain $S_0 \subset \dots \subset S_{n-1}$ whose cumulative Fourier spectrum $P_j = \sum_t |\widehat{\mathbf{1}_{S_t}}(j)|^2$ has $\sum_{j \ne 0}|P_j - \mu/2|^2 = o(n^4)$), or a non-myopic non-Cayley construction that avoids both the coarse-Latin wall (Theorem W) and the disjoint-switch rank wall (Theorem R).
2. **Non-Gaussian Local CLT / second-moment ensemble:** Finding a high-entropy ($\ge (\frac{3}{4}+\varepsilon) n^2 \log n$) Latin-square ensemble with tractable pair-distance covariance, or proving a central local limit theorem with the exact Cramér–von Mises / non-Gaussian prefactor on $S_n$.
3. **Iterative absorption for footrule-balanced Latin squares:** Designing a legal trade library whose distance-change vectors span the residual lattice and pack with controlled interference (which would simultaneously settle Le Bras's 2012 SBLS conjecture and `R1.H2`).
4. **Pushing finite witnesses past $n = 79$:** Removing the zero-hit cosine schedule tier from `solvers/gpu_r16_fastsa_34move.cu` gives an immediate ~33% T4 speedup for attacking $n = 82$, while $H_3$ subgroup reductions handle $n \in \{85, 97, 103, 109, \dots\}$.
