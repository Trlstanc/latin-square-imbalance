# Track 26 — Best-Shot Attack: Non-Cayley Row-by-Row Matching, Non-Cayley FoldUnits3p Surgery, Existence Engines

## 0. Bottom line

**No prong broke `O(n³)`, and none beat our records (`n³/9` on `n = p−1`, `0.06455 n^{7/2}` for all `n`).** So there is
no breakthrough blueprint to formalise. What this track did produce:

* **Five new exact structural lemmas**, all short and Lean-ready (§4). They explain *why* each engine stalls:
  * **Z — zero row sums.** In *every* Latin square, `Σ_{r'≠r} (d(r,r') − d̄) = 0` for each row `r`.
    Consequences: `I = 2·Σ_{e>0} e`, and the forced last row's error vector is exactly minus the accumulated column sums.
  * **U — exact fractional feasibility for free.** The uniform fractional row on `M_r` has error
    `−(1/(n−r))·Σ_{t<r} e(t,r')`.
  * **A — affine coins.** Row distances are *affine* in any family of adjacent-column intercalate coins.
  * **R — rank wall.** Any family of cell-disjoint switches has at most `n²/4` members, but there are `n(n−1)/2` pair
    constraints. Discrepancy rounding (Spencer / Lovett–Meka / Banaszczyk) over independent `O(1)`-effect coins therefore
    cannot absorb a generic error vector. The coin span has codimension ≈ `n²/4`; measured rank is `n²/4 − n`.
  * **W — bipartite / coarse-Latin wall.** On the dihedral skeleton with *any* orderings and *any* coin settings, the
    same-parity error sum is the exact invariant `(n/3)·2·C(n/2,2)`. Hence `I ≥ n²(n−2)/6 > n³/9` for that whole
    non-Cayley family. This is a new proved dead end.
* **Prong 2 facts.**
  * The `n/2` bad pairs `(r, u*r)` of FoldUnits3p form a perfect matching of rows, and each bad pair is `n/2`
    intercalates. So *no* Kempe swap between `r` and `u*r` can change `d(r,u*r)`.
  * FoldUnits3p is a strict local optimum for **every** single 3-row Kempe cycle touching a bad-pair row
    (0 improving moves at `p = 17 … 71`).
  * Unstructured annealing from FoldUnits3p does beat it at every tested `n`. But it does so by spreading the error,
    not by a structured move, and the gain shrinks with `n`: `I/n³` goes `0.044 → 0.075 → 0.086 → 0.093 → 0.098 → 0.103`
    for `n = 16 … 70`, against the `1/9 ≈ 0.111` limit.
* **Correction to the prompt's numbers.** In FoldUnits3p the bad pairs have excess exactly `((n−1)²+3)/9 ≈ n²/9`
  (not `n²/3`). The other pairs average `≈ −n/9` (not `−n/3`). These numbers are measured, and they are forced by
  Lemma Z together with `I = n((n−1)²+3)/9`.
* **Prong 3 verdict.** Under an independence heuristic, a first-moment (entropy) count gives
  `log E[#exact squares] ≈ (¼ − o(1)) n² log n → +∞`. So exactness for all large `n` is *plausible*. But every route to
  proving even `o(n³)` needs a multivariate local limit theorem / anticoncentration for `Θ(n)`–`Θ(n²)` footrule
  statistics of random Latin structures. No such tool exists today.

Environment note: the venv was missing `scipy`, so I installed it with `pip install scipy` (1.18.1) into
`../.venv`. I modified no git-tracked files. Everything is in this directory.

---

## 1. Prong 1 — Row-by-row matching / fractional rounding / discrepancy

Notation: `d̄ = n(n+1)/3` and `e(r,r') = d(r,r') − d̄`. For `n ≡ 1 (mod 3)` the parity floor is `|e| ≥ 2/3`.

### 1.1 Exact fractional feasibility — YES, and the reason is structural (Lemma U)

`p1_rowbyrow.py` solves an LP for each row: minimise `Σ|d(x,r')−d̄|` over fractional perfect matchings of `M_r`.
The optimum is exactly 0 for every row up to `r = n − 3 … n − 6`:

| n | first row with LP > 0 | | n | first row with LP > 0 |
|---|---|---|---|---|
| 10 | 8 (= n−2) | | 28 | 24 (= n−4) |
| 16 | 13 (= n−3) | | 40 | 33 (= n−7) |
| 22 | 19 (= n−3) | | 52 | 44 (= n−8) |

With a random-Latin prefix (`p1_endgame.py single`), the LP is still 0 at `k = n−r ≥ 4` for `n = 28, 40`.

**Why (Lemma U, proved in §4, checked with 0 violations in `p1_identity_check.py`).** Fix any completion. The
available edges of `M_r` are exactly the cells of the future rows. So `x_unif = 1_{M_r}/(n−r)` is the average of the
future rows, and Lemma Z gives

`d(x_unif, r') − d̄ = −(1/(n−r)) · Σ_{t<r, t≠r'} e(t,r')`.

If the prefix is balanced, the uniform point is balanced. Fractional feasibility is therefore **never** the obstacle;
everything rests on rounding.

### 1.2 Rounding — marginal-preserving rounding is stuck at `Θ(n^{3/2})`; short-span local fixes barely help

Script `p1_rounding.py`. The prefix is a random Latin square. For row `r`, take a zero-error LP point and do Birkhoff
(dependent, marginal-preserving) rounding, optionally followed by 2-swap descent with column span `≤ 2`, `≤ √n`, or
unrestricted. Entries are mean `|e|` per constraint:

| n | r | Birkhoff | /n^1.5 | +span≤2 | +span≤√n | +any 2-swap |
|---|---|---|---|---|---|---|
| 16 | 8 | 7.42 | 0.116 | 6.48 | 5.85 | 3.73 |
| 28 | 14 | 16.09 | 0.109 | 14.09 | 10.02 | 5.93 |
| 40 | 20 | 29.34 | 0.116 | 27.32 | 10.57 | 7.61 |
| 52 | 26 | 44.48 | 0.119 | 38.22 | 14.88 | 11.64 |
| 52 | 44 | 53.59 | 0.143 | 53.56 | 52.68 | 37.68 |

* Dependent rounding gives `|e| ≈ 0.12–0.15 n^{3/2}`. That is the random-matching scale, i.e. `I = Θ(n^{7/2})`, no
  better than Theorem G.
* Adjacent-column (span ≤ 2) fixes are almost useless. In a single row, short alternating cycles inside `M_r` are rare
  and give at most `~n/2` coins against `r` constraints.

### 1.3 Endgame — the real bottleneck, now explained exactly

**Plain greedy** (`p1_rowbyrow.py`, CP-SAT per row, 2–3 s limit):

| n | I | I/n^2.5 | I/n³ | share of I in last 1 / 3 / 10 rows | FoldUnits3p I/n³ |
|---|---|---|---|---|---|
| 10 | 116.0 | 0.367 | 0.116 | 37% / 81% / 100% | 0.093 |
| 16 | 497.3 | 0.486 | 0.121 | 38% / 75% / 98% | 0.099 |
| 22 | 1274.7 | 0.561 | 0.120 | 23% / 55% / 93% | 0.102 |
| 28 | 3140.0 | 0.757 | 0.143 | 19% / 45% / 84% | 0.104 |
| 40 | 14678.7 | 1.451 | 0.229 | 13% / 31% / 63% | 0.106 |
| 52 | 34532.0 | 1.771 | 0.246 | 11% / 25% / 58% | 0.107 |

Early rows sit at or near the parity floor (`|e| ≈ 2/3`). The forced or near-forced last rows carry most of `I`. At
`n ≥ 40`, CP-SAT under a time limit is far from optimal on middle rows too, so `I/n³` rises.

**Single-row optimum at `k = n − r`** (random prefix; `*` marks a solve stopped by the time limit):

| n \ k | 1 | 2 | 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|
| 16 | 0.208 n^1.5 | 0.108 | 0.105 | 0.082 | 0.029 | – |
| 28 | 0.171 | 0.147 | 0.084 | 0.053* | 0.045* | 0.043* |
| 40 | 0.141 | 0.127 | 0.085 | 0.070* | 0.050* | 0.052* |

`k·E/n^{1.5}` stays roughly constant (0.2–0.3) for small `k`. That matches the entropy heuristic `E(k) ≈ c·n^{3/2}/k`
(a row with `k` options has about `n log k` bits of freedom against `r` constraints).

**Joint CP-SAT completion of the last `k` rows vs sequential greedy** (`p1_endgame.py joint`): only 0–17% better
(n=16: ratio 0.95 / 0.96 / 0.90 / 0.86 for `k = 2, 3, 4, 6`; n=22: 1.00 / 0.87 / 0.83). With a fixed prefix the tail is
essentially forced.

**Exact mechanism (Lemma Z).**
* Final row: `e(n−1, r') = −Σ_{t<n−1, t≠r'} e(t,r')`. Its error is exactly minus the accumulated column sum.
* Last two rows: the average of the two choices is pinned the same way. The *split* between them is a signed sum over the
  cycles of the 2-regular graph `M_{n−2}`, which typically has only `Θ(log n)` cycles. So it carries `Θ(n^{3/2})` error.
  This is the unavoidable "k = 2 problem".

**Cumulative-sum-aware greedy** (`p1_rowbyrow_cum.py`) penalises `|S_r(r') + e|` in each row. It does not help:
I/n³ is 0.099, 0.111, 0.149 for n = 10, 16, 22, against plain greedy's 0.116, 0.121, 0.120.

### 1.4 The discrepancy engine done right: independent intercalate coins — and two walls that kill it

To use Lovett–Meka / Banaszczyk you need many *independent* `±O(1)` coins. The natural source is cell-disjoint
intercalates on adjacent column pairs `{2j, 2j+1}`, with *different* row partners in different column pairs (which
avoids the known twin-row / Kronecker wall).

**Construction** (`coins.py`). Take `n = 2m` and permutations `ρ, σ` of `Z_m`:
* `L(t,2j) = t + 2ρ(j)` and `L(t,2j+1) = 2σ(j)+1−t` (mod `n`). This is a column-ordered dihedral Cayley table.
* Rows `t` and `b_j − t`, with `b_j = 2(σ(j)−ρ(j))+1`, form an intercalate on `{2j, 2j+1}`.
* That gives `n²/4` cell-disjoint coins. With coins, the square is non-Cayley.

**Lemma A (verified, max deviation 0).** `d(ε) = d₀ + Vε` *exactly*, with `V` entries in `{0, ±2}`.

So the whole problem becomes discrepancy with `n²/4` coins against `n(n−1)/2` linear constraints: an LP followed by
rounding.

**Pipeline result** (`p1_coins_opt.py`: SA on `ρ, σ` at the midpoint, then exact LP on coins, then CP-SAT):

| n | midpoint I/n³ (SA skeleton) | LP-over-coins I/n² | integer I | I/n³ | n³/9 ref |
|---|---|---|---|---|---|
| 16 | 0.146 | 2.33 | 598.7 | 0.146 | 0.099 |
| 28 | 0.170 | 4.48 | 3528.0 | 0.161 | 0.104 |
| 40 | 0.178 | 6.63 | 10778.7 | 0.168 | 0.106 |
| 52 | 0.212 | 9.97 | 27136.0 | 0.193 | 0.107 |
| 70 | 0.206 | 13.45 | 66314.7 | 0.193 | 0.108 |

The LP optimum grows like `≈ n³/6`. Even fractional coins cannot fix the skeleton. Two reasons, both now theorems:

* **Theorem W (bipartite / coarse-Latin wall; proof in §4, exact in every sample of `p1_bipartite_wall.py`).**
  * Every `b_j` is odd, so partners always have opposite parity.
  * Within each parity class every symbol therefore sits in distinct column pairs, and the bits cancel cell by cell.
  * So `Σ_{same-parity pairs} e = (n/3)·2·C(n/2,2)` *for every* `ρ, σ` and *every* coin vector.
  * Hence `I ≥ n²(n−2)/6`. The LP value equals this bound exactly at `n = 16` (597) and `n = 28` (3397).
  * For `n ≡ 2 (mod 4)` this is unavoidable for any group-based skeleton. A group of order `2·odd` has an index-2
    subgroup with no involutions, so every partner graph is bipartite.

* **Theorem R (rank wall; `p1_coins_rank.py`).**
  * Each switch uses at least 4 cells (the intercalate is the smallest Latin trade), so a cell-disjoint family has at
    most `n²/4` coins.
  * The coin span lies inside the `{zero row sums}` subspace of dimension `n(n−1)/2 − n`. Its codimension there is at
    least `n²/4 − 3n/2`.
  * Measured: rank `V = n²/4 − n` (Z_n skeleton: 15, 48, 99, 168, 360 for `n = 10 … 40`).
  * The non-bipartite D_m skeletons with the central involution (`p1_coins_general.py`) still give LP/midpoint gains of
    only 5–15% (e.g. n=40: midpoint 0.285 → LP 0.254 n³).
  * Consequence: Spencer, Banaszczyk or Gram–Schmidt-walk rounding over such coins needs a skeleton whose midpoint is
    already balanced to `O(√n)` on a codimension-`≈n²/4` subspace. That is the original problem again, unless the
    skeleton has `Ω(n²)` degrees of freedom, in which case it is unstructured.

### 1.5 Prong 1 verdict

| question | answer |
|---|---|
| exact fractional feasibility | **Yes, for free** (Lemma U); LP = 0 down to `k ≈ 3–8` |
| dependent rounding scale | `Θ(n^{3/2})` per pair, measured constant 0.12–0.15 (so `n^{7/2}`) |
| short-step / adjacent rounding | per-row: negligible gain. Global coins: Theorems W and R |
| endgame | dominated by the `k = 1, 2` rows. Exact identity: last row = −accumulated sums. Joint completion helps ≤ 17% |
| heuristic optimum of an ideal row-by-row | `Σ_k n·c n^{3/2}/k ≈ n^{5/2} log n` **if** each row achieved its entropy bound — unproven, and our solvers do not get close at `n ≥ 28` |

---

## 2. Prong 2 — Non-Cayley surgery on FoldUnits3p (`p = 17, 23, 29, 41, 53, 71`)

`p2_surgery.py` (1M moves per run, `T₀ = 0.5n`, best-so-far) and `p2_move_anatomy.py`:

| n | I(fold) | bad-pair excess | other pairs mean | A: bad pairs = perfect matching of `n/2`-intercalate pairs | B: improving 3-row Kempe moves | SA from fold I/n³ | SA from random I/n³ |
|---|---|---|---|---|---|---|---|
| 16 | 405.3 | 25.3 | −1.81 | yes | **0** | 0.0436 | 0.0742 |
| 22 | 1085.3 | 49.3 | −2.47 | yes | **0** | 0.0753 | 0.0819 |
| 28 | 2277.3 | 81.3 | −3.13 | yes | **0** | 0.0858 | 0.0924 |
| 40 | 6773.3 | 169.3 | −4.46 | yes | **0** | 0.0934 | 0.1286 |
| 52 | 15045.3 | 289.3 | −5.79 | yes | **0** | 0.0975 | 0.1589 |
| 70 | 37053.3 | 529.3 | −7.78 | yes | **0** | 0.1026 | 0.2064 |

The excess equals `((n−1)²+3)/9` exactly. "Other pairs mean" is `−(n/2)·excess / (n(n−2)/2)`. Every saved square is
re-verified as Latin with exact `I` in `verify_saved_out.txt`.

**Findings.**
1. **Partner swaps are provably inert.** `L(u*r, ·)` is row `r` with the column involution `b ↦ fold(u*b)` applied, so
   rows `r, u*r` decompose into `n/2` intercalates. Swapping any of them preserves `d(r, u*r)`. This generalises the
   Cayley / coset-twist obstruction to *all* 2-row trades on the bad pairs.
2. **3-row trades: FoldUnits3p is a strict local optimum.** For each bad pair `(r, u*r)`, every third row `x`, and every
   Kempe cycle of `(r,x)` or `(u*r,x)`, there are 0 improving moves at every `p` tested.
3. **Zero-temperature descent** with all row and column Kempe cycles (`p2_move_anatomy_out.md`) finds only 2 / 4 / 21
   improving moves at n = 22 / 28 / 40. Most are adjacent-column Kempe cycles of length ≥ 8.
   * By Lemma Z (`I = 2·Σ_{e>0}e`), with all non-bad errors negative: bad-excess sum = Σ|others| = I/2.
   * Every useful move must cut bad excess without pushing any other pair positive. Descent achieves only
     `−44 / −56 / −496` of `543 / 1139 / 3387`.
4. **Annealing drains the bad pairs completely** (bad-pair mean error ends at −0.4 … +19). It does so by smearing
   small errors of both signs over all `n²/2` pairs. The net gain over FoldUnits3p shrinks monotonically (0.044 → 0.103
   n³). The from-random column shows the same budget is far from converged at large `n`. **No explicit formula or
   geometric pattern emerged.** Accepted moves are diffuse: row moves on bad pairs are 0–357 of ~500k, and column-Kempe
   gaps and cycle lengths are spread out.

**Verdict:**
* (a) No structured non-Cayley surgery found. FoldUnits3p is rigid against all 2- and 3-row trades on its bad pairs.
* (b) Unstructured search beats it at fixed `n` (irrelevant, since `n ≤ 79` is already exact), with a trend toward
  `1/9`.

---

## 3. Prong 3 — Feasibility audit (one page)

Targets: (a) `o(n³)`, (b) `O(n²)`, (c) exact `4n(n−1)/9`.

**1. Row-by-row + Banaszczyk / short-cycle discrepancy / nibble.**
* Fractional: solved (Lemma U).
* Integer: every *provable* rounding we know (dependent or swap rounding, concentration) gives `Θ(n^{3/2})` per pair,
  i.e. `n^{7/2}`. That is already Theorem G.
* Discrepancy needs independent `O(1)` coins, and those obey Theorem R (≤ `n²/4` coins against `n²/2` constraints).
  Every natural structured skeleton hits Theorem W or the codimension-`n²/4` balancing requirement.
* The only remaining hope is a non-myopic, entropy-optimal row choice, `E(k) ≈ n^{3/2}/k`, which heuristically gives
  `n^{5/2} log n`. Proving it requires an `r`-dimensional local CLT for linear statistics of perfect matchings in an
  `(n−r)`-regular bipartite graph we partially control, for `r` up to `n − O(1)`. Nothing like this is known; for
  `r = Θ(n)` it is beyond the state of the art.
* **(a): not with current technology. (b), (c): no.**

**2. Non-Cayley FoldUnits3p surgery.**
* The bad matching is intercalate-rigid (2-row trades are inert), and FoldUnits3p is a 3-row-trade local optimum.
* Annealing gains are shrinking and unstructured.
* No mechanism to make each bad pair lose `~n²/9` while keeping `Θ(n²)` other pairs ≤ 0, which is exactly what
  `I = 2Σ_{e>0}e` demands.
* **(a): no evidence. (b), (c): no.**

**3. High-dimensional local CLT / saddle point (Isaev–McKay type).**
* First moment (`p3_entropy_out.md`, using measured `σ(d) ≈ 0.21 n^{3/2}`):
  `log E[#exact] / n² = 0.08 → 0.20` for `n = 16 → 70`, growing like `(¼) log n`.
* So exact squares *should* exist in abundance for all large `n`. That is good news for the conjecture's truth, and
  consistent with the computed solutions for `n ≤ 79`.
* But making it rigorous needs a joint LCLT for `n(n−1)/2` dependent footrule statistics over uniform Latin squares.
  We cannot even get first-order asymptotics of the *count* of Latin squares (only `log`-asymptotics are known), and the
  Isaev–McKay method handles `O(n)`-dimensional degree-type constraints, not `Θ(n²)` nonlinear ones.
* A second-moment method over a cleverly restricted ensemble with `≥ (¾+ε)·n² log n` entropy and tractable pair
  statistics would be the most promising *theorem-shaped* target. I don't know such an ensemble: Cayley-type ones have
  `O(n log n)` entropy, far too little.
* **(a), (b), (c): out of reach.**

**4. Recursive / PBD / MOLS / algebraic.**
* Any inflation (`n_A × n_B` blocks, including `n ↦ 3n+1` or `2n+2` by prolongation, or `(a,b) ↦ ab`) puts
  `≈ n·n_B/2` row pairs in the same coarse row. Their coarse distance is 0, so `|e| ≈ n²/3` for each, giving
  `I ≳ n³·n_B/6`.
* Theorem W generalises this: *any* half-set of rows that is "coarse-Latin" on a column-pair partition pins
  `Σe = (n/3)·C(n/2,2)`.
* So recursions must twist the coarse structure so thoroughly that they are no longer recursions. Exact `n ↦ 3n+1` /
  `2n+2` constructions would additionally need every pair in `{d_low, d_high}`, a 2-distance condition that block
  structures violate at the coarse level.
* PBD-closure (idempotent quasigroups on blocks): untested here; no mechanism suggests balance. The AG(2,q) rank
  obstruction is the same phenomenon.
* An algebraic exact family would need a new identity. The `3 | 2n+1` obstruction (which kills the Le Bras prime trick)
  is exactly what appears as the `u*` involution in FoldUnits3p.
* **(a): no current candidate. (b), (c): blocked for simple recursions** by the coarse-quantization identity.

**Overall.** None of the four can currently prove (a), (b) or (c). The most informative new negative results are
Theorems W and R. Together with Lemma Z they say: every scheme of "structured skeleton + independent local corrections"
fails unless the skeleton is already balanced on a codimension-`≈n²/4` subspace.

---

## 4. Lean-4-ready statements (new, all short)

Notation: `P : Fin n → Fin n → Fin n` is the position table (`P r` a bijection, and `fun r => P r s` a bijection for
each `s`), `d r r' = Σ_s |P r s − P r' s|`, and `e = 3d − n(n+1)` (integer-scaled).

1. **Lemma Z (row-sum identity).** For all `r`: `Σ_{r'} d r r' = n(n²−1)/3`, hence `Σ_{r'≠r} e r r' = 0`.
   *Proof.* For fixed `s`, `r' ↦ P r' s` is a bijection, so `Σ_{r'} |P r s − P r' s| = F(P r s)` with
   `F c = Σ_{c'} |c − c'|`. Then `Σ_s F(P r s) = Σ_c F c` because `P r` is a bijection, and that equals `n(n²−1)/3`.
   *Corollaries:* `I = 2·Σ_{pairs, e>0} e/3`, and in any square the last row satisfies
   `e(n−1, r') = −Σ_{t≠r', n−1} e(t,r')`.

2. **Lemma U (uniform fractional row).** For a Latin rectangle on rows `< r` and any completion,
   `Σ_{(c,s) ∈ M_r} |c − P r' s| / (n−r) − d̄ = −(1/(n−r)) Σ_{t<r, t≠r'} (d t r' − d̄)`.
   *Proof.* `M_r` = ⊔ over future rows of their cells. Apply Lemma Z.

3. **Lemma A (affine coins).** Let `{2j, 2j+1}` be column pairs, and let the coins be cell-disjoint intercalates on
   rows `t, t'` inside one column pair, with `t, t'` the only rows holding those two symbols in that pair. Then `d` is
   affine in the coin vector, with coefficients in `{0, ±2}`.
   *Proof.* `|a − b|` is affine in each endpoint when the two endpoints lie in disjoint intervals.

4. **Theorem R (cell count).** A family of pairwise cell-disjoint Latin trades has at most `n²/4` members.
   *Proof.* Every nontrivial Latin trade has ≥ 4 cells.

5. **Theorem W (coarse-Latin wall).** Suppose `R` is a set of `m = n/2` rows such that for each symbol `s` the values
   `⌊P t s / 2⌋, t ∈ R` are distinct. Then `Σ_{t<t' ∈ R} (d t t' − d̄) = m²(m−1)/3`, i.e. `n/3` per pair.
   *Proof.*
   * Write `P = 2J + β`. For each `s`, `J(·,s)` is a bijection `R → Z_m`, so
     `Σ_{pairs} |ΔP| = Σ_{pairs} 2|ΔJ| + Σ_t β_t(s)(2J_t(s) − (m−1))`.
   * Summed over `s` within a row, each column pair `j` contributes exactly one `β = 1`, so the bit term is
     `Σ_j (2j−(m−1)) = 0`.
   * What remains is `n·2·(m³−m)/6`. Subtract `C(m,2)·d̄`.

   *Corollary:* the dihedral skeleton `L(t,2j)=t+2ρ(j)`, `L(t,2j+1)=2σ(j)+1−t` with any coin flips has both parity
   classes of this form, hence `I ≥ n²(n−2)/6`.

6. **FoldUnits3p rigidity.**
   * Rows `r` and `u*r` are related by the fixed-point-free column involution `b ↦ fold(u* b)`, so their Kempe cycles
     all have length 2. Every 2-row trade on a bad pair preserves `d(r, u*r)`.
   * Verified numerically for p ≤ 71. The proof is one line from `fold(u*·(u*b)) = b`.

---

## 5. Reproducibility (all scripts in this directory; Python = `../.venv/bin/python`)

| script | claim | output |
|---|---|---|
| `lib26.py`, `check_lib.py` | FoldUnits3p reproduces `n((n−1)²+3)/9`; random LS `I ≈ 0.08 n^{3.5}` | stdout |
| `p1_identity_check.py` | Lemmas Z and U, 0 violations | `p1_identity_check_out.txt` |
| `p1_rowbyrow.py` | LP feasibility per row and plain greedy | `p1_rowbyrow_small_out.txt`, `p1_rowbyrow_mid_out.txt`, `*.json`, `p1_greedy_P_n*.npy` |
| `p1_rounding.py` | Birkhoff rounding `Θ(n^{1.5})`, short-span fixes | `p1_rounding_out.md` |
| `p1_endgame.py single` / `joint` | `E(n,k)` profile; joint vs greedy completion | `p1_endgame_single_out.md`, `p1_endgame_joint_out.md` |
| `p1_rowbyrow_cum.py` | cumulative-sum-aware greedy | `p1_rowbyrow_cum_out.md` |
| `coins.py` | Lemma A (affinity), `n²/4` coins | `coins_lemmaA_out.txt` |
| `p1_coins_opt.py` | skeleton SA → coin LP → CP-SAT | `p1_coins_opt_out.md`, `p1_coins_opt_large_out.md`, `p1_coins_L_n*.npy` |
| `p1_coins_diag.py`, `p1_bipartite_wall.py` | Theorem W invariant (exact) | `p1_coins_diag_out.txt`, `p1_bipartite_wall_out.txt` |
| `p1_coins_general.py`, `p1_coins_rank.py` | non-bipartite D_m skeletons; Theorem R rank | `p1_coins_general_out.md`, `p1_coins_rank_out.md` |
| `p2_surgery.py` | FoldUnits3p structure, 3-row surgery, SA | `p2_surgery_out.md`, `p2_sa_*.npy` |
| `p2_move_anatomy.py` | which moves drain the bad pairs | `p2_move_anatomy_out.md` |
| `p3_entropy.py` | first-moment count | `p3_entropy_out.md` |
| `verify_saved.py` | re-verifies Latin property and exact I of every saved square | `verify_saved_out.txt` |
