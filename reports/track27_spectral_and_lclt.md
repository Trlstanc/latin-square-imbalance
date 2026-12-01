# Track 27 — Latin square imbalance

**Outcome.** None of the four directions yielded all-order existence, a better all-order upper bound, or a subcubic infinite family. Two exact results delimit the search. Arbitrary permutations inside four contiguous lanes leave an entire class of inflated squares at exactly quartic imbalance. A linear projection of the random cyclic distance vector stays a positive Kolmogorov distance from its matched Gaussian along even admissible orders. The second result gives a specific test that an existence argument based on Fourier inversion must pass. I make no priority claim for either identity.

## 1. Inflation, interleaving and frames

Write a row as $(i,r)$, a column as $(j,c)$ in position $aj+c$, and a symbol as $(s,v)$, where $i,j,s$ range over four values and the other coordinates over $a$. In lane $j$ of row $(i,r)$, put symbol $(i+j\bmod4,A_{ij}(r,c))$. Each $A_{ij}$ can be **any Latin square**. The low coordinate $i+j$ selects one lane per row and one row class per column, which proves Latin validity. Experiments used an optimal cyclic base, lane-dependent column rotations, the shear $r\mapsto r+ij$, and independent row permutations for each $(i,j)$ plus a column permutation for each lane.

**Exact theorem.** All these four-lane squares satisfy $I=16a^3(a-1)$ for $a\ge2$. Fix two rows in different classes with class difference $\delta$. For each symbol class its positions occupy two disjoint lanes, so the sign of the difference is fixed. Summing over its $a$ symbols cancels the within-lane offsets, each a permutation of the same ranks. Thus $d=2a^2\delta(4-\delta)$, above the mean for $a\ge 3$ and at least the mean for $a=2$. In the same row class each lane contributes at most $\lfloor a^2/2\rfloor$ (at a cut of size $t$, at most $2\min(t,a-t)$ crossings). Their total is below the mean. Within one class the mean distance is $4a(a+1)/3$ by the Latin total in each lane. The overall mean exceeds this by $4a^2$. Twice the total deficit over $4\binom a2$ pairs gives the stated formula. The asymptotic exponent is exactly 4. More generally the same-class deficit alone forces $I\ge b^2(b-1)a^3(a-1)/3$ for $b$ lanes with a Latin coarse symbol rule and arbitrary Latin fillings, by summing signed deficits over that subset. This identifies a rigidity that survives changing every fine row map.

The shuffled experiment uses symbol low coordinate $i+j+rc\bmod4$, ordinary cyclic base $A(r,c)$ and one global random column permutation. It changes the lane membership of each symbol by outer cell. We also glued idempotent squares on two pairwise balanced designs. In the first, use the lines of $PG(2,q)$, randomizing point order on each line. In the second, take three groups of size $a$, enlarge each separately with a shared infinity point, and cover intergroup pairs by triples $(x,y,x+y)$ in the three groups. This gives $3a+1$ points for every $a\ge2$. Each pair lies in a unique block, and idempotence makes the diagonal consistent, so each row takes every other value once. We tested interleaved group order and random column order.

| $n$ | Four lanes, any tested filling | Cell-dependent and shuffled | $3a+1$ interleaved | $3a+1$ shuffled |
|---:|---:|---:|---:|---:|
|16|3072|2816/3|1636|3896/3|
|28|32928|25744/3|—|—|
|40|144000|93152/3|71432|101116/3|
|64|983040|160192|—|—|
|94|—|—|7001620/3|2511680/3|
|100|6000000|2450896/3|—|—|
|121|—|—|19728436/3|1665876|
|124|14299680|5182448/3|—|—|

## 2. The folding identity and neighboring algebraic orders

For odd $q=2n+1$, let $f(x)=\min(x\bmod q,-x\bmod q)$ with residues in $[0,q-1]$, and put $G(t)=t(q-t)$ on these residues. For any unit $a$,

$$
12\sum_{x=1}^n |x-f(ax)|=q^2+1-\gcd(q,a-1)^2-\gcd(q,a+1)^2 .
$$

This also covers $a=\pm1$. To prove it, set $y=f(ax)$. Direct expansion gives $G(x+y)+G(x-y)=2q\max(x,y)-2(x^2+y^2)$. Evenness of $G$ permits replacing $y$ by $ax$ in the sum of the two $G$ terms. For $g=\gcd(k,q)$, multiplication by $k$ hits each multiple of $g$ exactly $g$ times on all residues. Summing the quadratic and halving by symmetry gives $\sum_{x=1}^n G(kx)=q(q^2-g^2)/12$. Use $2\max(x,y)-x-y=|x-y|$, that $y$ permutes $1,\ldots,n$, and the first two power sums. This proves the identity without an estimate. For prime $q$ both gcds equal 1 for distinct sign classes, giving exactly $(q^2-1)/12=\mu$. For composite $q$ this is a formula for **two rows**. Units need not act transitively on the folded ranks. We checked every unit for every odd $3\le q\le245$. Full prime-fold squares at orders 5, 8, 11, 23, 41, 53 and 113 had zero imbalance and zero spectral range to numerical precision.

Two ways of recovering exactly $n$ ranks were tested.

- For prime $q=4n+1$, fold the index-two subgroup of the multiplicative group modulo signs, then rank-compress its values. Gap compression changes the quadratic identity. At $n=7,28,64,100,130$ the exact $I$'s were $224/3,22624/3,372224/3,1982800/3,5150080/3$. At 130 the maximum absolute shift error was $1262/3$.
- For prime $q=2n-1$, traverse a full nonsplit torus orbit on the projective line via $x\mapsto(bx+\delta)/(x+b)$ with nonsquare $\delta$. Pair points half an orbit apart and rank the smaller projective labels (infinity last). This is optimal at 4 and 7. At 16, 64, 100 and 121 the values are $3712/3,455168/3,738800,4461512/3$. A regular action supplies a permutation but gives no quadratic cancellation in this order.

For $q=2n+3$ prime, deleting the identity row, identity column and identity symbol from the folded group table leaves holes at $(r,-r)$ in additive group coordinates. Their row needs $r$ and their column needs $-r$. Only nonzero involutions permit direct repair. At $n=7,10,13,19,22,40,52,112$, respectively $1,0,1,1,0,0,0,0$ of $n$ holes could be filled independently. This rules out pure deletion plus reindexing in this normalization. Coordinated changes to surviving entries are a different problem.

### Nested chains and a spectral certificate

Write $S_t$ for the first $t$ positions in rank order, $1\le t<n$, and $P_j=\sum_t|\sum_{x\in S_t}e^{2\pi ijx/n}|^2$. Counting threshold crossings gives $d_k=2\sum_t(t-|S_t\cap(S_t+k)|)$. Taking an unnormalized forward DFT gives $P_j=-\tfrac12\sum_{k=1}^{n-1} d_k e^{2\pi ijk/n}$ for $j\ne0$. In particular the mean nontrivial power is $\mu/2$. Apply Parseval to the errors $e_k=d_k-\mu$ with $e_0=0$. Their sum vanishes, giving

$$
\sum_{j=1}^{n-1}|P_j-\mu/2|^2=\frac n4\sum_{k=1}^{n-1}e_k^2.
$$

For admissible $n>1$ the left side has exact minimum $2n(n-1)/9$ whenever an optimum exists. Equality characterizes optimality because each even $d_k$ satisfies $(e_k+2/3)(e_k-4/3)\ge0$, and summing cancels the linear term. Thus optimum RMS spectral deviation is $\sqrt{2n}/3$, even though the two allowed distance values differ by only 2. A sufficient subcubic target is spectral squared error $o(n^4)$, by Cauchy–Schwarz and $I=(n/2)\sum|e_k|$.

We tried digit reversal with compressed keys, Gray order, all invertible monomial exponents at primes 7, 13 and 31, and a chain starting with a Singer difference set. For Singer we used a full companion-matrix orbit of projective points, took the indices of a line, verified each nonzero difference once, then appended unseen elements of each successive translate. At $n=7,13,31,133$ the exact Singer imbalances were $112/3,1300/3,48236/3,15132740/3$. A single perfect level does not control the other levels. At $n=100$ digit reversal and Gray gave $24500000/3$ and $4537200$. The best tested prime monomial at 31 gave 12648 against optimum $1240/3$.

## 3. Existing optima and symmetry

The local Lean file supplies orders 1 through 79 in the admissible class except 70 and 76. The two COLAB text files supplied those ranks. Every resulting full square attained $4n(n-1)/9$. Direct cumulative character sums agreed with the distance DFT to absolute error below $10^{-5}$ for every frequency tested. Spectral ranges (max minus min) included the following. Random columns denote one seeded random rank permutation per order.

| $n$ | Optimal $I$ | Optimal power range | Random power range |
|---:|---:|---:|---:|
|7|56/3|3.049|14.909|
|16|320/3|7.414|65.647|
|31|1240/3|9.417|272.535|
|64|1792|16.998|1467.710|
|70|6440/3|14.009|—|
|76|7600/3|18.218|—|
|79|8216/3|19.208|2682.737|

**Odd-order symmetry obstruction.** A skew-reflection permutation satisfies $\pi(c-x)=n-1-\pi(x)$. Then $S_{n-t}$ is the complement of a reflection of $S_t$. Complement and reflection preserve the cut count at every lag, by translation invariance and equality of the two crossing directions. At odd $n$ every threshold has a distinct mate, so every $d_k$ is divisible by 4. Both adjacent even targets must occur at a nontrivial optimum. This rules out the entire class for odd admissible $n>1$. More quantitatively, if $\delta=\mu\bmod4$, linear interpolation of absolute error between the adjacent multiples of four gives $I\ge\binom n2\delta(4-\delta)/2$. At even order there is one unpaired cut. Literal reflection invariance of a permutation is impossible when the reflection moves a point, by injectivity.

The skew searches were exhaustive at 7, 10 and 13 (fix the axis $x\mapsto n-1-x$, permute and orient complementary pairs). At even order an axis with fixed points cannot satisfy skew symmetry because no middle rank exists. The other axes are translations of the tested one. At larger orders we tried 5000 swaps/orientation proposals per order. We ranked by total distance outside the two allowed values and recomputed the winning square's exact imbalance. The $I$'s of the selected candidates at $7,10,13,16,19,22,25,28,31$ were $112/3,320/3,260,1088/3,2128/3,3784/3,2000,3136,19096/3$. None was optimal. Among the nontrivial Lean witnesses only order 4 had a skew-reflection axis. A two-interval permutation with affine rank order on each interval reached the optimum at 7. At orders $10,13,16,19,22,25,28,31$ its sample minima were $160,520,4288/3,8588/3,17512/3,29900/3,49616/3,71548/3$ (2400 proposals per order, two split points). No general exclusion follows for affine pieces.

## 4. A quantitative obstruction to a joint Gaussian proof

**Finite theorem.** Let $n\ge4$ be even and $\pi$ a uniform random permutation. For the order-two character let $P=P_{n/2}$. Then

$$
 E P=n(n+1)/6,\qquad \operatorname{Var} P=n^2(n+1)(n-2)/45.
$$

Since $P\ge0$, the Kolmogorov distance of standardized $P$ from a standard Gaussian is at least $\Phi(-EP/\sqrt{\operatorname{Var}P})$ (approach the left endpoint from below). The bound tends to $\Phi(-\sqrt{45}/6)\approx0.132$. As $P$ is a linear function of the distances, this also bounds the half-space error of a covariance-matched multivariate normal. It applies along $n\equiv4\pmod6$ without any asymptotic independence hypothesis.

**Proof.** List $X_i=(-1)^{\pi^{-1}(i)}$ for $0\le i<n$. These are a uniform ordering of equal numbers of both signs. $P$ is the sum of squares of the first $1,\ldots,n-1$ partial sums. A partial sum of length $t$ has second moment $t(n-t)/(n-1)$, giving the stated mean. For distinct indices the sign product expectations of degrees two and four are $u=-1/(n-1)$ and $v=3/((n-1)(n-3))$, by coefficient extraction in $(1-z^2)^{n/2}$ divided by the corresponding binomial coefficient. In the expansion of $P$, edge $i<j$ has coefficient $2w_{ij}=2(n-1-j)$. Let $W=\sum w$, $A=\sum w^2$, and $B=\sum_i(\sum_{e\ni i}w_e)^2-2A$. Identical, one-endpoint-overlap and disjoint ordered edge pairs give

$$
 \operatorname{Var}P/4=A+Bu+(W^2-A-B)v-W^2u^2 .
$$

Here $W=\binom n3$, $A=\sum_{j=1}^{n-1}j(n-1-j)^2$, and vertex $i$ has incident weight $(n-1-i)(n-2+i)/2$. Substitution and the power sums through degree four give the displayed variance. Exact enumeration over balanced sign sequences checked the moments through $n=10$.

In 3500 random permutations per order the marginal excess kurtosis of $d_1$ was $-0.588,-0.368,-0.091,-0.148,-0.090,0.164$ at $n=7,10,16,31,64,100$. An exploratory alternating sum of the first half of the lags gave $-0.651,3.410,5.063,2.343,9.811,9.176$. That exploratory projection counts the midpoint with the same weight as other lags. The theorem uses the exact full DFT, which weights paired lags twice. A separate simulation sampled the exact bridge. At 100 its observed variance divided by $n^4$ was 0.02375 against the exact 0.021996.

**Existence assessment.** Translating inputs to put rank zero at zero gives exact optimal fractions $96/720$ and $416/362880$ at 7 and 10. In the 3500 samples we found 452 and 3 hits there and none at the four larger orders. The heuristic $n! (n^{-3/2})^{n/2}=\exp((1/4+o(1))n\log n)$ treats the transverse lattice widths as comparable and ignores determinant, multiplicity and dependence corrections. There is one fixed weighted sum, $d_k=d_{n-k}$, and at even order $d_{n/2}/2\equiv\sum_x x\pmod2$ by pairing opposite positions. A candidate lattice estimate must respect these constraints. Fixed-dimensional marginal convergence cannot control relative error on a cell of mass $\exp(-\Theta(n\log n))$. The half-space theorem excludes a uniformly accurate joint Gaussian. It leaves open a central local estimate with a non-Gaussian prefactor. A saddle-point proof still needs an admissible central target, quantitative characteristic-function control off its dual lattice peaks, and a positive central contribution exceeding cancellation. None of these follows from a positive heuristic log-count.

For general Latin squares a nibble can distribute symbols among cells, but a remaining row pair's distance depends on positions of all symbols. A repair needs a library of legal trades whose distance-change vectors span the residual lattice and can be packed with controlled interference. As a diagnostic we performed a single intercalate trade in column-permuted cyclic squares at even order. At 16, 64 and 100 it changed respectively 8, 72 and 160 pair distances, with largest changes 6, 48 and 52. The move preserves Latin validity, affects only pairs incident to its two rows, and preserves the total distance. Disjoint cells alone do not decouple the constraints. There is no absorber theorem or completion probability estimate here.

## Scaling and reproducibility

The following are ordinary least-squares slopes of log exact imbalance against log order, over the larger half of each series. Only the four-lane formula gives an asymptotic exponent by proof. Two-point slopes and single shuffled instances have particularly limited predictive value.

| Series | Fit interval | Fitted slope |
|---|---:|---:|
| Four lanes |64–124|4.048|
| Cell-dependent, shuffled |64–124|3.595|
| Three-group frame, interleaved |31–121|4.071|
| Three-group frame, shuffled |31–121|3.640|
| Projective plane PBD |31–133|3.420|
| Index-two folded subgroup |64–130|3.512|
| Projective torus |55–121|3.607|
| Singer chain |31–133|3.947|
| Two affine intervals |22–100|4.166|

The four Python scripts use only the standard library. Run each with Python 3 from this directory. Their complete numerical tables are [results.txt](results.txt), [further.txt](further.txt), [more.txt](more.txt) and [frame.txt](frame.txt), generated respectively by [experiments.py](experiments.py), [further.py](further.py), [more.py](more.py) and [frame.py](frame.py). Full-square verification checks row and column symbol sets, constructs inverse rows, sums every unordered row distance independently, checks the exact mean, and uses rational arithmetic for imbalance. Searches screen proposals with integer cyclic distances and verify each reported winning construction on the full matrix. Moment sampling uses projected statistics directly. The original imbalance problem and tight lower bound are described by [Xia, Gomes, Selman and Szeider](https://arxiv.org/abs/2603.08322v2).

**Single next step.** Formalize the finite order-two character variance identity. It tests the joint-normal proof strategy on infinitely many admissible orders with an explicit constant and needs only finite sums. In Lean, use the uniform finset of subsets of `Fin n` of size $n/2$ as the space of positive signs. First count expected products at two and four distinct indices using binomial coefficients. Define the integer prefix energy, expand twice over unordered edges, and partition edge pairs by intersection size. Prove the weighted-degree and power-sum formulas by induction, then clear denominators over the rationals. Finally transport to uniform permutations by the constant fiber size $((n/2)!)^2$ and identify the prefix energy with the alternating distance sum using threshold cuts. The finite identity is proved above. This run produced no Lean certificate. Its consequence is a restriction on proof methods, not an upper bound for the conjecture.
