import Mathlib

/-!
# Exact second moments for cyclic Latin squares

The definitions of `IsLatin`, `rowDist`, and `imbalance` are those of
`OMAStatements/S_aist_latin_square_imbalance_1_mod_3.lean`.
The moments are finite sums over permutations of the cyclic index set `Fin n`.
-/

open Finset

/-- A Latin square of order `n`: each symbol occurs exactly once in every row and in every
column. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (L r)) ∧ ∀ c, Function.Bijective (fun r => L r c)

/-- The distance `d(r₁, r₂) = ∑_s |pos(r₁, s) - pos(r₂, s)|` between rows `r₁` and `r₂`,
written as a sum over the pairs of columns `(c₁, c₂)` carrying the same symbol. -/
def rowDist {n : ℕ} (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ :=
  ∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0

/-- The imbalance `I(L) = (1/3) ∑_{r₁ < r₂} |3·d(r₁, r₂) - n(n+1)|` (eq. (1) of the source). -/
def imbalance {n : ℕ} (L : Fin n → Fin n → Fin n) : ℚ :=
  (1 / 3 : ℚ) * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
    if r₁ < r₂ then (|3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| : ℚ) else 0


/-- In row `r`, symbol `s` occupies column `σ (s + r)`. -/
def cyclicSquare {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (r c : Fin n) : Fin n :=
  σ.symm c - r

/-- Total distance between labels at a fixed shift. -/
def D {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (t : Fin n) : ℤ :=
  ∑ x : Fin n, |(σ x : ℤ) - (σ (x + t) : ℤ)|

theorem cyclicSquare_isLatin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    IsLatin (cyclicSquare σ) :=
  ⟨fun r => (Equiv.subRight r).bijective.comp σ.symm.bijective,
    fun c => (Equiv.subLeft (σ.symm c)).bijective⟩

private theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℚ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

/-- The row distance is symmetric (for any array). -/
private theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : L a v = L b u
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- Row distances of the cyclic square `L r c = e⁻¹(c) - r`. -/
theorem rowDist_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => e.symm c - r) r₁ r₂ =
      ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n,
        (e.symm c₁ - r₁ = e.symm c₂ - r₂) ↔ (e (e.symm c₁ + (r₂ - r₁)) = c₂) := by
      intro c₂
      constructor
      · intro hh
        have h2 : e.symm c₂ = e.symm c₁ + (r₂ - r₁) := by
          have h3 : e.symm c₂ = (e.symm c₂ - r₂) + r₂ := by abel
          rw [h3, ← hh]; abel
        rw [← h2]; simp
      · intro hh
        rw [← hh, Equiv.symm_apply_apply]; abel
    simp_rw [hc]
    simp
  simp_rw [hin]
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro x _
  simp

theorem cyclic_imbalance {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    imbalance (cyclicSquare σ) =
      (n : ℚ) / 2 * ∑ t ∈ univ.erase (0 : Fin n), |(D σ t : ℚ) - n * (n + 1) / 3| := by
  let f (a b : Fin n) : ℚ :=
    if a = b then 0 else |(rowDist (cyclicSquare σ) a b : ℚ) - n * (n + 1) / 3|
  have hsym : ∀ a b, f a b = f b a := by
    intro a b
    simp [f, eq_comm, rowDist_symm]
  have h₁ : imbalance (cyclicSquare σ) = ∑ a, ∑ b, if a < b then f a b else 0 := by
    unfold imbalance
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases h : a < b
    · simp only [h, if_true, f, ne_of_lt h, if_false]
      push_cast
      rw [show (3 * (rowDist (cyclicSquare σ) a b : ℚ) - ↑n * (↑n + 1)) =
        3 * ((rowDist (cyclicSquare σ) a b : ℚ) - ↑n * (↑n + 1) / 3) by ring, abs_mul]
      norm_num; ring
    · simp [h]
  have h₂ : ∀ a : Fin n, ∑ b, f a b =
      ∑ t ∈ univ.erase (0 : Fin n), |(D σ t : ℚ) - n * (n + 1) / 3| := by
    intro a
    rw [← Equiv.sum_comp (Equiv.addRight a) (f a)]
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin n))]
    simp only [Equiv.coe_addRight, zero_add, f, if_true, add_zero]
    apply sum_congr rfl
    intro t ht
    have ht0 := (mem_erase.mp ht).1
    have hat : a ≠ t + a := by
      intro e
      apply ht0
      exact add_right_cancel (by simpa using e.symm : t + a = 0 + a)
    rw [if_neg hat]
    change |(rowDist (fun r c => σ.symm c - r) a (t + a) : ℚ) - _| = _
    rw [rowDist_cyclic, add_sub_cancel_right]
    rfl
  have hs := symm_split f hsym
  simp only [f, if_true, sum_const_zero, add_zero] at hs
  change (∑ a, ∑ b, f a b) = 2 * (∑ a, ∑ b, if a < b then f a b else 0) at hs
  simp_rw [h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [h₁, div_mul_eq_mul_div, hs]
  ring

/-- Distance between the integer representatives of two labels, in `ℚ`. -/
def labelDist {n : ℕ} (a b : Fin n) : ℚ := |(a.val : ℚ) - b.val|

private theorem w_symm {n : ℕ} (a b : Fin n) : labelDist a b = labelDist b a := abs_sub_comm _ _
@[simp] private theorem w_self {n : ℕ} (a : Fin n) : labelDist a a = 0 := by simp [labelDist]

private theorem cast_D {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    (D σ t : ℚ) = ∑ x, labelDist (σ x) (σ (x + t)) := by simp [D, labelDist]

private theorem sum_diff (k : ℕ) :
    ∑ i ∈ range k, ((k : ℚ) - i) = (k : ℚ) * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_succ, add_sub_cancel_left]
    simp_rw [show ∀ i : ℕ, (↑k + 1 - i : ℚ) = (↑k - i) + 1 by intro; ring,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ih]
    ring

private theorem abs_row (n a : ℕ) (ha : a < n) :
    ∑ b ∈ range n, |(a : ℚ) - b| =
      (a : ℚ) * (a + 1) / 2 + ((n : ℚ) - a - 1) * (n - a) / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : a < n
    · rw [ih h, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h.le))]
      push_cast
      ring
    · have e : a = n := by omega
      subst a
      simp only [sub_self, abs_zero, add_zero]
      rw [← sum_diff n]
      have hsum : (∑ i ∈ range n, |(n : ℚ) - i|) = ∑ i ∈ range n, ((n : ℚ) - i) := by
        apply sum_congr rfl
        intro i hi
        exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le))
      rw [hsum]
      push_cast
      ring

private theorem sum_antidiff (F : ℚ → ℚ) (n : ℕ) :
    ∑ i ∈ range n, (F (i + 1) - F i) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private def rowPoly (n a : ℚ) := a * (a + 1) / 2 + (n - a - 1) * (n - a) / 2

private theorem row_w {n : ℕ} (a : Fin n) : ∑ b, labelDist a b = rowPoly n a.val := by
  unfold labelDist rowPoly
  rw [Fin.sum_univ_eq_sum_range (fun b => |(a.val : ℚ) - b|)]
  exact abs_row n a.val a.isLt

theorem cyclic_label_pair_sum (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, labelDist a b = (n : ℚ) * (n^2 - 1) / 3 := by
  simp_rw [row_w]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => rowPoly n i)]
  let F (x : ℚ) := x^3/3 - x^2/2 + x/6 + (1-(n : ℚ))*x*(x-1)/2 +
    (n^2-n)*x/2
  have h : ∀ x : ℚ, rowPoly n x = F (x + 1) - F x := by
    intro x
    unfold F rowPoly
    ring
  simp_rw [h, sum_antidiff]
  unfold F
  ring

theorem cyclic_label_pair_square_sum (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, labelDist a b ^ 2 = (n : ℚ)^2 * (n^2 - 1) / 6 := by
  simp only [labelDist, sq_abs]
  have hrow (a : ℚ) :
      ∑ b : Fin n, (a - b.val)^2 =
        (n : ℚ)*a^2 - a*n*(n-1) + n*(n-1)*(2*n-1)/6 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (a - (i : ℚ))^2)]
    let F (x : ℚ) := x*a^2 - a*x*(x-1) + x*(x-1)*(2*x-1)/6
    have h : ∀ x : ℚ, (a - x)^2 = F (x + 1) - F x := by
      intro x
      unfold F
      ring
    simp_rw [h, sum_antidiff]
    unfold F
    ring
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (n : ℚ)*i^2 - i*n*(n-1) + n*(n-1)*(2*n-1)/6)]
  let F (x : ℚ) := n*x*(x-1)*(2*x-1)/6 - n*(n-1)*x*(x-1)/2 +
    n*(n-1)*(2*n-1)*x/6
  have h : ∀ x : ℚ, (n : ℚ)*x^2 - x*n*(n-1) + n*(n-1)*(2*n-1)/6 =
      F (x + 1) - F x := by
    intro x
    unfold F
    ring
  simp_rw [h, sum_antidiff]
  unfold F
  ring

private theorem sum_row_sq (n : ℕ) :
    ∑ a : Fin n, (∑ b : Fin n, labelDist a b)^2 =
      (n : ℚ)*(n^2-1)*(7*n^2-8)/60 := by
  simp_rw [row_w]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => rowPoly n i ^ 2)]
  let A : ℚ := 1 - (n : ℚ)
  let B : ℚ := (n : ℚ)*(n-1)/2
  let F (x : ℚ) := (6*x^5-15*x^4+10*x^3-x)/30 +
    2*A*(x*(x-1)/2)^2 + (A^2+2*B)*x*(x-1)*(2*x-1)/6 +
    2*A*B*x*(x-1)/2 + B^2*x
  have h : ∀ x : ℚ, rowPoly n x ^ 2 = F (x+1) - F x := by
    intro x
    unfold F A B rowPoly
    ring
  simp_rw [h, sum_antidiff]
  unfold F A B
  ring

private abbrev P (n : ℕ) := Equiv.Perm (Fin n)

-- Any two ordered tuples of distinct indices extend to the same permutation orbit.
private theorem perm_invariant {n k : ℕ} (f g : Fin k → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (W : (Fin k → Fin n) → ℚ) :
    (∑ σ : P n, W (σ ∘ f)) = ∑ σ : P n, W (σ ∘ g) := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let E : P n ≃ P n :=
    ⟨fun σ => e.trans σ, fun σ => e.symm.trans σ,
      fun σ => by ext x; simp, fun σ => by ext x; simp⟩
  rw [← Equiv.sum_comp E (fun σ => W (σ ∘ f))]
  apply sum_congr rfl
  intro σ _
  congr 1
  funext x
  exact congrArg σ (he x)

private def S₁ {n : ℕ} (a b : Fin n) := ∑ σ : P n, labelDist (σ a) (σ b)
private def S₂ {n : ℕ} (a b : Fin n) := ∑ σ : P n, labelDist (σ a) (σ b)^2
private def S₃ {n : ℕ} (a b c : Fin n) := ∑ σ : P n, labelDist (σ a) (σ b) * labelDist (σ a) (σ c)
private def S₄ {n : ℕ} (a b c d : Fin n) := ∑ σ : P n, labelDist (σ a) (σ b) * labelDist (σ c) (σ d)

private theorem inj₂ {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem inj₃ {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem inj₄ {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a,b,c,d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem S₁_const {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    S₁ a b = S₁ c d :=
  perm_invariant _ _ (inj₂ hab) (inj₂ hcd) (fun v => labelDist (v 0) (v 1))

private theorem S₂_const {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    S₂ a b = S₂ c d :=
  perm_invariant _ _ (inj₂ hab) (inj₂ hcd) (fun v => labelDist (v 0) (v 1)^2)

private theorem S₃_const {n : ℕ} {a b c u v z : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    S₃ a b c = S₃ u v z :=
  perm_invariant _ _ (inj₃ hab hac hbc) (inj₃ huv huz hvz)
    (fun v => labelDist (v 0) (v 1) * labelDist (v 0) (v 2))

private theorem S₄_const {n : ℕ} {a b c d u v z q : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huv : u ≠ v) (huz : u ≠ z) (huq : u ≠ q) (hvz : v ≠ z) (hvq : v ≠ q) (hzq : z ≠ q) :
    S₄ a b c d = S₄ u v z q :=
  perm_invariant _ _ (inj₄ hab hac had hbc hbd hcd) (inj₄ huv huz huq hvz hvq hzq)
    (fun v => labelDist (v 0) (v 1) * labelDist (v 2) (v 3))

private theorem sum_precomp₂ {n : ℕ} (σ : P n) (f : Fin n → Fin n → ℚ) :
    (∑ a, ∑ b, f (σ a) (σ b)) = ∑ a, ∑ b, f a b := by
  have h (a : Fin n) : (∑ b, f a (σ b)) = ∑ b, f a b := Equiv.sum_comp σ (f a)
  simp_rw [h]
  exact Equiv.sum_comp σ (fun a => ∑ b, f a b)

private theorem erase_decompose {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (ha : a ∈ s) (f : α → ℚ) : ∑ i ∈ s, f i = (∑ i ∈ s.erase a, f i) + f a :=
  (sum_erase_add s f ha).symm

private theorem erase_card {n : ℕ} (a : Fin n) :
    (↑((univ : Finset (Fin n)).erase a).card : ℚ) = n - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by have := a.isLt; omega)]
  norm_num

private theorem erase_card₂ {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (↑((univ.erase a).erase b).card : ℚ) = n - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    Nat.cast_sub (by have := card_pos.mpr ⟨b, mem_erase.mpr ⟨hab.symm, mem_univ b⟩⟩; omega),
    erase_card]
  ring

private theorem erase_card₃ {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (↑(((univ.erase a).erase b).erase c).card : ℚ) = n - 3 := by
  have hc : c ∈ (univ.erase a).erase b :=
    mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, mem_univ c⟩⟩
  rw [card_erase_of_mem hc, Nat.cast_sub (card_pos.mpr ⟨c, hc⟩), erase_card₂ hab]
  ring

private theorem perm_sum_pair {n : ℕ} (f : Fin n → Fin n → ℚ) (h0 : ∀ a, f a a = 0)
    (a b : Fin n)
    (hconst : ∀ c d, c ≠ d → (∑ σ : P n, f (σ c) (σ d)) = ∑ σ : P n, f (σ a) (σ b)) :
    (n : ℚ) * (n-1) * (∑ σ : P n, f (σ a) (σ b)) =
      (n.factorial : ℚ) * ∑ c : Fin n, ∑ d : Fin n, f c d := by
  have hrow (c : Fin n) : (∑ d, ∑ σ : P n, f (σ c) (σ d)) =
      (n-1 : ℚ) * ∑ σ : P n, f (σ a) (σ b) := by
    rw [erase_decompose univ c (mem_univ c)]
    simp only [h0, sum_const_zero, add_zero]
    rw [sum_congr rfl (fun d hd => hconst c d (mem_erase.mp hd).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card]
  calc
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ σ : P n, f (σ c) (σ d) := by
      simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by
      simp_rw [show (∑ c : Fin n, ∑ d : Fin n, ∑ σ : P n, f (σ c) (σ d)) =
          ∑ σ : P n, ∑ c : Fin n, ∑ d : Fin n, f (σ c) (σ d) by
        simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (P n)))]]
      simp only [sum_precomp₂, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

private theorem S₁_value {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    S₁ a b = (n.factorial : ℚ) * (n + 1) / 3 := by
  have h := perm_sum_pair labelDist w_self a b (fun _ _ h => S₁_const h hab)
  rw [cyclic_label_pair_sum] at h
  change (n : ℚ) * (n-1) * S₁ a b = _ at h
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  apply mul_left_cancel₀ (show (n : ℚ)*(n-1) ≠ 0 by exact mul_ne_zero (by linarith) (by linarith))
  rw [h]
  ring

private theorem S₂_value {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    S₂ a b = (n.factorial : ℚ) * n * (n + 1) / 6 := by
  have h := perm_sum_pair (fun x y => labelDist x y ^ 2) (by simp) a b (fun _ _ h => S₂_const h hab)
  rw [cyclic_label_pair_square_sum] at h
  change (n : ℚ) * (n-1) * S₂ a b = _ at h
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  apply mul_left_cancel₀ (show (n : ℚ)*(n-1) ≠ 0 by exact mul_ne_zero (by linarith) (by linarith))
  rw [h]
  ring

theorem cyclic_first_moment (n : ℕ) [NeZero n] (hn : 2 ≤ n) {t : Fin n} (ht : t ≠ 0) :
    ∑ σ : Equiv.Perm (Fin n), (D σ t : ℚ) = (n.factorial : ℚ) * (n * (n + 1) / 3) := by
  simp_rw [cast_D]
  rw [sum_comm]
  change ∑ x, S₁ x (x + t) = _
  have hx (x : Fin n) : x ≠ x + t := fun h => ht (add_left_cancel (by simpa using h.symm : x + t = x + 0))
  simp_rw [S₁_value hn (hx _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cyclic_first_moment_fraction (n : ℕ) [NeZero n] (hn : 2 ≤ n) {t : Fin n} (ht : t ≠ 0) :
    ∑ σ : Equiv.Perm (Fin n), (D σ t : ℚ) =
      (n.factorial : ℚ) * (n * (n^2 - 1) / 3) / (n - 1) := by
  rw [cyclic_first_moment n hn ht]
  have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
  field_simp [show (n : ℚ) - 1 ≠ 0 by linarith]
  ring

/-- The ordered triple moment with three distinct labels. The central label is the first index. -/
theorem cyclic_label_triple_sum (n : ℕ) :
    ∑ a : Fin n, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b, labelDist a b * labelDist a c =
      (n : ℚ)*(n^2-1)*(n-2)*(7*n+4)/60 := by
  have h (a : Fin n) :
      (∑ b, labelDist a b)^2 =
        (∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b, labelDist a b * labelDist a c) +
          ∑ b, labelDist a b ^ 2 := by
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
    rw [erase_decompose univ a (mem_univ a) (fun b => ∑ c, labelDist a b * labelDist a c)]
    rw [erase_decompose univ a (mem_univ a) (fun b => labelDist a b ^ 2)]
    simp only [w_self, zero_mul, sum_const_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [erase_decompose univ a (mem_univ a) (fun c => labelDist a b * labelDist a c),
      erase_decompose (univ.erase a) b hb]
    simp [pow_two]
  have H := congrArg (fun f : Fin n → ℚ => ∑ a, f a) (funext h)
  change (∑ a : Fin n, (∑ b, labelDist a b)^2) =
    ∑ a : Fin n, ((∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b, labelDist a b * labelDist a c) +
      ∑ b, labelDist a b ^ 2) at H
  rw [sum_add_distrib, sum_row_sq, cyclic_label_pair_square_sum] at H
  linear_combination -H

private theorem S₃_value {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    S₃ a b c = (n.factorial : ℚ) * (n + 1) * (7*n+4) / 60 := by
  have hinner (x y : Fin n) (hxy : x ≠ y) :
      ∑ z, S₃ x y z = (n-2 : ℚ) * S₃ a b c + S₂ x y := by
    rw [erase_decompose univ x (mem_univ x),
      erase_decompose (univ.erase x) y (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩)]
    have hz : S₃ x y x = 0 := by simp [S₃]
    have hy : S₃ x y y = S₂ x y := by simp [S₃, S₂, pow_two]
    rw [hz, hy, add_zero, sum_congr rfl (fun z hz =>
      S₃_const hxy (mem_erase.mp (mem_erase.mp hz).2).1.symm (mem_erase.mp hz).1.symm
        hab hac hbc)]
    simp only [sum_const, nsmul_eq_mul, erase_card₂ hxy]
  have hmid (x : Fin n) :
      ∑ y, ∑ z, S₃ x y z = (n-1 : ℚ) *
        ((n-2 : ℚ) * S₃ a b c + (n.factorial : ℚ) * n * (n+1)/6) := by
    rw [erase_decompose univ x (mem_univ x)]
    have hxx : (∑ z, S₃ x x z) = 0 := by simp [S₃]
    rw [hxx, add_zero]
    rw [sum_congr rfl (fun y hy => by
      have hxy := (mem_erase.mp hy).1.symm
      rw [hinner x y hxy, S₂_value (by omega) hxy])]
    simp only [sum_const, nsmul_eq_mul, erase_card]
  have htotal (σ : P n) :
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, labelDist (σ x) (σ y) * labelDist (σ x) (σ z) =
        (n : ℚ)*(n^2-1)*(7*n^2-8)/60 := by
    have he (x : Fin n) : (∑ y, labelDist x (σ y)) = ∑ y, labelDist x y := Equiv.sum_comp σ _
    simp_rw [← mul_sum, ← sum_mul, he, ← pow_two]
    rw [Equiv.sum_comp σ (fun x => (∑ y, labelDist x y)^2), sum_row_sq]
  have h : (n : ℚ) * ((n-1) * ((n-2) * S₃ a b c + (n.factorial : ℚ)*n*(n+1)/6)) =
      (n.factorial : ℚ) * ((n : ℚ)*(n^2-1)*(7*n^2-8)/60) := by
    calc
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, S₃ x y z := by
        simp only [hmid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by
        unfold S₃
        simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (P n)))]
        simp only [htotal, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  apply mul_left_cancel₀ (show (n : ℚ)*(n-1)*(n-2) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
  linear_combination h

private theorem S₄_symm {n : ℕ} (a b c d : Fin n) : S₄ a b c d = S₄ a b d c := by
  unfold S₄
  exact sum_congr rfl (fun σ _ => by rw [w_symm (σ c) (σ d)])

private theorem S₄_diag {n : ℕ} (a b c : Fin n) : S₄ a b c c = 0 := by simp [S₄]

-- For a fixed edge, sum over every ordered second edge and subtract the overlaps.
private theorem S₄_value {n : ℕ} (hn : 4 ≤ n) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    S₄ a b c d = (n.factorial : ℚ) * (n+1) * (5*n+4)/45 := by
  let s := (univ.erase a).erase b
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  let A : ℚ := (n.factorial : ℚ)*n*(n+1)/6
  let B : ℚ := (n.factorial : ℚ)*(n+1)*(7*n+4)/60
  have haRow (x : Fin n) (hx : x ∈ s) : S₄ a b a x = B :=
    S₃_value (by omega) hab (mem_erase.mp (mem_erase.mp hx).2).1.symm (mem_erase.mp hx).1.symm
  have hbRow (x : Fin n) (hx : x ∈ s) : S₄ a b b x = B := by
    have h : S₄ a b b x = S₃ b a x := by
      unfold S₄ S₃
      exact sum_congr rfl (fun σ _ => by rw [w_symm (σ a) (σ b)])
    rw [h]
    exact S₃_value (by omega) hab.symm (mem_erase.mp hx).1.symm (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have habA : S₄ a b a b = A := by
    simpa [S₂, S₄, pow_two, A] using S₂_value (by omega) hab
  have hrowA : ∑ x, S₄ a b a x = (n-2 : ℚ)*B + A := by
    rw [erase_decompose univ a (mem_univ a), erase_decompose _ b hb, S₄_diag, habA, add_zero]
    rw [sum_congr rfl haRow]
    simp only [sum_const, nsmul_eq_mul, s, erase_card₂ hab]
  have hrowB : ∑ x, S₄ a b b x = (n-2 : ℚ)*B + A := by
    rw [erase_decompose univ a (mem_univ a), erase_decompose _ b hb, S₄_diag, add_zero,
      S₄_symm a b b a, habA, sum_congr rfl hbRow]
    simp only [sum_const, nsmul_eq_mul, s, erase_card₂ hab]
  have hrow (x : Fin n) (hx : x ∈ s) :
      ∑ y, S₄ a b x y = (n-3 : ℚ)*S₄ a b c d + 2*B := by
    have hax := (mem_erase.mp (mem_erase.mp hx).2).1.symm
    have hbx := (mem_erase.mp hx).1.symm
    rw [erase_decompose univ a (mem_univ a), erase_decompose _ b hb,
      erase_decompose _ x hx, S₄_diag, add_zero, S₄_symm a b x a, S₄_symm a b x b,
      haRow x hx, hbRow x hx]
    rw [sum_congr rfl (fun y hy => by
      have hy' := (mem_erase.mp hy).2
      exact S₄_const hab hax (mem_erase.mp (mem_erase.mp hy').2).1.symm
        hbx (mem_erase.mp hy').1.symm (mem_erase.mp hy).1.symm hab hac had hbc hbd hcd)]
    simp only [sum_const, nsmul_eq_mul, s, erase_card₃ hab hax hbx]
    ring
  have H : ∑ x, ∑ y, S₄ a b x y =
      (n-2 : ℚ)*((n-3 : ℚ)*S₄ a b c d + 2*B) + 2*((n-2 : ℚ)*B + A) := by
    rw [erase_decompose univ a (mem_univ a), erase_decompose _ b hb, hrowA, hrowB]
    rw [sum_congr rfl hrow]
    simp only [sum_const, nsmul_eq_mul, s, erase_card₂ hab]
    ring
  have H' : ∑ x, ∑ y, S₄ a b x y = S₁ a b * ((n : ℚ)*(n^2-1)/3) := by
    unfold S₄ S₁
    simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (P n))),
      ← mul_sum, sum_precomp₂, cyclic_label_pair_sum, sum_mul]
  rw [H', S₁_value (by omega) hab] at H
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  apply mul_left_cancel₀ (show ((n : ℚ)-2)*(n-3) ≠ 0 by
    exact mul_ne_zero (by linarith) (by linarith))
  unfold A B at H
  linear_combination -H

private theorem sum_erase_map {n : ℕ} (σ : P n) (s : Finset (Fin n)) (f : Fin n → ℚ) :
    (∑ i ∈ s, f (σ i)) = ∑ i ∈ s.map σ.toEmbedding, f i :=
  (sum_map s σ.toEmbedding f).symm

/-- The ordered product sum over four distinct labels. -/
theorem cyclic_label_quadruple_sum (n : ℕ) (hn : 4 ≤ n) :
    ∑ a : Fin n, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
      ∑ d ∈ ((univ.erase a).erase b).erase c, labelDist a b * labelDist c d =
      (n : ℚ)*(n-1)*(n-2)*(n-3)*(n+1)*(5*n+4)/45 := by
  let T : ℚ := ∑ a : Fin n, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
    ∑ d ∈ ((univ.erase a).erase b).erase c, labelDist a b * labelDist c d
  have hreindex (σ : P n) :
      (∑ a : Fin n, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
        ∑ d ∈ ((univ.erase a).erase b).erase c, labelDist (σ a) (σ b) * labelDist (σ c) (σ d)) = T := by
    have hd (a b c : Fin n) :
        (∑ d ∈ ((univ.erase a).erase b).erase c, labelDist (σ a) (σ b) * labelDist (σ c) (σ d)) =
        ∑ d ∈ ((univ.erase (σ a)).erase (σ b)).erase (σ c),
          labelDist (σ a) (σ b) * labelDist (σ c) d := by
      rw [sum_erase_map σ _ (fun d => labelDist (σ a) (σ b) * labelDist (σ c) d)]
      simp only [map_erase, map_univ_equiv, Equiv.toEmbedding_apply]
    have hc (a b : Fin n) (f : Fin n → ℚ) :
        (∑ c ∈ (univ.erase a).erase b, f (σ c)) = ∑ c ∈ (univ.erase (σ a)).erase (σ b), f c := by
      rw [sum_erase_map σ _ f]
      simp only [map_erase, map_univ_equiv, Equiv.toEmbedding_apply]
    have hb (a : Fin n) (f : Fin n → ℚ) :
        (∑ b ∈ univ.erase a, f (σ b)) = ∑ b ∈ univ.erase (σ a), f b := by
      rw [sum_erase_map σ _ f]
      simp only [map_erase, map_univ_equiv, Equiv.toEmbedding_apply]
    have hcols (a b : Fin n) :
        (∑ c ∈ (univ.erase a).erase b, ∑ d ∈ ((univ.erase a).erase b).erase c,
          labelDist (σ a) (σ b) * labelDist (σ c) (σ d)) =
        ∑ c ∈ (univ.erase (σ a)).erase (σ b),
          ∑ d ∈ ((univ.erase (σ a)).erase (σ b)).erase c,
            labelDist (σ a) (σ b) * labelDist c d := by
      simp_rw [hd]
      exact hc a b (fun c => ∑ d ∈ ((univ.erase (σ a)).erase (σ b)).erase c,
        labelDist (σ a) (σ b) * labelDist c d)
    have hrows (a : Fin n) :
        (∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
          ∑ d ∈ ((univ.erase a).erase b).erase c,
            labelDist (σ a) (σ b) * labelDist (σ c) (σ d)) =
        ∑ b ∈ univ.erase (σ a), ∑ c ∈ (univ.erase (σ a)).erase b,
          ∑ d ∈ ((univ.erase (σ a)).erase b).erase c,
            labelDist (σ a) b * labelDist c d := by
      simp_rw [hcols]
      exact hb a (fun b => ∑ c ∈ (univ.erase (σ a)).erase b,
        ∑ d ∈ ((univ.erase (σ a)).erase b).erase c, labelDist (σ a) b * labelDist c d)
    simp_rw [hrows]
    exact Equiv.sum_comp σ (fun a => ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
      ∑ d ∈ ((univ.erase a).erase b).erase c, labelDist a b * labelDist c d)
  let V : ℚ := (n.factorial : ℚ)*(n+1)*(5*n+4)/45
  have hd (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (∑ d ∈ ((univ.erase a).erase b).erase c, S₄ a b c d) = (n-3 : ℚ)*V := by
    rw [sum_congr rfl (fun d hd => S₄_value hn hab hac (mem_erase.mp (mem_erase.mp
      (mem_erase.mp hd).2).2).1.symm hbc (mem_erase.mp (mem_erase.mp hd).2).1.symm
      (mem_erase.mp hd).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card₃ hab hac hbc, V]
  have hc (a b : Fin n) (hab : a ≠ b) :
      (∑ c ∈ (univ.erase a).erase b, ∑ d ∈ ((univ.erase a).erase b).erase c, S₄ a b c d) =
        (n-2 : ℚ)*((n-3 : ℚ)*V) := by
    rw [sum_congr rfl (fun c hc => hd a b c hab (mem_erase.mp (mem_erase.mp hc).2).1.symm
      (mem_erase.mp hc).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card₂ hab]
  have hb (a : Fin n) :
      (∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
        ∑ d ∈ ((univ.erase a).erase b).erase c, S₄ a b c d) =
        (n-1 : ℚ)*((n-2 : ℚ)*((n-3 : ℚ)*V)) := by
    rw [sum_congr rfl (fun b hb => hc a b (mem_erase.mp hb).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card]
  have H : (n.factorial : ℚ)*T = (n : ℚ)*((n-1 : ℚ)*((n-2 : ℚ)*((n-3 : ℚ)*V))) := by
    calc
      _ = ∑ a : Fin n, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
          ∑ d ∈ ((univ.erase a).erase b).erase c, S₄ a b c d := by
        unfold S₄
        simp_rw [sum_comm (t := (univ : Finset (P n))), hreindex]
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by simp only [hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change T = _
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [H]
  unfold V
  ring

private theorem cast_D_sq_sum {n : ℕ} [NeZero n] (t : Fin n) :
    ∑ σ : P n, (D σ t : ℚ)^2 = ∑ x : Fin n, ∑ y : Fin n, S₄ x (x+t) y (y+t) := by
  simp_rw [cast_D, pow_two, sum_mul, mul_sum, S₄]
  simp_rw [sum_comm (s := (univ : Finset (P n))) (t := (univ : Finset (Fin n)))]

private theorem shift_ne {n : ℕ} [NeZero n] {t : Fin n} (ht : t ≠ 0) (x : Fin n) :
    x ≠ x + t := fun h => ht (add_left_cancel (by simpa using h.symm : x + t = x + 0))

private theorem sub_shift_ne {n : ℕ} [NeZero n] {t : Fin n} (ht : t ≠ 0) (x : Fin n) :
    x ≠ x - t := by
  intro h
  apply shift_ne ht (x-t)
  calc
    x - t = x := h.symm
    _ = x - t + t := (sub_add_cancel x t).symm

private theorem cycle_disjoint {n : ℕ} [NeZero n] (hn : 4 ≤ n) {t : Fin n}
    (ht : t ≠ 0) {x y : Fin n} (hxy : x ≠ y) (hp : x+t ≠ y) (hm : x-t ≠ y) :
    S₄ x (x+t) y (y+t) = (n.factorial : ℚ) * (n+1) * (5*n+4)/45 := by
  apply S₄_value hn (shift_ne ht x) hxy _ hp _ (shift_ne ht y)
  · intro h
    apply hm
    exact sub_eq_iff_eq_add.mpr h
  · intro h
    exact hxy (add_right_cancel h)

-- For a non-involutive shift, the two adjacent edges are distinct.
private theorem cycle_second_non_inv {n : ℕ} [NeZero n] (hn : 4 ≤ n) {t : Fin n} (ht : t ≠ 0)
    (h₂ : t+t ≠ 0) :
    ∑ σ : P n, (D σ t : ℚ)^2 =
      (n : ℚ)*((n.factorial : ℚ)*n*(n+1)/6 +
        2*((n.factorial : ℚ)*(n+1)*(7*n+4)/60) +
        (n-3)*((n.factorial : ℚ)*(n+1)*(5*n+4)/45)) := by
  rw [cast_D_sq_sum]
  have hrow (x : Fin n) :
      ∑ y : Fin n, S₄ x (x+t) y (y+t) =
        (n.factorial : ℚ)*n*(n+1)/6 + 2*((n.factorial : ℚ)*(n+1)*(7*n+4)/60) +
        (n-3)*((n.factorial : ℚ)*(n+1)*(5*n+4)/45) := by
    have hp := shift_ne ht x
    have hm := sub_shift_ne ht x
    have hpm : x+t ≠ x-t := by
      intro e
      apply h₂
      apply add_left_cancel (a := x)
      simpa [← add_assoc] using congrArg (· + t) e
    have hpp : x ≠ x+t+t := by
      rw [add_assoc]
      exact shift_ne h₂ x
    have he₁ : x+t ∈ univ.erase x := mem_erase.mpr ⟨hp.symm, mem_univ _⟩
    have he₂ : x-t ∈ (univ.erase x).erase (x+t) :=
      mem_erase.mpr ⟨hpm.symm, mem_erase.mpr ⟨hm.symm, mem_univ _⟩⟩
    have hdiag : S₄ x (x+t) x (x+t) = (n.factorial : ℚ)*n*(n+1)/6 := by
      simpa [S₄, S₂, pow_two] using S₂_value (by omega) hp
    have hpos : S₄ x (x+t) (x+t) (x+t+t) = (n.factorial : ℚ)*(n+1)*(7*n+4)/60 := by
      have h : S₄ x (x+t) (x+t) (x+t+t) = S₃ (x+t) x (x+t+t) := by
        unfold S₄ S₃
        exact sum_congr rfl (fun σ _ => by rw [w_symm (σ x) (σ (x+t))])
      rw [h]
      exact S₃_value (by omega) hp.symm (shift_ne ht (x+t)) hpp
    have hneg : S₄ x (x+t) (x-t) (x-t+t) = (n.factorial : ℚ)*(n+1)*(7*n+4)/60 := by
      rw [sub_add_cancel, S₄_symm]
      exact S₃_value (by omega) hp hm hpm
    rw [erase_decompose univ x (mem_univ x), erase_decompose _ (x+t) he₁,
      erase_decompose _ (x-t) he₂, hdiag, hpos, hneg]
    rw [sum_congr rfl (fun y hy =>
      cycle_disjoint hn ht (mem_erase.mp (mem_erase.mp (mem_erase.mp hy).2).2).1.symm
        (mem_erase.mp (mem_erase.mp hy).2).1.symm (mem_erase.mp hy).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card₃ hp hm hpm]
    ring
  simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

-- For an involutive shift, the only adjacent edge reverses the original edge.
private theorem cycle_second_inv {n : ℕ} [NeZero n] (hn : 4 ≤ n) {t : Fin n} (ht : t ≠ 0)
    (h₂ : t+t = 0) :
    ∑ σ : P n, (D σ t : ℚ)^2 =
      (n : ℚ)*(2*((n.factorial : ℚ)*n*(n+1)/6) +
        (n-2)*((n.factorial : ℚ)*(n+1)*(5*n+4)/45)) := by
  rw [cast_D_sq_sum]
  have hrow (x : Fin n) :
      ∑ y : Fin n, S₄ x (x+t) y (y+t) = 2*((n.factorial : ℚ)*n*(n+1)/6) +
        (n-2)*((n.factorial : ℚ)*(n+1)*(5*n+4)/45) := by
    have hp := shift_ne ht x
    have hsub : x-t = x+t := sub_eq_iff_eq_add.mpr (by rw [add_assoc, h₂, add_zero])
    have hdiag : S₄ x (x+t) x (x+t) = (n.factorial : ℚ)*n*(n+1)/6 := by
      simpa [S₄, S₂, pow_two] using S₂_value (by omega) hp
    have hpos : S₄ x (x+t) (x+t) (x+t+t) = (n.factorial : ℚ)*n*(n+1)/6 := by
      rw [add_assoc, h₂, add_zero, S₄_symm, hdiag]
    rw [erase_decompose univ x (mem_univ x),
      erase_decompose _ (x+t) (mem_erase.mpr ⟨hp.symm, mem_univ _⟩), hdiag, hpos]
    rw [sum_congr rfl (fun y hy => by
      have hpy := (mem_erase.mp hy).1.symm
      exact cycle_disjoint hn ht (mem_erase.mp (mem_erase.mp hy).2).1.symm hpy (hsub ▸ hpy))]
    simp only [sum_const, nsmul_eq_mul, erase_card₂ hp]
    ring
  simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private def mean (n : ℕ) : ℚ := n * (n+1) / 3

private theorem center_moment {n : ℕ} [NeZero n] (hn : 2 ≤ n) {t : Fin n} (ht : t ≠ 0) :
    ∑ σ : P n, ((D σ t : ℚ) - mean n)^2 =
      (∑ σ : P n, (D σ t : ℚ)^2) - (n.factorial : ℚ)*(mean n)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [cyclic_first_moment n hn ht]
  unfold mean
  ring

private theorem fin_two_mul {n : ℕ} [NeZero n] (hn : 4 ≤ n) (t : Fin n) :
    2*t = t+t := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_add]
  have h : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h, two_mul]

theorem cyclic_variance_non_inv (n : ℕ) [NeZero n] (hn : 4 ≤ n) {t : Fin n}
    (ht : t ≠ 0) (h₂ : 2*t ≠ 0) :
    ∑ σ : P n, ((D σ t : ℚ) - n*(n+1)/3)^2 =
      (n.factorial : ℚ)*(2/45 : ℚ)*n*(n+1)*(n-3) := by
  change ∑ σ : P n, ((D σ t : ℚ) - mean n)^2 = _
  rw [center_moment (by omega) ht, cycle_second_non_inv hn ht (by rwa [← fin_two_mul hn])]
  unfold mean
  ring

theorem cyclic_variance_inv (n : ℕ) [NeZero n] (hn : 4 ≤ n) {t : Fin n}
    (ht : t ≠ 0) (h₂ : 2*t = 0) :
    ∑ σ : P n, ((D σ t : ℚ) - n*(n+1)/3)^2 =
      (n.factorial : ℚ)*(4/45 : ℚ)*n*(n+1)*(n-2) := by
  change ∑ σ : P n, ((D σ t : ℚ) - mean n)^2 = _
  rw [center_moment (by omega) ht, cycle_second_inv hn ht (by rwa [← fin_two_mul hn])]
  unfold mean
  ring

private theorem double_shift_val {n : ℕ} [NeZero n] (hn : 4 ≤ n) {t : Fin n}
    (ht : t ≠ 0) (h₂ : 2*t = 0) : t.val + t.val = n := by
  have h := congrArg Fin.val (show t+t = 0 by simpa only [fin_two_mul hn] using h₂)
  rw [Fin.val_add, Fin.val_zero] at h
  have ht' : 0 < t.val := by
    by_contra! hzero
    exact ht (Fin.ext (by simpa using hzero))
  have hb := t.isLt
  by_cases hlt : t.val + t.val < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem cyclic_total_variance_le (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    (∑ σ : P n, ∑ t ∈ univ.erase (0 : Fin n), ((D σ t : ℚ) - n*(n+1)/3)^2) ≤
      (n.factorial : ℚ)*(2/45 : ℚ)*n*(n+1)*(n-1)*(n-2) := by
  rw [sum_comm]
  let A : ℚ := (n.factorial : ℚ)*(2/45 : ℚ)*n*(n+1)
  let f (t : Fin n) : ℚ := ∑ σ : P n, ((D σ t : ℚ) - n*(n+1)/3)^2
  change (∑ t ∈ univ.erase (0 : Fin n), f t) ≤ A*(n-1)*(n-2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hnon (t : Fin n) (ht : t ≠ 0) (h₂ : 2*t ≠ 0) : f t = A*(n-3) :=
    cyclic_variance_non_inv n hn ht h₂
  by_cases H : ∃ t : Fin n, t ≠ 0 ∧ 2*t = 0
  · obtain ⟨u, hu, hu₂⟩ := H
    rw [erase_decompose _ u (mem_erase.mpr ⟨hu, mem_univ u⟩)]
    have huval := double_shift_val hn hu hu₂
    have hfu : f u = 2*A*(n-2) := by
      unfold f A
      rw [cyclic_variance_inv n hn hu hu₂]
      ring
    rw [hfu, sum_congr rfl (fun t ht => by
      have ht₀ := (mem_erase.mp (mem_erase.mp ht).2).1
      apply hnon t ht₀
      intro ht₂
      have htval := double_shift_val hn ht₀ ht₂
      exact (mem_erase.mp ht).1 (Fin.ext (by omega)))]
    simp only [sum_const, nsmul_eq_mul, erase_card₂ hu.symm]
    apply le_of_eq
    ring
  · rw [sum_congr rfl (fun t ht => hnon t (mem_erase.mp ht).1
      (fun ht₂ => H ⟨t, (mem_erase.mp ht).1, ht₂⟩))]
    simp only [sum_const, nsmul_eq_mul, erase_card]
    have := mul_nonneg hA (show (0 : ℚ) ≤ n-1 by linarith)
    nlinarith

theorem exists_cyclic_imbalance_sq_le (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∃ σ : P n, 90 * (imbalance (cyclicSquare σ))^2 ≤
      (n : ℚ)^3 * (n-1)^2 * (n+1) * (n-2) := by
  let s := univ.erase (0 : Fin n)
  let V (σ : P n) : ℚ := ∑ t ∈ s, ((D σ t : ℚ) - n*(n+1)/3)^2
  let B : ℚ := (2/45 : ℚ)*n*(n+1)*(n-1)*(n-2)
  have hsum : (∑ σ : P n, V σ) ≤ ∑ _σ : P n, B := by
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    convert cyclic_total_variance_le n hn using 1
    unfold B
    ring
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le ⟨Equiv.refl _, mem_univ _⟩ hsum
  refine ⟨σ, ?_⟩
  let F (t : Fin n) : ℚ := (D σ t : ℚ) - n*(n+1)/3
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) (fun t => |F t|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, s, erase_card] at hc
  have hc' : (∑ t ∈ s, |F t|)^2 ≤ (n-1 : ℚ)*B :=
    hc.trans (mul_le_mul_of_nonneg_left hσ (by
      have : (4 : ℚ) ≤ n := by exact_mod_cast hn
      linarith))
  rw [cyclic_imbalance]
  change 90 * ((n : ℚ)/2 * ∑ t ∈ s, |F t|)^2 ≤ _
  calc
    _ = (90 * ((n : ℚ)/2)^2) * (∑ t ∈ s, |F t|)^2 := by ring
    _ ≤ (90 * ((n : ℚ)/2)^2) * ((n-1 : ℚ)*B) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by unfold B; ring

theorem exists_latin_imbalance_sq_le (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      90 * (imbalance L : ℚ)^2 ≤ (n : ℚ)^3 * (n - 1)^2 * (n + 1) * (n - 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_cyclic_imbalance_sq_le n hn
  exact ⟨cyclicSquare σ, cyclicSquare_isLatin σ, hσ⟩

theorem exists_cyclic_imbalance_le (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∃ σ : P n, (imbalance (cyclicSquare σ) : ℝ) ≤
      (1 / (3 * Real.sqrt 10)) * (n : ℝ) * (n - 1) *
        Real.sqrt ((n : ℝ) * (n + 1) * (n - 2)) := by
  obtain ⟨σ, hq⟩ := exists_cyclic_imbalance_sq_le n hn
  refine ⟨σ, ?_⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 90 * (imbalance (cyclicSquare σ) : ℝ)^2 ≤ (n : ℝ)^3 * (n-1)^2 * (n+1) * (n-2) := by
    exact_mod_cast hq
  have hs₀ : (Real.sqrt 10)^2 = 10 := Real.sq_sqrt (by norm_num)
  have hs₁ : (Real.sqrt ((n : ℝ)*(n+1)*(n-2)))^2 = (n : ℝ)*(n+1)*(n-2) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  apply le_of_sq_le_sq _ (by
    have h₁ : (0 : ℝ) ≤ n-1 := by linarith
    positivity)
  rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, hs₀, hs₁]
  norm_num
  linarith

theorem exists_latin_imbalance_le_pow_seven_halves (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (imbalance L : ℝ) ≤ (1 / (3 * Real.sqrt 10)) * (n : ℝ) * (n - 1) *
        Real.sqrt ((n : ℝ) * (n + 1) * (n - 2)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_cyclic_imbalance_le n hn
  exact ⟨cyclicSquare σ, cyclicSquare_isLatin σ, hσ⟩

theorem exists_latin_imbalance_zero_one :
    ∃ L : Fin 1 → Fin 1 → Fin 1, IsLatin L ∧ imbalance L = 0 := by
  refine ⟨cyclicSquare (Equiv.refl _), cyclicSquare_isLatin _, ?_⟩
  simp [imbalance]

theorem exists_latin_imbalance_sq_le_mod_three (n : ℕ) (hn : n % 3 = 1) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      90 * (imbalance L : ℚ)^2 ≤ (n : ℚ)^3 * (n-1)^2 * (n+1) * (n-2) := by
  by_cases h : 4 ≤ n
  · exact exists_latin_imbalance_sq_le n h
  · have e : n = 1 := by omega
    subst n
    obtain ⟨L, hL, hI⟩ := exists_latin_imbalance_zero_one
    exact ⟨L, hL, by norm_num [hI]⟩

theorem exists_latin_imbalance_le_pow_seven_halves_mod_three (n : ℕ) (hn : n % 3 = 1) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (imbalance L : ℝ) ≤ (1 / (3 * Real.sqrt 10)) * (n : ℝ) * (n - 1) *
        Real.sqrt ((n : ℝ) * (n + 1) * (n - 2)) := by
  by_cases h : 4 ≤ n
  · exact exists_latin_imbalance_le_pow_seven_halves n h
  · have e : n = 1 := by omega
    subst n
    obtain ⟨L, hL, hI⟩ := exists_latin_imbalance_zero_one
    exact ⟨L, hL, by norm_num [hI]⟩

