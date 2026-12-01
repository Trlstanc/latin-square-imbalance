import LatinImbalance.Defs
import Mathlib

/-! # Two-band drift and autocorrelation

The label averages are adapted from Track 20. The drift and half-shift
identities generalize the calculations in Track 16, §§1.1 and 1.5.
-/

set_option warningAsError true

open Finset
open scoped BigOperators

noncomputable section

private def labelDist {n : ℕ} (a b : Fin n) : ℚ := |(a.val : ℚ) - b.val|

@[simp] private theorem w_self {n : ℕ} (a : Fin n) : labelDist a a = 0 := by simp [labelDist]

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

private theorem cyclic_label_pair_sum (n : ℕ) :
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
private theorem inj₂ {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem S₁_const {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    S₁ a b = S₁ c d :=
  perm_invariant _ _ (inj₂ hab) (inj₂ hcd) (fun v => labelDist (v 0) (v 1))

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

private theorem expect_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℚ) : (𝔼 x, f (e x)) = 𝔼 y, f y :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

private theorem eval_expect {b : ℕ} (i : Fin b) (f : Fin b → ℚ) :
    (𝔼 σ : P b, f (σ i)) = 𝔼 j : Fin b, f j := by
  have : Nonempty (Fin b) := ⟨i⟩
  have h (j : Fin b) : (𝔼 σ : P b, f (σ j)) = 𝔼 σ : P b, f (σ i) := by
    let e : P b ≃ P b :=
      ⟨fun σ => (Equiv.swap j i).trans σ, fun σ => (Equiv.swap j i).trans σ,
        fun σ => by ext x; simp, fun σ => by ext x; simp⟩
    rw [← expect_reindex e (fun σ => f (σ j))]
    simp [e]
  calc
    (𝔼 σ : P b, f (σ i)) = 𝔼 j : Fin b, 𝔼 σ : P b, f (σ j) := by
      simp_rw [h, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      simp_rw [expect_reindex, Fintype.expect_const]

private theorem offdiag_expect {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j)
    (f : Fin b → Fin b → ℚ) (hf : ∀ x, f x x = 0) :
    (𝔼 σ : P b, f (σ i) (σ j)) = (∑ x, ∑ y, f x y) / ((b : ℚ) * (b-1)) := by
  have hs := perm_sum_pair f hf i j (fun x y hxy =>
    perm_invariant ![x,y] ![i,j] (inj₂ hxy) (inj₂ hij) (fun v => f (v 0) (v 1)))
  rw [← Fintype.card_mul_expect (fun σ : P b => f (σ i) (σ j)), Fintype.card_perm,
    Fintype.card_fin] at hs
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).2
  apply mul_left_cancel₀ (show (b.factorial : ℚ) ≠ 0 by positivity)
  linear_combination hs

private theorem expected_labelDist {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j) :
    (𝔼 σ : P b, labelDist (σ i) (σ j)) = (b + 1 : ℚ) / 3 := by
  rw [offdiag_expect hb hij labelDist w_self, cyclic_label_pair_sum]
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  field_simp [show (b : ℚ) ≠ 0 by linarith, show (b : ℚ) - 1 ≠ 0 by linarith]
  ring

private theorem prod_expect {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.expect_product]
  simp

private def centered {b : ℕ} (i : Fin b) : ℚ := i.val - (b - 1 : ℚ) / 2

private theorem offset_sum (b : ℕ) :
    (∑ i : Fin b, (i.val : ℚ)) = (b : ℚ) * (b - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ))]
  induction b with
  | zero => norm_num
  | succ b ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem centered_sum (b : ℕ) : ∑ i : Fin b, centered i = 0 := by
  simp only [centered, sum_sub_distrib, offset_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem expect_fin {b : ℕ} (f : Fin b → ℚ) :
    (𝔼 i, f i) = (∑ i, f i) / b := by
  by_cases hb : b = 0
  · subst b
    simp
  · have h := Fintype.card_mul_expect f
    rw [Fintype.card_fin] at h
    apply (eq_div_iff (by exact_mod_cast hb)).2
    linear_combination h

private theorem centered_eval {b : ℕ} (i : Fin b) :
    (𝔼 σ : P b, centered (σ i)) = 0 := by
  rw [eval_expect, expect_fin, centered_sum, zero_div]

private theorem expect_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℚ) :
    (𝔼 τ : α × β, f τ.1) = 𝔼 a, f a := by
  rw [prod_expect]
  simp

private theorem expect_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℚ) :
    (𝔼 τ : α × β, f τ.2) = 𝔼 b, f b := by
  rw [prod_expect]
  simp

private def crossLabel {l r : ℕ} (i : Fin l) (j : Fin r) : ℚ :=
  ((l : ℚ)+r)/2 + centered j - centered i

private def bandWeight {l r : ℕ} (τ : P l × P r) : Sum (Fin l) (Fin r) → Sum (Fin l) (Fin r) → ℚ
  | .inl i, .inl j => labelDist (τ.1 i) (τ.1 j)
  | .inr i, .inr j => labelDist (τ.2 i) (τ.2 j)
  | .inl i, .inr j => crossLabel (τ.1 i) (τ.2 j)
  | .inr j, .inl i => crossLabel (τ.1 i) (τ.2 j)

private def sumBand {l r : ℕ} : Sum (Fin l) (Fin r) → Bool
  | .inl _ => true
  | .inr _ => false

private theorem expect_crossLabel {l r : ℕ} (i : Fin l) (j : Fin r) :
    (𝔼 τ : P l × P r, crossLabel (τ.1 i) (τ.2 j)) = ((l : ℚ)+r)/2 := by
  simp only [crossLabel, expect_sub_distrib, expect_add_distrib, Fintype.expect_const]
  rw [expect_fst (β := P r) (fun σ : P l => centered (σ i)),
    expect_snd (α := P l) (fun σ : P r => centered (σ j)), centered_eval, centered_eval]
  ring


section Group

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
local notation "n" => Fintype.card G

def corr (v : G → ℤ) (t : G) : ℤ := ∑ x, v x * v (x + t)

def sumV (v : G → ℤ) : ℤ := ∑ x, v x

omit [DecidableEq G] in
private theorem sum_shift {R : Type*} [AddCommMonoid R] (t : G) (f : G → R) :
    ∑ x, f (x + t) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight t) f

omit [DecidableEq G] in
theorem corr_zero (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    corr v 0 = (n : ℤ) := by
  have h (x : G) : v x * v x = 1 := by rcases hv x with h | h <;> simp [h]
  simp [corr, h]

theorem sum_corr_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    ∑ t ∈ univ.erase (0 : G), corr v t = sumV v ^ 2 - (n : ℤ) := by
  have hall : ∑ t, corr v t = sumV v ^ 2 := by
    unfold corr sumV
    rw [sum_comm]
    simp_rw [← mul_sum]
    have h (x : G) : (∑ t : G, v (x + t)) = sumV v := by
      simpa only [sumV, add_comm x] using sum_shift x v
    change (∑ x : G, v x * (∑ t : G, v (x + t))) = _
    simp_rw [h]
    rw [← sum_mul, pow_two]
    rfl
  linarith [sum_erase_add univ (corr v) (mem_univ 0), corr_zero v hv]

theorem sum_corr_ge (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    -(n : ℤ) ≤ ∑ t ∈ univ.erase (0 : G), corr v t := by
  rw [sum_corr_eq v hv]
  linarith [sq_nonneg (sumV v)]

omit [DecidableEq G] in
private theorem sum_corr_double_nonneg (v : G → ℤ) : 0 ≤ ∑ t, corr v (t + t) := by
  let f (x : G) := ∑ t : G, v (x + (t + t))
  have hf (x s : G) : f (x + (s + s)) = f x := by
    simpa only [f, add_add_add_comm, add_assoc, add_comm s] using
      (sum_shift s (fun t : G => v (x + (t + t))))
  have htotal : ∑ t, corr v (t + t) = ∑ x, v x * f x := by
    unfold corr
    rw [sum_comm]
    simp_rw [f, mul_sum]
  have hsquare : (∑ x, f x ^ 2) = (n : ℤ) * (∑ x, v x * f x) := by
    calc
      _ = ∑ x, ∑ t : G, v (x + (t + t)) * f x := by
        simp_rw [← sum_mul, pow_two]
        rfl
      _ = ∑ t : G, ∑ x, v (x + (t + t)) * f (x + (t + t)) := by
        rw [sum_comm]
        simp_rw [hf]
      _ = _ := by
        simp_rw [sum_shift (f := fun x => v x * f x), sum_const, card_univ, nsmul_eq_mul]
  rw [htotal]
  apply nonneg_of_mul_nonneg_left _ (show (0 : ℤ) < n by exact_mod_cast Fintype.card_pos)
  rw [mul_comm, ← hsquare]
  exact sum_nonneg fun x _ => sq_nonneg (f x)

theorem sum_corr_two_ge (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    -(n : ℤ) ≤ ∑ t ∈ univ.erase (0 : G), corr v (t + t) := by
  have h := sum_erase_add univ (fun t : G => corr v (t + t)) (mem_univ 0)
  simp only [zero_add, corr_zero v hv] at h
  linarith [sum_corr_double_nonneg v]

def low (v : G → ℤ) (x : G) : Prop := v x = 1

def high (v : G → ℤ) (x : G) : Prop := v x = -1

instance (v : G → ℤ) : DecidablePred (low v) := fun x => inferInstanceAs (Decidable (v x = 1))

instance (v : G → ℤ) : DecidablePred (high v) := fun x => inferInstanceAs (Decidable (v x = -1))

private def highEquiv (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    {x // ¬ low v x} ≃ {x // high v x} :=
  Equiv.subtypeEquivRight fun x => by
    unfold low high
    rcases hv x with h | h <;> simp [h]

abbrev loSize (v : G → ℤ) := Fintype.card {x // low v x}
abbrev hiSize (v : G → ℤ) := Fintype.card {x // high v x}

private def bandSplit (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    {x // low v x} ⊕ {x // high v x} ≃ G :=
  (Equiv.sumCongr (Equiv.refl _) (highEquiv v hv).symm).trans (Equiv.sumCompl (low v))

omit [AddCommGroup G] [DecidableEq G] in
theorem bandSizes (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    loSize v + hiSize v = n := by
  simpa using Fintype.card_congr (bandSplit v hv)

omit [AddCommGroup G] [DecidableEq G] in
theorem sumV_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    sumV v = (loSize v : ℤ) - hiSize v := by
  unfold sumV
  rw [← Equiv.sum_comp (bandSplit v hv), Fintype.sum_sum_type]
  have hlo (x : {x // low v x}) : v (bandSplit v hv (.inl x)) = 1 := x.2
  have hhi (x : {x // high v x}) : v (bandSplit v hv (.inr x)) = -1 := x.2
  simp [hlo, hhi, sub_eq_add_neg]

private def band (v : G → ℤ) (x : G) : Bool := decide (low v x)

private def pairCount (v : G → ℤ) (t : G) (a b : Bool) : ℕ :=
  (univ.filter fun x => band v x = a ∧ band v (x + t) = b).card

abbrev N_LL (v : G → ℤ) (t : G) := pairCount v t true true
abbrev N_HH (v : G → ℤ) (t : G) := pairCount v t false false
abbrev N_LH (v : G → ℤ) (t : G) := pairCount v t true false
abbrev N_HL (v : G → ℤ) (t : G) := pairCount v t false true

private def sign (a : Bool) : ℤ := if a then 1 else -1

omit [DecidableEq G] in
private theorem four_pairCount (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (t : G) (a b : Bool) :
    4 * (pairCount v t a b : ℤ) =
      (n : ℤ) + (sign a + sign b) * sumV v + sign a * sign b * corr v t := by
  have h (x : G) :
      (if band v x = a ∧ band v (x + t) = b then (4 : ℤ) else 0) =
        (1 + sign a * v x) * (1 + sign b * v (x + t)) := by
    rcases hv x with hx | hx <;> rcases hv (x + t) with hy | hy <;>
      cases a <;> cases b <;> norm_num [band, low, sign, hx, hy]
  calc
    _ = ∑ x, if band v x = a ∧ band v (x + t) = b then (4 : ℤ) else 0 := by
      rw [← sum_filter]
      simp [pairCount, mul_comm]
    _ = ∑ x, (1 + sign a * v x + sign b * v (x + t) +
        (sign a * sign b) * (v x * v (x + t))) := by
      simp_rw [h]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_shift]
      simp [sumV, corr, add_mul, add_assoc]

omit [DecidableEq G] in
theorem twoBand_pairCounts_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G) :
    4 * (N_LL v t : ℤ) = (n : ℤ) + 2 * sumV v + corr v t ∧
    4 * (N_HH v t : ℤ) = (n : ℤ) - 2 * sumV v + corr v t ∧
    4 * (N_LH v t : ℤ) = (n : ℤ) - corr v t ∧
    4 * (N_HL v t : ℤ) = (n : ℤ) - corr v t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sign] using four_pairCount v hv t true true
  · have h := four_pairCount v hv t false false
    norm_num [sign] at h
    linear_combination h
  · simpa [sign, sub_eq_add_neg] using four_pairCount v hv t true false
  · simpa [sign, sub_eq_add_neg] using four_pairCount v hv t false true

abbrev ens (v : G → ℤ) := P (loSize v) × P (hiSize v)

private def bandBase (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) :
    G ≃ Fin (loSize v) ⊕ Fin (hiSize v) :=
  (bandSplit v hv).symm.trans ((Fintype.equivFin _).sumCongr (Fintype.equivFin _))

def sigmaOf (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) (τ : ens v) : G ≃ Fin n :=
  (bandBase v hv).trans ((τ.1.sumCongr τ.2).trans (finSumFinEquiv.trans (finCongr (bandSizes v hv))))

def D {m : ℕ} (σ : G ≃ Fin m) (t : G) : ℤ :=
  ∑ x, |(σ x : ℤ) - (σ (x + t) : ℤ)|

def meanD (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G) : ℚ :=
  𝔼 τ : ens v, (D (sigmaOf v hv τ) t : ℚ)

omit [AddCommGroup G] [DecidableEq G] in
private theorem bandBase_band (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) (x : G) :
    sumBand (bandBase v hv x) = band v x := by
  by_cases h : low v x
  · simp [bandBase, bandSplit, Equiv.sumCompl_symm_apply_of_pos h, sumBand, band, h]
  · simp [bandBase, bandSplit, Equiv.sumCompl_symm_apply_of_neg h, sumBand, band, h]

private def weight {v : G → ℤ} (hv : ∀ x, v x = 1 ∨ v x = -1)
    (τ : ens v) (x y : G) : ℚ :=
  |(sigmaOf v hv τ x : ℚ) - (sigmaOf v hv τ y : ℚ)|

omit [AddCommGroup G] [DecidableEq G] in
private theorem weight_eq_bandWeight {v : G → ℤ} (hv : ∀ x, v x = 1 ∨ v x = -1)
    (τ : ens v) (x y : G) :
    weight hv τ x y = bandWeight τ (bandBase v hv x) (bandBase v hv y) := by
  have hcross (i : Fin (loSize v)) (j : Fin (hiSize v)) :
      |(i.val : ℚ) - ((loSize v : ℚ) + j.val)| = crossLabel i j := by
    have hi : (i.val : ℚ) < loSize v := by exact_mod_cast i.isLt
    rw [abs_of_nonpos (by have : (0 : ℚ) ≤ j.val := by positivity
                          linarith)]
    unfold crossLabel centered
    ring
  unfold weight sigmaOf
  simp only [Equiv.trans_apply]
  rcases bandBase v hv x with i | i <;> rcases bandBase v hv y with j | j
  · rfl
  · simpa [bandWeight] using hcross (τ.1 i) (τ.2 j)
  · rw [abs_sub_comm]
    simpa [bandWeight] using hcross (τ.1 j) (τ.2 i)
  · simp [bandWeight, labelDist]

private def pairMean (l r : ℚ) : Bool → Bool → ℚ
  | true, true => (l + 1) / 3
  | false, false => (r + 1) / 3
  | true, false | false, true => (l + r) / 2

private theorem bandWeight_mean {l r : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r)
    {a b : Fin l ⊕ Fin r} (hab : a ≠ b) :
    (𝔼 τ : P l × P r, bandWeight τ a b) = pairMean l r (sumBand a) (sumBand b) := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      exact (expect_fst (β := P r) _).trans
        (expected_labelDist hl (fun h => hab (congrArg Sum.inl h)))
    | inr j => exact expect_crossLabel i j
  | inr i =>
    cases b with
    | inl j => exact expect_crossLabel j i
    | inr j =>
      exact (expect_snd (α := P l) _).trans
        (expected_labelDist hr (fun h => hab (congrArg Sum.inr h)))

omit [DecidableEq G] in
private theorem sum_pair_bands (v : G → ℤ) (t : G) (f : Bool → Bool → ℚ) :
    (∑ x, f (band v x) (band v (x + t))) =
      ∑ a : Bool, ∑ b : Bool, (pairCount v t a b : ℚ) * f a b := by
  calc
    _ = ∑ x : G, ∑ a : Bool, ∑ b : Bool,
        if band v x = a ∧ band v (x + t) = b then f a b else 0 := by
      apply sum_congr rfl
      intro x _
      cases band v x <;> cases band v (x + t) <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_filter]
      simp [pairCount]

omit [DecidableEq G] in
theorem twoBand_mean_D (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 2 ≤ loSize v) (hr : 2 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
    meanD v hv t =
      (N_LL v t : ℚ) * (loSize v + 1) / 3 + (N_HH v t : ℚ) * (hiSize v + 1) / 3 +
        ((N_LH v t : ℚ) + N_HL v t) * ((n : ℚ) / 2) := by
  have hcast (τ : ens v) : (D (sigmaOf v hv τ) t : ℚ) = ∑ x, weight hv τ x (x + t) := by
    unfold D weight
    push_cast
    rfl
  have hmean (x : G) : (𝔼 τ : ens v, weight hv τ x (x + t)) =
      pairMean (loSize v) (hiSize v) (band v x) (band v (x + t)) := by
    simp_rw [weight_eq_bandWeight]
    rw [bandWeight_mean hl hr, bandBase_band, bandBase_band]
    exact fun h => ht (by simpa using (bandBase v hv).injective h.symm)
  have hn : (loSize v : ℚ) + hiSize v = n := by exact_mod_cast bandSizes v hv
  simp_rw [meanD, hcast, Finset.expect_sum_comm, hmean]
  rw [sum_pair_bands]
  simp only [Fintype.sum_bool, pairMean, hn, N_LL, N_HH, N_LH, N_HL]
  ring

omit [DecidableEq G] in
theorem twoBand_drift_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 2 ≤ loSize v) (hr : 2 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
    6 * (meanD v hv t - (n : ℚ) * (n + 1) / 3) =
      (sumV v : ℚ)^2 - (n : ℚ) - ((n : ℚ) - 1) * (corr v t : ℚ) := by
  rw [twoBand_mean_D v hv hl hr ht]
  obtain ⟨hll, hhh, hlh, hhl⟩ := twoBand_pairCounts_eq v hv t
  have hll' := congrArg (fun z : ℤ => (z : ℚ)) hll
  have hhh' := congrArg (fun z : ℤ => (z : ℚ)) hhh
  have hlh' := congrArg (fun z : ℤ => (z : ℚ)) hlh
  have hhl' := congrArg (fun z : ℤ => (z : ℚ)) hhl
  push_cast at hll' hhh' hlh' hhl'
  have hn : (loSize v : ℚ) + hiSize v = n := by exact_mod_cast bandSizes v hv
  have hs : (sumV v : ℚ) = (loSize v : ℚ) - hiSize v := by exact_mod_cast sumV_eq v hv
  have hl' : (loSize v : ℚ) = ((n : ℚ) + sumV v) / 2 := by linarith
  have hr' : (hiSize v : ℚ) = ((n : ℚ) - sumV v) / 2 := by linarith
  rw [hl', hr']
  linear_combination (((n : ℚ) + sumV v) / 2 + 1) / 2 * hll' +
    (((n : ℚ) - sumV v) / 2 + 1) / 2 * hhh' + (3 * (n : ℚ) / 4) * (hlh' + hhl')

omit [DecidableEq G] in
theorem twoBand_zero_drift_iff (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 2 ≤ loSize v) (hr : 2 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
    meanD v hv t = (n : ℚ) * (n + 1) / 3 ↔
      ((n : ℤ) - 1) * corr v t = sumV v ^ 2 - (n : ℤ) := by
  have h := twoBand_drift_eq v hv hl hr ht
  constructor
  · intro he
    have hq : ((n : ℚ) - 1) * (corr v t : ℚ) = (sumV v : ℚ)^2 - n := by linarith
    exact_mod_cast hq
  · intro he
    have hq : ((n : ℚ) - 1) * (corr v t : ℚ) = (sumV v : ℚ)^2 - n := by exact_mod_cast he
    linarith

theorem sum_drift_sq_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 2 ≤ loSize v) (hr : 2 ≤ hiSize v) :
    36 * ∑ t ∈ univ.erase (0 : G), (meanD v hv t - (n : ℚ) * (n + 1) / 3)^2 =
      ((n : ℚ) - 1)^2 * ∑ t ∈ univ.erase (0 : G),
        ((corr v t : ℚ) - ((sumV v : ℚ)^2 - n) / (n - 1))^2 := by
  have hn : 4 ≤ n := by have := bandSizes v hv; omega
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℚ) - 1 ≠ 0 := by linarith
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro t ht
  have hd := twoBand_drift_eq v hv hl hr (mem_erase.mp ht).1
  have h : ((n : ℚ) - 1) * ((corr v t : ℚ) - ((sumV v : ℚ)^2 - n) / (n - 1)) =
      -(6 * (meanD v hv t - (n : ℚ) * (n + 1) / 3)) := by
    rw [mul_sub, mul_div_cancel₀ _ hne]
    linarith
  calc
    _ = (-(6 * (meanD v hv t - (n : ℚ) * (n + 1) / 3)))^2 := by ring
    _ = _ := by rw [← h, mul_pow]

theorem sum_drift_sq_eq_zero_iff (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 2 ≤ loSize v) (hr : 2 ≤ hiSize v) :
    (∑ t ∈ univ.erase (0 : G), (meanD v hv t - (n : ℚ) * (n + 1) / 3)^2) = 0 ↔
      ∃ c : ℚ, ∀ t : G, t ≠ 0 → (corr v t : ℚ) = c := by
  have hn : 4 ≤ n := by have := bandSizes v hv; omega
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℚ) - 1 ≠ 0 := by linarith
  let c₀ : ℚ := ((sumV v : ℚ)^2 - n) / (n - 1)
  have hoff :
      (∑ t ∈ univ.erase (0 : G), (corr v t : ℚ)) = (sumV v : ℚ)^2 - n := by
    exact_mod_cast sum_corr_eq v hv
  have hcard : ((univ.erase (0 : G)).card : ℚ) = (n : ℚ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    refine ⟨c₀, fun t ht => ?_⟩
    have hzero := h t (mem_erase.mpr ⟨ht, mem_univ _⟩)
    have hd := twoBand_drift_eq v hv hl hr ht
    rw [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hzero
    apply (eq_div_iff hne).2
    linarith
  · rintro ⟨c, hc⟩ t ht
    have hsum : (∑ t ∈ univ.erase (0 : G), (corr v t : ℚ)) =
        ((n : ℚ) - 1) * c := by
      rw [sum_congr rfl (fun t ht => hc t (mem_erase.mp ht).1), sum_const,
        nsmul_eq_mul, hcard]
    have hd := twoBand_drift_eq v hv hl hr (mem_erase.mp ht).1
    rw [hc t (mem_erase.mp ht).1] at hd
    have hzero : meanD v hv t - (n : ℚ) * (n + 1) / 3 = 0 := by linarith
    simp [hzero]

end Group

theorem halfShift_complement_dist {m : ℕ} [NeZero (2 * m)]
    (σ : ZMod (2 * m) ≃ Fin (2 * m))
    (h : ∀ x, (σ (x + (m : ℕ)) : ℕ) + (σ x : ℕ) = 2 * m - 1) :
    D σ (m : ℕ) = 2 * (m : ℤ)^2 := by
  have hm : 0 < m := by
    have := NeZero.ne (2 * m)
    omega
  have hc (x : ZMod (2 * m)) :
      (σ (x + (m : ℕ)) : ℤ) + (σ x : ℤ) = 2 * (m : ℤ) - 1 := by
    have hx := congrArg (fun z : ℕ => (z : ℤ)) (h x)
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)] at hx
    exact hx
  have hd (x : ZMod (2 * m)) :
      |(σ x : ℤ) - (σ (x + (m : ℕ)) : ℤ)| = |2 * (σ x : ℤ) - (2 * (m : ℤ) - 1)| := by
    congr 1
    linarith [hc x]
  let f (i : Fin (2 * m)) : ℤ := |2 * (i : ℤ) - (2 * (m : ℤ) - 1)|
  unfold D
  simp_rw [hd]
  change (∑ x, f (σ x)) = _
  rw [Equiv.sum_comp σ f]
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, ← sum_add_distrib]
  have hp (i : Fin m) : f (e (.inl i)) + f (e (.inr i)) = 2 * (m : ℤ) := by
    have hi : (i.val : ℤ) < m := by exact_mod_cast i.isLt
    have hi' : (0 : ℤ) ≤ i.val := by positivity
    change |2 * (i.val : ℤ) - (2 * (m : ℤ) - 1)| +
      |2 * ((m + i.val : ℕ) : ℤ) - (2 * (m : ℤ) - 1)| = _
    push_cast
    rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
    ring
  simp_rw [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

