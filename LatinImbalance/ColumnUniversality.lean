import LatinImbalance.Defs
import Mathlib

/-!
# Exact moments for uniform column permutations of an arbitrary Latin square

The label-sum and permutation-averaging proofs are adapted from Track 8's
`CyclicSecondMoment.lean`.
-/

open Finset
open OMA.S_aist_latin_square_imbalance_1_mod_3 (IsLatin rowDist imbalance)

section
def labelDist {n : ℕ} (a b : Fin n) : ℚ := |(a.val : ℚ) - b.val|

private theorem w_symm {n : ℕ} (a b : Fin n) : labelDist a b = labelDist b a := abs_sub_comm _ _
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


variable {n : ℕ} {L : Fin n → Fin n → Fin n} {r₁ r₂ : Fin n}

/-- Move the entry in column `c` to column `σ c`. -/
def colPerm (σ : Equiv.Perm (Fin n)) (L : Fin n → Fin n → Fin n) (r c : Fin n) :
    Fin n := L r (σ.symm c)

theorem colPerm_isLatin (σ : Equiv.Perm (Fin n)) (hL : IsLatin L) :
    IsLatin (colPerm σ L) :=
  ⟨fun r => (hL.1 r).comp σ.symm.bijective, fun c => hL.2 (σ.symm c)⟩

/-- The column occupied by a symbol in a specified row. -/
noncomputable def pos (hL : IsLatin L) (r s : Fin n) : Fin n :=
  (Equiv.ofBijective (L r) (hL.1 r)).symm s

theorem colPerm_pos (σ : Equiv.Perm (Fin n)) (hL : IsLatin L) (r c : Fin n) :
    pos (colPerm_isLatin σ hL) r (L r c) = σ c := by
  let e := Equiv.ofBijective (colPerm σ L r) ((colPerm_isLatin σ hL).1 r)
  change e.symm (L r c) = σ c
  apply e.injective
  simp [e, colPerm]

/-- Match each column in the first row to the column with the same symbol in the second. -/
noncomputable def inducedPerm (hL : IsLatin L) (r₁ r₂ : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (L r₁) (hL.1 r₁)).trans (Equiv.ofBijective (L r₂) (hL.1 r₂)).symm

theorem inducedPerm_apply (hL : IsLatin L) (r₁ r₂ c : Fin n) :
    L r₂ (inducedPerm hL r₁ r₂ c) = L r₁ c :=
  (Equiv.ofBijective (L r₂) (hL.1 r₂)).apply_symm_apply (L r₁ c)

theorem inducedPerm_derangement (hL : IsLatin L) (hr : r₁ ≠ r₂) (c : Fin n) :
    inducedPerm hL r₁ r₂ c ≠ c := by
  intro h
  have he := inducedPerm_apply hL r₁ r₂ c
  rw [h] at he
  exact hr ((hL.2 c).1 he.symm)

theorem colPerm_rowDist_eq (σ : Equiv.Perm (Fin n)) (hL : IsLatin L) (r₁ r₂ : Fin n) :
    rowDist (colPerm σ L) r₁ r₂ =
      ∑ c : Fin n, |(σ c : ℤ) - (σ (inducedPerm hL r₁ r₂ c) : ℤ)| := by
  classical
  unfold rowDist
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro c _
  have h (d : Fin n) : colPerm σ L r₁ (σ c) = colPerm σ L r₂ d ↔
      d = σ (inducedPerm hL r₁ r₂ c) := by
    rw [colPerm, colPerm, σ.symm_apply_apply, ← inducedPerm_apply hL r₁ r₂ c]
    exact ⟨fun he => σ.symm.injective (((hL.1 r₂).1 he).symm.trans
      (σ.symm_apply_apply _).symm), fun he => by rw [he, σ.symm_apply_apply]⟩
  simp [h]

private theorem cast_colPerm_rowDist (σ : Equiv.Perm (Fin n)) (hL : IsLatin L)
    (r₁ r₂ : Fin n) :
    (rowDist (colPerm σ L) r₁ r₂ : ℚ) =
      ∑ c, labelDist (σ c) (σ (inducedPerm hL r₁ r₂ c)) := by
  simp [colPerm_rowDist_eq σ hL, labelDist]

theorem colPerm_mean_rowDist (hn : 2 ≤ n) (hL : IsLatin L) (hr : r₁ ≠ r₂) :
    (∑ σ : Equiv.Perm (Fin n), (rowDist (colPerm σ L) r₁ r₂ : ℚ)) =
      (n.factorial : ℚ) * ((n : ℚ) * (n + 1) / 3) := by
  simp_rw [cast_colPerm_rowDist _ hL r₁ r₂]
  rw [Finset.sum_comm]
  have hv (c : Fin n) := S₁_value hn (inducedPerm_derangement hL hr c).symm
  unfold S₁ at hv
  simp_rw [hv]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Count the vertices belonging to two-cycles. Each two-cycle contributes two vertices. -/
def twoCycleVertices (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun c => π (π c) = c)).card

private theorem twoCycleVertices_le (π : Equiv.Perm (Fin n)) : twoCycleVertices π ≤ n := by
  simpa [twoCycleVertices] using card_filter_le (s := (univ : Finset (Fin n)))
    (p := fun c => π (π c) = c)

private def edgeSquare (n : ℕ) : ℚ := (n.factorial : ℚ) * n * (n + 1) / 6
private def edgeAdjacent (n : ℕ) : ℚ := (n.factorial : ℚ) * (n + 1) * (7*n+4) / 60
private def edgeDisjoint (n : ℕ) : ℚ := (n.factorial : ℚ) * (n+1) * (5*n+4) / 45

private theorem edge_row_sum (hn : 4 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ c, π c ≠ c) (x : Fin n) :
    (∑ y, S₄ x (π x) y (π y)) =
      edgeSquare n + 2 * edgeAdjacent n + (n - 3 : ℚ) * edgeDisjoint n +
        if π (π x) = x then edgeSquare n - 2 * edgeAdjacent n + edgeDisjoint n else 0 := by
  have hp : x ≠ π x := (hπ x).symm
  have hm : x ≠ π.symm x := by
    intro h
    exact hπ x (by simpa using congrArg π h)
  have hdiag : S₄ x (π x) x (π x) = edgeSquare n := by
    simpa [S₄, S₂, pow_two, edgeSquare] using S₂_value (by omega) hp
  have hdisj (y : Fin n) (hx : x ≠ y) (hy : π x ≠ y) (hz : π.symm x ≠ y) :
      S₄ x (π x) y (π y) = edgeDisjoint n := by
    apply S₄_value hn hp hx _ hy _ (hπ y).symm
    · intro h
      exact hz (by simpa using congrArg π.symm h)
    · exact fun he => hx (π.injective he)
  have he₁ : π x ∈ univ.erase x := mem_erase.mpr ⟨hp.symm, mem_univ _⟩
  rw [erase_decompose univ x (mem_univ x), erase_decompose _ (π x) he₁, hdiag]
  by_cases h : π (π x) = x
  · have hs : π x = π.symm x := by
      apply π.injective
      simpa using h
    rw [if_pos h, h, S₄_symm x (π x) (π x) x, hdiag]
    rw [sum_congr rfl (fun y hy =>
      hdisj y (mem_erase.mp (mem_erase.mp hy).2).1.symm
        (mem_erase.mp hy).1.symm (hs ▸ (mem_erase.mp hy).1.symm))]
    simp only [sum_const, nsmul_eq_mul, erase_card₂ hp]
    ring
  · have hpm : π x ≠ π.symm x := fun he => h (by simpa using congrArg π he)
    have he₂ : π.symm x ∈ (univ.erase x).erase (π x) :=
      mem_erase.mpr ⟨hpm.symm, mem_erase.mpr ⟨hm.symm, mem_univ _⟩⟩
    have hpos : S₄ x (π x) (π x) (π (π x)) = edgeAdjacent n := by
      have he : S₄ x (π x) (π x) (π (π x)) = S₃ (π x) x (π (π x)) := by
        unfold S₄ S₃
        exact sum_congr rfl (fun σ _ => by rw [w_symm (σ x) (σ (π x))])
      rw [he]
      exact S₃_value (by omega) hp.symm (hπ (π x)).symm (Ne.symm h)
    have hneg : S₄ x (π x) (π.symm x) (π (π.symm x)) = edgeAdjacent n := by
      rw [π.apply_symm_apply, S₄_symm]
      exact S₃_value (by omega) hp hm hpm
    rw [if_neg h, erase_decompose _ (π.symm x) he₂, hpos, hneg]
    rw [sum_congr rfl (fun y hy =>
      hdisj y (mem_erase.mp (mem_erase.mp (mem_erase.mp hy).2).2).1.symm
        (mem_erase.mp (mem_erase.mp hy).2).1.symm (mem_erase.mp hy).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card₃ hp hm hpm]
    ring

private theorem colPerm_second_moment (hn : 4 ≤ n) (hL : IsLatin L) (hr : r₁ ≠ r₂) :
    (∑ σ : P n, (rowDist (colPerm σ L) r₁ r₂ : ℚ)^2) =
      (n : ℚ) * (edgeSquare n + 2 * edgeAdjacent n + (n - 3 : ℚ) * edgeDisjoint n) +
        (twoCycleVertices (inducedPerm hL r₁ r₂) : ℚ) *
          (edgeSquare n - 2 * edgeAdjacent n + edgeDisjoint n) := by
  simp_rw [cast_colPerm_rowDist _ hL r₁ r₂, pow_two, sum_mul, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (P n))) (t := (univ : Finset (Fin n)))]
  have hv (x : Fin n) := edge_row_sum hn _ (inducedPerm_derangement hL hr) x
  unfold S₄ at hv
  simp_rw [hv]
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, twoCycleVertices]

/-- The common expected distance between distinct rows under column randomization. -/
def colPermMean (n : ℕ) : ℚ := n * (n + 1) / 3

theorem colPerm_variance_universality (hn : 4 ≤ n) (hL : IsLatin L) (hr : r₁ ≠ r₂) :
    (∑ σ : Equiv.Perm (Fin n), ((rowDist (colPerm σ L) r₁ r₂ : ℚ) - colPermMean n)^2) =
      (n.factorial : ℚ) * ((2 / 45 : ℚ) * (n + 1) *
        ((n : ℚ) * (n - 3) + (twoCycleVertices (inducedPerm hL r₁ r₂) : ℚ) * (n - 1))) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [colPerm_second_moment hn hL hr, colPerm_mean_rowDist (by omega) hL hr]
  unfold colPermMean edgeSquare edgeAdjacent edgeDisjoint
  ring

theorem colPerm_variance_bounds (hn : 4 ≤ n) (hL : IsLatin L) (hr : r₁ ≠ r₂) :
    let V := (1 / (n.factorial : ℚ)) *
      ∑ σ : Equiv.Perm (Fin n), ((rowDist (colPerm σ L) r₁ r₂ : ℚ) - colPermMean n)^2
    (2 / 45 : ℚ) * (n + 1) * n * (n - 3) ≤ V ∧
      V ≤ (2 / 45 : ℚ) * (n + 1) * n * (2 * n - 4) := by
  dsimp only
  rw [colPerm_variance_universality hn hL hr, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero n)), one_mul]
  have hkn : (twoCycleVertices (inducedPerm hL r₁ r₂) : ℚ) ≤ n := by
    exact_mod_cast twoCycleVertices_le (inducedPerm hL r₁ r₂)
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℚ) ≤ n - 1 := by linarith
  have h₂ : (0 : ℚ) ≤ 2 / 45 * (n + 1) := by positivity
  constructor
  · calc
      _ = (2 / 45 : ℚ) * (n + 1) * ((n : ℚ) * (n - 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) h₂
  · calc
      _ ≤ (2 / 45 : ℚ) * (n + 1) * ((n : ℚ) * (n - 3) + n * (n - 1)) :=
        by
          apply mul_le_mul_of_nonneg_left _ h₂
          exact add_le_add_right (mul_le_mul_of_nonneg_right hkn h₁) _
      _ = _ := by ring

/-- The row pairs contributing to the imbalance. -/
def rowPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (univ ×ˢ univ).filter (fun p => p.1 < p.2)

private theorem rowPairs_card (hn : 2 ≤ n) :
    ((rowPairs n).card : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  have hc : (rowPairs n).card = n.choose 2 := by
    simpa [rowPairs] using card_product_filter_lt (s := (univ : Finset (Fin n)))
  have he := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) hn
  have hf : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h₁ : n - 2 + 1 = n - 1 := by omega
    have h₂ : n - 1 + 1 = n := by omega
    have ha := Nat.factorial_succ (n - 2)
    have hb := Nat.factorial_succ (n - 1)
    rw [h₁] at ha
    rw [h₂] at hb
    rw [hb, ha, Nat.mul_assoc]
  rw [hf, Nat.mul_right_cancel_iff (Nat.factorial_pos _)] at he
  have hq := congrArg (fun a : ℕ => (a : ℚ)) he
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hq
  rw [hc]
  norm_num [Nat.factorial] at hq
  linarith

private theorem imbalance_eq_sum (K : Fin n → Fin n → Fin n) :
    imbalance K = ∑ p ∈ rowPairs n, |(rowDist K p.1 p.2 : ℚ) - colPermMean n| := by
  unfold imbalance rowPairs
  rw [sum_filter, sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : a < b
  · rw [if_pos h, if_pos h]
    push_cast
    rw [show (3 * (rowDist K a b : ℚ) - n * (n + 1)) =
      3 * ((rowDist K a b : ℚ) - colPermMean n) by unfold colPermMean; ring, abs_mul]
    norm_num
    ring
  · simp [h]

/-- Total two-cycle vertex count over the strictly ordered row pairs. -/
noncomputable def totalTwoCycleVertices (hL : IsLatin L) : ℕ :=
  ∑ p ∈ rowPairs n, twoCycleVertices (inducedPerm hL p.1 p.2)

theorem colPerm_exists_imbalance_sq_le_twoCycles (hn : 4 ≤ n) (hL : IsLatin L) :
    ∃ σ : Equiv.Perm (Fin n), (imbalance (colPerm σ L))^2 ≤
      ((2 / 45 : ℚ) * (n + 1)) * ((n : ℚ) * (n - 1) / 2) *
        (((n : ℚ) * (n - 1) / 2) * n * (n - 3) +
          (totalTwoCycleVertices hL : ℚ) * (n - 1)) := by
  let s := rowPairs n
  let F (σ : P n) (p : Fin n × Fin n) := (rowDist (colPerm σ L) p.1 p.2 : ℚ) - colPermMean n
  let V (σ : P n) := ∑ p ∈ s, (F σ p)^2
  let B : ℚ := (2 / 45 : ℚ) * (n + 1) *
    ((s.card : ℚ) * n * (n - 3) + (totalTwoCycleVertices hL : ℚ) * (n - 1))
  have hsum : (∑ σ : P n, V σ) = ∑ _σ : P n, B := by
    unfold V
    rw [sum_comm]
    have hv (p : Fin n × Fin n) (hp : p ∈ s) :
        (∑ σ : P n, F σ p ^ 2) =
          (n.factorial : ℚ) * ((2 / 45 : ℚ) * (n + 1) *
            ((n : ℚ) * (n - 3) + (twoCycleVertices (inducedPerm hL p.1 p.2) : ℚ) * (n - 1))) :=
      colPerm_variance_universality hn hL (ne_of_lt (mem_filter.mp hp).2)
    rw [sum_congr rfl hv]
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul,
      Fintype.card_fin, ← sum_mul]
    unfold B totalTwoCycleVertices s
    push_cast
    ring
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le ⟨Equiv.refl _, mem_univ _⟩ hsum.le
  refine ⟨σ, ?_⟩
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) (fun p => |F σ p|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hc
  rw [imbalance_eq_sum]
  change (∑ p ∈ s, |F σ p|)^2 ≤ _
  calc
    _ ≤ (s.card : ℚ) * V σ := hc
    _ ≤ (s.card : ℚ) * B := mul_le_mul_of_nonneg_left hσ (by positivity)
    _ = _ := by unfold B s; rw [rowPairs_card (by omega)]; ring

theorem colPerm_exists_imbalance_sq_le (hn : 4 ≤ n) (hL : IsLatin L) :
    ∃ σ : Equiv.Perm (Fin n), 45 * (imbalance (colPerm σ L))^2 ≤
      (n : ℚ)^3 * (n - 1)^2 * (n + 1) * (n - 2) := by
  obtain ⟨σ, hσ⟩ := colPerm_exists_imbalance_sq_le_twoCycles hn hL
  refine ⟨σ, ?_⟩
  have hK : (totalTwoCycleVertices hL : ℚ) ≤ ((n : ℚ) * (n - 1) / 2) * n := by
    rw [← rowPairs_card (by omega : 2 ≤ n)]
    unfold totalTwoCycleVertices
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p _ => by exact_mod_cast twoCycleVertices_le (inducedPerm hL p.1 p.2))
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℚ) ≤ n - 1 := by linarith
  let m : ℚ := (n : ℚ) * (n - 1) / 2
  calc
    _ ≤ 45 * (((2 / 45 : ℚ) * (n + 1)) * m *
        (m * n * (n - 3) + (totalTwoCycleVertices hL : ℚ) * (n - 1))) :=
      mul_le_mul_of_nonneg_left hσ (by norm_num)
    _ ≤ 45 * (((2 / 45 : ℚ) * (n + 1)) * m *
        (m * n * (n - 3) + (m * n) * (n - 1))) := by
      gcongr
    _ = _ := by unfold m; ring

theorem colPerm_exists_imbalance_sq_le_of_no_twoCycles (hn : 4 ≤ n) (hL : IsLatin L)
    (h : ∀ a b, a < b → twoCycleVertices (inducedPerm hL a b) = 0) :
    ∃ σ : Equiv.Perm (Fin n), 90 * (imbalance (colPerm σ L))^2 ≤
      (n : ℚ)^3 * (n - 1)^2 * (n + 1) * (n - 3) := by
  have hK : totalTwoCycleVertices hL = 0 :=
    sum_eq_zero (fun p hp => h p.1 p.2 (mem_filter.mp hp).2)
  obtain ⟨σ, hσ⟩ := colPerm_exists_imbalance_sq_le_twoCycles hn hL
  rw [hK] at hσ
  refine ⟨σ, (mul_le_mul_of_nonneg_left hσ (show (0 : ℚ) ≤ 90 by norm_num)).trans_eq ?_⟩
  push_cast
  ring


end
