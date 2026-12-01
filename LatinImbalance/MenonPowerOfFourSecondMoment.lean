import LatinImbalance.Defs
import Mathlib

/-! # Exact second moment of the Menon two-band ensemble on `(ZMod 4)^k`

The two-band label averages are adapted from Track 19. The signed product
layer determines all pair counts and the aggregate counts of three-term
progressions. Order-two shifts are treated separately in the edge expansion.
-/
set_option warningAsError true

open Finset
open scoped BigOperators
open OMA.S_aist_latin_square_imbalance_1_mod_3 (IsLatin rowDist imbalance)

namespace MenonPowerOfFourSecondMoment

noncomputable section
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

section Assembly

private def pairMean (l r : ℚ) : Bool → Bool → ℚ
  | true, true => (l+1)/3
  | false, false => (r+1)/3
  | _, _ => (l+r)/2

private def pairSquare (l r : ℚ) : Bool → Bool → ℚ
  | true, true => l*(l+1)/6
  | false, false => r*(r+1)/6
  | _, _ => (l^2+r^2)/3+l*r/2-1/6

private def adjacentMoment (l r : ℚ) : Bool → Bool → Bool → ℚ
  | true, true, true => (l+1)*(7*l+4)/60
  | false, false, false => (r+1)*(7*r+4)/60
  | true, true, false | false, true, true => (l+1)*(l+r)/6
  | true, false, false | false, false, true => (r+1)*(l+r)/6
  | true, false, true => l^2/4+r^2/3+l*r/2-l/12-1/6
  | false, true, false => r^2/4+l^2/3+l*r/2-r/12-1/6

private def disjointMoment (l r : ℚ) (a b c d : Bool) : ℚ :=
  if a && b then
    if c && d then (l+1)*(5*l+4)/45
    else if !c && !d then (l+1)*(r+1)/9
    else (l+1)*(l+r)/6
  else if !a && !b then
    if !c && !d then (r+1)*(5*r+4)/45
    else if c && d then (l+1)*(r+1)/9
    else (r+1)*(l+r)/6
  else if c && d then (l+1)*(l+r)/6
  else if !c && !d then (r+1)*(l+r)/6
  else (l+r)^2/4-(l+r)/12-1/6

end Assembly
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

private theorem offset_sq_sum (b : ℕ) :
    (∑ i : Fin b, (i.val : ℚ)^2) = (b : ℚ) * (b - 1) * (2*b - 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ)^2)]
  induction b with
  | zero => norm_num
  | succ b ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem centered_sum (b : ℕ) : ∑ i : Fin b, centered i = 0 := by
  simp only [centered, sum_sub_distrib, offset_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem centered_sq_sum (b : ℕ) :
    ∑ i : Fin b, centered i ^ 2 = (b : ℚ) * ((b : ℚ)^2 - 1) / 12 := by
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, offset_sq_sum,
    mul_assoc, ← mul_sum, ← sum_mul, offset_sum, sum_const, card_univ, Fintype.card_fin,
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

private theorem centered_variance {b : ℕ} (i : Fin b) :
    (𝔼 σ : P b, centered (σ i)^2) = ((b : ℚ)^2 - 1) / 12 := by
  rw [eval_expect i (fun j => centered j ^ 2), expect_fin, centered_sq_sum]
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by have := i.isLt; omega)
  field_simp

private theorem centered_covariance {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j) :
    (𝔼 σ : P b, centered (σ i) * centered (σ j)) = -((b : ℚ) + 1) / 12 := by
  let f (x y : Fin b) := centered x * centered y - centered x ^ 2
  have hh := offdiag_expect hb hij f (fun x => by dsimp [f]; ring)
  have hsum : (∑ x : Fin b, ∑ y : Fin b, f x y) =
      -(b : ℚ) * ((b : ℚ) * ((b : ℚ)^2 - 1) / 12) := by
    simp only [f, sum_sub_distrib, ← mul_sum, centered_sum, mul_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, centered_sq_sum]
    ring
  rw [hsum] at hh
  dsimp [f] at hh
  rw [expect_sub_distrib, centered_variance] at hh
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  field_simp [show (b : ℚ) ≠ 0 by linarith, show (b : ℚ) - 1 ≠ 0 by linarith] at hh
  have hn : (b : ℚ) - 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ hn
  linear_combination hh / 12

private theorem expect_dist_square {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (𝔼 σ : P n, labelDist (σ a) (σ b)^2) = (n : ℚ)*(n+1)/6 := by
  have h := S₂_value hn hab
  unfold S₂ at h
  rw [← Fintype.card_mul_expect, Fintype.card_perm, Fintype.card_fin] at h
  exact mul_left_cancel₀ (by positivity : (n.factorial : ℚ) ≠ 0) (by linear_combination h)

private theorem expect_dist_adjacent {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (𝔼 σ : P n, labelDist (σ a) (σ b) * labelDist (σ b) (σ c)) = (n+1 : ℚ)*(7*n+4)/60 := by
  have h := S₃_value hn hab.symm hbc hac
  unfold S₃ at h
  rw [← Fintype.card_mul_expect, Fintype.card_perm, Fintype.card_fin] at h
  apply mul_left_cancel₀ (by positivity : (n.factorial : ℚ) ≠ 0)
  simp_rw [show ∀ σ : P n, labelDist (σ a) (σ b) = labelDist (σ b) (σ a) from fun σ => w_symm _ _]
  linear_combination h

private theorem expect_dist_disjoint {n : ℕ} (hn : 4 ≤ n) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (𝔼 σ : P n, labelDist (σ a) (σ b) * labelDist (σ c) (σ d)) = (n+1 : ℚ)*(5*n+4)/45 := by
  have h := S₄_value hn hab hac had hbc hbd hcd
  unfold S₄ at h
  rw [← Fintype.card_mul_expect, Fintype.card_perm, Fintype.card_fin] at h
  exact mul_left_cancel₀ (by positivity : (n.factorial : ℚ) ≠ 0) (by linear_combination h)

private theorem centered_rev {n : ℕ} (a : Fin n) : centered a.rev = -centered a := by
  have h : ((a.rev.val : ℕ) : ℚ) = n - 1 - (a.val : ℚ) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  unfold centered
  rw [h]
  ring

private theorem labelDist_rev {n : ℕ} (a b : Fin n) : labelDist a.rev b.rev = labelDist a b := by
  have h (a b : Fin n) : labelDist a b = |centered a - centered b| := by
    unfold labelDist centered
    congr 1
    ring
  rw [h, h, centered_rev, centered_rev, neg_sub_neg, abs_sub_comm]

private theorem expect_dist_centered {n : ℕ} (a b c : Fin n) :
    (𝔼 σ : P n, labelDist (σ a) (σ b) * centered (σ c)) = 0 := by
  let e : P n ≃ P n :=
    ⟨fun σ => σ.trans Fin.revPerm, fun σ => σ.trans Fin.revPerm,
      fun σ => by ext x; simp, fun σ => by ext x; simp⟩
  have h := (expect_reindex e (fun σ => labelDist (σ a) (σ b) * centered (σ c))).symm
  change (𝔼 σ : P n, labelDist (σ a) (σ b) * centered (σ c)) =
    𝔼 σ : P n, labelDist (σ a).rev (σ b).rev * centered (σ c).rev at h
  simp only [labelDist_rev, centered_rev, mul_neg, expect_neg_distrib] at h
  linarith

private theorem expect_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℚ) :
    (𝔼 τ : α × β, f τ.1) = 𝔼 a, f a := by
  rw [prod_expect]
  simp

private theorem expect_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℚ) :
    (𝔼 τ : α × β, f τ.2) = 𝔼 b, f b := by
  rw [prod_expect]
  simp

private theorem expect_factor {α β : Type*} [Fintype α] [Fintype β] (f : α → ℚ) (g : β → ℚ) :
    (𝔼 τ : α × β, f τ.1 * g τ.2) = (𝔼 a, f a) * (𝔼 b, g b) := by
  rw [prod_expect]
  exact (Finset.expect_mul_expect univ univ f g).symm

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

private def labelCov {n : ℕ} (i j : Fin n) : ℚ :=
  if i = j then ((n : ℚ)^2-1)/12 else -((n : ℚ)+1)/12

private theorem expect_centered_mul {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (𝔼 σ : P n, centered (σ i) * centered (σ j)) = labelCov i j := by
  by_cases h : i = j
  · subst j
    simpa only [labelCov, if_true, pow_two] using centered_variance i
  · simpa only [labelCov, if_neg h] using centered_covariance hn h

private theorem expect_crossLabel_mul {l r : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r)
    (i i' : Fin l) (j j' : Fin r) :
    (𝔼 τ : P l × P r, crossLabel (τ.1 i) (τ.2 j) * crossLabel (τ.1 i') (τ.2 j')) =
      (((l : ℚ)+r)/2)^2 + labelCov i i' + labelCov j j' := by
  let m := ((l : ℚ)+r)/2
  calc
    _ = 𝔼 τ : P l × P r,
      (m^2 + m*centered (τ.2 j') - m*centered (τ.1 i') +
      centered (τ.2 j)*m + centered (τ.2 j)*centered (τ.2 j') -
      centered (τ.1 i')*centered (τ.2 j) -
      centered (τ.1 i)*m - centered (τ.1 i)*centered (τ.2 j') +
      centered (τ.1 i)*centered (τ.1 i')) := by
        apply expect_congr rfl
        intro τ _
        change (m + centered (τ.2 j) - centered (τ.1 i)) *
          (m + centered (τ.2 j') - centered (τ.1 i')) = _
        ring
    _ = _ := by
      simp only [expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
        ← mul_expect _ (fun σ : P l × P r => centered (σ.2 j')),
        ← mul_expect _ (fun σ : P l × P r => centered (σ.1 i')),
        ← expect_mul _ (fun σ : P l × P r => centered (σ.2 j)),
        ← expect_mul _ (fun σ : P l × P r => centered (σ.1 i))]
      rw [expect_fst (β := P r) (fun σ : P l => centered (σ i)),
        expect_fst (β := P r) (fun σ : P l => centered (σ i')),
        expect_snd (α := P l) (fun σ : P r => centered (σ j)),
        expect_snd (α := P l) (fun σ : P r => centered (σ j')),
        expect_fst (β := P r) (fun σ : P l => centered (σ i) * centered (σ i')),
        expect_snd (α := P l) (fun σ : P r => centered (σ j) * centered (σ j')),
        expect_factor (fun σ : P l => centered (σ i')) (fun σ : P r => centered (σ j)),
        expect_factor (fun σ : P l => centered (σ i)) (fun σ : P r => centered (σ j')),
        expect_centered_mul hl, expect_centered_mul hr]
      simp only [centered_eval]
      unfold m
      ring

private theorem expect_dist_cross_left {l r : ℕ} (hl : 2 ≤ l)
    {a b : Fin l} (hab : a ≠ b) (i : Fin l) (j : Fin r) :
    (𝔼 τ : P l × P r, labelDist (τ.1 a) (τ.1 b) * crossLabel (τ.1 i) (τ.2 j)) =
      (l+1 : ℚ)*(l+r)/6 := by
  simp only [crossLabel, mul_sub, mul_add, expect_sub_distrib, expect_add_distrib,
    ← expect_mul _ (fun τ : P l × P r => labelDist (τ.1 a) (τ.1 b))]
  rw [expect_factor (fun σ : P l => labelDist (σ a) (σ b)) (fun σ : P r => centered (σ j)),
    expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b)),
    expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b) * centered (σ i)),
    expected_labelDist hl hab, centered_eval, expect_dist_centered]
  ring

private theorem expect_dist_cross_right {l r : ℕ} (hr : 2 ≤ r)
    {a b : Fin r} (hab : a ≠ b) (i : Fin l) (j : Fin r) :
    (𝔼 τ : P l × P r, crossLabel (τ.1 i) (τ.2 j) * labelDist (τ.2 a) (τ.2 b)) =
      (r+1 : ℚ)*(l+r)/6 := by
  simp only [crossLabel, sub_mul, add_mul, expect_sub_distrib, expect_add_distrib,
    ← mul_expect _ (fun τ : P l × P r => labelDist (τ.2 a) (τ.2 b))]
  rw [expect_factor (fun σ : P l => centered (σ i)) (fun σ : P r => labelDist (σ a) (σ b)),
    expect_snd (α := P l) (fun σ : P r => labelDist (σ a) (σ b)),
    expect_snd (α := P l) (fun σ : P r => centered (σ j) * labelDist (σ a) (σ b)),
    expected_labelDist hr hab, centered_eval]
  have h : (𝔼 σ : P r, centered (σ j) * labelDist (σ a) (σ b)) = 0 := by
    simpa only [mul_comm] using expect_dist_centered a b j
  rw [h]
  ring

private theorem bandWeight_mean {l r : ℕ} (hl : 4 ≤ l) (hr : 4 ≤ r)
    (a b : Sum (Fin l) (Fin r)) (hab : a ≠ b) :
    (𝔼 τ : P l × P r, bandWeight τ a b) =
      pairMean l r (sumBand a) (sumBand b) := by
  rcases a with a|a <;> rcases b with b|b
  · simp only [bandWeight, sumBand, pairMean]
    rw [expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b)),
      expected_labelDist (by omega : 2 ≤ l) (by simpa using hab)]
  · simp only [bandWeight, sumBand, pairMean]
    exact expect_crossLabel a b
  · simp only [bandWeight, sumBand, pairMean]
    exact expect_crossLabel b a
  · simp only [bandWeight, sumBand, pairMean]
    rw [expect_snd (α := P l) (fun σ : P r => labelDist (σ a) (σ b)),
      expected_labelDist (by omega : 2 ≤ r) (by simpa using hab)]

private theorem bandWeight_square {l r : ℕ} (hl : 4 ≤ l) (hr : 4 ≤ r)
    (a b : Sum (Fin l) (Fin r)) (hab : a ≠ b) :
    (𝔼 τ : P l × P r, bandWeight τ a b ^ 2) =
      pairSquare l r (sumBand a) (sumBand b) := by
  rcases a with a|a <;> rcases b with b|b
  · simp only [bandWeight, sumBand, pairSquare]
    rw [expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b)^2),
      expect_dist_square (by omega : 2 ≤ l) (by simpa using hab)]
  · simp only [bandWeight, sumBand, pairSquare]
    simp only [pow_two]
    rw [expect_crossLabel_mul (by omega) (by omega) a a b b]
    simp [labelCov]
    ring
  · simp only [bandWeight, sumBand, pairSquare]
    simp only [pow_two]
    rw [expect_crossLabel_mul (by omega) (by omega) b b a a]
    simp [labelCov]
    ring
  · simp only [bandWeight, sumBand, pairSquare]
    rw [expect_snd (α := P l) (fun σ : P r => labelDist (σ a) (σ b)^2),
      expect_dist_square (by omega : 2 ≤ r) (by simpa using hab)]

private theorem bandWeight_adjacent {l r : ℕ} (hl : 4 ≤ l) (hr : 4 ≤ r)
    (a b c : Sum (Fin l) (Fin r)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (𝔼 τ : P l × P r, bandWeight τ a b * bandWeight τ b c) =
      adjacentMoment l r (sumBand a) (sumBand b) (sumBand c) := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · simp only [bandWeight, sumBand, adjacentMoment]
    rw [expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b) * labelDist (σ b) (σ c)),
      expect_dist_adjacent (by omega : 3 ≤ l) (by simpa using hab) (by simpa using hac) (by simpa using hbc)]
  · simp only [bandWeight, sumBand, adjacentMoment]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hab) b c
  · simp only [bandWeight, sumBand, adjacentMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) a c b b]
    simp [labelCov, show a ≠ c from (by simpa using hac)]
    ring
  · simp only [bandWeight, sumBand, adjacentMoment]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hbc) a b
  · simp only [bandWeight, sumBand, adjacentMoment]
    simp_rw [show ∀ τ : P l × P r, crossLabel (τ.1 b) (τ.2 a) * labelDist (τ.1 b) (τ.1 c) = labelDist (τ.1 b) (τ.1 c) * crossLabel (τ.1 b) (τ.2 a) from fun _ => mul_comm _ _]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hbc) b a
  · simp only [bandWeight, sumBand, adjacentMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) b b a c]
    simp [labelCov, show a ≠ c from (by simpa using hac)]
    ring
  · simp only [bandWeight, sumBand, adjacentMoment]
    simp_rw [show ∀ τ : P l × P r, labelDist (τ.2 a) (τ.2 b) * crossLabel (τ.1 c) (τ.2 b) = crossLabel (τ.1 c) (τ.2 b) * labelDist (τ.2 a) (τ.2 b) from fun _ => mul_comm _ _]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hab) c b
  · simp only [bandWeight, sumBand, adjacentMoment]
    rw [expect_snd (α := P l) (fun σ : P r => labelDist (σ a) (σ b) * labelDist (σ b) (σ c)),
      expect_dist_adjacent (by omega : 3 ≤ r) (by simpa using hab) (by simpa using hac) (by simpa using hbc)]

private theorem bandWeight_disjoint {l r : ℕ} (hl : 4 ≤ l) (hr : 4 ≤ r)
    (a b c d : Sum (Fin l) (Fin r)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (𝔼 τ : P l × P r, bandWeight τ a b * bandWeight τ c d) =
      disjointMoment l r (sumBand a) (sumBand b) (sumBand c) (sumBand d) := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_fst (β := P r) (fun σ : P l => labelDist (σ a) (σ b) * labelDist (σ c) (σ d)),
      expect_dist_disjoint (by omega : 4 ≤ l) (by simpa using hab) (by simpa using hac) (by simpa using had) (by simpa using hbc) (by simpa using hbd) (by simpa using hcd)]
  · simp [bandWeight, sumBand, disjointMoment]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hab) c d
  · simp [bandWeight, sumBand, disjointMoment]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hab) d c
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_factor (fun σ : P l => labelDist (σ a) (σ b)) (fun σ : P r => labelDist (σ c) (σ d)),
      expected_labelDist (by omega : 2 ≤ l) (by simpa using hab), expected_labelDist (by omega : 2 ≤ r) (by simpa using hcd)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    simp_rw [show ∀ τ : P l × P r, crossLabel (τ.1 a) (τ.2 b) * labelDist (τ.1 c) (τ.1 d) = labelDist (τ.1 c) (τ.1 d) * crossLabel (τ.1 a) (τ.2 b) from fun _ => mul_comm _ _]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hcd) a b
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) a c b d]
    simp [labelCov, show a ≠ c from (by simpa using hac), show b ≠ d from (by simpa using hbd)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) a d b c]
    simp [labelCov, show a ≠ d from (by simpa using had), show b ≠ c from (by simpa using hbc)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hcd) a b
  · simp [bandWeight, sumBand, disjointMoment]
    simp_rw [show ∀ τ : P l × P r, crossLabel (τ.1 b) (τ.2 a) * labelDist (τ.1 c) (τ.1 d) = labelDist (τ.1 c) (τ.1 d) * crossLabel (τ.1 b) (τ.2 a) from fun _ => mul_comm _ _]
    exact expect_dist_cross_left (by omega : 2 ≤ l) (by simpa using hcd) b a
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) b c a d]
    simp [labelCov, show b ≠ c from (by simpa using hbc), show a ≠ d from (by simpa using had)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_crossLabel_mul (by omega) (by omega) b d a c]
    simp [labelCov, show b ≠ d from (by simpa using hbd), show a ≠ c from (by simpa using hac)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hcd) b a
  · simp [bandWeight, sumBand, disjointMoment]
    simp_rw [show ∀ τ : P l × P r, labelDist (τ.2 a) (τ.2 b) * labelDist (τ.1 c) (τ.1 d) = labelDist (τ.1 c) (τ.1 d) * labelDist (τ.2 a) (τ.2 b) from fun _ => mul_comm _ _]
    rw [expect_factor (fun σ : P l => labelDist (σ c) (σ d)) (fun σ : P r => labelDist (σ a) (σ b)),
      expected_labelDist (by omega : 2 ≤ l) (by simpa using hcd), expected_labelDist (by omega : 2 ≤ r) (by simpa using hab)]
    ring
  · simp [bandWeight, sumBand, disjointMoment]
    simp_rw [show ∀ τ : P l × P r, labelDist (τ.2 a) (τ.2 b) * crossLabel (τ.1 c) (τ.2 d) = crossLabel (τ.1 c) (τ.2 d) * labelDist (τ.2 a) (τ.2 b) from fun _ => mul_comm _ _]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hab) c d
  · simp [bandWeight, sumBand, disjointMoment]
    simp_rw [show ∀ τ : P l × P r, labelDist (τ.2 a) (τ.2 b) * crossLabel (τ.1 d) (τ.2 c) = crossLabel (τ.1 d) (τ.2 c) * labelDist (τ.2 a) (τ.2 b) from fun _ => mul_comm _ _]
    exact expect_dist_cross_right (by omega : 2 ≤ r) (by simpa using hab) d c
  · simp [bandWeight, sumBand, disjointMoment]
    rw [expect_snd (α := P l) (fun σ : P r => labelDist (σ a) (σ b) * labelDist (σ c) (σ d)),
      expect_dist_disjoint (by omega : 4 ≤ r) (by simpa using hab) (by simpa using hac) (by simpa using had) (by simpa using hbc) (by simpa using hbd) (by simpa using hcd)]


section Cayley
variable {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F]
local notation "q" => Fintype.card F
omit [DecidableEq F] in
private theorem card_one_le : 1 ≤ q := Fintype.card_pos
/-- The additive Cayley square with column labelling σ. -/
noncomputable def cyclicSquare (σ : F ≃ Fin q) (r c : Fin q) : Fin q :=
  Fintype.equivFin F (σ.symm c - (Fintype.equivFin F).symm r)

def D (σ : F ≃ Fin q) (t : F) : ℤ :=
  ∑ x : F, |(σ x : ℤ) - (σ (x + t) : ℤ)|

omit [DecidableEq F] in
theorem cyclicSquare_isLatin (σ : F ≃ Fin q) : IsLatin (cyclicSquare σ) := by
  constructor
  · intro r
    exact (Fintype.equivFin F).bijective.comp
      ((Equiv.subRight ((Fintype.equivFin F).symm r)).bijective.comp σ.symm.bijective)
  · intro c
    exact (Fintype.equivFin F).bijective.comp
      ((Equiv.subLeft (σ.symm c)).bijective.comp (Fintype.equivFin F).symm.bijective)

private theorem rowDist_cayley (e : F ≃ Fin q) (r₁ r₂ : F) :
    rowDist (cyclicSquare e) (Fintype.equivFin F r₁) (Fintype.equivFin F r₂) =
      ∑ x : F, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  simp only [rowDist, cyclicSquare, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  have hin : ∀ c₁ : Fin q,
      (∑ c₂ : Fin q, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin q,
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

theorem cyclic_imbalance (σ : F ≃ Fin q) :
    imbalance (cyclicSquare σ) =
      (q : ℚ) / 2 * ∑ t ∈ univ.erase (0 : F), |(D σ t : ℚ) - q * (q + 1) / 3| := by
  let f (a b : Fin q) : ℚ :=
    if a = b then 0 else |(rowDist (cyclicSquare σ) a b : ℚ) - q * (q + 1) / 3|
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
      rw [show (3 * (rowDist (cyclicSquare σ) a b : ℚ) - ↑q * (↑q + 1)) =
        3 * ((rowDist (cyclicSquare σ) a b : ℚ) - ↑q * (↑q + 1) / 3) by ring, abs_mul]
      norm_num; ring
    · simp [h]
  have h₂ : ∀ a : Fin q, ∑ b, f a b =
      ∑ t ∈ univ.erase (0 : F), |(D σ t : ℚ) - q * (q + 1) / 3| := by
    intro a
    let e := Fintype.equivFin F
    let g := (Equiv.addRight (e.symm a)).trans e
    rw [← Equiv.sum_comp g (f a), ← sum_erase_add _ _ (mem_univ (0 : F))]
    have hzero : g 0 = a := by simp [g, e]
    rw [hzero]
    simp only [f, if_true, add_zero]
    apply sum_congr rfl
    intro t ht
    have hat : a ≠ g t := fun h => (mem_erase.mp ht).1 (g.injective (h.symm.trans hzero.symm))
    rw [if_neg hat]
    have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
    conv_lhs => rw [ha]
    change |(rowDist (cyclicSquare σ) (e (e.symm a)) (e (t + e.symm a)) : ℚ) - _| = _
    rw [rowDist_cayley, add_sub_cancel_right]
    rfl
  have hs := symm_split f hsym
  simp only [f, if_true, sum_const_zero, add_zero] at hs
  change (∑ a, ∑ b, f a b) = 2 * (∑ a, ∑ b, if a < b then f a b else 0) at hs
  simp_rw [h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [h₁, div_mul_eq_mul_div, hs]
  ring

theorem exists_latin_of_total_second_moment_le {E : Type*} [Fintype E] [Nonempty E] (sigma : E → F ≃ Fin q) {B : ℚ}
    (hB : (∑ τ : E, ∑ t ∈ univ.erase (0 : F),
      ((D (sigma τ) t : ℚ) - q * (q + 1) / 3)^2) ≤
        (Fintype.card (E) : ℚ) * B) :
    ∃ L : Fin q → Fin q → Fin q, IsLatin L ∧
      4 * (imbalance L)^2 ≤ (q : ℚ)^2 * (q - 1) * B := by
  let s := univ.erase (0 : F)
  let offset (τ : E) (t : F) := (D (sigma τ) t : ℚ) - q * (q + 1) / 3
  have hsum : (∑ τ : E, ∑ t ∈ s, offset τ t ^ 2) ≤ ∑ _ : E, B := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using hB
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le
    univ_nonempty hsum
  have hcard : (s.card : ℚ) = (q : ℚ) - 1 := by
    simp [s, card_erase_of_mem, Nat.cast_sub (card_one_le (F := F))]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) (fun t => |offset τ t|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, hcard] at hc
  have hcn : (0 : ℚ) ≤ (q : ℚ) - 1 := by rw [← hcard]; positivity
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hτ hcn)
  refine ⟨cyclicSquare (sigma τ), cyclicSquare_isLatin _, ?_⟩
  rw [cyclic_imbalance]
  change 4 * ((q : ℚ) / 2 * ∑ t ∈ s, |offset τ t|)^2 ≤ _
  calc
    _ = (q : ℚ)^2 * (∑ t ∈ s, |offset τ t|)^2 := by ring
    _ ≤ (q : ℚ)^2 * ((q - 1) * B) := mul_le_mul_of_nonneg_left hc' (sq_nonneg _)
    _ = _ := by ring
omit [DecidableEq F] in
private theorem sum_shift {R : Type*} [AddCommMonoid R] (t : F) (f : F → R) :
    ∑ x, f (x + t) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight t) f

theorem two_edge_sum_correction {t : F} (ht : t ≠ 0) (h₂ : t + t ≠ 0)
    (edge base : F → F → ℚ)
    (h : ∀ x y, y ≠ x → y ≠ x + t → y ≠ x - t → edge x y = base x y) :
    (∑ x, ∑ y, edge x y) = (∑ x, ∑ y, base x y) +
      (∑ x, (edge x x - base x x)) +
      (∑ x, (edge x (x+t) - base x (x+t))) +
      (∑ x, (edge x (x-t) - base x (x-t))) := by
  have hr (x y : F) :
      edge x y = base x y + (if y = x then edge x x - base x x else 0) +
        (if y = x + t then edge x (x+t) - base x (x+t) else 0) +
        (if y = x - t then edge x (x-t) - base x (x-t) else 0) := by
    have h₁ : x + t ≠ x := by
      intro e
      exact ht (add_left_cancel (e.trans (add_zero x).symm))
    have h₃ : x - t ≠ x := by
      intro e
      exact ht (by simpa using (sub_eq_iff_eq_add.mp e).symm)
    have h₄ : x + t ≠ x - t := by
      intro e
      apply h₂
      have he := congrArg (· + t) e
      rw [sub_add_cancel, add_assoc] at he
      exact add_left_cancel (he.trans (add_zero x).symm)
    by_cases hx : y = x
    · subst y
      simp [h₁.symm, h₃.symm]
    by_cases hpos : y = x + t
    · subst y
      simp [h₁, h₄]
    by_cases hneg : y = x - t
    · subst y
      simp [h₃, h₄.symm]
    simp [hx, hpos, hneg, h x y hx hpos hneg]
  calc
    _ = ∑ x, ∑ y, (base x y + (if y = x then edge x x - base x x else 0) +
        (if y = x + t then edge x (x+t) - base x (x+t) else 0) +
        (if y = x - t then edge x (x-t) - base x (x-t) else 0)) :=
      sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hr x y))
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]

end Cayley

abbrev G (k : ℕ) := Fin k → ZMod 4
abbrev s (k : ℕ) : ℕ := 2^k
abbrev n (k : ℕ) : ℕ := 4^k

theorem card_G (k : ℕ) : Fintype.card (G k) = n k := by
  simp [G, Fintype.card_pi, ZMod.card]

theorem n_eq_sq (k : ℕ) : n k = (s k)^2 := by
  rw [pow_right_comm]
  rfl

def u4 (z : ZMod 4) : ℤ := if z = 3 then -1 else 1

def v {k : ℕ} (x : G k) : ℤ := ∏ i, u4 (x i)

theorem v_sign {k : ℕ} (x : G k) : v x = 1 ∨ v x = -1 := by
  have h : (v x)^2 = 1 := by
    rw [v, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    unfold u4
    split <;> decide
  exact (sq_eq_one_iff.mp h)

theorem sum_v (k : ℕ) : ∑ x : G k, v x = (s k : ℤ) := by
  rw [show (∑ x : G k, v x) = ∏ i : Fin k, ∑ z : ZMod 4, u4 z from
    (Fintype.prod_sum (fun (_ : Fin k) z => u4 z)).symm]
  rw [show (∑ z : ZMod 4, u4 z) = 2 by decide]
  simp

theorem menon_corr_eq_zero {k : ℕ} {t : G k} (ht : t ≠ 0) :
    ∑ x : G k, v x * v (x+t) = 0 := by
  have hcoord : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := hcoord
  simp only [v, ← Finset.prod_mul_distrib, Pi.add_apply]
  rw [← Fintype.prod_sum (fun (j : Fin k) z => u4 z * u4 (z + t j))]
  exact Finset.prod_eq_zero (mem_univ i)
    ((show ∀ c : ZMod 4, c ≠ 0 → (∑ z : ZMod 4, u4 z * u4 (z+c)) = 0 by decide) _ hi)

def w3 {k : ℕ} (t : G k) : ℤ := ∑ x : G k, v x * v (x+t) * v (x+(t+t))

def localW3 (c : ZMod 4) : ℤ :=
  ∑ z : ZMod 4, u4 z * u4 (z+c) * u4 (z+(c+c))

theorem localW3_values :
    localW3 0 = 2 ∧ localW3 1 = -2 ∧ localW3 2 = 2 ∧ localW3 3 = -2 := by
  decide

private theorem w3_prod {k : ℕ} (t : G k) :
    w3 t = ∏ i, localW3 (t i) := by
  simp only [w3, v, ← Finset.prod_mul_distrib, Pi.add_apply, localW3]
  rw [Fintype.prod_sum]

theorem w3_all {k : ℕ} (hk : 0 < k) : ∑ t : G k, w3 t = 0 := by
  simp_rw [w3_prod]
  rw [← Fintype.prod_sum, show (∑ c : ZMod 4, localW3 c) = 0 by decide]
  simp [zero_pow (Nat.ne_of_gt hk)]

private abbrev InvCoord := {c : ZMod 4 // c+c = 0}

private def invEquiv (k : ℕ) : {t : G k // t+t = 0} ≃ (Fin k → InvCoord) where
  toFun t i := ⟨t.1 i, congrFun t.2 i⟩
  invFun f := ⟨fun i => (f i).1, funext fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem involution_coordinate : ∀ c : ZMod 4, c+c = 0 ↔ c = 0 ∨ c = 2 := by decide

theorem double_eq_zero_iff {k : ℕ} (t : G k) :
    t+t = 0 ↔ ∀ i, t i = 0 ∨ t i = 2 := by
  constructor
  · intro h i
    exact (involution_coordinate (t i)).mp (congrFun h i)
  · intro h
    exact funext fun i => (involution_coordinate (t i)).mpr (h i)

theorem card_inv (k : ℕ) : Fintype.card {t : G k // t+t = 0} = s k := by
  rw [Fintype.card_congr (invEquiv k), Fintype.card_pi,
    show Fintype.card InvCoord = 2 by decide]
  simp

theorem w3_inv (k : ℕ) : ∑ t : {t : G k // t+t = 0}, w3 t.1 = (s k : ℤ)^2 := by
  rw [← Equiv.sum_comp (invEquiv k).symm]
  simp_rw [w3_prod]
  change (∑ t : Fin k → InvCoord, ∏ i, localW3 (t i).1) = _
  rw [← Fintype.prod_sum (fun (_ : Fin k) (z : InvCoord) => localW3 z.1), show (∑ c : InvCoord, localW3 c.1) = 4 by decide]
  calc
    _ = (n k : ℤ) := by simp
    _ = _ := by rw [n_eq_sq, Nat.cast_pow]

def noninv (k : ℕ) : Finset (G k) := univ.filter fun t => t+t ≠ 0

theorem menon_W3_noninv {k : ℕ} (hk : 0 < k) :
    ∑ t ∈ noninv k, w3 t = -(s k : ℤ)^2 := by
  have h := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (G k)))
    (p := fun t => t+t = 0) (f := w3)
  rw [w3_all hk, ← Finset.sum_subtype_eq_sum_filter] at h
  simp only [Finset.subtype_univ] at h
  change (∑ t : {t : G k // t+t = 0}, w3 t.1) + (∑ t ∈ noninv k, w3 t) = 0 at h
  rw [w3_inv] at h
  linarith

theorem card_noninv (k : ℕ) : (noninv k).card = n k - s k := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (G k))) (p := fun t => t+t = 0)
  rw [← Fintype.card_subtype, card_inv, card_univ, card_G] at h
  change s k + (noninv k).card = n k at h
  omega

theorem card_nonzero_involutions (k : ℕ) :
    ((univ.erase (0 : G k)).filter fun t => t+t = 0).card = s k - 1 := by
  rw [filter_erase, card_erase_of_mem (by simp), ← Fintype.card_subtype, card_inv]

def low {k : ℕ} (x : G k) : Prop := v x = 1

instance {k : ℕ} (x : G k) : Decidable (low x) := inferInstanceAs (Decidable (v x = 1))

def band {k : ℕ} (x : G k) : Bool := decide (low x)

abbrev loSize (k : ℕ) := Fintype.card {x : G k // low x}
abbrev hiSize (k : ℕ) := Fintype.card {x : G k // ¬low x}
abbrev ens (k : ℕ) := P (loSize k) × P (hiSize k)

private theorem bandSizes (k : ℕ) : loSize k + hiSize k = Fintype.card (G k) := by
  simpa using Fintype.card_congr (Equiv.sumCompl (low (k := k)))

private theorem counts (k : ℕ) : (loSize k : ℤ) - hiSize k = s k := by
  rw [← sum_v]
  rw [← Equiv.sum_comp (Equiv.sumCompl (low (k := k))), Fintype.sum_sum_type]
  have hlo (x : {x : G k // low x}) : v x.1 = 1 := x.2
  have hhi (x : {x : G k // ¬low x}) : v x.1 = -1 := (v_sign x.1).resolve_left x.2
  simp [hlo, hhi, sub_eq_add_neg]

theorem band_cardinalities (k : ℕ) :
    loSize k = (n k + s k) / 2 ∧ hiSize k = (n k - s k) / 2 := by
  have h := bandSizes k
  rw [card_G] at h
  have h' := counts k
  omega

private abbrev loQ (k : ℕ) : ℚ := ((n k : ℚ)+(s k : ℚ))/2
private abbrev hiQ (k : ℕ) : ℚ := ((n k : ℚ)-(s k : ℚ))/2

private theorem cast_bandSizes (k : ℕ) : (loSize k : ℚ) = loQ k ∧ (hiSize k : ℚ) = hiQ k := by
  have h : (loSize k : ℚ) + hiSize k = n k := by
    exact_mod_cast (bandSizes k).trans (card_G k)
  have h' : (loSize k : ℚ) - hiSize k = s k := by exact_mod_cast counts k
  constructor
  · unfold loQ; linarith
  · unfold hiQ; linarith

private theorem s_ge_four {k : ℕ} (hk : 2 ≤ k) : 4 ≤ s k := by
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk

private theorem band_ge_four {k : ℕ} (hk : 2 ≤ k) : 4 ≤ loSize k ∧ 4 ≤ hiSize k := by
  have hs : (4 : ℚ) ≤ s k := by exact_mod_cast s_ge_four hk
  have hn : (n k : ℚ) = (s k : ℚ)^2 := by exact_mod_cast n_eq_sq k
  obtain ⟨hl, hr⟩ := cast_bandSizes k
  have hprod := mul_nonneg (sub_nonneg.mpr hs) (show (0 : ℚ) ≤ (s k : ℚ) + 3 by positivity)
  unfold loQ at hl
  unfold hiQ at hr
  rw [hn] at hl hr
  have hL : (4 : ℚ) ≤ loSize k := by nlinarith
  have hR : (4 : ℚ) ≤ hiSize k := by nlinarith
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hR⟩

private def bandBase (k : ℕ) : G k ≃ Fin (loSize k) ⊕ Fin (hiSize k) :=
  (Equiv.sumCompl low).symm.trans ((Fintype.equivFin _).sumCongr (Fintype.equivFin _))

def sigmaOf {k : ℕ} (τ : ens k) : G k ≃ Fin (Fintype.card (G k)) :=
  (bandBase k).trans ((τ.1.sumCongr τ.2).trans (finSumFinEquiv.trans (finCongr (bandSizes k))))

variable {k : ℕ}

private def weight (τ : ens k) (x y : G k) : ℚ :=
  |(sigmaOf τ x : ℚ) - (sigmaOf τ y : ℚ)|

private theorem cast_D (τ : ens k) (t : G k) :
    (D (sigmaOf τ) t : ℚ) = ∑ x : G k, weight τ x (x+t) := by
  unfold D weight
  push_cast
  rfl
def avg {k : ℕ} (f : ens k → ℚ) : ℚ :=
  (∑ τ : ens k, f τ) / Fintype.card (ens k)

private theorem avg_const {k : ℕ} (c : ℚ) : avg (k := k) (fun _ => c) = c := by
  have : Nonempty (ens k) := ⟨Equiv.refl _, Equiv.refl _⟩
  have h : (Fintype.card (ens k) : ℚ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem avg_sum {k : ℕ} {α : Type*} (S : Finset α) (f : ens k → α → ℚ) :
    avg (fun τ => ∑ x ∈ S, f τ x) = ∑ x ∈ S, avg (fun τ => f τ x) := by
  unfold avg
  rw [sum_comm, sum_div]

private theorem avg_eq_expect {k : ℕ} (f : ens k → ℚ) : avg f = 𝔼 τ, f τ := by
  have : Nonempty (ens k) := ⟨Equiv.refl _, Equiv.refl _⟩
  apply (div_eq_iff (by positivity : (Fintype.card (ens k) : ℚ) ≠ 0)).2
  rw [mul_comm, Fintype.card_mul_expect]

/-- The four label averages needed to assemble the Menon second moment. -/
private structure LabelMoments (k : ℕ) : Prop where
  mean (x y : G k) (hxy : x ≠ y) :
    avg (fun τ => weight τ x y) = pairMean (loQ k) (hiQ k) (band x) (band y)
  square (x y : G k) (hxy : x ≠ y) :
    avg (fun τ => weight τ x y ^ 2) = pairSquare (loQ k) (hiQ k) (band x) (band y)
  adjacent (x y z : G k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    avg (fun τ => weight τ x y * weight τ y z) =
      adjacentMoment (loQ k) (hiQ k) (band x) (band y) (band z)
  disjoint (x y z w : G k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    avg (fun τ => weight τ x y * weight τ z w) =
      disjointMoment (loQ k) (hiQ k) (band x) (band y) (band z) (band w)

private theorem shift_ne (x : G k) {t : G k} (ht : t ≠ 0) : x ≠ x+t :=
  fun h => ht (add_left_cancel (h.symm.trans (add_zero x).symm))

private theorem disjointMoment_swap (l r : ℚ) (a b c d : Bool) :
    disjointMoment l r a b c d = disjointMoment l r c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bandBase_band (k : ℕ) (x : G k) :
    sumBand (bandBase k x) = band x := by
  by_cases h : low x
  · simp [bandBase, Equiv.sumCompl_symm_apply_of_pos h, sumBand, band, h]
  · simp [bandBase, Equiv.sumCompl_symm_apply_of_neg h, sumBand, band, h]

private theorem weight_eq_bandWeight (k : ℕ) (τ : ens k) (x y : G k) :
    weight τ x y = bandWeight τ (bandBase k x) (bandBase k y) := by
  have hcross (i : Fin (loSize k)) (j : Fin (hiSize k)) :
      |(i.val : ℚ) - ((loSize k : ℚ) + j.val)| = crossLabel i j := by
    have hi : (i.val : ℚ) < loSize k := by exact_mod_cast i.isLt
    rw [abs_of_nonpos (by have : (0 : ℚ) ≤ j.val := by positivity
                          linarith)]
    unfold crossLabel centered
    ring
  unfold weight sigmaOf
  simp only [Equiv.trans_apply]
  rcases bandBase k x with i | i <;> rcases bandBase k y with j | j
  · rfl
  · simpa [bandWeight] using hcross (τ.1 i) (τ.2 j)
  · rw [abs_sub_comm]
    simpa [bandWeight] using hcross (τ.1 j) (τ.2 i)
  · simp [bandWeight, labelDist]

private theorem label_moments (hk : 2 ≤ k) : LabelMoments k := by
  obtain ⟨hl, hr⟩ := band_ge_four hk
  let e := bandBase k
  have he {x y : G k} (h : x ≠ y) : e x ≠ e y := fun hxy => h (e.injective hxy)
  obtain ⟨hL, hR⟩ := cast_bandSizes k
  constructor
  · intro x y hxy
    simp_rw [avg_eq_expect, weight_eq_bandWeight]
    rw [bandWeight_mean hl hr _ _ (he hxy), hL, hR, bandBase_band, bandBase_band]
  · intro x y hxy
    simp_rw [avg_eq_expect, weight_eq_bandWeight]
    rw [bandWeight_square hl hr _ _ (he hxy), hL, hR, bandBase_band, bandBase_band]
  · intro x y z hxy hxz hyz
    simp_rw [avg_eq_expect, weight_eq_bandWeight]
    rw [bandWeight_adjacent hl hr _ _ _ (he hxy) (he hxz) (he hyz),
      hL, hR, bandBase_band, bandBase_band, bandBase_band]
  · intro x y z w hxy hxz hxw hyz hyw hzw
    simp_rw [avg_eq_expect, weight_eq_bandWeight]
    rw [bandWeight_disjoint hl hr _ _ _ _ (he hxy) (he hxz) (he hxw) (he hyz) (he hyw) (he hzw),
      hL, hR, bandBase_band, bandBase_band, bandBase_band, bandBase_band]


def signQ (b : Bool) : ℚ := if b then 1 else -1

def ind (b : Bool) (x : G k) : ℚ := if b = band x then 1 else 0

private theorem two_ind (b : Bool) (x : G k) :
    2 * ind b x = 1 + signQ b * (v x : ℚ) := by
  rcases v_sign x with h | h <;> cases b <;> norm_num [ind, band, low, h, signQ]

private theorem band_eval (x : G k) (f : Bool → ℚ) :
    (∑ b : Bool, ind b x * f b) = f (band x) := by
  cases h : band x <;> simp [ind, h]

private theorem sum_vQ (k : ℕ) : ∑ x : G k, (v x : ℚ) = s k := by
  exact_mod_cast sum_v k

private theorem corrQ (t : G k) (ht : t ≠ 0) :
    ∑ x : G k, (v x : ℚ) * (v (x+t) : ℚ) = 0 := by
  exact_mod_cast menon_corr_eq_zero ht

def pairCount (n s : ℚ) (a b : Bool) : ℚ :=
  (n + (signQ a + signQ b) * s) / 4

theorem pair_band_count {t : G k} (ht : t ≠ 0) (a b : Bool) :
    (∑ x : G k, ind a x * ind b (x+t)) = pairCount (n k) (s k) a b := by
  have h (x : G k) :
      4 * (ind a x * ind b (x+t)) =
        1 + signQ a * v x + signQ b * v (x+t) +
          (signQ a * signQ b) * ((v x : ℚ) * v (x+t)) := by
    calc
      _ = (2 * ind a x) * (2 * ind b (x+t)) := by ring
      _ = _ := by rw [two_ind, two_ind]; ring
  have hh := sum_congr (rfl : (univ : Finset (G k)) = univ) (fun x _ => h x)
  simp only [← mul_sum, sum_add_distrib, sum_shift t (fun x => (v x : ℚ)), sum_vQ,
    corrQ t ht, sum_const, card_univ, card_G, nsmul_eq_mul, mul_one] at hh
  unfold pairCount
  linarith

theorem pair_type_cardinality {t : G k} (ht : t ≠ 0) (a b : Bool) :
    (((univ : Finset (G k)).filter fun x => a = band x ∧ b = band (x+t)).card : ℚ) =
      pairCount (n k) (s k) a b := by
  rw [← Finset.sum_boole, ← pair_band_count ht]
  apply sum_congr rfl
  intro x _
  by_cases ha : a = band x <;> by_cases hb : b = band (x+t) <;> simp [ind, ha, hb]

private def tripleCount (n s w : ℚ) (a b c : Bool) : ℚ :=
  (n + (signQ a + signQ b + signQ c) * s + signQ a * signQ b * signQ c * w) / 8

private theorem triple_band_count {t : G k} (ht : t+t ≠ 0) (a b c : Bool) :
    (∑ x : G k, ind a x * ind b (x+t) * ind c (x+(t+t))) =
      tripleCount (n k) (s k) (w3 t) a b c := by
  let A := signQ a
  let B := signQ b
  let C := signQ c
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (zero_add _)
  have h (x : G k) :
      8 * (ind a x * ind b (x+t) * ind c (x+(t+t))) =
        1 + A*v x + B*v (x+t) + C*v (x+(t+t)) +
        A*B*((v x : ℚ)*v (x+t)) + A*C*((v x : ℚ)*v (x+(t+t))) +
        B*C*((v (x+t) : ℚ)*v (x+(t+t))) +
        A*B*C*((v x : ℚ)*v (x+t)*v (x+(t+t))) := by
    calc
      _ = (2 * ind a x) * (2 * ind b (x+t)) * (2 * ind c (x+(t+t))) := by ring
      _ = _ := by rw [two_ind, two_ind, two_ind]; dsimp [A,B,C]; ring
  have hshift : ∑ x : G k, (v (x+t) : ℚ) * v (x+(t+t)) = 0 := by
    simpa only [add_assoc] using
      (sum_shift t (fun x => (v x : ℚ) * v (x+t))).trans (corrQ t ht0)
  have hw : (∑ x : G k, (v x : ℚ)*v (x+t)*v (x+(t+t))) = w3 t := by
    unfold w3
    push_cast
    rfl
  have hh := sum_congr (rfl : (univ : Finset (G k)) = univ) (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, sum_shift t (fun x => (v x : ℚ)),
    sum_shift (t+t) (fun x => (v x : ℚ)), sum_vQ, corrQ t ht0, corrQ (t+t) ht,
    hshift, hw, sum_const, card_univ, card_G, nsmul_eq_mul, mul_one] at hh
  dsimp [A, B, C] at hh
  unfold tripleCount
  linarith

private theorem sum_pair_bands {t : G k} (ht : t ≠ 0)
    (f : Bool → Bool → ℚ) :
    (∑ x : G k, f (band x) (band (x+t))) =
      ∑ a : Bool, ∑ b : Bool, pairCount (n k) (s k) a b * f a b := by
  calc
    _ = ∑ x : G k, ∑ a : Bool, ∑ b : Bool,
        ind a x * ind b (x+t) * f a b := by
      simp_rw [mul_assoc, ← mul_sum, band_eval]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ x : G k,
        ind a x * ind b (x+t) * f a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [← sum_mul, pair_band_count ht]


private theorem sum_three_ap_bands {t : G k} (ht : t+t ≠ 0)
    (f : Bool → Bool → Bool → ℚ) :
    (∑ x : G k, f (band x) (band (x+t)) (band (x+(t+t)))) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        tripleCount (n k) (s k) (w3 t) a b c * f a b c := by
  let g (x : G k) (a b c : Bool) := ind a x * ind b (x+t) * ind c (x+(t+t)) * f a b c
  calc
    _ = ∑ x : G k, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, g x a b c := by
      simp_rw [g, mul_assoc, ← mul_sum, band_eval]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ x : G k, g x a b c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = _ := by simp_rw [g, ← sum_mul, triple_band_count ht]

theorem menon_zero_drift (hk : 2 ≤ k) {t : G k} (ht : t ≠ 0) :
    avg (fun τ => (D (sigmaOf τ) t : ℚ)) = (n k : ℚ) * (n k + 1) / 3 := by
  have H := label_moments hk
  simp_rw [cast_D, avg_sum, H.mean _ _ (shift_ne _ ht)]
  rw [sum_pair_bands ht]
  have hn : (n k : ℚ) = (s k : ℚ)^2 := by exact_mod_cast n_eq_sq k
  rw [show (∑ a : Bool, ∑ b : Bool, pairCount (n k) (s k) a b *
      pairMean (loQ k) (hiQ k) a b) =
      (n k : ℚ)^2/3 + (n k : ℚ)/6 + (s k : ℚ)^2/6 by
    unfold loQ hiQ
    simp only [Fintype.sum_bool, pairCount, signQ, if_true, if_false, Bool.false_eq_true, pairMean]
    ring]
  rw [← hn]
  ring

private theorem two_edge_sum_involution {t : G k} (ht : t ≠ 0) (h₂ : t+t = 0)
    (edge base : G k → G k → ℚ)
    (h : ∀ x y, y ≠ x → y ≠ x+t → y ≠ x-t → edge x y = base x y) :
    (∑ x, ∑ y, edge x y) = (∑ x, ∑ y, base x y) +
      (∑ x, (edge x x - base x x)) +
      (∑ x, (edge x (x+t) - base x (x+t))) := by
  have heq (x : G k) : x-t = x+t := by
    apply sub_eq_of_eq_add
    rw [add_assoc, h₂, add_zero]
  have hp (x y : G k) :
      edge x y = base x y + (if y = x then edge x x - base x x else 0) +
        (if y = x+t then edge x (x+t) - base x (x+t) else 0) := by
    by_cases hx : y = x
    · subst y
      simp [shift_ne x ht]
    by_cases hy : y = x+t
    · subst y
      simp [(shift_ne x ht).symm]
    simp [hx, hy, h x y hx hy (by rwa [heq])]
  calc
    _ = ∑ x, ∑ y, (base x y + (if y = x then edge x x - base x x else 0) +
        (if y = x+t then edge x (x+t) - base x (x+t) else 0)) :=
      sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hp x y))
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]

private def baseMoment (n s : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    pairCount n s a b * pairCount n s c d * disjointMoment ((n+s)/2) ((n-s)/2) a b c d

private def diagMoment (n s : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, pairCount n s a b *
    (pairSquare ((n+s)/2) ((n-s)/2) a b - disjointMoment ((n+s)/2) ((n-s)/2) a b a b)

private def overlapMoment (n s w : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, tripleCount n s w a b c *
    (adjacentMoment ((n+s)/2) ((n-s)/2) a b c - disjointMoment ((n+s)/2) ((n-s)/2) a b b c)

private theorem disjoint_reverse (l r : ℚ) (a b c d : Bool) :
    disjointMoment l r a b c d = disjointMoment l r a b d c := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

set_option maxHeartbeats 1000000 in
private theorem uncentered (H : LabelMoments k) {t : G k} (ht : t ≠ 0) :
    avg (fun τ => (D (sigmaOf τ) t : ℚ)^2) =
      baseMoment (n k) (s k) + diagMoment (n k) (s k) +
        if t+t = 0 then diagMoment (n k) (s k) else 2 * overlapMoment (n k) (s k) (w3 t) := by
  let edge (x y : G k) := avg (fun τ => weight τ x (x+t) * weight τ y (y+t))
  let base (x y : G k) :=
    disjointMoment (loQ k) (hiQ k) (band x) (band (x+t)) (band y) (band (y+t))
  have hdis (x y : G k) (hxy : y ≠ x) (hp' : y ≠ x+t) (hm : y ≠ x-t) :
      edge x y = base x y := by
    apply H.disjoint _ _ _ _ (shift_ne _ ht) hxy.symm _ hp'.symm _ (shift_ne _ ht)
    · intro e
      exact hm (eq_sub_of_add_eq e.symm)
    · exact fun e => hxy (add_right_cancel e.symm)
  have hbase :
      (∑ x, ∑ y, base x y) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        pairCount (n k) (s k) a b * pairCount (n k) (s k) c d * disjointMoment (loQ k) (hiQ k) a b c d := by
    calc
      _ = ∑ x : G k, ∑ c : Bool, ∑ d : Bool,
          pairCount (n k) (s k) c d * disjointMoment (loQ k) (hiQ k) (band x) (band (x+t)) c d := by
        exact sum_congr rfl (fun x _ => sum_pair_bands ht (disjointMoment (loQ k) (hiQ k) (band x) (band (x+t))))
      _ = ∑ c : Bool, ∑ d : Bool, ∑ x : G k,
          pairCount (n k) (s k) c d * disjointMoment (loQ k) (hiQ k) (band x) (band (x+t)) c d := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by
        simp_rw [← mul_sum, show ∀ c d : Bool,
          (∑ x : G k, disjointMoment (loQ k) (hiQ k) (band x) (band (x+t)) c d) =
          ∑ a : Bool, ∑ b : Bool, pairCount (n k) (s k) a b * disjointMoment (loQ k) (hiQ k) a b c d
          from fun c d => sum_pair_bands ht (fun a b => disjointMoment (loQ k) (hiQ k) a b c d), mul_sum]
        conv_lhs =>
          enter [2, c]
          rw [sum_comm]
          enter [2, a]
          rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intro d _
        ring
  have hdiag (x : G k) : edge x x = pairSquare (loQ k) (hiQ k) (band x) (band (x+t)) := by
    simpa only [edge, pow_two] using H.square x (x+t) (shift_ne x ht)
  have hd : (∑ x, (edge x x - base x x)) = diagMoment (n k) (s k) := by
    simp_rw [hdiag, base]
    exact sum_pair_bands ht (fun a b =>
      pairSquare (loQ k) (hiQ k) a b - disjointMoment (loQ k) (hiQ k) a b a b)
  have hc : avg (fun τ => (D (sigmaOf τ) t : ℚ)^2) = ∑ x, ∑ y, edge x y := by
    simp_rw [cast_D, pow_two, sum_mul, mul_sum, avg_sum, edge]
  rw [hc]
  by_cases h₂ : t+t = 0
  · rw [if_pos h₂, two_edge_sum_involution ht h₂ edge base hdis, hbase, hd]
    congr 1
    rw [← hd]
    apply sum_congr rfl
    intro x _
    have hxt : x+t+t = x := by rw [add_assoc, h₂, add_zero]
    simp only [edge, base, hxt, disjoint_reverse _ _ _ _ (band (x+t)) (band x)]
    congr 1
    congr 1
    funext τ
    rw [show weight τ (x+t) x = weight τ x (x+t) from abs_sub_comm _ _]
  · rw [if_neg h₂, two_edge_sum_correction ht h₂ edge base hdis, hbase, hd]
    have hpos (x : G k) : edge x (x+t) =
        adjacentMoment (loQ k) (hiQ k) (band x) (band (x+t)) (band (x+(t+t))) := by
      simpa only [edge, add_assoc] using
        H.adjacent x (x+t) (x+t+t) (shift_ne x ht)
          ((add_assoc x t t).symm ▸ shift_ne x h₂) (shift_ne _ ht)
    have hadj : (∑ x, (edge x (x-t) - base x (x-t))) = ∑ x, (edge x (x+t) - base x (x+t)) := by
      rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => edge x (x-t) - base x (x-t))]
      apply sum_congr rfl
      intro x _
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      dsimp [edge, base]
      rw [disjointMoment_swap]
      congr 1
      congr 1
      funext τ
      exact mul_comm _ _
    rw [hadj]
    have hOverlap : (∑ x, (edge x (x+t) - base x (x+t))) =
        overlapMoment (n k) (s k) (w3 t) := by
      simp_rw [hpos, base, add_assoc]
      exact sum_three_ap_bands h₂ (fun a b c =>
        adjacentMoment (loQ k) (hiQ k) a b c - disjointMoment (loQ k) (hiQ k) a b b c)
    rw [hOverlap]
    change baseMoment _ _ + diagMoment _ _ + _ + _ = _
    ring

def targetPolynomial (s : ℚ) : ℚ :=
  3*s^6 + 3*s^5 + 2*s^4 + 10*s^3 - 43*s^2 - 6*s + 24

private theorem centered_at (hk : 2 ≤ k) {t : G k} (ht : t ≠ 0) :
    avg (fun τ => ((D (sigmaOf τ) t : ℚ) - (n k : ℚ)*(n k+1)/3)^2) =
      baseMoment (n k) (s k) + 2 * diagMoment (n k) (s k) - ((n k : ℚ)*(n k+1)/3)^2 +
      if t+t ≠ 0 then 2 * overlapMoment (n k) (s k) (w3 t) - diagMoment (n k) (s k)
      else 0 := by
  let m : ℚ := (n k : ℚ)*(n k+1)/3
  change avg (fun τ => ((D (sigmaOf τ) t : ℚ) - m)^2) = _
  have havg :
      avg (fun τ => ((D (sigmaOf τ) t : ℚ) - m)^2) =
        avg (fun τ => (D (sigmaOf τ) t : ℚ)^2) -
          2 * m * avg (fun τ => (D (sigmaOf τ) t : ℚ)) + m^2 := by
    calc
      _ = avg (fun τ => (D (sigmaOf τ) t : ℚ)^2 -
          (2*m) * (D (sigmaOf τ) t : ℚ) + m^2) := by
        congr 1
        funext τ
        ring
      _ = _ := by
        have hconst := avg_const (k := k) (m^2)
        unfold avg at hconst ⊢
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc, hconst]
  rw [havg, menon_zero_drift hk ht, uncentered (label_moments hk) ht]
  change _ - 2 * m * m + m^2 = baseMoment _ _ + 2 * diagMoment _ _ - m^2 + _
  by_cases h : t+t = 0
  · rw [if_pos h, if_neg (not_not.mpr h)]
    ring
  · rw [if_neg h, if_pos h]
    ring

private theorem overlap_affine (n s w : ℚ) :
    overlapMoment n s w = overlapMoment n s 0 +
      (overlapMoment n s 1 - overlapMoment n s 0) * w := by
  simp [overlapMoment, tripleCount]
  ring

theorem menon_total_second_moment (hk : 2 ≤ k) :
    (∑ τ : ens k, ∑ t ∈ univ.erase (0 : G k),
      ((D (sigmaOf τ) t : ℚ) - (n k : ℚ)*(n k+1)/3)^2) =
      (Fintype.card (ens k) : ℚ) * ((s k : ℚ)^2 * targetPolynomial (s k) / 180) := by
  let N : ℚ := n k
  let S : ℚ := s k
  let T := (univ : Finset (G k)).erase 0
  let B := baseMoment N S + 2 * diagMoment N S - (N*(N+1)/3)^2
  let C := 2 * overlapMoment N S 0 - diagMoment N S
  let W := 2 * (overlapMoment N S 1 - overlapMoment N S 0)
  have hn : N = S^2 := by
    dsimp only [N, S]
    exact_mod_cast n_eq_sq k
  have hns : s k ≤ n k := Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 4) _
  have hn1 : 1 ≤ n k := Nat.one_le_pow _ _ (by decide)
  have htcard : (T.card : ℚ) = N-1 := by
    simp [T, N, card_erase_of_mem, Nat.cast_sub hn1]
  have hncard : ((noninv k).card : ℚ) = N-S := by
    simp [card_noninv, N, S, Nat.cast_sub hns]
  have hw : (∑ t ∈ noninv k, (w3 t : ℚ)) = -S^2 := by
    dsimp only [S]
    exact_mod_cast menon_W3_noninv (show 0 < k by omega)
  have hf : T.filter (fun t => t+t ≠ 0) = noninv k := by
    ext t
    simp only [T, noninv, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; exact h (zero_add _), h⟩⟩
  have havg : avg (fun τ => ∑ t ∈ T,
      ((D (sigmaOf τ) t : ℚ) - N*(N+1)/3)^2) = (N-1)*B + (N-S)*C + W*(-S^2) := by
    rw [avg_sum]
    calc
      _ = ∑ t ∈ T, (B + if t+t ≠ 0 then C + W*(w3 t : ℚ) else 0) := by
        apply sum_congr rfl
        intro t ht
        rw [centered_at hk (mem_erase.mp ht).1]
        change B + (if t+t ≠ 0 then 2 * overlapMoment N S (w3 t) - diagMoment N S else 0) = _
        by_cases h : t+t ≠ 0
        · rw [if_pos h, if_pos h, overlap_affine]
          dsimp [C, W]
          ring
        · rw [if_neg h, if_neg h]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, hf]
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, htcard, hncard, ← mul_sum, hw]
        ring
  have hpoly : (N-1)*B + (N-S)*C + W*(-S^2) = S^2 * targetPolynomial S / 180 := by
    dsimp only [B, C, W]
    rw [hn]
    simp [baseMoment, diagMoment, overlapMoment, targetPolynomial,
      pairCount, tripleCount, signQ, pairSquare, disjointMoment, adjacentMoment]
    ring
  have hpos : (Fintype.card (ens k) : ℚ) ≠ 0 := by positivity
  have h := (div_eq_iff hpos).mp (havg.trans hpoly)
  simpa only [mul_comm (S^2 * targetPolynomial S / 180)] using h

theorem exists_latin_imbalance_sq_le_pow_four (hk : 2 ≤ k) :
    ∃ L : Fin (4^k) → Fin (4^k) → Fin (4^k), IsLatin L ∧
      720 * (imbalance L)^2 ≤ (s k : ℚ)^6 * ((s k : ℚ)^2 - 1) * targetPolynomial (s k) := by
  have hm := menon_total_second_moment hk
  rw [← card_G k] at hm
  have he := exists_latin_of_total_second_moment_le (sigmaOf (k := k)) hm.le
  rw [card_G k] at he
  obtain ⟨L, hL, hb⟩ := he
  refine ⟨L, hL, ?_⟩
  have hn : (n k : ℚ) = (s k : ℚ)^2 := by exact_mod_cast n_eq_sq k
  change 4 * _ ≤ (n k : ℚ)^2 * ((n k : ℚ) - 1) * _ at hb
  rw [hn] at hb
  nlinarith only [hb]

theorem menon_pow_four_lt_cyclic (hk : 2 ≤ k) :
    ((s k : ℚ)^6 * ((s k : ℚ)^2 - 1) * targetPolynomial (s k)) / 720 <
      ((n k : ℚ)^3 * ((n k : ℚ) - 1)^2 * (n k + 1) * ((n k : ℚ) - 2)) / 90 := by
  let S : ℚ := s k
  have hs : 4 ≤ S := by
    dsimp only [S]
    exact_mod_cast s_ge_four hk
  have hn : (n k : ℚ) = S^2 := by
    dsimp only [S]
    exact_mod_cast n_eq_sq k
  change S^6 * (S^2-1) * targetPolynomial S / 720 <
    (n k : ℚ)^3 * ((n k : ℚ)-1)^2 * ((n k : ℚ)+1) * ((n k : ℚ)-2) / 90
  rw [hn]
  have hfactor : 0 < S^6 * (S^2-1) / 720 := by
    have hS : 0 < S := by linarith
    have hS2 : 0 < S^2-1 := by nlinarith
    positivity
  have hpoly : targetPolynomial S < 8*(S^2-1)*(S^2+1)*(S^2-2) := by
    let d := S-4
    have hd : 0 ≤ d := sub_nonneg.mpr hs
    have hS : S = d+4 := by dsimp [d]; ring
    rw [hS]
    unfold targetPolynomial
    nlinarith only [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4,
      pow_nonneg hd 5, pow_nonneg hd 6, hd]
  calc
    _ = (S^6*(S^2-1)/720) * targetPolynomial S := by ring
    _ < (S^6*(S^2-1)/720) * (8*(S^2-1)*(S^2+1)*(S^2-2)) :=
      mul_lt_mul_of_pos_left hpoly hfactor
    _ = _ := by ring


private theorem order_four_bound :
    ∃ L : Fin 4 → Fin 4 → Fin 4, IsLatin L ∧
      720 * (imbalance L)^2 ≤ (2 : ℚ)^6 * (2^2 - 1) * targetPolynomial 2 := by
  refine ⟨fun r c => r + c, ⟨?_, ?_⟩, ?_⟩
  · intro r
    exact (Equiv.addLeft r).bijective
  · intro c
    exact (Equiv.addRight c).bijective
  · have hI : imbalance (fun r c : Fin 4 => r+c) = 16/3 := by
      simp only [imbalance, rowDist, Fin.sum_univ_four, Fin.lt_def, Fin.ext_iff, Fin.val_add]
      norm_num
    norm_num [hI, targetPolynomial]

/-- Every positive exponent with `2^m ≡ 1 (mod 3)` gives a power of four.
The exponent `m / 2` determines the parameter in the same imbalance bound. -/
theorem exists_latin_imbalance_sq_le_even_prime_powers {m : ℕ} (hm : 1 ≤ m)
    (hmod : 2^m % 3 = 1) :
    ∃ L : Fin (2^m) → Fin (2^m) → Fin (2^m), IsLatin L ∧
      720 * (imbalance L)^2 ≤
        (s (m/2) : ℚ)^6 * ((s (m/2) : ℚ)^2 - 1) * targetPolynomial (s (m/2)) := by
  let k := m / 2
  have hfour (j : ℕ) : 4^j % 3 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have he : m = 2*k := by
    by_contra h
    have hm' : m = 2*k + 1 := by dsimp [k] at *; omega
    rw [hm', pow_succ, pow_mul, show (2 : ℕ)^2 = 4 by decide, Nat.mul_mod, hfour] at hmod
    contradiction
  have hp : 2^m = 4^k := by rw [he, pow_mul]; rfl
  rw [hp]
  change ∃ L : Fin (4^k) → Fin (4^k) → Fin (4^k), IsLatin L ∧
      720 * (imbalance L)^2 ≤ (s k : ℚ)^6 * ((s k : ℚ)^2 - 1) * targetPolynomial (s k)
  by_cases hk : 2 ≤ k
  · exact exists_latin_imbalance_sq_le_pow_four hk
  · have h : k = 1 := by omega
    rw [h]
    exact order_four_bound


end
end MenonPowerOfFourSecondMoment
