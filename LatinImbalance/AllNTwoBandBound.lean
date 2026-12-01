import LatinImbalance.Defs
import Mathlib

/-! # The all-order two-band bound for Latin square imbalance

Uses the label moment calculations from Track 20, the generic drift
calculation from Track 21, and the finite-field character sums from Track 19.
-/
set_option warningAsError true
open Finset
open scoped BigOperators
open OMA.S_aist_latin_square_imbalance_1_mod_3 (IsLatin rowDist imbalance)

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

def D {m : ℕ} (σ : F ≃ Fin m) (t : F) : ℤ :=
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
section Group

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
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
    (hl : 4 ≤ loSize v) (hr : 4 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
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
    rw [bandWeight_mean hl hr _ _, bandBase_band, bandBase_band]
    exact fun h => ht (by simpa using (bandBase v hv).injective h.symm)
  have hn : (loSize v : ℚ) + hiSize v = n := by exact_mod_cast bandSizes v hv
  simp_rw [meanD, hcast, Finset.expect_sum_comm, hmean]
  rw [sum_pair_bands]
  simp only [Fintype.sum_bool, pairMean, hn, N_LL, N_HH, N_LH, N_HL]
  ring

omit [DecidableEq G] in
theorem twoBand_drift_eq (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
    (hl : 4 ≤ loSize v) (hr : 4 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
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

def w3 (v : G → ℤ) (t : G) : ℤ := ∑ x, v x * v (x + t) * v (x + (t + t))

variable {v : G → ℤ} (hv : ∀ x, v x = 1 ∨ v x = -1)
def signQ (b : Bool) : ℚ := if b then 1 else -1

def ind (v : G → ℤ) (b : Bool) (x : G) : ℚ := if b = band v x then 1 else 0

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem two_ind (hv : ∀ x, v x = 1 ∨ v x = -1) (b : Bool) (x : G) :
    2 * ind v b x = 1 + signQ b * (v x : ℚ) := by
  rcases hv x with h | h <;> cases b <;> norm_num [ind, band, low, h, signQ]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem band_eval (x : G) (f : Bool → ℚ) :
    (∑ b : Bool, ind v b x * f b) = f (band v x) := by
  cases h : band v x <;> simp [ind, h]

omit [AddCommGroup G] [DecidableEq G] in
private theorem sum_vQ : ∑ x : G, (v x : ℚ) = sumV v := by simp [sumV]

omit [DecidableEq G] in
private theorem corrQ (t : G) :
    ∑ x : G, (v x : ℚ) * (v (x+t) : ℚ) = corr v t := by simp [corr]

def pairCountQ (N s c : ℚ) (a b : Bool) : ℚ :=
  (N + (signQ a + signQ b) * s + signQ a * signQ b * c) / 4

omit [DecidableEq G] in
theorem pair_band_count (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G) (a b : Bool) :
    (∑ x : G, ind v a x * ind v b (x+t)) = pairCountQ n (sumV v) (corr v t) a b := by
  have h (x : G) :
      4 * (ind v a x * ind v b (x+t)) =
        1 + signQ a * v x + signQ b * v (x+t) +
          (signQ a * signQ b) * ((v x : ℚ) * v (x+t)) := by
    calc
      _ = (2 * ind v a x) * (2 * ind v b (x+t)) := by ring
      _ = _ := by rw [two_ind hv, two_ind hv]; ring
  have hh := sum_congr (rfl : (univ : Finset (G)) = univ) (fun x _ => h x)
  simp only [← mul_sum, sum_add_distrib, sum_shift t (fun x => (v x : ℚ)), sum_vQ,
    corrQ t, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  unfold pairCountQ
  linarith

private def tripleCountQ (N s c₁ c₂ w : ℚ) (a b c : Bool) : ℚ :=
  (N + (signQ a + signQ b + signQ c) * s + (signQ a * signQ b + signQ b * signQ c) * c₁ + signQ a * signQ c * c₂ + signQ a * signQ b * signQ c * w) / 8

omit [DecidableEq G] in
private theorem triple_band_count (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G) (a b c : Bool) :
    (∑ x : G, ind v a x * ind v b (x+t) * ind v c (x+(t+t))) =
      tripleCountQ n (sumV v) (corr v t) (corr v (t+t)) (w3 v t) a b c := by
  let A := signQ a
  let B := signQ b
  let C := signQ c
  have h (x : G) :
      8 * (ind v a x * ind v b (x+t) * ind v c (x+(t+t))) =
        1 + A*v x + B*v (x+t) + C*v (x+(t+t)) +
        A*B*((v x : ℚ)*v (x+t)) + A*C*((v x : ℚ)*v (x+(t+t))) +
        B*C*((v (x+t) : ℚ)*v (x+(t+t))) +
        A*B*C*((v x : ℚ)*v (x+t)*v (x+(t+t))) := by
    calc
      _ = (2 * ind v a x) * (2 * ind v b (x+t)) * (2 * ind v c (x+(t+t))) := by ring
      _ = _ := by rw [two_ind hv, two_ind hv, two_ind hv]; dsimp [A,B,C]; ring
  have hshift : ∑ x : G, (v (x+t) : ℚ) * v (x+(t+t)) = corr v t := by
    simpa only [add_assoc] using
      (sum_shift t (fun x => (v x : ℚ) * v (x+t))).trans (corrQ t)
  have hw : (∑ x : G, (v x : ℚ)*v (x+t)*v (x+(t+t))) = w3 v t := by
    unfold w3
    push_cast
    rfl
  have hh := sum_congr (rfl : (univ : Finset (G)) = univ) (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, sum_shift t (fun x => (v x : ℚ)),
    sum_shift (t+t) (fun x => (v x : ℚ)), sum_vQ, corrQ t, corrQ (t+t),
    hshift, hw, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  dsimp [A, B, C] at hh
  unfold tripleCountQ
  linarith

omit [DecidableEq G] in
private theorem sum_pair_bandsQ (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G)
    (f : Bool → Bool → ℚ) :
    (∑ x : G, f (band v x) (band v (x+t))) =
      ∑ a : Bool, ∑ b : Bool, pairCountQ n (sumV v) (corr v t) a b * f a b := by
  calc
    _ = ∑ x : G, ∑ a : Bool, ∑ b : Bool,
        ind v a x * ind v b (x+t) * f a b := by
      simp_rw [mul_assoc, ← mul_sum, band_eval]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ x : G,
        ind v a x * ind v b (x+t) * f a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [← sum_mul, pair_band_count hv t]


omit [DecidableEq G] in
private theorem sum_three_ap_bands (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G)
    (f : Bool → Bool → Bool → ℚ) :
    (∑ x : G, f (band v x) (band v (x+t)) (band v (x+(t+t)))) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        tripleCountQ n (sumV v) (corr v t) (corr v (t+t)) (w3 v t) a b c * f a b c := by
  let g (x : G) (a b c : Bool) := ind v a x * ind v b (x+t) * ind v c (x+(t+t)) * f a b c
  calc
    _ = ∑ x : G, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, g x a b c := by
      simp_rw [g, mul_assoc, ← mul_sum, band_eval]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ x : G, g x a b c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = _ := by simp_rw [g, ← sum_mul, triple_band_count hv t]

local notation "loQ" => ((n : ℚ) + (sumV v : ℚ)) / 2
local notation "hiQ" => ((n : ℚ) - (sumV v : ℚ)) / 2

omit [AddCommGroup G] [DecidableEq G] in
private theorem cast_bandSizes (hv : ∀ x, v x = 1 ∨ v x = -1) : (loSize v : ℚ) = loQ ∧ (hiSize v : ℚ) = hiQ := by
  have hN : (loSize v : ℚ) + hiSize v = n := by exact_mod_cast bandSizes v hv
  have hS : (sumV v : ℚ) = (loSize v : ℚ) - hiSize v := by exact_mod_cast sumV_eq v hv
  constructor <;> linarith

omit [DecidableEq G] in
private theorem cast_D (τ : ens v) (t : G) :
    (D (sigmaOf v hv τ) t : ℚ) = ∑ x : G, weight hv τ x (x+t) := by
  unfold D weight
  push_cast
  rfl
private structure LabelMoments : Prop where
  mean (x y : G) (hxy : x ≠ y) :
    (𝔼 τ : ens v, weight hv τ x y) = pairMean loQ hiQ (band v x) (band v y)
  square (x y : G) (hxy : x ≠ y) :
    (𝔼 τ : ens v, weight hv τ x y ^ 2) = pairSquare loQ hiQ (band v x) (band v y)
  adjacent (x y z : G) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (𝔼 τ : ens v, weight hv τ x y * weight hv τ y z) =
      adjacentMoment loQ hiQ (band v x) (band v y) (band v z)
  disjoint (x y z w : G)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (𝔼 τ : ens v, weight hv τ x y * weight hv τ z w) =
      disjointMoment loQ hiQ (band v x) (band v y) (band v z) (band v w)

omit [Fintype G] [DecidableEq G] in
private theorem shift_ne (x : G) {t : G} (ht : t ≠ 0) : x ≠ x+t :=
  fun h => ht (add_left_cancel (h.symm.trans (add_zero x).symm))

private theorem disjointMoment_swap (l r : ℚ) (a b c d : Bool) :
    disjointMoment l r a b c d = disjointMoment l r c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

omit [AddCommGroup G] [DecidableEq G] in
private theorem label_moments (hl : 4 ≤ loSize v) (hr : 4 ≤ hiSize v) : LabelMoments hv := by
  let e := bandBase v hv
  have he {x y : G} (h : x ≠ y) : e x ≠ e y := fun hxy => h (e.injective hxy)
  obtain ⟨hL, hR⟩ := cast_bandSizes hv
  constructor
  · intro x y hxy
    simp_rw [weight_eq_bandWeight]
    rw [bandWeight_mean hl hr _ _ (he hxy), hL, hR, bandBase_band, bandBase_band]
  · intro x y hxy
    simp_rw [weight_eq_bandWeight]
    rw [bandWeight_square hl hr _ _ (he hxy), hL, hR, bandBase_band, bandBase_band]
  · intro x y z hxy hxz hyz
    simp_rw [weight_eq_bandWeight]
    rw [bandWeight_adjacent hl hr _ _ _ (he hxy) (he hxz) (he hyz),
      hL, hR, bandBase_band, bandBase_band, bandBase_band]
  · intro x y z w hxy hxz hxw hyz hyw hzw
    simp_rw [weight_eq_bandWeight]
    rw [bandWeight_disjoint hl hr _ _ _ _ (he hxy) (he hxz) (he hxw) (he hyz) (he hyw) (he hzw),
      hL, hR, bandBase_band, bandBase_band, bandBase_band, bandBase_band]

private theorem two_edge_sum_involution {t : G} (ht : t ≠ 0) (h₂ : t+t = 0)
    (edge base : G → G → ℚ)
    (h : ∀ x y, y ≠ x → y ≠ x+t → y ≠ x-t → edge x y = base x y) :
    (∑ x, ∑ y, edge x y) = (∑ x, ∑ y, base x y) +
      (∑ x, (edge x x - base x x)) +
      (∑ x, (edge x (x+t) - base x (x+t))) := by
  have heq (x : G) : x-t = x+t := by
    apply sub_eq_of_eq_add
    rw [add_assoc, h₂, add_zero]
  have hp (x y : G) :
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

private def baseMoment (N s c₁ : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    pairCountQ N s c₁ a b * pairCountQ N s c₁ c d * disjointMoment ((N+s)/2) ((N-s)/2) a b c d

private def diagMoment (N s c₁ : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, pairCountQ N s c₁ a b *
    (pairSquare ((N+s)/2) ((N-s)/2) a b - disjointMoment ((N+s)/2) ((N-s)/2) a b a b)

private def overlapMoment (N s c₁ c₂ w : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, tripleCountQ N s c₁ c₂ w a b c *
    (adjacentMoment ((N+s)/2) ((N-s)/2) a b c - disjointMoment ((N+s)/2) ((N-s)/2) a b b c)

private theorem disjoint_reverse (l r : ℚ) (a b c d : Bool) :
    disjointMoment l r a b c d = disjointMoment l r a b d c := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

set_option maxHeartbeats 1000000 in
private theorem uncentered (H : LabelMoments hv) {t : G} (ht : t ≠ 0) :
    (𝔼 τ : ens v, (D (sigmaOf v hv τ) t : ℚ)^2) =
      baseMoment n (sumV v) (corr v t) + diagMoment n (sumV v) (corr v t) +
        if t+t = 0 then diagMoment n (sumV v) (corr v t) else 2 * overlapMoment n (sumV v) (corr v t) (corr v (t+t)) (w3 v t) := by
  let edge (x y : G) := (𝔼 τ : ens v, weight hv τ x (x+t) * weight hv τ y (y+t))
  let base (x y : G) :=
    disjointMoment loQ hiQ (band v x) (band v (x+t)) (band v y) (band v (y+t))
  have hdis (x y : G) (hxy : y ≠ x) (hp' : y ≠ x+t) (hm : y ≠ x-t) :
      edge x y = base x y := by
    apply H.disjoint _ _ _ _ (shift_ne _ ht) hxy.symm _ hp'.symm _ (shift_ne _ ht)
    · intro e
      exact hm (eq_sub_of_add_eq e.symm)
    · exact fun e => hxy (add_right_cancel e.symm)
  have hbase :
      (∑ x, ∑ y, base x y) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        pairCountQ n (sumV v) (corr v t) a b * pairCountQ n (sumV v) (corr v t) c d * disjointMoment loQ hiQ a b c d := by
    calc
      _ = ∑ x : G, ∑ c : Bool, ∑ d : Bool,
          pairCountQ n (sumV v) (corr v t) c d * disjointMoment loQ hiQ (band v x) (band v (x+t)) c d := by
        exact sum_congr rfl (fun x _ => sum_pair_bandsQ hv t (disjointMoment loQ hiQ (band v x) (band v (x+t))))
      _ = ∑ c : Bool, ∑ d : Bool, ∑ x : G,
          pairCountQ n (sumV v) (corr v t) c d * disjointMoment loQ hiQ (band v x) (band v (x+t)) c d := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by
        simp_rw [← mul_sum, show ∀ c d : Bool,
          (∑ x : G, disjointMoment loQ hiQ (band v x) (band v (x+t)) c d) =
          ∑ a : Bool, ∑ b : Bool, pairCountQ n (sumV v) (corr v t) a b * disjointMoment loQ hiQ a b c d
          from fun c d => sum_pair_bandsQ hv t (fun a b => disjointMoment loQ hiQ a b c d), mul_sum]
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
  have hdiag (x : G) : edge x x = pairSquare loQ hiQ (band v x) (band v (x+t)) := by
    simpa only [edge, pow_two] using H.square x (x+t) (shift_ne x ht)
  have hd : (∑ x, (edge x x - base x x)) = diagMoment n (sumV v) (corr v t) := by
    simp_rw [hdiag, base]
    exact sum_pair_bandsQ hv t (fun a b =>
      pairSquare loQ hiQ a b - disjointMoment loQ hiQ a b a b)
  have hc : (𝔼 τ : ens v, (D (sigmaOf v hv τ) t : ℚ)^2) = ∑ x, ∑ y, edge x y := by
    simp_rw [cast_D hv, pow_two, sum_mul, mul_sum, Finset.expect_sum_comm, edge]
  rw [hc]
  by_cases h₂ : t+t = 0
  · rw [if_pos h₂, two_edge_sum_involution ht h₂ edge base hdis, hbase, hd]
    congr 1
    rw [← hd]
    apply sum_congr rfl
    intro x _
    have hxt : x+t+t = x := by rw [add_assoc, h₂, add_zero]
    simp only [edge, base, hxt, disjoint_reverse _ _ _ _ (band v (x+t)) (band v x)]
    congr 1
    congr 1
    funext τ
    rw [show weight hv τ (x+t) x = weight hv τ x (x+t) from abs_sub_comm _ _]
  · rw [if_neg h₂, two_edge_sum_correction ht h₂ edge base hdis, hbase, hd]
    have hpos (x : G) : edge x (x+t) =
        adjacentMoment loQ hiQ (band v x) (band v (x+t)) (band v (x+(t+t))) := by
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
        overlapMoment n (sumV v) (corr v t) (corr v (t+t)) (w3 v t) := by
      simp_rw [hpos, base, add_assoc]
      exact sum_three_ap_bands hv t (fun a b c =>
        adjacentMoment loQ hiQ a b c - disjointMoment loQ hiQ a b b c)
    rw [hOverlap]
    change baseMoment _ _ _ + diagMoment _ _ _ + _ + _ = _
    ring

private def meanMoment (N S C : ℚ) : ℚ :=
  ∑ a : Bool, ∑ b : Bool, pairCountQ N S C a b * pairMean ((N+S)/2) ((N-S)/2) a b

private theorem mean_poly (N S C : ℚ) :
    6 * meanMoment N S C = 2*N^2 + N + S^2 - (N-1)*C := by
  simp [meanMoment, pairCountQ, signQ, pairMean]
  ring

def Apoly (N S : ℚ) := 3*N^3 + N^2 + 7*N*S^2 - 10*N - 11*S^2
def Bpoly (N S : ℚ) := N^2 - 4*N - 7*S^2 - 12
def Cpoly (N S : ℚ) := 2*N^2 + 3*N + 2*S^2 - 2
def Dpoly (N S : ℚ) := S*(4*N + 3)
def Epoly (N S C : ℚ) := N^3 + 5*N*S^2 - 4*N + (N^2 + S^2 - 4)*C

private theorem var_poly_noninv (N S C C₂ W : ℚ) :
    180 * (baseMoment N S C + diagMoment N S C + 2 * overlapMoment N S C C₂ W -
      meanMoment N S C ^ 2) =
      Apoly N S + Bpoly N S * C + Cpoly N S * C₂ + Dpoly N S * W - 4*(N+2)*C^2 := by
  simp [baseMoment, diagMoment, overlapMoment, meanMoment, pairCountQ, tripleCountQ, signQ,
    pairMean, pairSquare, adjacentMoment, disjointMoment,
    Apoly, Bpoly, Cpoly, Dpoly]
  ring

private theorem var_poly_inv (N S C : ℚ) :
    180 * (baseMoment N S C + 2 * diagMoment N S C - meanMoment N S C ^ 2) =
      Apoly N S + Bpoly N S * C + Cpoly N S * N + Dpoly N S * S - 4*(N+2)*C^2 +
        Epoly N S C := by
  simp [baseMoment, diagMoment, meanMoment, pairCountQ, signQ,
    pairMean, pairSquare, disjointMoment, Apoly, Bpoly, Cpoly, Dpoly, Epoly]
  ring

def Var (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1) (t : G) : ℚ :=
  𝔼 τ : ens v, ((D (sigmaOf v hv τ) t : ℚ) - meanD v hv t)^2

omit [DecidableEq G] in
private theorem w3_involution (hv : ∀ x, v x = 1 ∨ v x = -1) {t : G} (ht : t+t = 0) : w3 v t = sumV v := by
  unfold w3 sumV
  rw [← sum_shift t v]
  apply sum_congr rfl
  intro x _
  have hs : v x * v x = 1 := by rcases hv x with h | h <;> simp [h]
  rw [ht, add_zero, mul_right_comm, hs, one_mul]

omit [DecidableEq G] in
private theorem variance_expand (t : G) : Var v hv t =
    (𝔼 τ : ens v, (D (sigmaOf v hv τ) t : ℚ)^2) - meanD v hv t ^ 2 := by
  let X (τ : ens v) : ℚ := D (sigmaOf v hv τ) t
  let μ := meanD v hv t
  change (𝔼 τ : ens v, (X τ - μ)^2) = (𝔼 τ : ens v, X τ ^ 2) - μ ^ 2
  have h (τ : ens v) : (X τ - μ)^2 = X τ ^ 2 - (2*μ)*X τ + μ^2 := by ring
  simp_rw [h, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Fintype.expect_const]
  change _ - (2*μ)*μ + μ^2 = _ - μ^2
  ring

/-- Exact variance at a nonzero shift of the two-band ensemble. -/
theorem var_shift (hl : 4 ≤ loSize v) (hr : 4 ≤ hiSize v) {t : G} (ht : t ≠ 0) :
    180 * Var v hv t =
      Apoly n (sumV v) + Bpoly n (sumV v) * corr v t + Cpoly n (sumV v) * corr v (t+t) +
        Dpoly n (sumV v) * w3 v t - 4*((n : ℚ)+2)*(corr v t : ℚ)^2 +
        if t+t = 0 then Epoly n (sumV v) (corr v t) else 0 := by
  have hm : meanD v hv t = meanMoment n (sumV v) (corr v t) := by
    linarith [twoBand_drift_eq v hv hl hr ht,
      mean_poly n (sumV v) (corr v t)]
  rw [variance_expand hv, uncentered hv (label_moments hv hl hr) ht, hm]
  by_cases h : t+t = 0
  · rw [if_pos h, if_pos h, w3_involution hv h, h, corr_zero v hv, Int.cast_natCast,
      show ∀ a b : ℚ, a+b+b = a+2*b from fun a b => by ring]
    exact var_poly_inv _ _ _
  · rw [if_neg h, if_neg h, add_zero]
    exact var_poly_noninv _ _ _ _ _

end Group
namespace Paley
section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

omit [DecidableEq F] in

private abbrev χ (x : F) := quadraticChar F x

private theorem char_mul (x y : F) : χ (x * y) = χ x * χ y :=
  map_mul (quadraticChar (F)) x y

theorem triple_char_sum (hp : ringChar F ≠ 2) :
    ∑ x : F, ∑ t : F, χ x * χ (x + t) * χ (x + 2 * t) = 0 := by
  let C : ℤ := ∑ u : F, χ (1 + u) * χ (1 + 2 * u)
  have h (x : F) : (∑ t : F, χ x * χ (x + t) * χ (x + 2 * t)) = χ x * C := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
    have he (u : F) :
        χ x * χ (x + x * u) * χ (x + 2 * (x * u)) =
          χ x * (χ (1 + u) * χ (1 + 2 * u)) := by
      rw [show x + x * u = x * (1 + u) by ring,
        show x + 2 * (x * u) = x * (1 + 2 * u) by ring, char_mul, char_mul]
      linear_combination (χ x * χ (1 + u) * χ (1 + 2 * u)) * quadraticChar_sq_one hx
    simp only [Equiv.mulLeft₀_apply, he, ← mul_sum, C]
  simp_rw [h, ← sum_mul, quadraticChar_sum_zero (hp), zero_mul]

def v (x : F) : ℤ := if x = 0 then -1 else χ x

omit [Fintype F] [DecidableEq F] in
private theorem two_ne_zero (hp : ringChar F ≠ 2) : (2 : F) ≠ 0 :=
  fun h => hp (((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd h)).resolve_left
    CharP.ringChar_ne_one)

private theorem triple_boundary (hp : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) (x : F) :
    v x * v (x + t) * v (x + 2 * t) =
      χ x * χ (x + t) * χ (x + 2 * t) -
        (if x = 0 then χ (2 : F) else 0) -
        (if x = -t then χ (-1 : F) else 0) -
        (if x = -(2 * t) then χ (2 : F) else 0) := by
  have h2 := mul_ne_zero (two_ne_zero hp) ht
  have ha : -(2 * t) + t = -t := by ring
  have hb : (-t : F) + 2 * t = t := by ring
  have hne : -t ≠ -(2 * t) := by
    intro h
    have he : t = 0 := by linear_combination h
    exact ht he
  have hc : χ t * χ (2 * t) = χ (2 : F) := by
    rw [char_mul]
    linear_combination χ (2 : F) * quadraticChar_sq_one ht
  have hd : χ (-t) * χ t = χ (-1 : F) := by
    rw [show -t = (-1) * t by ring, char_mul]
    linear_combination χ (-1 : F) * quadraticChar_sq_one ht
  have he : χ (-(2 * t)) * χ (-t) = χ (2 : F) := by
    rw [show -(2 * t) = 2 * (-t) by ring, char_mul]
    linear_combination χ (2 : F) * quadraticChar_sq_one (neg_ne_zero.mpr ht)
  by_cases hx : x = 0
  · subst x
    simp [v, ht, h2, neg_mul]
    exact hc
  by_cases hy : x = -t
  · subst x
    simp [v, ht, hne, hb]
    exact hd
  by_cases hz : x = -(2 * t)
  · subst x
    simp [v, ht, h2, Ne.symm hne, ha]
    exact he
  have hxt : x + t ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
  have hx2t : x + 2 * t ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  simp [v, hx, hy, hz, hxt, hx2t]

theorem signed_three_ap_sum (hp : ringChar F ≠ 2) :
    ∑ t ∈ univ.erase (0 : F), ∑ x : F, v x * v (x + t) * v (x + 2 * t) =
      -((q : ℤ) - 1) * (χ (-1 : F) + 2 * χ (2 : F)) := by
  let term (t x : F) := χ x * χ (x + t) * χ (x + 2 * t)
  have h0 : ∑ x, term 0 x = 0 := by
    have h (x : F) : term 0 x = χ x := by
      by_cases hx : x = 0
      · simp [term, hx]
      simp only [term, mul_zero, add_zero]
      linear_combination χ x * quadraticChar_sq_one hx
    simp_rw [h, quadraticChar_sum_zero (hp)]
  have hF : ∑ t ∈ univ.erase 0, ∑ x, term t x = 0 := by
    rw [← add_zero (∑ t ∈ univ.erase 0, ∑ x, term t x), ← h0,
      sum_erase_add _ _ (mem_univ _), sum_comm]
    exact (triple_char_sum hp).trans h0.symm
  have hcard : ((univ.erase (0 : F)).card : ℤ) = (q : ℤ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub (card_one_le (F := F)), Nat.cast_one]
  calc
    _ = ∑ t ∈ univ.erase (0 : F), ((∑ x, term t x) - (χ (-1 : F) + 2 * χ (2 : F))) := by
      apply sum_congr rfl
      intro t ht
      simp_rw [triple_boundary hp (mem_erase.mp ht).1]
      simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, term]
      ring
    _ = _ := by
      simp only [sum_sub_distrib, hF, sum_const, nsmul_eq_mul, hcard]
      ring

theorem qc_inv (a : F) : quadraticChar F a⁻¹ = quadraticChar F a := by
  by_cases ha : a = 0
  · simp [ha]
  · have h1 : quadraticChar F a ^ 2 = 1 := quadraticChar_sq_one ha
    have h2 : quadraticChar F a⁻¹ * quadraticChar F a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    calc quadraticChar F a⁻¹ = quadraticChar F a⁻¹ * (quadraticChar F a ^ 2) := by
          rw [h1, mul_one]
      _ = (quadraticChar F a⁻¹ * quadraticChar F a) * quadraticChar F a := by ring
      _ = quadraticChar F a := by rw [h2, one_mul]

/-- `J(χ,χ) = -χ(-1)` for the quadratic character. -/
theorem jac (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (1 - x) = - quadraticChar F (-1) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [jacobiSum] at h
  have hi : ∀ x : F, (quadraticChar F)⁻¹ (1 - x) = quadraticChar F (1 - x) := fun x => by
    rw [MulChar.inv_apply', qc_inv]
  simp_rw [hi] at h
  exact h

/-- **Jacobsthal sum**: `∑ₓ χ(x) χ(x+t) = -1` for `t ≠ 0`. -/
theorem jacobsthal (hF : ringChar F ≠ 2) (t : F) (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + t) = -1 := by
  have e : ∑ x : F, quadraticChar F x * quadraticChar F (x + t) =
      ∑ y : F, quadraticChar F (-t * y) * quadraticChar F (-t * y + t) := by
    refine (Fintype.sum_bijective (fun y => -t * y) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨fun a b h => ?_, fun x => ⟨-t⁻¹ * x, ?_⟩⟩
    · have hn : -t ≠ 0 := neg_ne_zero.mpr ht
      exact mul_left_cancel₀ hn h
    · simp only; field_simp
  rw [e]
  have key : ∀ y : F, quadraticChar F (-t * y) * quadraticChar F (-t * y + t) =
      quadraticChar F (-1) * (quadraticChar F y * quadraticChar F (1 - y)) := by
    intro y
    have h1 : -t * y + t = t * (1 - y) := by ring
    have h2 : -t * y = (-1) * t * y := by ring
    rw [h1, h2, map_mul, map_mul, map_mul]
    have := quadraticChar_sq_one ht
    linear_combination (quadraticChar F (-1) * quadraticChar F y * quadraticChar F (1 - y)) * this
  simp_rw [key, ← Finset.mul_sum, jac hF]
  have := quadraticChar_sq_one (show (-1 : F) ≠ 0 by simp)
  linear_combination -this
/-- The autocorrelation of the signed Paley bands at a nonzero shift. -/
theorem corr_v (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    ∑ x : F, v x * v (x + t) = -1 - (1 + χ (-1 : F)) * χ t := by
  have h (x : F) : v x * v (x + t) =
      χ x * χ (x + t) - (if x = 0 then χ t else 0) -
        (if x = -t then χ (-t) else 0) := by
    by_cases hx : x = 0
    · subst x
      simp [v, ht]
    by_cases hy : x = -t
    · subst x
      simp [v, ht]
    have hz : x + t ≠ 0 := fun hz => hy (eq_neg_of_add_eq_zero_left hz)
    simp [v, hx, hy, hz]
  simp_rw [h, sum_sub_distrib, jacobsthal ho t ht]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [show -t = (-1) * t by ring, char_mul]
  ring
end FiniteField
end Paley

/-- The number of distinct prime factors. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

structure Layer where
  G : Type
  [grp : AddCommGroup G]
  [fin : Fintype G]
  [dec : DecidableEq G]
  v : G → ℤ
  hv : ∀ x, v x = 1 ∨ v x = -1

attribute [instance] Layer.grp Layer.fin Layer.dec

namespace Layer

variable (L : Layer)
def N : ℕ := Fintype.card L.G
def s : ℤ := sumV L.v
def c (t : L.G) : ℤ := corr L.v t
def w (t : L.G) : ℤ := w3 L.v t
def A1 : ℤ := ∑ t, |L.c t|
def W : ℤ := ∑ t, L.w t
def X : ℤ := ∑ t, L.c (t+t)
def I : ℤ := ∑ t : L.G, if t+t = 0 then 1 else 0

structure Good (K e : ℤ) : Prop where
  s_sq : L.s ^ 2 ≤ L.N
  A1_le : L.A1 ≤ K * L.N
  W_le : |L.W| ≤ K * L.N
  X_sq : L.X ^ 2 ≤ e * (L.N : ℤ) ^ 3
  I_sq : L.I ^ 2 ≤ e * L.N

def prod (A B : Layer) : Layer where
  G := A.G × B.G
  v x := A.v x.1 * B.v x.2
  hv x := by rcases A.hv x.1 with h | h <;> rcases B.hv x.2 with h' | h' <;> simp [h, h']

private theorem sum_prod_mul {α β} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    ∑ p : α × β, f p.1 * g p.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

variable (A B : Layer)

theorem N_prod : (A.prod B).N = A.N * B.N := Fintype.card_prod _ _
theorem s_prod : (A.prod B).s = A.s * B.s := sum_prod_mul A.v B.v

theorem c_prod (t : A.G × B.G) : (A.prod B).c t = A.c t.1 * B.c t.2 := by
  unfold c corr
  rw [← sum_prod_mul]
  apply sum_congr rfl
  intro x _
  change A.v x.1 * B.v x.2 * (A.v (x.1+t.1) * B.v (x.2+t.2)) = _
  ring

theorem w_prod (t : A.G × B.G) : (A.prod B).w t = A.w t.1 * B.w t.2 := by
  unfold w w3
  rw [← sum_prod_mul]
  apply sum_congr rfl
  intro x _
  change A.v x.1 * B.v x.2 * (A.v (x.1+t.1) * B.v (x.2+t.2)) *
    (A.v (x.1+(t.1+t.1)) * B.v (x.2+(t.2+t.2))) = _
  ring

theorem A1_prod : (A.prod B).A1 = A.A1 * B.A1 := by
  change (∑ t : A.G × B.G, |(A.prod B).c t|) = _
  simp_rw [c_prod, abs_mul]
  exact sum_prod_mul (fun t => |A.c t|) (fun t => |B.c t|)

theorem W_prod : (A.prod B).W = A.W * B.W := by
  change (∑ t : A.G × B.G, (A.prod B).w t) = _
  simp_rw [w_prod]
  exact sum_prod_mul (A.w) (B.w)

theorem X_prod : (A.prod B).X = A.X * B.X := by
  change (∑ t : A.G × B.G, (A.prod B).c (t.1+t.1,t.2+t.2)) = _
  simp_rw [c_prod]
  exact sum_prod_mul (fun t => A.c (t+t)) (fun t => B.c (t+t))

theorem I_prod : (A.prod B).I = A.I * B.I := by
  unfold I
  rw [← sum_prod_mul]
  apply sum_congr rfl
  intro t _
  change (if (t.1+t.1,t.2+t.2) = (0,0) then (1 : ℤ) else 0) = _
  by_cases h₁ : t.1+t.1 = 0 <;> by_cases h₂ : t.2+t.2 = 0 <;>
    simp [Prod.ext_iff, h₁, h₂]

theorem Good.prod {A B : Layer} {K₁ K₂ e₁ e₂ : ℤ}
    (ha : A.Good K₁ e₁) (hb : B.Good K₂ e₂) (hk : 0 ≤ K₁) (he : 0 ≤ e₁) :
    (A.prod B).Good (K₁*K₂) (e₁*e₂) := by
  constructor
  · simpa [s_prod, N_prod, mul_pow] using
      mul_le_mul ha.s_sq hb.s_sq (sq_nonneg _) (Int.natCast_nonneg _)
  · rw [A1_prod, N_prod, Nat.cast_mul, mul_mul_mul_comm K₁ K₂]
    exact mul_le_mul ha.A1_le hb.A1_le (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [W_prod, abs_mul, N_prod, Nat.cast_mul, mul_mul_mul_comm K₁ K₂]
    exact mul_le_mul ha.W_le hb.W_le (abs_nonneg _) (by positivity)
  · rw [X_prod, N_prod, Nat.cast_mul, mul_pow, mul_pow, mul_mul_mul_comm e₁ e₂]
    exact mul_le_mul ha.X_sq hb.X_sq (sq_nonneg _) (by positivity)
  · rw [I_prod, N_prod, Nat.cast_mul, mul_pow, mul_mul_mul_comm e₁ e₂]
    exact mul_le_mul ha.I_sq hb.I_sq (sq_nonneg _) (by positivity)

theorem Good.mono {L : Layer} {K e K' e' : ℤ} (h : L.Good K e) (hk : K ≤ K') (he : e ≤ e') :
    L.Good K' e' :=
  ⟨h.s_sq, h.A1_le.trans (by gcongr), h.W_le.trans (by gcongr),
    h.X_sq.trans (by gcongr), h.I_sq.trans (by gcongr)⟩

def unitL : Layer where
  G := ZMod 1
  v _ := 1
  hv _ := Or.inl rfl

def z2L : Layer where
  G := ZMod 2
  v x := if x = 0 then 1 else -1
  hv x := by split <;> decide

def z4L : Layer where
  G := ZMod 4
  v x := if x = 3 then -1 else 1
  hv x := by split <;> decide

private theorem unit_good : unitL.Good 1 1 := by
  constructor <;> decide

private theorem z2_good : z2L.Good 2 2 := by
  constructor <;> decide

private theorem z4_good : z4L.Good 1 1 := by
  constructor <;> decide

def L2 : ℕ → Layer
  | 0 => unitL
  | 1 => z2L
  | a+2 => z4L.prod (L2 a)

private theorem L2_good : ∀ a : ℕ, (L2 a).N = 2^a ∧ (L2 a).Good 2 2
  | 0 => ⟨rfl, unit_good.mono (by decide) (by decide)⟩
  | 1 => ⟨rfl, z2_good⟩
  | a+2 => by
    obtain ⟨hn, hg⟩ := L2_good a
    change (z4L.prod (L2 a)).N = _ ∧ (z4L.prod (L2 a)).Good 2 2
    constructor
    · rw [N_prod, hn, show z4L.N = 4 from rfl, pow_add]
      ring
    · simpa using z4_good.prod hg (by decide) (by decide)

section FieldLayer
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def fieldL : Layer where
  G := F
  v := Paley.v
  hv x := by
    by_cases h : x = 0
    · simp [Paley.v, h]
    · simpa [Paley.v, h] using quadraticChar_dichotomy (F := F) h

private theorem field_s (hp : ringChar F ≠ 2) : (fieldL F).s = -1 := by
  change ∑ x : F, Paley.v x = _
  rw [← sum_erase_add univ _ (mem_univ (0 : F))]
  have hz : ∑ x ∈ univ.erase (0 : F), quadraticChar F x = 0 := by
    simpa using (sum_erase_add univ (quadraticChar F) (mem_univ (0 : F))).trans
      (quadraticChar_sum_zero hp)
  simp_rw [Paley.v]
  rw [sum_congr rfl (fun x hx => if_neg (mem_erase.mp hx).1), hz]
  simp

private theorem char_abs (x : F) : |quadraticChar F x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy (F := F) hx with h | h <;> simp [h]

private theorem field_good (hp : ringChar F ≠ 2) : (fieldL F).Good 4 1 := by
  let L := fieldL F
  have hn : (1 : ℤ) ≤ L.N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hs : L.s = -1 := field_s F hp
  have hc : L.c 0 = L.N := corr_zero L.v L.hv
  have hv : ∀ x : F, Paley.v x = 1 ∨ Paley.v x = -1 := L.hv
  have htwo : (2 : F) ≠ 0 := Paley.two_ne_zero hp
  have hzero (t : F) : t+t = 0 ↔ t = 0 := by
    rw [← two_mul, mul_eq_zero, or_iff_right htwo]
  constructor
  · rw [hs]; norm_num; exact_mod_cast hn
  · change L.A1 ≤ _
    unfold A1
    rw [← sum_erase_add univ (fun t => |L.c t|) (mem_univ (0 : L.G)), hc, abs_of_nonneg (by positivity)]
    have h : ∀ t ∈ univ.erase (0 : F), |L.c t| ≤ 3 := by
      intro t ht
      change |∑ x : F, Paley.v x * Paley.v (x+t)| ≤ 3
      rw [Paley.corr_v hp (mem_erase.mp ht).1]
      rcases quadraticChar_dichotomy (F := F) (show (-1 : F) ≠ 0 by simp) with h | h <;>
        rcases quadraticChar_dichotomy (F := F) (mem_erase.mp ht).1 with j | j <;> norm_num [h,j]
    calc
      _ ≤ (∑ _ ∈ univ.erase (0 : F), (3 : ℤ)) + L.N := by gcongr; exact sum_le_sum h
      _ ≤ _ := by
        have hcard : (univ.erase (0 : F)).card ≤ L.N := card_le_card (erase_subset _ _)
        simp only [sum_const, nsmul_eq_mul]
        exact_mod_cast (show (univ.erase (0 : F)).card * 3 + L.N ≤ 4 * L.N by omega)
  · change |∑ t : F, w3 Paley.v t| ≤ 4 * (Fintype.card F : ℤ)
    rw [← sum_erase_add univ (w3 (Paley.v : F → ℤ)) (mem_univ (0 : F))]
    have hw : w3 (Paley.v : F → ℤ) 0 = -1 :=
      (w3_involution L.hv (zero_add (0 : F))).trans hs
    have hW : ∑ t ∈ univ.erase (0 : F), w3 Paley.v t =
        -((Fintype.card F : ℤ)-1)*(quadraticChar F (-1) + 2*quadraticChar F 2) := by
      simpa only [w3, two_mul] using Paley.signed_three_ap_sum hp
    rw [hw, hW]
    have hchar : |quadraticChar F (-1) + 2 * quadraticChar F 2| ≤ 3 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
      linarith [char_abs F (-1), char_abs F 2]
    have hq : (0 : ℤ) ≤ (Fintype.card F : ℤ)-1 := sub_nonneg.mpr hn
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hq]
    calc
      _ ≤ ((Fintype.card F : ℤ)-1)*3 + |(-1 : ℤ)| := by
        gcongr
      _ ≤ _ := by norm_num; omega
  · change (∑ t : F, corr Paley.v (t+t)) ^ 2 ≤ 1 * (Fintype.card F : ℤ)^3
    have hx : (∑ t : F, corr Paley.v (t+t)) = 1 := by
      simp_rw [← two_mul]
      refine (Equiv.sum_comp (Equiv.mulLeft₀ 2 htwo) (corr Paley.v)).trans ?_
      rw [← sum_erase_add univ (corr Paley.v) (mem_univ (0 : F)),
        sum_corr_eq Paley.v hv, corr_zero Paley.v hv]
      change L.s ^ 2 - (L.N : ℤ) + L.N = _
      rw [hs]; ring
    rw [hx]; norm_num
    exact one_le_pow₀ hn
  · change L.I ^ 2 ≤ _
    have hi : L.I = 1 := by
      change (∑ t : F, if t+t = 0 then (1 : ℤ) else 0) = 1
      simp [hzero]
    rw [hi]; norm_num; exact_mod_cast hn

end FieldLayer

private theorem odd_layer (m : ℕ) : Odd m → ∃ L : Layer, L.N = m ∧ L.Good (4 ^ omega m) 1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => intro _; exact ⟨unitL, rfl, by simpa [omega] using unit_good⟩
  | prime_pow p k hp hk =>
    intro hodd
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd (2 : ℕ)) ((Nat.odd_pow_iff hk.ne').mp hodd)
    let F := GaloisField p k
    let : Fintype F := Fintype.ofFinite F
    let : DecidableEq F := Classical.decEq F
    refine ⟨fieldL F, ?_, ?_⟩
    · change Fintype.card F = _
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p k hk.ne'
    · simpa [omega, Nat.primeFactors_prime_pow hk.ne' hp] using
        field_good F (by rwa [ringChar.eq F p])
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    obtain ⟨A, hA, hgA⟩ := iha (Nat.odd_mul.mp hodd).1
    obtain ⟨B, hB, hgB⟩ := ihb (Nat.odd_mul.mp hodd).2
    have hω : omega (a*b) = omega a + omega b := by
      simp [omega, hab.primeFactors_mul,
        card_union_of_disjoint hab.disjoint_primeFactors]
    refine ⟨A.prod B, by rw [N_prod, hA, hB], ?_⟩
    simpa [hω, pow_add] using hgA.prod hgB (by positivity) (by decide)

theorem layer_exists (n : ℕ) (hn : n ≠ 0) : ∃ L : Layer, L.N = n ∧ L.Good (2 * 4 ^ omega n) 2 := by
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨M,hM,hgM⟩ := odd_layer m hm
  obtain ⟨h2,hg2⟩ := L2_good a
  have hω : omega m ≤ omega (2^a*m) :=
    card_le_card (Nat.primeFactors_mono (dvd_mul_left m _) hn)
  refine ⟨(L2 a).prod M, by rw [N_prod, h2, hM], ?_⟩
  have h := hg2.prod hgM (by decide : (0 : ℤ) ≤ 2) (by decide)
  exact h.mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hω) (by norm_num)) (by decide)

end Layer

section Estimates

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable (v : G → ℤ) (hv : ∀ x, v x = 1 ∨ v x = -1)
local notation "N" => (Fintype.card G : ℚ)
local notation "S" => (sumV v : ℚ)
local notation "T" => (univ.erase (0 : G))

omit [DecidableEq G] in
include hv in
private theorem abs_corr_le (t : G) : |corr v t| ≤ (Fintype.card G : ℤ) := by
  unfold corr
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hv' (x : G) : |v x| = 1 := by rcases hv x with h | h <;> simp [h]
  simp [abs_mul, hv']

omit [DecidableEq G] [AddCommGroup G] in
include hv in
private theorem bands_large (hn : 16 ≤ Fintype.card G) (hs : S^2 ≤ N) :
    4 ≤ loSize v ∧ 4 ≤ hiSize v := by
  obtain ⟨hl, hr⟩ := cast_bandSizes hv
  have hnq : 16 ≤ N := by exact_mod_cast hn
  have h₁ : (4 : ℚ) ≤ loSize v := by
    by_contra! h
    have h' : S < -8 := by linarith
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1-S by linarith)]
  have h₂ : (4 : ℚ) ≤ hiSize v := by
    by_contra! h
    have h' : 8 < S := by linarith
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < S+1 by linarith)]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem var_upper (hn : 16 ≤ Fintype.card G) (hs : S^2 ≤ N) {t : G} (ht : t ≠ 0) :
    180 * Var v hv t ≤ Apoly N S + Bpoly N S * corr v t +
      Cpoly N S * corr v (t+t) + Dpoly N S * w3 v t +
      if t+t = 0 then 3*N^3 else 0 := by
  obtain ⟨hl, hr⟩ := bands_large v hv hn hs
  rw [var_shift hv hl hr ht]
  have hnq : 16 ≤ N := by exact_mod_cast hn
  have hpen : 0 ≤ 4*(N+2)*(corr v t : ℚ)^2 := by positivity
  by_cases h : t+t = 0
  · simp only [if_pos h]
    have hc : (corr v t : ℚ) ≤ N := by
      exact_mod_cast (le_abs_self (corr v t)).trans (abs_corr_le v hv t)
    have hmul := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ N^2+S^2-4 by nlinarith [sq_nonneg (N-16)])
    have hsn := mul_le_mul_of_nonneg_left hs (show 0 ≤ N by positivity)
    have hcube : 6*N^2 ≤ N^3 := by
      nlinarith [mul_nonneg (show 0 ≤ N-6 by linarith) (sq_nonneg N)]
    unfold Epoly
    linarith only [hpen, hmul, hsn, hcube]
  · simp only [if_neg h, add_zero]
    linarith

private theorem summed_var (hn : 16 ≤ Fintype.card G) (hs : S^2 ≤ N) :
    180 * ∑ t ∈ T, Var v hv t ≤
      3*N^4 + 5*N^3 + 3*N^2*(∑ t, (corr v (t+t) : ℚ)) +
      5*N*|S| * |∑ t, (w3 v t : ℚ)| + 3*N^3*(∑ t : G, if t+t=0 then (1:ℚ) else 0) := by
  let X : ℚ := ∑ t, (corr v (t+t) : ℚ)
  let W : ℚ := ∑ t, (w3 v t : ℚ)
  let I : ℚ := ∑ t : G, if t+t=0 then (1:ℚ) else 0
  have hN : 16 ≤ N := by exact_mod_cast hn
  have h0 : 0 ≤ N := by positivity
  have hcard : (Finset.card T : ℚ) = N-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hc : ∑ t ∈ T, (corr v t : ℚ) = S^2-N := by exact_mod_cast sum_corr_eq v hv
  have hx : ∑ t ∈ T, (corr v (t+t) : ℚ) = X-N := by
    have h := sum_erase_add univ (fun t : G => (corr v (t+t) : ℚ)) (mem_univ 0)
    simpa only [zero_add, corr_zero v hv, Int.cast_natCast, eq_sub_iff_add_eq] using h
  have hw : ∑ t ∈ T, (w3 v t : ℚ) = W-S := by
    have h := sum_erase_add univ (fun t : G => (w3 v t : ℚ)) (mem_univ 0)
    simpa only [w3_involution hv (zero_add (0 : G)), eq_sub_iff_add_eq] using h
  have hi : ∑ t ∈ T, (if t+t=0 then (1:ℚ) else 0) = I-1 := by
    have h := sum_erase_add univ (fun t : G => if t+t=0 then (1:ℚ) else 0) (mem_univ 0)
    apply eq_sub_iff_add_eq.mpr
    rw [show (if (0 : G)+0=0 then (1:ℚ) else 0) = 1 by simp] at h
    exact h
  have hX : 0 ≤ X := by dsimp [X]; exact_mod_cast sum_corr_double_nonneg v
  have hA : (N-1)*Apoly N S ≤ 3*N^4+5*N^3 := by
    calc
      _ ≤ (N-1)*(3*N^3+8*N^2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        unfold Apoly
        nlinarith [mul_le_mul_of_nonneg_left hs h0, sq_nonneg S]
      _ ≤ _ := by nlinarith [sq_nonneg N]
  have hB : Bpoly N S * (S^2-N) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hs)
    unfold Bpoly
    nlinarith [mul_nonneg (show 0 ≤ N-12 by linarith) (show 0 ≤ N+1 by positivity)]
  have hC : Cpoly N S * (X-N) ≤ 3*N^2*X := by
    have hC0 : 0 ≤ Cpoly N S := by
      unfold Cpoly
      nlinarith [sq_nonneg N, sq_nonneg S]
    calc
      _ ≤ Cpoly N S * X := by gcongr; exact sub_le_self _ h0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hX
        unfold Cpoly
        nlinarith [mul_nonneg h0 (show 0 ≤ N-5 by linarith)]
  have hD : Dpoly N S * (W-S) ≤ 5*N*|S| * |W| := by
    have hSW : S*W ≤ |S| * |W| := by rw [← abs_mul]; exact le_abs_self _
    have hF : 0 ≤ 4*N+3 := by positivity
    calc
      _ ≤ (4*N+3)*(S*W) := by
        unfold Dpoly
        nlinarith [mul_nonneg hF (sq_nonneg S)]
      _ ≤ (4*N+3)*(|S| * |W|) := mul_le_mul_of_nonneg_left hSW hF
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hI : 3*N^3*(I-1) ≤ 3*N^3*I :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ = ∑ t ∈ T, 180 * Var v hv t := mul_sum ..
    _ ≤ ∑ t ∈ T, (Apoly N S + Bpoly N S * corr v t +
        Cpoly N S * corr v (t+t) + Dpoly N S * w3 v t +
        3*N^3*(if t+t=0 then (1:ℚ) else 0)) := by
      apply sum_le_sum
      intro t ht
      have hu := var_upper v hv hn hs (mem_erase.mp ht).1
      by_cases h : t+t=0 <;> simpa [h] using hu
    _ = (N-1)*Apoly N S + Bpoly N S*(S^2-N) + Cpoly N S*(X-N) +
        Dpoly N S*(W-S) + 3*N^3*(I-1) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, hc, hx, hw, hi]
    _ ≤ _ := by change _ ≤ 3*N^4 + 5*N^3 + 3*N^2*X + 5*N*|S| * |W| + 3*N^3*I; linarith

private theorem summed_drift (hn : 16 ≤ Fintype.card G) (hs : S^2 ≤ N) :
    6 * ∑ t ∈ T, |meanD v hv t - N*(N+1)/3| ≤
      (N-1)*N + (N-1)*∑ t, |(corr v t : ℚ)| := by
  obtain ⟨hl, hr⟩ := bands_large v hv hn hs
  have hN : 16 ≤ N := by exact_mod_cast hn
  have hcard : (Finset.card T : ℚ) = N-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hN1 : 0 ≤ N-1 := by linarith
  calc
    _ = ∑ t ∈ T, |6*(meanD v hv t - N*(N+1)/3)| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 6), mul_sum]
    _ ≤ ∑ t ∈ T, (N+(N-1)*|(corr v t : ℚ)|) := by
      apply sum_le_sum
      intro t ht
      rw [twoBand_drift_eq v hv hl hr (mem_erase.mp ht).1]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_mul, abs_of_nonneg hN1]
      linarith [sq_nonneg S]
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hN1
      exact sum_le_sum_of_subset_of_nonneg (erase_subset ..)
        (fun t _ _ => abs_nonneg (corr v t : ℚ))

end Estimates

section Averaging
variable {G E : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype E] [Nonempty E]
local notation "N" => (Fintype.card G : ℝ)
local notation "T" => (univ.erase (0 : G))

private theorem exists_latin_abs (σ : E → G ≃ Fin (Fintype.card G))
    (μ : G → ℝ) (V : G → ℝ)
    (hV : ∀ t, V t = 𝔼 τ : E, ((D (σ τ) t : ℝ)-μ t)^2) :
    ∃ L : Fin (Fintype.card G) → Fin (Fintype.card G) → Fin (Fintype.card G),
      IsLatin L ∧ (imbalance L : ℝ) ≤ N/2 *
        ((∑ t ∈ T, |μ t-N*(N+1)/3|) + Real.sqrt ((N-1)*∑ t ∈ T, V t)) := by
  let Y (τ : E) (t : G) := (D (σ τ) t : ℝ)-μ t
  let e : ℝ := Fintype.card E
  let A := ∑ τ : E, ∑ t ∈ T, |Y τ t|
  let B := (N-1)*∑ t ∈ T, V t
  have he : 0 ≤ e := by positivity
  have hN : 1 ≤ Fintype.card G := card_one_le
  have hcard : (Finset.card T : ℝ) = N-1 := by
    simp [card_erase_of_mem, Nat.cast_sub hN]
  have hV' (t : G) : e * V t = ∑ τ : E, Y τ t ^ 2 := by
    rw [hV, Fintype.card_mul_expect]
  have hVs : 0 ≤ ∑ t ∈ T, V t := by
    apply sum_nonneg
    intro t _
    apply nonneg_of_mul_nonneg_left _ (show 0 < e by dsimp [e]; positivity)
    rw [mul_comm, hV']
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg (by rw [← hcard]; positivity) hVs
  have hcs := sum_mul_sq_le_sq_mul_sq (univ ×ˢ T : Finset (E × G))
    (fun _ => (1:ℝ)) (fun p => |Y p.1 p.2|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs,
    card_product, card_univ, Nat.cast_mul, hcard, sum_product] at hcs
  have hsum : (∑ τ : E, ∑ t ∈ T, Y τ t ^ 2) = e * ∑ t ∈ T, V t := by
    rw [sum_comm]
    simp_rw [← hV', ← mul_sum]
  rw [hsum] at hcs
  have hA2 : A ^ 2 ≤ (e * Real.sqrt B)^2 := by
    rw [mul_pow, Real.sq_sqrt hB]
    exact hcs.trans_eq (by dsimp [B,e]; ring)
  have hA : A ≤ e * Real.sqrt B :=
    (abs_le_of_sq_le_sq' hA2 (by positivity)).2
  let drift := ∑ t ∈ T, |μ t-N*(N+1)/3|
  have htotal : (∑ τ : E, ∑ t ∈ T, |(D (σ τ) t : ℝ)-N*(N+1)/3|) ≤
      ∑ _ : E, (drift + Real.sqrt B) := by
    calc
      _ ≤ ∑ τ : E, ∑ t ∈ T, (|Y τ t| + |μ t-N*(N+1)/3|) := by
        apply sum_le_sum
        intro τ _
        apply sum_le_sum
        intro t _
        rw [show (D (σ τ) t : ℝ)-N*(N+1)/3 = Y τ t + (μ t-N*(N+1)/3) by dsimp [Y]; ring]
        exact abs_add_le ..
      _ = A + e*drift := by simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, A, e, drift]
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← show (Fintype.card E : ℝ) = e from rfl]
        change A + e*drift ≤ e*(drift + Real.sqrt B)
        linarith only [hA]
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty htotal
  refine ⟨cyclicSquare (σ τ), cyclicSquare_isLatin _, ?_⟩
  have hcast := congrArg (fun x : ℚ => (x : ℝ)) (cyclic_imbalance (σ τ))
  push_cast at hcast
  rw [hcast]
  exact mul_le_mul_of_nonneg_left hτ (by positivity)

end Averaging

private theorem final_real (R K V Dr : ℝ) (hR : 4 ≤ R) (hK : 0 ≤ K)
    (hV : 180 * V ≤ 3*R^8 + 14*R^7 + 5*K*R^5) (hD : 6 * Dr ≤ (K+1) * R^4) :
    R^2/2 * (Dr + Real.sqrt (R^2 * V)) ≤ R^7 / Real.sqrt 240 + (K+3) * R^6 / 10 := by
  let u := Real.sqrt 60
  have hu : 0 < u := Real.sqrt_pos.2 (by norm_num)
  have hu2 : u^2 = 60 := Real.sq_sqrt (by norm_num)
  have hu' : u ≤ 31/4 := (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  have h240 : Real.sqrt 240 = 2*u := by
    rw [show (240:ℝ) = 4*60 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num [u]
  have hR0 : 0 ≤ R := by linarith
  let a := R^4/u
  let b := u*(14*R^3+5*K*R)/360
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : 2*a*b = (14*R^7+5*K*R^5)/180 := by
    dsimp [a,b]
    field_simp
    ring
  have ha2 : a^2 = R^8/60 := by
    dsimp [a]; rw [div_pow, hu2]; ring
  have hroot : Real.sqrt V ≤ a+b := by
    apply Real.sqrt_le_iff.2
    exact ⟨add_nonneg ha hb, by nlinarith only [ha2, hab, hV, sq_nonneg b]⟩
  have h4 : R^4 ≤ R^6/16 := by
    have hsq : 16 ≤ R^2 := by nlinarith [mul_nonneg (show 0 ≤ R-4 by linarith) hR0]
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ R^4 by positivity)]
  have hKu := mul_le_mul_of_nonneg_left h4 hK
  have hub := mul_le_mul_of_nonneg_right hu' (show 0 ≤ 14*R^6+5*K*R^4 by positivity)
  rw [h240, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0]
  calc
    _ ≤ R^2/2 * ((K+1)*R^4/6 + R*(a+b)) := by
      gcongr
      linarith only [hD]
    _ = R^7/(2*u) + u*(14*R^6+5*K*R^4)/720 + (K+1)*R^6/12 := by
      dsimp [a,b]; ring
    _ ≤ _ := by
      linarith only [hub, hKu, show 0 ≤ R^6 by positivity, show 0 ≤ K*R^6 by positivity]

private theorem generic_bound (L : Layer) (hn : 16 ≤ L.N) (K : ℤ)
    (hK : 0 ≤ K) (h : L.Good K 2) :
    ∃ lat : Fin L.N → Fin L.N → Fin L.N, IsLatin lat ∧
      (imbalance lat : ℝ) ≤ (Real.sqrt L.N)^7 / Real.sqrt 240 +
        ((K : ℝ)+3)*(Real.sqrt L.N)^6/10 := by
  let N : ℝ := L.N
  let R := Real.sqrt N
  let T := univ.erase (0 : L.G)
  let μ (t : L.G) : ℝ := meanD L.v L.hv t
  let V (t : L.G) : ℝ := Var L.v L.hv t
  let Vtotal := ∑ t ∈ T, V t
  let Dr := ∑ t ∈ T, |μ t-N*(N+1)/3|
  let σ := sigmaOf L.v L.hv
  have hV (t : L.G) : V t = 𝔼 τ : ens L.v, ((D (σ τ) t : ℝ)-μ t)^2 := by
    simp only [V, Var, Finset.expect_eq_sum_div_card]
    push_cast
    rfl
  obtain ⟨lat, hlat, hlatb⟩ := exists_latin_abs σ μ V hV
  have hN : 16 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  have hsq : R^2 = N := Real.sq_sqrt (by positivity)
  have hR : 4 ≤ R := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hN
  have hR0 : 0 ≤ R := by linarith
  have hs : (L.s : ℚ)^2 ≤ (L.N : ℚ) := by exact_mod_cast h.s_sq
  have hsR : |(L.s : ℝ)| ≤ R := by
    apply abs_le_of_sq_le_sq _ hR0
    rw [hsq]
    dsimp [N]
    exact_mod_cast h.s_sq
  have hX : (L.X : ℝ) ≤ 2*R^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hx : (L.X : ℝ)^2 ≤ 2*N^3 := by dsimp [N]; exact_mod_cast h.X_sq
    rw [← hsq] at hx
    nlinarith only [hx, show 0 ≤ R^6 by positivity]
  have hI : (L.I : ℝ) ≤ 2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    have hi : (L.I : ℝ)^2 ≤ 2*N := by dsimp [N]; exact_mod_cast h.I_sq
    rw [← hsq] at hi
    nlinarith only [hi, sq_nonneg R]
  have hW : |(L.W : ℝ)| ≤ (K : ℝ)*N := by dsimp [N]; exact_mod_cast h.W_le
  have hA : (L.A1 : ℝ) ≤ (K : ℝ)*N := by dsimp [N]; exact_mod_cast h.A1_le
  have hiCast (t : L.G) :
      ((if t+t=0 then (1:ℤ) else 0 : ℤ) : ℝ) = if t+t=0 then 1 else 0 := by
    split <;> norm_num
  have hiCastQ (t : L.G) :
      ((if t+t=0 then (1:ℚ) else 0 : ℚ) : ℝ) = if t+t=0 then 1 else 0 := by
    split <;> norm_num
  have hvar : 180*Vtotal ≤
      3*N^4 + 5*N^3 + 3*N^2*(L.X : ℝ) + 5*N*|(L.s : ℝ)| *|(L.W : ℝ)| +
      3*N^3*(L.I : ℝ) := by
    have hq := summed_var L.v L.hv hn hs
    have hr := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at hr
    simpa only [Vtotal, V, N, Layer.N, Layer.X, Layer.c, Layer.s, Layer.W, Layer.w, Layer.I, T, Int.cast_sum, hiCast, hiCastQ] using hr
  have hdr : 6*Dr ≤ (N-1)*N + (N-1)*(L.A1 : ℝ) := by
    have hr := (Rat.cast_le (K := ℝ)).2 (summed_drift L.v L.hv hn hs)
    push_cast at hr
    simpa only [Dr, μ, N, Layer.N, Layer.A1, T, Layer.c, Int.cast_sum, Int.cast_abs] using hr
  have hv0 : 0 ≤ Vtotal := by
    apply sum_nonneg
    intro t _
    rw [hV, Finset.expect_eq_sum_div_card]
    positivity
  have hvar' : 180*Vtotal ≤ 3*R^8 + 14*R^7 + 5*(K : ℝ)*R^5 := by
    calc
      _ ≤ 3*N^4 + 5*N^3 + 3*N^2*(2*R^3) + 5*N*R*((K : ℝ)*N) + 3*N^3*(2*R) := by
        refine hvar.trans ?_
        gcongr
      _ ≤ _ := by
        rw [← hsq]
        nlinarith only [mul_nonneg (show 0 ≤ 2*R-5 by linarith) (show 0 ≤ R^6 by positivity)]
  have hdr' : 6*Dr ≤ ((K : ℝ)+1)*R^4 := by
    have hp : 0 ≤ N-1 := by linarith
    calc
      _ ≤ (N-1)*N + (N-1)*((K : ℝ)*N) :=
        hdr.trans (add_le_add_right (mul_le_mul_of_nonneg_left hA hp) _)
      _ ≤ N*N + N*((K : ℝ)*N) := by gcongr <;> linarith
      _ = _ := by rw [← hsq]; ring
  refine ⟨lat, hlat, hlatb.trans ?_⟩
  change N/2*(Dr + Real.sqrt ((N-1)*Vtotal)) ≤ _
  calc
    _ ≤ N/2*(Dr + Real.sqrt (N*Vtotal)) := by
      gcongr
      linarith
    _ ≤ _ := by rw [← hsq]; exact final_real R K Vtotal Dr hR hK' hvar' hdr'

private theorem omega_bound (n : ℕ) (hn : n ≠ 0) : 64 ^ omega n ≤ 2 ^ 108 * n := by
  let pf := n.primeFactors
  let S := pf.filter (· < 64)
  let T := pf.filter (¬ · < 64)
  have hS : S.card ≤ 18 := by
    calc
      _ ≤ ((range 64).filter Nat.Prime).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp, hlt⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hp⟩
      _ = 18 := by decide
  have hT : 64 ^ T.card ≤ n := by
    calc
      _ = ∏ _ ∈ T, (64 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ T, p := by
        apply prod_le_prod'
        intro p hp
        exact Nat.le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ pf, p := by
        apply prod_le_prod_of_subset_of_one_le' (filter_subset ..)
        intro p hp _
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  calc
    _ = ∏ _ ∈ pf, (64 : ℕ) := (prod_const _).symm
    _ = 64 ^ S.card * 64 ^ T.card := by
      rw [← prod_filter_mul_prod_filter_not pf (· < 64)]
      simp only [S, T, prod_const]
    _ ≤ 64 ^ 18 * n := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS) hT
    _ = _ := by norm_num

private theorem sqrt_pow_seven (n : ℕ) :
    (Real.sqrt n)^7 = (n : ℝ)^((7 : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private theorem sqrt_pow_six (n : ℕ) : (Real.sqrt n)^6 = (n : ℝ)^3 := by
  rw [show (6 : ℕ) = 2*3 by decide, pow_mul, Real.sq_sqrt (by positivity)]

/-- Explicit two-band bound for every order at least sixteen. -/
theorem theoremG_explicit (n : ℕ) (hn : 16 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (imbalance L : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 2) / Real.sqrt 240 + 4 ^ omega n * (n : ℝ) ^ 3 / 2 := by
  obtain ⟨L, hL, hgood⟩ := Layer.layer_exists n (by omega)
  subst n
  obtain ⟨lat, hLatin, hBound⟩ := generic_bound L hn (2*4^omega L.N) (by positivity) hgood
  rw [sqrt_pow_seven, sqrt_pow_six] at hBound
  push_cast at hBound
  refine ⟨lat, hLatin, hBound.trans ?_⟩
  have hω : (1 : ℝ) ≤ 4^omega L.N := one_le_pow₀ (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hω) (show 0 ≤ (L.N : ℝ)^3 by positivity)]

/-- The asymptotic two-band bound holds across all sufficiently large orders. -/
theorem theoremG (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (imbalance L : ℝ) ≤ (1 / Real.sqrt 240 + ε) * (n : ℝ) ^ ((7 : ℝ) / 2) := by
  refine ⟨max 16 ⌈(2:ℝ)^210/ε^6⌉₊, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨L, hL, hb⟩ := theoremG_explicit n hn16
  have ht : (2 : ℝ)^210 ≤ ε^6*(n : ℝ) := by
    have hceil : ((2:ℝ)^210/ε^6) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hceil
  have hw : (64 : ℝ)^omega n ≤ (2:ℝ)^108*(n : ℝ) := by exact_mod_cast omega_bound n (by omega)
  have hQ6 : ((4:ℝ)^omega n)^6 ≤ (2*ε*Real.sqrt n)^6 := by
    calc
      _ = ((64:ℝ)^omega n)^2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (omega n), pow_mul, mul_comm (omega n), pow_mul]
        norm_num
      _ ≤ ((2:ℝ)^108*(n:ℝ))^2 := by gcongr
      _ ≤ (2*ε*Real.sqrt n)^6 := by
        rw [mul_pow, mul_pow, sqrt_pow_six]
        norm_num
        nlinarith only [mul_le_mul_of_nonneg_left ht
          (show 0 ≤ (64:ℝ)*(n:ℝ)^2 by positivity)]
  have hQ : (4:ℝ)^omega n ≤ 2*ε*Real.sqrt n :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp hQ6
  refine ⟨L, hL, hb.trans ?_⟩
  rw [← sqrt_pow_seven, ← sqrt_pow_six]
  let R := Real.sqrt (n : ℝ)
  change R^7 / Real.sqrt 240 + (4:ℝ)^omega n * R^6 / 2 ≤ (1 / Real.sqrt 240 + ε)*R^7
  change (4:ℝ)^omega n ≤ 2*ε*R at hQ
  calc
    _ ≤ R^7 / Real.sqrt 240 + (2*ε*R)*R^6/2 := by gcongr
    _ = _ := by ring

/-- The two-band bound is strictly below the cyclic second-moment benchmark eventually. -/
theorem theoremG_beats_cyclic :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (imbalance L : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 2) / (3 * Real.sqrt 10) := by
  let a := 1 / Real.sqrt 240
  let b := 1 / (3 * Real.sqrt 10)
  have ha : 0 < Real.sqrt (240:ℝ) := by positivity
  have hb : 0 < 3 * Real.sqrt (10:ℝ) := by positivity
  have hba : a < b := by
    apply (div_lt_div_iff₀ ha hb).2
    simp only [one_mul]
    have h10 : (Real.sqrt 10)^2 = 10 := Real.sq_sqrt (by norm_num)
    have h240 : (Real.sqrt 240)^2 = 240 := Real.sq_sqrt (by norm_num)
    exact lt_of_not_ge fun hle =>
      (by nlinarith [pow_le_pow_left₀ ha.le hle 2] : False)
  obtain ⟨M,hM⟩ := theoremG ((b-a)/2) (by linarith)
  refine ⟨max 1 M, ?_⟩
  intro n hn
  obtain ⟨L,hL,h⟩ := hM n ((le_max_right _ _).trans hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (le_max_left 1 M).trans hn
  refine ⟨L,hL,h.trans_lt ?_⟩
  let P := (n : ℝ)^((7:ℝ)/2)
  change (a + (b-a)/2) * P < P / (3*Real.sqrt 10)
  calc
    _ < b * P := mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hn0 _)
    _ = _ := by dsimp [b]; ring

