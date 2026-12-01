import LatinImbalance.Defs
import Mathlib

/-!
# Exact second moments for the Paley two-band ensemble

The character sums and band counts determine the incidence of identical, adjacent,
and disjoint edges. The label moments use uniform permutations within each band.
For mixed-band distances, centering the two labels reduces the calculation to
one-coordinate means and covariances within a band.

The Jacobsthal argument and the order-seven witness follow `PaleyTwoBand.lean`.
The cyclic imbalance identity and the one-band distance moments follow
`CyclicSecondMoment.lean`. The centered-label averages follow
`BandSecondMomentAndLemmaA.lean`.
-/

set_option warningAsError true

open Finset
open scoped BigOperators
open OMA.S_aist_latin_square_imbalance_1_mod_3 (IsLatin rowDist imbalance)

namespace PaleySecondMoment

variable {p : ℕ} [Fact p.Prime]

private local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def low (x : ZMod p) : Prop := x ≠ 0 ∧ IsSquare x

noncomputable local instance lowDecidable (x : ZMod p) : Decidable (low x) :=
  Classical.propDecidable _

abbrev ens (p : ℕ) := Equiv.Perm (Fin ((p - 1) / 2)) × Equiv.Perm (Fin ((p + 1) / 2))

private abbrev χ (x : ZMod p) := quadraticChar (ZMod p) x

private theorem char_mul (x y : ZMod p) : χ (x * y) = χ x * χ y :=
  map_mul (quadraticChar (ZMod p)) x y

private theorem char_ne_two (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

theorem triple_char_sum (hp : p ≠ 2) :
    ∑ x : ZMod p, ∑ t : ZMod p, χ x * χ (x + t) * χ (x + 2 * t) = 0 := by
  let C : ℤ := ∑ u : ZMod p, χ (1 + u) * χ (1 + 2 * u)
  have h (x : ZMod p) : (∑ t : ZMod p, χ x * χ (x + t) * χ (x + 2 * t)) = χ x * C := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
    have he (u : ZMod p) :
        χ x * χ (x + x * u) * χ (x + 2 * (x * u)) =
          χ x * (χ (1 + u) * χ (1 + 2 * u)) := by
      rw [show x + x * u = x * (1 + u) by ring,
        show x + 2 * (x * u) = x * (1 + 2 * u) by ring, char_mul, char_mul]
      linear_combination (χ x * χ (1 + u) * χ (1 + 2 * u)) * quadraticChar_sq_one hx
    simp only [Equiv.mulLeft₀_apply, he, ← mul_sum, C]
  simp_rw [h, ← sum_mul, quadraticChar_sum_zero (char_ne_two hp), zero_mul]

def v (x : ZMod p) : ℤ := if x = 0 then -1 else χ x

private theorem two_ne_zero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := (Fact.out : p.Prime).two_le
  omega

private theorem triple_boundary (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) (x : ZMod p) :
    v x * v (x + t) * v (x + 2 * t) =
      χ x * χ (x + t) * χ (x + 2 * t) -
        (if x = 0 then χ (2 : ZMod p) else 0) -
        (if x = -t then χ (-1 : ZMod p) else 0) -
        (if x = -(2 * t) then χ (2 : ZMod p) else 0) := by
  have h2 := mul_ne_zero (two_ne_zero hp) ht
  have ha : -(2 * t) + t = -t := by ring
  have hb : (-t : ZMod p) + 2 * t = t := by ring
  have hne : -t ≠ -(2 * t) := by
    intro h
    have he : t = 0 := by linear_combination h
    exact ht he
  have hc : χ t * χ (2 * t) = χ (2 : ZMod p) := by
    rw [char_mul]
    linear_combination χ (2 : ZMod p) * quadraticChar_sq_one ht
  have hd : χ (-t) * χ t = χ (-1 : ZMod p) := by
    rw [show -t = (-1) * t by ring, char_mul]
    linear_combination χ (-1 : ZMod p) * quadraticChar_sq_one ht
  have he : χ (-(2 * t)) * χ (-t) = χ (2 : ZMod p) := by
    rw [show -(2 * t) = 2 * (-t) by ring, char_mul]
    linear_combination χ (2 : ZMod p) * quadraticChar_sq_one (neg_ne_zero.mpr ht)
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

theorem signed_three_ap_sum (hp : p ≠ 2) :
    ∑ t ∈ univ.erase (0 : ZMod p), ∑ x : ZMod p, v x * v (x + t) * v (x + 2 * t) =
      -((p : ℤ) - 1) * (χ (-1 : ZMod p) + 2 * χ (2 : ZMod p)) := by
  let F (t x : ZMod p) := χ x * χ (x + t) * χ (x + 2 * t)
  have h0 : ∑ x, F 0 x = 0 := by
    have h (x : ZMod p) : F 0 x = χ x := by
      by_cases hx : x = 0
      · simp [F, hx]
      simp only [F, mul_zero, add_zero]
      linear_combination χ x * quadraticChar_sq_one hx
    simp_rw [h, quadraticChar_sum_zero (char_ne_two hp)]
  have hF : ∑ t ∈ univ.erase 0, ∑ x, F t x = 0 := by
    rw [← add_zero (∑ t ∈ univ.erase 0, ∑ x, F t x), ← h0,
      sum_erase_add _ _ (mem_univ _), sum_comm]
    exact (triple_char_sum hp).trans h0.symm
  have hcard : ((univ.erase (0 : ZMod p)).card : ℤ) = (p : ℤ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  calc
    _ = ∑ t ∈ univ.erase (0 : ZMod p), ((∑ x, F t x) - (χ (-1 : ZMod p) + 2 * χ (2 : ZMod p))) := by
      apply sum_congr rfl
      intro t ht
      simp_rw [triple_boundary hp (mem_erase.mp ht).1]
      simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, F]
      ring
    _ = _ := by
      simp only [sum_sub_distrib, hF, sum_const, nsmul_eq_mul, hcard]
      ring

section Jacobsthal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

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

/-- Indicator of the nonzero squares. -/
def Jsq (x : F) : ℤ := if IsSquare x ∧ x ≠ 0 then 1 else 0

theorem Jsq_cases (x : F) :
    (x = 0 ∧ Jsq x = 0 ∧ quadraticChar F x = 0) ∨
    (x ≠ 0 ∧ Jsq x = 1 ∧ quadraticChar F x = 1) ∨
    (x ≠ 0 ∧ Jsq x = 0 ∧ quadraticChar F x = -1) := by
  by_cases hx : x = 0
  · left; simp [Jsq, hx]
  · by_cases hs : IsSquare x
    · right; left; exact ⟨hx, by simp [Jsq, hs, hx], (quadraticChar_one_iff_isSquare hx).mpr hs⟩
    · right; right
      exact ⟨hx, by simp [Jsq, hs], quadraticChar_neg_one_iff_not_isSquare.mpr hs⟩

theorem two_Jsq (x : F) :
    2 * Jsq x = quadraticChar F x + 1 - (if x = 0 then 1 else 0) := by
  rcases Jsq_cases x with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rw [h1, h2] <;> simp [h0]

/-- Number of nonzero squares: `2 · #QR* = q - 1`. -/
theorem sum_Jsq (hF : ringChar F ≠ 2) : 2 * ∑ x : F, Jsq x = (Fintype.card F : ℤ) - 1 := by
  rw [mul_sum]; simp_rw [two_Jsq]
  rw [sum_sub_distrib, sum_add_distrib, quadraticChar_sum_zero hF]; simp

theorem four_JJ (hneg : quadraticChar F (-1) = -1) (t : F) (ht : t ≠ 0) (x : F) :
    4 * (Jsq x * Jsq (x + t)) =
      1 + quadraticChar F x + quadraticChar F (x + t) +
        quadraticChar F x * quadraticChar F (x + t) -
        (if x = 0 then 1 + quadraticChar F t else 0) -
        (if x = -t then 1 + quadraticChar F (-t) else 0) := by
  have hm : quadraticChar F (-t) = - quadraticChar F t := by
    rw [show -t = (-1) * t by ring, map_mul, hneg]; ring
  by_cases hx : x = 0
  · subst hx
    have hne : (0 : F) ≠ -t := by simpa [eq_comm] using ht
    simp [hne, Jsq]
  · by_cases hxt : x = -t
    · subst hxt
      simp [hx, Jsq]
    · have hx2 : x + t ≠ 0 := fun h => hxt (eq_neg_of_add_eq_zero_left h)
      rw [if_neg hx, if_neg hxt]
      rcases Jsq_cases x with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
      · exact absurd a0 hx
      all_goals
        rcases Jsq_cases (x + t) with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩
        · exact absurd b0 hx2
        all_goals rw [a1, a2, b1, b2]; norm_num

/-- Pairs of nonzero squares at difference `t`: `4 · #{x : x, x+t ∈ QR*} = q - 3`. -/
theorem sum_JJ (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (t : F) (ht : t ≠ 0) :
    4 * ∑ x : F, Jsq x * Jsq (x + t) = (Fintype.card F : ℤ) - 3 := by
  rw [mul_sum]; simp_rw [four_JJ hneg t ht]
  have hs : ∑ x : F, quadraticChar F (x + t) = 0 := by
    rw [Fintype.sum_equiv (Equiv.addRight t) (fun x => quadraticChar F (x + t))
      (fun x => quadraticChar F x) (fun _ => rfl), quadraticChar_sum_zero hF]
  simp only [sum_sub_distrib, sum_add_distrib, quadraticChar_sum_zero hF, hs, jacobsthal hF t ht,
    sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hm : quadraticChar F (-t) = - quadraticChar F t := by
    rw [show -t = (-1) * t by ring, map_mul, hneg]; ring
  rw [hm]; ring

end Jacobsthal

theorem card_low (hp : p ≠ 2) :
    Fintype.card {x : ZMod p // low x} = (p - 1) / 2 := by
  classical
  have h := sum_Jsq (F := ZMod p) (char_ne_two hp)
  have hsum : (∑ x : ZMod p, Jsq x) = (Fintype.card {x : ZMod p // low x} : ℤ) := by
    simp [Jsq, low, and_comm, Fintype.card_subtype]
  rw [hsum, ZMod.card] at h
  omega

theorem card_high (hp : p ≠ 2) :
    Fintype.card {x : ZMod p // ¬low x} = (p + 1) / 2 := by
  classical
  have h := Fintype.card_subtype_compl (low (p := p))
  simp only [card_low hp, ZMod.card] at h
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  omega

private abbrev loSize (p : ℕ) := (p - 1) / 2
private abbrev hiSize (p : ℕ) := (p + 1) / 2

private theorem bandSizes (hp : p ≠ 2) : loSize p + hiSize p = p := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  dsimp [loSize, hiSize]
  omega

private noncomputable def bandBase (hp : p ≠ 2) : ZMod p ≃ Fin (loSize p) ⊕ Fin (hiSize p) :=
  (Equiv.sumCompl low).symm.trans
    ((Fintype.equivFinOfCardEq (card_low hp)).sumCongr (Fintype.equivFinOfCardEq (card_high hp)))

noncomputable def sigmaOf (hp : p ≠ 2) (τ : ens p) : ZMod p ≃ Fin p :=
  (bandBase hp).trans ((τ.1.sumCongr τ.2).trans (finSumFinEquiv.trans (finCongr (bandSizes hp))))

def cyclicSquare (σ : ZMod p ≃ Fin p) (r c : Fin p) : Fin p :=
  (ZMod.finEquiv p).symm (σ.symm c - ZMod.finEquiv p r)

def D (σ : ZMod p ≃ Fin p) (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, |(σ x : ℤ) - (σ (x + t) : ℤ)|

theorem cyclicSquare_isLatin (σ : ZMod p ≃ Fin p) : IsLatin (cyclicSquare σ) := by
  constructor
  · intro r
    exact (ZMod.finEquiv p).symm.bijective.comp
      ((Equiv.subRight (ZMod.finEquiv p r)).bijective.comp σ.symm.bijective)
  · intro c
    exact (ZMod.finEquiv p).symm.bijective.comp
      ((Equiv.subLeft (σ.symm c)).bijective.comp (ZMod.finEquiv p).bijective)

def cyclicSquareFin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (r c : Fin n) : Fin n :=
  σ.symm c - r

/-- Total distance between labels at a fixed shift. -/
def DFin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (t : Fin n) : ℤ :=
  ∑ x : Fin n, |(σ x : ℤ) - (σ (x + t) : ℤ)|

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
private theorem rowDist_cyclicFin {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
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

private theorem cyclic_imbalanceFin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    imbalance (cyclicSquareFin σ) =
      (n : ℚ) / 2 * ∑ t ∈ univ.erase (0 : Fin n), |(DFin σ t : ℚ) - n * (n + 1) / 3| := by
  let f (a b : Fin n) : ℚ :=
    if a = b then 0 else |(rowDist (cyclicSquareFin σ) a b : ℚ) - n * (n + 1) / 3|
  have hsym : ∀ a b, f a b = f b a := by
    intro a b
    simp [f, eq_comm, rowDist_symm]
  have h₁ : imbalance (cyclicSquareFin σ) = ∑ a, ∑ b, if a < b then f a b else 0 := by
    unfold imbalance
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases h : a < b
    · simp only [h, if_true, f, ne_of_lt h, if_false]
      push_cast
      rw [show (3 * (rowDist (cyclicSquareFin σ) a b : ℚ) - ↑n * (↑n + 1)) =
        3 * ((rowDist (cyclicSquareFin σ) a b : ℚ) - ↑n * (↑n + 1) / 3) by ring, abs_mul]
      norm_num; ring
    · simp [h]
  have h₂ : ∀ a : Fin n, ∑ b, f a b =
      ∑ t ∈ univ.erase (0 : Fin n), |(DFin σ t : ℚ) - n * (n + 1) / 3| := by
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
    rw [rowDist_cyclicFin, add_sub_cancel_right]
    rfl
  have hs := symm_split f hsym
  simp only [f, if_true, sum_const_zero, add_zero] at hs
  change (∑ a, ∑ b, f a b) = 2 * (∑ a, ∑ b, if a < b then f a b else 0) at hs
  simp_rw [h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [h₁, div_mul_eq_mul_div, hs]
  ring


theorem cyclic_imbalance (σ : ZMod p ≃ Fin p) :
    imbalance (cyclicSquare σ) =
      (p : ℚ) / 2 * ∑ t ∈ univ.erase (0 : ZMod p), |(D σ t : ℚ) - p * (p + 1) / 3| := by
  let e := ZMod.finEquiv p
  let s := e.toEquiv.trans σ
  have hs : cyclicSquare σ = cyclicSquareFin s := by
    funext r c
    change e.symm (σ.symm c - e r) = e.symm (σ.symm c) - r
    rw [map_sub, e.symm_apply_apply]
  have hD (t : Fin p) : DFin s t = D σ (e t) := by
    unfold DFin D
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro x
    change |(σ (e x) : ℤ) - (σ (e (x + t)) : ℤ)| = _
    rw [map_add]
    rfl
  rw [hs, cyclic_imbalanceFin]
  simp_rw [hD]
  congr 1
  refine sum_bij (fun t _ => e t) ?_ ?_ ?_ ?_
  · intro t ht
    simpa using (mem_erase.mp ht).1
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simpa using (mem_erase.mp hb).1
  · intros
    rfl

def fanoL : Fin 7 → Fin 7 → Fin 7 :=
  ![![4, 2, 1, 6, 0, 5, 3],
    ![2, 3, 5, 4, 6, 0, 1],
    ![6, 4, 3, 0, 5, 1, 2],
    ![5, 0, 4, 1, 3, 2, 6],
    ![1, 5, 6, 3, 2, 4, 0],
    ![0, 6, 2, 5, 1, 3, 4],
    ![3, 1, 0, 2, 4, 6, 5]]

theorem fano_isLatin : IsLatin fanoL := by
  unfold IsLatin
  simp only [Fintype.bijective_iff_injective_and_card, and_true]
  decide +kernel

theorem fano_imbalance : imbalance fanoL = 4 * 7 * 6 / 9 := by
  have h : (∑ r₁ : Fin 7, ∑ r₂ : Fin 7,
      if r₁ < r₂ then |3 * rowDist fanoL r₁ r₂ - ((7 : ℕ) : ℤ) * ((7 : ℕ) + 1)| else 0) = 56 := by
    decide +kernel
  unfold imbalance
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h' ⊢
  rw [show (7 : ℚ) * (7 + 1) = 56 by norm_num, h']; norm_num

theorem order_seven :
    ∃ L : Fin 7 → Fin 7 → Fin 7, IsLatin L ∧
      720 * (imbalance L)^2 ≤ (7 : ℚ)^2 * (7-1)^2 * (7+1) * (3*7^2 - 5*7 + 3) := by
  exact ⟨fanoL, fano_isLatin, by rw [fano_imbalance]; norm_num⟩


/-- Transfer an upper bound on the total centered second moment to one square. -/
theorem exists_latin_of_total_second_moment_le (hp : p ≠ 2) {B : ℚ}
    (hB : (∑ τ : ens p, ∑ t ∈ univ.erase (0 : ZMod p),
      ((D (sigmaOf hp τ) t : ℚ) - p * (p + 1) / 3)^2) ≤
        (Fintype.card (ens p) : ℚ) * B) :
    ∃ L : Fin p → Fin p → Fin p, IsLatin L ∧
      4 * (imbalance L)^2 ≤ (p : ℚ)^2 * (p - 1) * B := by
  let s := univ.erase (0 : ZMod p)
  let F (τ : ens p) (t : ZMod p) := (D (sigmaOf hp τ) t : ℚ) - p * (p + 1) / 3
  have hsum : (∑ τ : ens p, ∑ t ∈ s, F τ t ^ 2) ≤ ∑ _ : ens p, B := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using hB
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le
    ⟨(Equiv.refl _, Equiv.refl _), mem_univ _⟩ hsum
  have hcard : (s.card : ℚ) = (p : ℚ) - 1 := by
    simp [s, card_erase_of_mem, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) (fun t => |F τ t|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, hcard] at hc
  have hcn : (0 : ℚ) ≤ (p : ℚ) - 1 := by rw [← hcard]; positivity
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hτ hcn)
  refine ⟨cyclicSquare (sigmaOf hp τ), cyclicSquare_isLatin _, ?_⟩
  rw [cyclic_imbalance]
  change 4 * ((p : ℚ) / 2 * ∑ t ∈ s, |F τ t|)^2 ≤ _
  calc
    _ = (p : ℚ)^2 * (∑ t ∈ s, |F τ t|)^2 := by ring
    _ ≤ (p : ℚ)^2 * ((p - 1) * B) := mul_le_mul_of_nonneg_left hc' (sq_nonneg _)
    _ = _ := by ring

private theorem paley_polynomial_le (q : ℚ) (hq : 2 ≤ q) :
    (q - 1)^2 * (q + 1) * (3*q^2 - 5*q + 3) ≤ 3*q^5 := by
  have h : 0 ≤ (q - 2) * (8*q^3 + 11*q^2 + 17*q + 26) :=
    mul_nonneg (sub_nonneg.mpr hq) (by
      have hzero : 0 ≤ q := by linarith
      positivity)
  nlinarith

theorem paley_240_of_sharp {L : Fin p → Fin p → Fin p}
    (h : 720 * (imbalance L)^2 ≤ (p : ℚ)^2 * (p-1)^2 * (p+1) * (3*p^2-5*p+3)) :
    240 * (imbalance L)^2 ≤ (p : ℚ)^7 := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hh := mul_le_mul_of_nonneg_left (paley_polynomial_le p hq) (sq_nonneg (p : ℚ))
  nlinarith

omit [Fact p.Prime] in
theorem paley_real_of_240 {L : Fin p → Fin p → Fin p}
    (h : 240 * (imbalance L)^2 ≤ (p : ℚ)^7) :
    (imbalance L : ℝ) ≤ (p : ℝ) ^ ((7 : ℝ) / 2) / Real.sqrt 240 := by
  have hR : 240 * (imbalance L : ℝ)^2 ≤ (p : ℝ)^7 := by exact_mod_cast h
  have hs : (Real.sqrt 240)^2 = 240 := Real.sq_sqrt (by norm_num)
  have hr : ((p : ℝ) ^ ((7 : ℝ) / 2))^2 = (p : ℝ)^7 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (p : ℝ)), show (7 : ℝ) / 2 * (2 : ℕ) = 7 by norm_num]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, hs, hr, le_div_iff₀ (by norm_num)]
  linarith

theorem arbitrarily_large_primes_7_mod_12 (N : ℕ) :
    ∃ p > N, p.Prime ∧ 7 ≤ p ∧ p % 4 = 3 ∧ p % 3 = 1 := by
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 7) (q := 12) (a := 7) (by decide) (by decide)
  change p % 12 = 7 % 12 at hmod
  exact ⟨p, by omega, hprime, by omega, by omega, by omega⟩


private theorem char_neg_one (hp : p % 4 = 3) : χ (-1 : ZMod p) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp)

theorem char_two_mod8_7 (hp : p % 8 = 7) : χ (2 : ZMod p) = 1 := by
  have h := legendreSym.at_two (p := p) (by omega)
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
  have hodd : p % 2 ≠ 0 := by omega
  simpa [legendreSym, hp, hodd] using h

theorem char_two_mod8_3 (hp : p % 8 = 3) : χ (2 : ZMod p) = -1 := by
  have h := legendreSym.at_two (p := p) (by omega)
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
  have hodd : p % 2 ≠ 0 := by omega
  simpa [legendreSym, hp, hodd] using h

private theorem v_eq (x : ZMod p) : v x = 2 * Jsq x - 1 := by
  rw [two_Jsq]
  by_cases h : x = 0 <;> simp [v, h]

private theorem sum_v (hp : p ≠ 2) : ∑ x : ZMod p, v x = -1 := by
  simp_rw [v_eq, sum_sub_distrib, ← mul_sum, sum_Jsq (char_ne_two hp)]
  simp

private theorem sum_shift {R : Type*} [AddCommMonoid R] (t : ZMod p) (f : ZMod p → R) :
    ∑ x, f (x + t) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight t) f

private theorem corr_v (hp : p % 4 = 3) {t : ZMod p} (ht : t ≠ 0) :
    ∑ x : ZMod p, v x * v (x + t) = -1 := by
  have ho : p ≠ 2 := by omega
  have h (x : ZMod p) : v x * v (x + t) =
      4 * (Jsq x * Jsq (x + t)) - (2 * Jsq x + 2 * Jsq (x + t)) + 1 := by
    rw [v_eq, v_eq]
    ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_JJ (char_ne_two ho) (char_neg_one hp) t ht]
  simp_rw [sum_add_distrib, ← mul_sum, sum_shift t Jsq, sum_Jsq (char_ne_two ho)]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The indicator of the specified band, with `true` denoting the low band. -/
noncomputable def bandInd (b : Bool) (x : ZMod p) : ℤ :=
  if (low x ↔ b = true) then 1 else 0

def bandSign (b : Bool) : ℤ := if b then 1 else -1

private theorem two_bandInd (b : Bool) (x : ZMod p) : 2 * bandInd b x = 1 + bandSign b * v x := by
  have hj : Jsq x = (if low x then 1 else 0) := by
    simp only [Jsq, low, and_comm]
  rw [v_eq, hj]
  cases b <;> by_cases h : low x <;> simp [bandInd, bandSign, h]

theorem pair_band_count (hp : p % 4 = 3) {t : ZMod p} (ht : t ≠ 0) (a b : Bool) :
    4 * (∑ x : ZMod p, bandInd a x * bandInd b (x + t)) =
      (p : ℤ) - bandSign a - bandSign b - bandSign a * bandSign b := by
  have ho : p ≠ 2 := by omega
  rw [mul_sum]
  have h (x : ZMod p) :
      4 * (bandInd a x * bandInd b (x + t)) =
        1 + bandSign a * v x + bandSign b * v (x+t) +
          (bandSign a * bandSign b) * (v x * v (x+t)) := by
    calc
      _ = (2 * bandInd a x) * (2 * bandInd b (x + t)) := by ring
      _ = _ := by rw [two_bandInd, two_bandInd]; ring
  simp_rw [h, sum_add_distrib, ← mul_sum, sum_shift t v, sum_v ho, corr_v hp ht]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem three_ap_band_count (hp : p % 4 = 3) (a b c : Bool) :
    8 * (∑ t ∈ univ.erase (0 : ZMod p), ∑ x : ZMod p,
      bandInd a x * bandInd b (x + t) * bandInd c (x + 2 * t)) =
    ((p : ℤ) - 1) * (p - bandSign a - bandSign b - bandSign c -
      bandSign a * bandSign b - bandSign a * bandSign c - bandSign b * bandSign c -
      bandSign a * bandSign b * bandSign c * (-1 + 2 * χ (2 : ZMod p))) := by
  have ho : p ≠ 2 := by omega
  let A := bandSign a
  let B := bandSign b
  let C := bandSign c
  let T (t : ZMod p) := ∑ x : ZMod p, v x * v (x + t) * v (x + 2 * t)
  let K : ℤ := p - A - B - C - A*B - A*C - B*C
  have h (t : ZMod p) (ht : t ≠ 0) :
      8 * (∑ x : ZMod p, bandInd a x * bandInd b (x + t) * bandInd c (x + 2*t)) =
        K + A*B*C * T t := by
    have hpt (x : ZMod p) :
        8 * (bandInd a x * bandInd b (x+t) * bandInd c (x+2*t)) =
        1 + A*v x + B*v (x+t) + C*v (x+2*t) +
        A*B*(v x * v (x+t)) + A*C*(v x * v (x+2*t)) +
        B*C*(v (x+t) * v (x+2*t)) + A*B*C*(v x * v (x+t) * v (x+2*t)) := by
      calc
        _ = (2 * bandInd a x) * (2 * bandInd b (x+t)) * (2 * bandInd c (x+2*t)) := by ring
        _ = _ := by rw [two_bandInd, two_bandInd, two_bandInd]; dsimp [A,B,C]; ring
    have hshift : ∑ x : ZMod p, v (x+t) * v (x+2*t) = -1 := by
      simpa only [show ∀ x : ZMod p, x+t+t = x+2*t from fun x => by ring] using
        (sum_shift t (fun x => v x * v (x+t))).trans (corr_v hp ht)
    simp_rw [mul_sum, hpt, sum_add_distrib, ← mul_sum,
      sum_shift t v, sum_shift (2*t) v, sum_v ho, corr_v hp ht,
      corr_v hp (mul_ne_zero (two_ne_zero ho) ht), hshift]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, K, T]
    ring
  rw [mul_sum]
  calc
    _ = ∑ t ∈ univ.erase (0 : ZMod p), (K + A*B*C * T t) :=
      sum_congr rfl (fun t ht => h t (mem_erase.mp ht).1)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
        card_univ, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, ← mul_sum]
      change ((p : ℤ) - 1) * K + A*B*C * (∑ t ∈ univ.erase 0, T t) = _
      rw [show (∑ t ∈ univ.erase 0, T t) = _ from signed_three_ap_sum ho, char_neg_one hp]
      dsimp [K,A,B,C]
      ring


/-- Expand a two-edge sum about a reference expression valid for disjoint edges. -/
theorem two_edge_sum_correction {t : ZMod p} (ht : t ≠ 0) (h₂ : t + t ≠ 0)
    (F G : ZMod p → ZMod p → ℚ)
    (h : ∀ x y, y ≠ x → y ≠ x + t → y ≠ x - t → F x y = G x y) :
    (∑ x, ∑ y, F x y) = (∑ x, ∑ y, G x y) +
      (∑ x, (F x x - G x x)) +
      (∑ x, (F x (x+t) - G x (x+t))) +
      (∑ x, (F x (x-t) - G x (x-t))) := by
  have hr (x y : ZMod p) :
      F x y = G x y + (if y = x then F x x - G x x else 0) +
        (if y = x + t then F x (x+t) - G x (x+t) else 0) +
        (if y = x - t then F x (x-t) - G x (x-t) else 0) := by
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
    _ = ∑ x, ∑ y, (G x y + (if y = x then F x x - G x x else 0) +
        (if y = x + t then F x (x+t) - G x (x+t) else 0) +
        (if y = x - t then F x (x-t) - G x (x-t) else 0)) :=
      sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hr x y))
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]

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

private def pairCount (q : ℚ) (a b : Bool) : ℚ :=
  if a && b then (q-3)/4 else (q+1)/4

private def signQ (b : Bool) : ℚ := if b then 1 else -1

private def tripleCount (q z : ℚ) (a b c : Bool) : ℚ :=
  (q-1) * (q - signQ a - signQ b - signQ c -
    signQ a * signQ b - signQ a * signQ c - signQ b * signQ c -
    signQ a * signQ b * signQ c * (-1+2*z)) / 8

private def assembledMoment (q z : ℚ) : ℚ :=
  let l := (q-1)/2
  let r := (q+1)/2
  let N := pairCount q
  let T := tripleCount q z
  (q-1) * ((∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    N a b * N c d * disjointMoment l r a b c d) +
    (∑ a : Bool, ∑ b : Bool, N a b * (pairSquare l r a b - disjointMoment l r a b a b))) +
  2 * (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    T a b c * (adjacentMoment l r a b c - disjointMoment l r a b b c)) -
  (q-1) * (q*(q+1)/3)^2

private theorem assembled_mean (q : ℚ) :
    (∑ a : Bool, ∑ b : Bool, pairCount q a b * pairMean ((q-1)/2) ((q+1)/2) a b) =
      q*(q+1)/3 := by
  simp [pairCount, pairMean]
  ring

private theorem assembled_closed_form (q z : ℚ) :
    assembledMoment q z = (q-1) * (3*q^3 - 2*q^2 - 10*q - 3 + (8*q+6)*z) / 180 := by
  simp [assembledMoment, pairCount, tripleCount, pairSquare,
    disjointMoment, adjacentMoment, signQ]
  ring

private theorem assembled_moment_mod8_7 (q : ℚ) :
    assembledMoment q 1 = (q-1)*(q+1)*(3*q^2-5*q+3)/180 := by
  rw [assembled_closed_form]
  ring

private theorem assembled_moment_mod8_3 (q : ℚ) :
    assembledMoment q (-1) = (q-1)*(q-3)*(3*q^2+7*q+3)/180 := by
  rw [assembled_closed_form]
  ring

end Assembly


private noncomputable def band (x : ZMod p) : Bool := decide (low x)

private theorem bandInd_eq (b : Bool) (x : ZMod p) :
    bandInd b x = if b = band x then 1 else 0 := by
  cases b <;> by_cases h : low x <;> simp [bandInd, band, h]

private theorem band_eval (x : ZMod p) (f : Bool → ℚ) :
    (∑ b : Bool, (bandInd b x : ℚ) * f b) = f (band x) := by
  cases h : band x <;> simp [bandInd_eq, h]

private theorem pairCount_eq (hp : p % 4 = 3) {t : ZMod p} (ht : t ≠ 0) (a b : Bool) :
    ∑ x : ZMod p, (bandInd a x : ℚ) * bandInd b (x+t) = pairCount p a b := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (pair_band_count hp ht a b)
  push_cast at h
  cases a <;> cases b <;> simp [pairCount, bandSign] at h ⊢ <;> linarith

private theorem tripleCount_eq (hp : p % 4 = 3) (a b c : Bool) :
    (∑ t ∈ univ.erase (0 : ZMod p), ∑ x : ZMod p,
      (bandInd a x : ℚ) * bandInd b (x+t) * bandInd c (x+2*t)) =
      tripleCount p (χ (2 : ZMod p)) a b c := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (three_ap_band_count hp a b c)
  push_cast at h
  cases a <;> cases b <;> cases c <;> simp [tripleCount, signQ, bandSign] at h ⊢ <;> linarith

private theorem sum_pair_bands (hp : p % 4 = 3) {t : ZMod p} (ht : t ≠ 0)
    (f : Bool → Bool → ℚ) :
    (∑ x : ZMod p, f (band x) (band (x+t))) =
      ∑ a : Bool, ∑ b : Bool, pairCount p a b * f a b := by
  calc
    _ = ∑ x : ZMod p, ∑ a : Bool, ∑ b : Bool,
        (bandInd a x : ℚ) * bandInd b (x+t) * f a b := by
      simp_rw [mul_assoc, ← mul_sum, band_eval]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ x : ZMod p,
        (bandInd a x : ℚ) * bandInd b (x+t) * f a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [← sum_mul, pairCount_eq hp ht]

private theorem sum_three_ap_bands (hp : p % 4 = 3) (f : Bool → Bool → Bool → ℚ) :
    (∑ t ∈ univ.erase (0 : ZMod p), ∑ x : ZMod p,
      f (band x) (band (x+t)) (band (x+2*t))) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, tripleCount p (χ (2 : ZMod p)) a b c * f a b c := by
  let S := univ.erase (0 : ZMod p)
  let g (t x : ZMod p) (a b c : Bool) :=
    (bandInd a x : ℚ) * bandInd b (x+t) * bandInd c (x+2*t) * f a b c
  calc
    _ = ∑ t ∈ S, ∑ x : ZMod p, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, g t x a b c := by
      simp_rw [g, mul_assoc, ← mul_sum, band_eval]
      rfl
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ t ∈ S, ∑ x : ZMod p, g t x a b c := by
      conv_lhs =>
        enter [2, t]
        rw [sum_comm]
        enter [2, a]
        rw [sum_comm]
        enter [2, b]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = _ := by simp_rw [g, ← sum_mul, S, tripleCount_eq hp]


private def avg (f : ens p → ℚ) : ℚ :=
  (∑ τ : ens p, f τ) / Fintype.card (ens p)

omit [Fact p.Prime] in
private theorem avg_const (c : ℚ) : avg (p := p) (fun _ => c) = c := by
  have : Nonempty (ens p) := ⟨Equiv.refl _, Equiv.refl _⟩
  have h : (Fintype.card (ens p) : ℚ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [Fact p.Prime] in
private theorem avg_sum {α : Type*} (S : Finset α) (f : ens p → α → ℚ) :
    avg (fun τ => ∑ x ∈ S, f τ x) = ∑ x ∈ S, avg (fun τ => f τ x) := by
  unfold avg
  rw [sum_comm, sum_div]

private noncomputable def weight (hp : p ≠ 2) (τ : ens p) (x y : ZMod p) : ℚ :=
  |(sigmaOf hp τ x : ℚ) - (sigmaOf hp τ y : ℚ)|

private theorem cast_D (hp : p ≠ 2) (τ : ens p) (t : ZMod p) :
    (D (sigmaOf hp τ) t : ℚ) = ∑ x : ZMod p, weight hp τ x (x+t) := by
  unfold D weight
  push_cast
  rfl

private abbrev loQ (p : ℕ) : ℚ := ((p : ℚ)-1)/2
private abbrev hiQ (p : ℕ) : ℚ := ((p : ℚ)+1)/2

/-- The four label averages needed to assemble the Paley second moment. -/
private structure LabelMoments (hp : p ≠ 2) : Prop where
  mean (x y : ZMod p) (hxy : x ≠ y) :
    avg (fun τ => weight hp τ x y) = pairMean (loQ p) (hiQ p) (band x) (band y)
  square (x y : ZMod p) (hxy : x ≠ y) :
    avg (fun τ => weight hp τ x y ^ 2) = pairSquare (loQ p) (hiQ p) (band x) (band y)
  adjacent (x y z : ZMod p) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    avg (fun τ => weight hp τ x y * weight hp τ y z) =
      adjacentMoment (loQ p) (hiQ p) (band x) (band y) (band z)
  disjoint (x y z w : ZMod p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    avg (fun τ => weight hp τ x y * weight hp τ z w) =
      disjointMoment (loQ p) (hiQ p) (band x) (band y) (band z) (band w)

private theorem shift_ne (x : ZMod p) {t : ZMod p} (ht : t ≠ 0) : x ≠ x+t :=
  fun h => ht (add_left_cancel (h.symm.trans (add_zero x).symm))

private theorem mean_of_label_moments (hp : p % 4 = 3) (ho : p ≠ 2) (H : LabelMoments ho)
    {t : ZMod p} (ht : t ≠ 0) :
    avg (fun τ => (D (sigmaOf ho τ) t : ℚ)) = p*((p : ℚ)+1)/3 := by
  simp_rw [cast_D, avg_sum, H.mean _ _ (shift_ne _ ht)]
  rw [sum_pair_bands hp ht, assembled_mean]

private theorem disjointMoment_swap (l r : ℚ) (a b c d : Bool) :
    disjointMoment l r a b c d = disjointMoment l r c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem uncentered_of_label_moments (hp : p % 4 = 3) (ho : p ≠ 2)
    (H : LabelMoments ho) {t : ZMod p} (ht : t ≠ 0) :
    avg (fun τ => (D (sigmaOf ho τ) t : ℚ)^2) =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        pairCount p a b * pairCount p c d * disjointMoment (loQ p) (hiQ p) a b c d) +
      (∑ a : Bool, ∑ b : Bool,
        pairCount p a b * (pairSquare (loQ p) (hiQ p) a b - disjointMoment (loQ p) (hiQ p) a b a b)) +
      2 * (∑ x : ZMod p, (adjacentMoment (loQ p) (hiQ p) (band x) (band (x+t)) (band (x+2*t)) -
        disjointMoment (loQ p) (hiQ p) (band x) (band (x+t)) (band (x+t)) (band (x+2*t)))) := by
  let F (x y : ZMod p) := avg (fun τ => weight ho τ x (x+t) * weight ho τ y (y+t))
  let G (x y : ZMod p) :=
    disjointMoment (loQ p) (hiQ p) (band x) (band (x+t)) (band y) (band (y+t))
  have h₂ : 2 * t ≠ 0 := mul_ne_zero (two_ne_zero ho) ht
  have hdis (x y : ZMod p) (hxy : y ≠ x) (hp' : y ≠ x+t) (hm : y ≠ x-t) :
      F x y = G x y := by
    apply H.disjoint _ _ _ _ (shift_ne _ ht) hxy.symm _ hp'.symm _ (shift_ne _ ht)
    · intro e
      exact hm (eq_sub_of_add_eq e.symm)
    · exact fun e => hxy (add_right_cancel e.symm)
  have hbase :
      (∑ x, ∑ y, G x y) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        pairCount p a b * pairCount p c d * disjointMoment (loQ p) (hiQ p) a b c d := by
    calc
      _ = ∑ x : ZMod p, ∑ c : Bool, ∑ d : Bool,
          pairCount p c d * disjointMoment (loQ p) (hiQ p) (band x) (band (x+t)) c d := by
        exact sum_congr rfl (fun x _ => sum_pair_bands hp ht (disjointMoment (loQ p) (hiQ p) (band x) (band (x+t))))
      _ = ∑ c : Bool, ∑ d : Bool, ∑ x : ZMod p,
          pairCount p c d * disjointMoment (loQ p) (hiQ p) (band x) (band (x+t)) c d := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by
        simp_rw [← mul_sum, show ∀ c d : Bool,
          (∑ x : ZMod p, disjointMoment (loQ p) (hiQ p) (band x) (band (x+t)) c d) =
          ∑ a : Bool, ∑ b : Bool, pairCount p a b * disjointMoment (loQ p) (hiQ p) a b c d
          from fun c d => sum_pair_bands hp ht (fun a b => disjointMoment (loQ p) (hiQ p) a b c d), mul_sum]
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
  have hdiag (x : ZMod p) : F x x = pairSquare (loQ p) (hiQ p) (band x) (band (x+t)) := by
    simpa only [F, pow_two] using H.square x (x+t) (shift_ne x ht)
  have hpos (x : ZMod p) : F x (x+t) =
      adjacentMoment (loQ p) (hiQ p) (band x) (band (x+t)) (band (x+2*t)) := by
    have hxt : x+t+t = x+2*t := by ring
    simpa only [F, hxt] using
      H.adjacent x (x+t) (x+t+t) (shift_ne x ht) (hxt ▸ shift_ne x h₂) (shift_ne _ ht)
  have hadj : (∑ x, (F x (x-t) - G x (x-t))) = ∑ x, (F x (x+t) - G x (x+t)) := by
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => F x (x-t) - G x (x-t))]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    dsimp [F, G]
    rw [disjointMoment_swap]
    congr 1
    congr 1
    funext τ
    exact mul_comm _ _
  have hc : avg (fun τ => (D (sigmaOf ho τ) t : ℚ)^2) = ∑ x, ∑ y, F x y := by
    simp_rw [cast_D, pow_two, sum_mul, mul_sum, avg_sum, F]
  rw [hc, two_edge_sum_correction ht (by simpa [two_mul] using h₂) F G hdis, hbase, hadj]
  simp_rw [hdiag, hpos, G, show ∀ x : ZMod p, x+t+t = x+2*t from fun x => by ring]
  rw [sum_pair_bands hp ht (fun a b => pairSquare (loQ p) (hiQ p) a b -
    disjointMoment (loQ p) (hiQ p) a b a b)]
  ring


private theorem centered_of_label_moments (hp : p % 4 = 3) (ho : p ≠ 2) (H : LabelMoments ho) :
    avg (fun τ => ∑ t ∈ univ.erase (0 : ZMod p),
      ((D (sigmaOf ho τ) t : ℚ) - p*((p : ℚ)+1)/3)^2) =
      assembledMoment p (χ (2 : ZMod p)) := by
  let m : ℚ := p*((p : ℚ)+1)/3
  let S := univ.erase (0 : ZMod p)
  let A : ℚ := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    pairCount p a b * pairCount p c d * disjointMoment (loQ p) (hiQ p) a b c d
  let B : ℚ := ∑ a : Bool, ∑ b : Bool,
    pairCount p a b * (pairSquare (loQ p) (hiQ p) a b - disjointMoment (loQ p) (hiQ p) a b a b)
  let f (a b c : Bool) := adjacentMoment (loQ p) (hiQ p) a b c - disjointMoment (loQ p) (hiQ p) a b b c
  have h (t : ZMod p) (ht : t ∈ S) :
      avg (fun τ => ((D (sigmaOf ho τ) t : ℚ) - m)^2) =
        A + B + 2 * (∑ x : ZMod p, f (band x) (band (x+t)) (band (x+2*t))) - m^2 := by
    have ht0 := (mem_erase.mp ht).1
    have havg :
        avg (fun τ => ((D (sigmaOf ho τ) t : ℚ) - m)^2) =
          avg (fun τ => (D (sigmaOf ho τ) t : ℚ)^2) -
            2 * m * avg (fun τ => (D (sigmaOf ho τ) t : ℚ)) + m^2 := by
      calc
        _ = avg (fun τ => (D (sigmaOf ho τ) t : ℚ)^2 -
            (2*m) * (D (sigmaOf ho τ) t : ℚ) + m^2) := by
          congr 1
          funext τ
          ring
        _ = _ := by
          have hconst := avg_const (p := p) (m^2)
          unfold avg at hconst ⊢
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc, hconst]
    rw [havg, mean_of_label_moments hp ho H ht0, uncentered_of_label_moments hp ho H ht0]
    change A + B + 2 * (∑ x : ZMod p, f (band x) (band (x+t)) (band (x+2*t))) -
      2 * m * m + m^2 = _
    ring
  rw [avg_sum, sum_congr (rfl : S = S) (fun t ht => h t ht)]
  have hcard : (S.card : ℚ) = (p : ℚ) - 1 := by
    simp [S, card_erase_of_mem, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum]
  rw [sum_three_ap_bands hp f]
  change ((p : ℚ)-1)*A + ((p : ℚ)-1)*B + 2 * (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      tripleCount p (χ (2 : ZMod p)) a b c * f a b c) - ((p : ℚ)-1)*m^2 =
    ((p : ℚ)-1)*(A+B) + 2 * (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      tripleCount p (χ (2 : ZMod p)) a b c * f a b c) - ((p : ℚ)-1)*m^2
  ring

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


private theorem bandBase_band (ho : p ≠ 2) (x : ZMod p) :
    sumBand (bandBase ho x) = band x := by
  by_cases h : low x
  · simp [bandBase, Equiv.sumCompl_symm_apply_of_pos h, sumBand, band, h]
  · simp [bandBase, Equiv.sumCompl_symm_apply_of_neg h, sumBand, band, h]

private theorem weight_eq_bandWeight (ho : p ≠ 2) (τ : ens p) (x y : ZMod p) :
    weight ho τ x y = bandWeight τ (bandBase ho x) (bandBase ho y) := by
  have hcross (i : Fin (loSize p)) (j : Fin (hiSize p)) :
      |(i.val : ℚ) - ((loSize p : ℚ) + j.val)| = crossLabel i j := by
    have hi : (i.val : ℚ) < loSize p := by exact_mod_cast i.isLt
    rw [abs_of_nonpos (by have : (0 : ℚ) ≤ j.val := by positivity
                          linarith)]
    unfold crossLabel centered
    ring
  unfold weight sigmaOf
  simp only [Equiv.trans_apply]
  rcases bandBase ho x with i | i <;> rcases bandBase ho y with j | j
  · rfl
  · simpa [bandWeight] using hcross (τ.1 i) (τ.2 j)
  · rw [abs_sub_comm]
    simpa [bandWeight] using hcross (τ.1 j) (τ.2 i)
  · simp [bandWeight, labelDist]

private theorem cast_bandSizes (ho : p ≠ 2) :
    (loSize p : ℚ) = loQ p ∧ (hiSize p : ℚ) = hiQ p := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two ho
  have hl : loSize p = k := by dsimp [loSize]; omega
  have hr : hiSize p = k + 1 := by dsimp [hiSize]; omega
  have hq : (p : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
  rw [hl, hr]
  push_cast
  change (k : ℚ) = ((p : ℚ)-1)/2 ∧ (k : ℚ)+1 = ((p : ℚ)+1)/2
  rw [hq]
  constructor <;> ring

omit [Fact p.Prime] in
private theorem avg_eq_expect (f : ens p → ℚ) : avg f = 𝔼 τ, f τ := by
  have : Nonempty (ens p) := ⟨Equiv.refl _, Equiv.refl _⟩
  apply (div_eq_iff (by positivity : (Fintype.card (ens p) : ℚ) ≠ 0)).2
  rw [mul_comm, Fintype.card_mul_expect]

private theorem label_moments (ho : p ≠ 2) (hp : 11 ≤ p) : LabelMoments ho := by
  have hl : 4 ≤ loSize p := by dsimp [loSize]; omega
  have hr : 4 ≤ hiSize p := by dsimp [hiSize]; omega
  let e := bandBase ho
  have he {x y : ZMod p} (h : x ≠ y) : e x ≠ e y := fun hxy => h (e.injective hxy)
  obtain ⟨hL, hR⟩ := cast_bandSizes ho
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

theorem paley_total_second_moment_mod8_7 (hp : 11 ≤ p) (h8 : p % 8 = 7) :
    (∑ τ : ens p, ∑ t ∈ univ.erase (0 : ZMod p),
      ((D (sigmaOf (by omega) τ) t : ℚ) - (p : ℚ)*(p+1)/3)^2) =
      (Fintype.card (ens p) : ℚ) * (((p : ℚ)-1)*(p+1)*(3*p^2-5*p+3)/180) := by
  have ho : p ≠ 2 := by omega
  have h := centered_of_label_moments (by omega : p % 4 = 3) ho (label_moments ho hp)
  rw [char_two_mod8_7 h8, Int.cast_one, assembled_moment_mod8_7] at h
  have : Nonempty (ens p) := ⟨Equiv.refl _, Equiv.refl _⟩
  unfold avg at h
  exact (div_eq_iff (by positivity : (Fintype.card (ens p) : ℚ) ≠ 0)).mp h |>.trans (mul_comm _ _)

theorem paley_total_second_moment_mod8_3 (hp : 11 ≤ p) (h8 : p % 8 = 3) :
    (∑ τ : ens p, ∑ t ∈ univ.erase (0 : ZMod p),
      ((D (sigmaOf (by omega) τ) t : ℚ) - (p : ℚ)*(p+1)/3)^2) =
      (Fintype.card (ens p) : ℚ) * (((p : ℚ)-1)*(p-3)*(3*p^2+7*p+3)/180) := by
  have ho : p ≠ 2 := by omega
  have h := centered_of_label_moments (by omega : p % 4 = 3) ho (label_moments ho hp)
  rw [char_two_mod8_3 h8, Int.cast_neg, Int.cast_one, assembled_moment_mod8_3] at h
  have : Nonempty (ens p) := ⟨Equiv.refl _, Equiv.refl _⟩
  unfold avg at h
  exact (div_eq_iff (by positivity : (Fintype.card (ens p) : ℚ) ≠ 0)).mp h |>.trans (mul_comm _ _)


theorem exists_latin_imbalance_sq_le_paley (hp : 7 ≤ p) (h4 : p % 4 = 3) :
    ∃ L : Fin p → Fin p → Fin p, IsLatin L ∧
      720 * (imbalance L)^2 ≤ (p : ℚ)^2*(p-1)^2*(p+1)*(3*p^2-5*p+3) := by
  by_cases h7 : p = 7
  · subst p
    exact order_seven
  have h11 : 11 ≤ p := by omega
  have ho : p ≠ 2 := by omega
  let B : ℚ := ((p : ℚ)-1)*(p+1)*(3*p^2-5*p+3)/180
  have hB : (∑ τ : ens p, ∑ t ∈ univ.erase (0 : ZMod p),
      ((D (sigmaOf ho τ) t : ℚ) - (p : ℚ)*(p+1)/3)^2) ≤
        (Fintype.card (ens p) : ℚ) * B := by
    rcases (show p % 8 = 7 ∨ p % 8 = 3 by omega) with h8 | h8
    · exact (paley_total_second_moment_mod8_7 h11 h8).le
    · rw [paley_total_second_moment_mod8_3 h11 h8]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hq : (7 : ℚ) ≤ p := by exact_mod_cast hp
      have h : 0 ≤ ((p : ℚ)-1)*(16*p+12)/180 := by
        have hpos : (0 : ℚ) ≤ (p : ℚ)-1 := by linarith
        positivity
      dsimp [B]
      nlinarith
  obtain ⟨L, hL, h⟩ := exists_latin_of_total_second_moment_le ho hB
  refine ⟨L, hL, ?_⟩
  dsimp [B] at h
  nlinarith

theorem exists_latin_imbalance_le_paley_240 (hp : 7 ≤ p) (h4 : p % 4 = 3) :
    ∃ L : Fin p → Fin p → Fin p, IsLatin L ∧
      240 * (imbalance L)^2 ≤ (p : ℚ)^7 := by
  obtain ⟨L, hL, h⟩ := exists_latin_imbalance_sq_le_paley hp h4
  exact ⟨L, hL, paley_240_of_sharp h⟩

theorem exists_latin_imbalance_le_paley_real (hp : 7 ≤ p) (h4 : p % 4 = 3) :
    ∃ L : Fin p → Fin p → Fin p, IsLatin L ∧
      (imbalance L : ℝ) ≤ (p : ℝ) ^ ((7 : ℝ)/2) / Real.sqrt 240 := by
  obtain ⟨L, hL, h⟩ := exists_latin_imbalance_le_paley_240 hp h4
  exact ⟨L, hL, paley_real_of_240 h⟩

theorem paley_primes_1_mod_3_infinite :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ p % 3 = 1 ∧
      ∃ L : Fin p → Fin p → Fin p, IsLatin L ∧ 240 * (imbalance L)^2 ≤ (p : ℚ)^7 := by
  intro N
  obtain ⟨p, hpN, hprime, hp, h4, h3⟩ := arbitrarily_large_primes_7_mod_12 N
  let : Fact p.Prime := ⟨hprime⟩
  exact ⟨p, hpN, hprime, h3, exists_latin_imbalance_le_paley_240 hp h4⟩


end PaleySecondMoment
