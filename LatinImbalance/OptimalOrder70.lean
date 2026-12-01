import LatinImbalance.Defs
import Mathlib

/-!
# Certified Optimal Latin Square of Order 70

Constructs an explicit cyclic Latin square `L70 : Fin 70 → Fin 70 → Fin 70` attaining the exact
minimum imbalance `4 * 70 * (70 - 1) / 9 = 6440 / 3`, with every unordered pair of rows having
distance in `{1656, 1658}`.

Verified entirely in the Lean 4 kernel without `native_decide` or `sorry`.
-/

namespace OptimalOrder70

open OMA.S_aist_latin_square_imbalance_1_mod_3
open scoped BigOperators

private def pi70Arr : Array ℕ :=
  #[13, 22, 29, 2, 23, 63, 47, 4, 36, 69, 61, 64, 30, 10, 60, 1, 0, 11, 39, 53,
    55, 5, 46, 3, 14, 38, 25, 12, 65, 32, 45, 9, 28, 18, 15, 66, 44, 41, 27, 58,
    67, 37, 56, 57, 40, 26, 17, 35, 21, 54, 16, 68, 33, 62, 51, 6, 52, 49, 24, 34,
    42, 8, 59, 43, 48, 19, 20, 31, 7, 50]

private def inv70Arr : Array ℕ :=
  #[16, 15, 3, 23, 7, 21, 55, 68, 61, 31, 13, 17, 27, 0, 24, 34, 50, 46, 33, 65,
    66, 48, 1, 4, 58, 26, 45, 38, 32, 2, 12, 67, 29, 52, 59, 47, 8, 41, 25, 18,
    44, 37, 60, 63, 36, 30, 22, 6, 64, 57, 69, 54, 56, 19, 49, 20, 42, 43, 39, 62,
    14, 10, 53, 5, 11, 28, 35, 40, 51, 9]

private def pi70Nat (x : ℕ) : ℕ := pi70Arr.getD x 0
private def inv70Nat (x : ℕ) : ℕ := inv70Arr.getD x 0

private lemma pi70_lt : ∀ x : Fin 70, pi70Nat x.1 < 70 := by decide +kernel
private lemma inv70_lt : ∀ x : Fin 70, inv70Nat x.1 < 70 := by decide +kernel
private lemma pi70_inv70 : ∀ x : Fin 70, pi70Nat (inv70Nat x.1) = x.1 := by decide +kernel
private lemma inv70_pi70 : ∀ x : Fin 70, inv70Nat (pi70Nat x.1) = x.1 := by decide +kernel

private def toZ (x : Fin 70) : ZMod 70 := x
private def ofZ (x : ZMod 70) : Fin 70 := x

private def finEquivZ : Fin 70 ≃ ZMod 70 where
  toFun := toZ
  invFun := ofZ
  left_inv _ := rfl
  right_inv _ := rfl

private def pi70Equiv : ZMod 70 ≃ Fin 70 where
  toFun x := ⟨pi70Nat x.val, pi70_lt ⟨x.val, x.val_lt⟩⟩
  invFun c := ⟨inv70Nat c.1, inv70_lt c⟩
  left_inv x := by
    apply Fin.ext
    exact inv70_pi70 ⟨x.val, x.val_lt⟩
  right_inv c := by
    apply Fin.ext
    exact pi70_inv70 c

/-- The optimal cyclic Latin square of order 70. -/
def L70 (r c : Fin 70) : Fin 70 :=
  ofZ (pi70Equiv.symm c - toZ r)

theorem L70_isLatin : IsLatin L70 := by
  constructor
  · intro r
    change Function.Bijective (fun c : Fin 70 => finEquivZ.symm (pi70Equiv.symm c - finEquivZ r))
    exact finEquivZ.symm.bijective.comp ((Equiv.subRight (finEquivZ r)).bijective.comp pi70Equiv.symm.bijective)
  · intro c
    change Function.Bijective (fun r : Fin 70 => finEquivZ.symm (pi70Equiv.symm c - finEquivZ r))
    exact finEquivZ.symm.bijective.comp ((Equiv.subLeft (pi70Equiv.symm c)).bijective.comp finEquivZ.bijective)

private def D70 (t : ZMod 70) : ℤ :=
  ∑ x : ZMod 70, |(pi70Equiv x : ℤ) - (pi70Equiv (x + t) : ℤ)|

private lemma rowDist_L70 (r₁ r₂ : Fin 70) : rowDist L70 r₁ r₂ = D70 (toZ r₂ - toZ r₁) := by
  unfold rowDist D70 L70
  rw [← Equiv.sum_comp pi70Equiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp pi70Equiv]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (x + (toZ r₂ - toZ r₁))]
  · have h : x - toZ r₁ = x + (toZ r₂ - toZ r₁) - toZ r₂ := by ring
    simp [h]
  · intro y _ hy
    have hne : ofZ (x - toZ r₁) ≠ ofZ (y - toZ r₂) := by
      intro heq
      have heq' : x - toZ r₁ = y - toZ r₂ := finEquivZ.symm.injective heq
      apply hy
      calc y = (y - toZ r₂) + toZ r₂ := by ring
        _ = (x - toZ r₁) + toZ r₂ := by rw [← heq']
        _ = x + (toZ r₂ - toZ r₁) := by ring
    simp [hne]
  · intro hx; exact absurd (Finset.mem_univ _) hx

private lemma D70_neg (t : ZMod 70) : D70 (-t) = D70 t := by
  unfold D70
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change |(pi70Equiv (x + t) : ℤ) - (pi70Equiv (x + t + -t) : ℤ)| =
    |(pi70Equiv x : ℤ) - (pi70Equiv (x + t) : ℤ)|
  rw [add_neg_cancel_right]
  exact abs_sub_comm _ _

private def natAbsDiff (a b : ℕ) : ℕ := if a ≥ b then a - b else b - a

private def D70Fast (t : ℕ) : ℕ :=
  (List.range 70).foldl (fun acc x => acc + natAbsDiff (pi70Nat x) (pi70Nat ((x + t) % 70))) 0

private def dev70Fast (t : ℕ) : ℕ :=
  natAbsDiff (3 * D70Fast t) 4970

private def sumDev70Fast : ℕ :=
  (List.range 70).foldl (fun acc t => if t = 0 then acc else acc + dev70Fast t) 0

private lemma sumDev70Fast_eq : sumDev70Fast = 184 := by decide +kernel

private lemma natAbsDiff_cast (a b : ℕ) : (natAbsDiff a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold natAbsDiff
  split_ifs with h
  · rw [Nat.cast_sub h, abs_of_nonneg (by omega)]
  · rw [Nat.cast_sub (by omega), abs_of_neg (by omega)]; ring

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_fin_eq_range : ∀ (n : ℕ) (f : ℕ → ℕ),
    (∑ x : Fin n, f x.1) = ((List.range n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    exact congrArg (· + f n) (sum_fin_eq_range n f)

private lemma D70_eq_fast (t : ZMod 70) : D70 t = (D70Fast t.val : ℤ) := by
  unfold D70 D70Fast
  rw [foldl_add_eq, zero_add, ← sum_fin_eq_range 70, Nat.cast_sum]
  rw [← Equiv.sum_comp finEquivZ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [natAbsDiff_cast]
  have h1 : (pi70Equiv (finEquivZ x) : ℤ) = (pi70Nat x.1 : ℤ) := rfl
  have h2 : (pi70Equiv (finEquivZ x + t) : ℤ) = (pi70Nat ((x.1 + t.val) % 70) : ℤ) := by
    have hv : (finEquivZ x + t).val = (x.1 + t.val) % 70 := ZMod.val_add (finEquivZ x) t
    change (pi70Nat (finEquivZ x + t).val : ℤ) = _
    rw [hv]
  rw [h1, h2]

private lemma sum_dev_eq :
    (∑ t ∈ (Finset.univ : Finset (ZMod 70)).erase 0, |3 * D70 t - 4970|) = 184 := by
  have h1 : (∑ t ∈ (Finset.univ : Finset (ZMod 70)).erase 0, |3 * D70 t - 4970|) =
      ∑ t : ZMod 70, if t = 0 then (0 : ℤ) else |3 * D70 t - 4970| := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp [Finset.mem_erase]
  rw [h1, ← Equiv.sum_comp finEquivZ]
  have h2 : (∑ t : Fin 70, if finEquivZ t = 0 then (0 : ℤ) else |3 * D70 (finEquivZ t) - 4970|) =
      ((∑ t : Fin 70, if t.1 = 0 then 0 else dev70Fast t.1 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hz : finEquivZ t = 0 ↔ t.1 = 0 := by
      constructor
      · intro h; exact congrArg ZMod.val h
      · intro h; exact Fin.ext h
    by_cases ht : t.1 = 0
    · simp [hz.mpr ht, ht]
    · simp only [hz.not.mpr ht, ↓reduceIte, ht]
      rw [D70_eq_fast]
      unfold dev70Fast
      rw [natAbsDiff_cast]
      change |3 * (D70Fast t.1 : ℤ) - 4970| = |((3 * D70Fast t.1 : ℕ) : ℤ) - ((4970 : ℕ) : ℤ)|
      push_cast; rfl
  rw [h2, sum_fin_eq_range 70 (fun t => if t = 0 then 0 else dev70Fast t)]
  have h3 : sumDev70Fast = ((List.range 70).map (fun t => if t = 0 then 0 else dev70Fast t)).sum := by
    unfold sumDev70Fast
    have hf : (fun acc t => if t = 0 then acc else acc + dev70Fast t) =
        (fun acc t => acc + (if t = 0 then 0 else dev70Fast t)) := by
      ext acc t; split_ifs <;> omega
    rw [hf, foldl_add_eq, zero_add]
  rw [← h3, sumDev70Fast_eq]
  rfl

theorem L70_imbalance : imbalance L70 = (4 * 70 * (70 - 1) / 9 : ℚ) := by
  unfold imbalance
  let f : Fin 70 → Fin 70 → ℤ := fun r₁ r₂ => |3 * rowDist L70 r₁ r₂ - 4970|
  have hsym : ∀ r₁ r₂ : Fin 70, f r₁ r₂ = f r₂ r₁ := by
    intro r₁ r₂
    dsimp only [f]
    rw [rowDist_L70, rowDist_L70]
    have hneg : toZ r₁ - toZ r₂ = -(toZ r₂ - toZ r₁) := by ring
    rw [hneg, D70_neg]
  have hdouble : (2 : ℤ) * (∑ r₁ : Fin 70, ∑ r₂ : Fin 70, if r₁ < r₂ then f r₁ r₂ else 0) =
      ∑ r₁ : Fin 70, ∑ r₂ ∈ (Finset.univ : Finset (Fin 70)).erase r₁, f r₁ r₂ := by
    have hsplit : ∀ r₁ r₂ : Fin 70,
        (if r₂ ≠ r₁ then f r₁ r₂ else 0) =
          (if r₁ < r₂ then f r₁ r₂ else 0) + (if r₂ < r₁ then f r₂ r₁ else 0) := by
      intro r₁ r₂
      rcases lt_trichotomy r₁ r₂ with h | rfl | h
      · simp [h, h.ne', not_lt_of_ge h.le]
      · simp
      · simp [h, h.ne, not_lt_of_ge h.le, hsym r₁ r₂]
    have h1 : (∑ r₁ : Fin 70, ∑ r₂ ∈ (Finset.univ : Finset (Fin 70)).erase r₁, f r₁ r₂) =
        ∑ r₁ : Fin 70, ∑ r₂ : Fin 70, if r₂ ≠ r₁ then f r₁ r₂ else 0 := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext r₂; simp [Finset.mem_erase]
    rw [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r₁ r₂ => if r₂ < r₁ then f r₂ r₁ else 0), two_mul]
  have hshift : (∑ r₁ : Fin 70, ∑ r₂ ∈ (Finset.univ : Finset (Fin 70)).erase r₁, f r₁ r₂) =
      70 * (∑ t ∈ (Finset.univ : Finset (ZMod 70)).erase 0, |3 * D70 t - 4970|) := by
    have hinner : ∀ r₁ : Fin 70,
        (∑ r₂ ∈ (Finset.univ : Finset (Fin 70)).erase r₁, f r₁ r₂) =
          ∑ t ∈ (Finset.univ : Finset (ZMod 70)).erase 0, |3 * D70 t - 4970| := by
      intro r₁
      refine Finset.sum_bij (fun r₂ _ => toZ r₂ - toZ r₁) ?_ ?_ ?_ ?_
      · intro r₂ hr₂
        rw [Finset.mem_erase] at hr₂ ⊢
        exact ⟨sub_ne_zero.mpr (fun h => hr₂.1 (finEquivZ.injective h)), Finset.mem_univ _⟩
      · intro a _ b _ hab
        exact finEquivZ.injective (sub_left_inj.mp hab)
      · intro t ht
        rw [Finset.mem_erase] at ht
        refine ⟨ofZ (t + toZ r₁), ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have h' : t + toZ r₁ = toZ r₁ := congrArg toZ h
          exact ht.1 (add_eq_right.mp h')
        · change (t + toZ r₁) - toZ r₁ = t
          ring
      · intro r₂ _
        dsimp only [f]
        rw [rowDist_L70]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hZ : (∑ r₁ : Fin 70, ∑ r₂ : Fin 70, if r₁ < r₂ then f r₁ r₂ else 0) = 6440 := by
    rw [hshift, sum_dev_eq] at hdouble
    omega
  have hQ : (∑ r₁ : Fin 70, ∑ r₂ : Fin 70,
      if r₁ < r₂ then (|3 * rowDist L70 r₁ r₂ - ((70 : ℕ) : ℤ) * ((70 : ℕ) + 1)| : ℚ) else 0) = 6440 := by
    have hc : ∀ r₁ r₂ : Fin 70,
        (if r₁ < r₂ then (|3 * rowDist L70 r₁ r₂ - ((70 : ℕ) : ℤ) * ((70 : ℕ) + 1)| : ℚ) else 0) =
          ((if r₁ < r₂ then f r₁ r₂ else 0 : ℤ) : ℚ) := by
      intro r₁ r₂
      split_ifs
      · dsimp only [f]
        norm_num
      · simp
    simp_rw [hc, ← Int.cast_sum, hZ]
    norm_num
  rw [hQ]
  norm_num

/-- Order 70 achieves the exact minimum Latin square imbalance `4 * 70 * 69 / 9 = 6440 / 3`. -/
theorem exists_optimal_latin_70 :
    ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧ imbalance L = (4 * 70 * (70 - 1) / 9 : ℚ) :=
  ⟨L70, L70_isLatin, L70_imbalance⟩


end OptimalOrder70
