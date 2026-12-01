import LatinImbalance.Defs
import Mathlib

/-!
# Certified Optimal Latin Square of Order 76

Constructs an explicit cyclic Latin square `L76 : Fin 76 → Fin 76 → Fin 76` attaining the exact
minimum imbalance `4 * 76 * (76 - 1) / 9 = 7600 / 3`, with every unordered pair of rows having
distance in `{1950, 1952}`.

Verified entirely in the Lean 4 kernel without `native_decide` or `sorry`.
-/

namespace OptimalOrder76

open OMA.S_aist_latin_square_imbalance_1_mod_3
open scoped BigOperators

private def pi76Arr : Array ℕ :=
  #[29, 5, 56, 58, 23, 11, 19, 4, 14, 16, 50, 12, 69, 57, 13, 3, 18, 61, 46, 54,
    65, 49, 8, 63, 6, 72, 75, 44, 31, 0, 66, 39, 64, 25, 20, 38, 70, 17, 32, 60,
    35, 48, 74, 59, 71, 37, 7, 21, 55, 1, 9, 42, 22, 51, 28, 30, 73, 43, 27, 62,
    40, 10, 36, 15, 52, 2, 34, 68, 67, 47, 41, 26, 45, 24, 53, 33]

private def inv76Arr : Array ℕ :=
  #[29, 49, 65, 15, 7, 1, 24, 46, 22, 50, 61, 5, 11, 14, 8, 63, 9, 37, 16, 6,
    34, 47, 52, 4, 73, 33, 71, 58, 54, 0, 55, 28, 38, 75, 66, 40, 62, 45, 35, 31,
    60, 70, 51, 57, 27, 72, 18, 69, 41, 21, 10, 53, 64, 74, 19, 48, 2, 13, 3, 43,
    39, 17, 59, 23, 32, 20, 30, 68, 67, 12, 36, 44, 25, 56, 42, 26]

private def pi76Nat (x : ℕ) : ℕ := pi76Arr.getD x 0
private def inv76Nat (x : ℕ) : ℕ := inv76Arr.getD x 0

private lemma pi76_lt : ∀ x : Fin 76, pi76Nat x.1 < 76 := by decide +kernel
private lemma inv76_lt : ∀ x : Fin 76, inv76Nat x.1 < 76 := by decide +kernel
private lemma pi76_inv76 : ∀ x : Fin 76, pi76Nat (inv76Nat x.1) = x.1 := by decide +kernel
private lemma inv76_pi76 : ∀ x : Fin 76, inv76Nat (pi76Nat x.1) = x.1 := by decide +kernel

private def toZ (x : Fin 76) : ZMod 76 := x
private def ofZ (x : ZMod 76) : Fin 76 := x

private def finEquivZ : Fin 76 ≃ ZMod 76 where
  toFun := toZ
  invFun := ofZ
  left_inv _ := rfl
  right_inv _ := rfl

private def pi76Equiv : ZMod 76 ≃ Fin 76 where
  toFun x := ⟨pi76Nat x.val, pi76_lt ⟨x.val, x.val_lt⟩⟩
  invFun c := ⟨inv76Nat c.1, inv76_lt c⟩
  left_inv x := by
    apply Fin.ext
    exact inv76_pi76 ⟨x.val, x.val_lt⟩
  right_inv c := by
    apply Fin.ext
    exact pi76_inv76 c

/-- The optimal cyclic Latin square of order 76. -/
def L76 (r c : Fin 76) : Fin 76 :=
  ofZ (pi76Equiv.symm c - toZ r)

theorem L76_isLatin : IsLatin L76 := by
  constructor
  · intro r
    change Function.Bijective (fun c : Fin 76 => finEquivZ.symm (pi76Equiv.symm c - finEquivZ r))
    exact finEquivZ.symm.bijective.comp ((Equiv.subRight (finEquivZ r)).bijective.comp pi76Equiv.symm.bijective)
  · intro c
    change Function.Bijective (fun r : Fin 76 => finEquivZ.symm (pi76Equiv.symm c - finEquivZ r))
    exact finEquivZ.symm.bijective.comp ((Equiv.subLeft (pi76Equiv.symm c)).bijective.comp finEquivZ.bijective)

private def D76 (t : ZMod 76) : ℤ :=
  ∑ x : ZMod 76, |(pi76Equiv x : ℤ) - (pi76Equiv (x + t) : ℤ)|

private lemma rowDist_L76 (r₁ r₂ : Fin 76) : rowDist L76 r₁ r₂ = D76 (toZ r₂ - toZ r₁) := by
  unfold rowDist D76 L76
  rw [← Equiv.sum_comp pi76Equiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp pi76Equiv]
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

private lemma D76_neg (t : ZMod 76) : D76 (-t) = D76 t := by
  unfold D76
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change |(pi76Equiv (x + t) : ℤ) - (pi76Equiv (x + t + -t) : ℤ)| =
    |(pi76Equiv x : ℤ) - (pi76Equiv (x + t) : ℤ)|
  rw [add_neg_cancel_right]
  exact abs_sub_comm _ _

private def natAbsDiff (a b : ℕ) : ℕ := if a ≥ b then a - b else b - a

private def D76Fast (t : ℕ) : ℕ :=
  (List.range 76).foldl (fun acc x => acc + natAbsDiff (pi76Nat x) (pi76Nat ((x + t) % 76))) 0

private def dev76Fast (t : ℕ) : ℕ :=
  natAbsDiff (3 * D76Fast t) 5852

private def sumDev76Fast : ℕ :=
  (List.range 76).foldl (fun acc t => if t = 0 then acc else acc + dev76Fast t) 0

private lemma sumDev76Fast_eq : sumDev76Fast = 200 := by decide +kernel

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

private lemma D76_eq_fast (t : ZMod 76) : D76 t = (D76Fast t.val : ℤ) := by
  unfold D76 D76Fast
  rw [foldl_add_eq, zero_add, ← sum_fin_eq_range 76, Nat.cast_sum]
  rw [← Equiv.sum_comp finEquivZ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [natAbsDiff_cast]
  have h1 : (pi76Equiv (finEquivZ x) : ℤ) = (pi76Nat x.1 : ℤ) := rfl
  have h2 : (pi76Equiv (finEquivZ x + t) : ℤ) = (pi76Nat ((x.1 + t.val) % 76) : ℤ) := by
    have hv : (finEquivZ x + t).val = (x.1 + t.val) % 76 := ZMod.val_add (finEquivZ x) t
    change (pi76Nat (finEquivZ x + t).val : ℤ) = _
    rw [hv]
  rw [h1, h2]

private lemma sum_dev_eq :
    (∑ t ∈ (Finset.univ : Finset (ZMod 76)).erase 0, |3 * D76 t - 5852|) = 200 := by
  have h1 : (∑ t ∈ (Finset.univ : Finset (ZMod 76)).erase 0, |3 * D76 t - 5852|) =
      ∑ t : ZMod 76, if t = 0 then (0 : ℤ) else |3 * D76 t - 5852| := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp [Finset.mem_erase]
  rw [h1, ← Equiv.sum_comp finEquivZ]
  have h2 : (∑ t : Fin 76, if finEquivZ t = 0 then (0 : ℤ) else |3 * D76 (finEquivZ t) - 5852|) =
      ((∑ t : Fin 76, if t.1 = 0 then 0 else dev76Fast t.1 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hz : finEquivZ t = 0 ↔ t.1 = 0 := by
      constructor
      · intro h; exact congrArg ZMod.val h
      · intro h; exact Fin.ext h
    by_cases ht : t.1 = 0
    · simp [hz.mpr ht, ht]
    · simp only [hz.not.mpr ht, ↓reduceIte, ht]
      rw [D76_eq_fast]
      unfold dev76Fast
      rw [natAbsDiff_cast]
      change |3 * (D76Fast t.1 : ℤ) - 5852| = |((3 * D76Fast t.1 : ℕ) : ℤ) - ((5852 : ℕ) : ℤ)|
      push_cast; rfl
  rw [h2, sum_fin_eq_range 76 (fun t => if t = 0 then 0 else dev76Fast t)]
  have h3 : sumDev76Fast = ((List.range 76).map (fun t => if t = 0 then 0 else dev76Fast t)).sum := by
    unfold sumDev76Fast
    have hf : (fun acc t => if t = 0 then acc else acc + dev76Fast t) =
        (fun acc t => acc + (if t = 0 then 0 else dev76Fast t)) := by
      ext acc t; split_ifs <;> omega
    rw [hf, foldl_add_eq, zero_add]
  rw [← h3, sumDev76Fast_eq]
  rfl

theorem L76_imbalance : imbalance L76 = (4 * 76 * (76 - 1) / 9 : ℚ) := by
  unfold imbalance
  let f : Fin 76 → Fin 76 → ℤ := fun r₁ r₂ => |3 * rowDist L76 r₁ r₂ - 5852|
  have hsym : ∀ r₁ r₂ : Fin 76, f r₁ r₂ = f r₂ r₁ := by
    intro r₁ r₂
    dsimp only [f]
    rw [rowDist_L76, rowDist_L76]
    have hneg : toZ r₁ - toZ r₂ = -(toZ r₂ - toZ r₁) := by ring
    rw [hneg, D76_neg]
  have hdouble : (2 : ℤ) * (∑ r₁ : Fin 76, ∑ r₂ : Fin 76, if r₁ < r₂ then f r₁ r₂ else 0) =
      ∑ r₁ : Fin 76, ∑ r₂ ∈ (Finset.univ : Finset (Fin 76)).erase r₁, f r₁ r₂ := by
    have hsplit : ∀ r₁ r₂ : Fin 76,
        (if r₂ ≠ r₁ then f r₁ r₂ else 0) =
          (if r₁ < r₂ then f r₁ r₂ else 0) + (if r₂ < r₁ then f r₂ r₁ else 0) := by
      intro r₁ r₂
      rcases lt_trichotomy r₁ r₂ with h | rfl | h
      · simp [h, h.ne', not_lt_of_ge h.le]
      · simp
      · simp [h, h.ne, not_lt_of_ge h.le, hsym r₁ r₂]
    have h1 : (∑ r₁ : Fin 76, ∑ r₂ ∈ (Finset.univ : Finset (Fin 76)).erase r₁, f r₁ r₂) =
        ∑ r₁ : Fin 76, ∑ r₂ : Fin 76, if r₂ ≠ r₁ then f r₁ r₂ else 0 := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext r₂; simp [Finset.mem_erase]
    rw [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r₁ r₂ => if r₂ < r₁ then f r₂ r₁ else 0), two_mul]
  have hshift : (∑ r₁ : Fin 76, ∑ r₂ ∈ (Finset.univ : Finset (Fin 76)).erase r₁, f r₁ r₂) =
      76 * (∑ t ∈ (Finset.univ : Finset (ZMod 76)).erase 0, |3 * D76 t - 5852|) := by
    have hinner : ∀ r₁ : Fin 76,
        (∑ r₂ ∈ (Finset.univ : Finset (Fin 76)).erase r₁, f r₁ r₂) =
          ∑ t ∈ (Finset.univ : Finset (ZMod 76)).erase 0, |3 * D76 t - 5852| := by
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
        rw [rowDist_L76]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hZ : (∑ r₁ : Fin 76, ∑ r₂ : Fin 76, if r₁ < r₂ then f r₁ r₂ else 0) = 7600 := by
    rw [hshift, sum_dev_eq] at hdouble
    omega
  have hQ : (∑ r₁ : Fin 76, ∑ r₂ : Fin 76,
      if r₁ < r₂ then (|3 * rowDist L76 r₁ r₂ - ((76 : ℕ) : ℤ) * ((76 : ℕ) + 1)| : ℚ) else 0) = 7600 := by
    have hc : ∀ r₁ r₂ : Fin 76,
        (if r₁ < r₂ then (|3 * rowDist L76 r₁ r₂ - ((76 : ℕ) : ℤ) * ((76 : ℕ) + 1)| : ℚ) else 0) =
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

/-- Order 76 achieves the exact minimum Latin square imbalance `4 * 76 * 75 / 9 = 7600 / 3`. -/
theorem exists_optimal_latin_76 :
    ∃ L : Fin 76 → Fin 76 → Fin 76, IsLatin L ∧ imbalance L = (4 * 76 * (76 - 1) / 9 : ℚ) :=
  ⟨L76, L76_isLatin, L76_imbalance⟩


end OptimalOrder76
