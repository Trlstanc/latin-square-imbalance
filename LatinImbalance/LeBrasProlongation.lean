import LatinImbalance.Defs
import Mathlib

/-!
# Folded prime Latin squares and end-column prolongation

The square is represented by the position of each symbol in each row. Multiplication
up to sign provides the row permutations, and the Cayley transform gives the common
row distance. The prolongation works for any family of disjoint transversals and is
specialized to the first one or two folded-square transversals below.
-/

namespace LeBrasProlongation
open OMA.S_aist_latin_square_imbalance_1_mod_3
open scoped BigOperators

def rep {p : ℕ} (x : ZMod p) : ℕ := min x.val (p - x.val)

section Fold
variable {p m : ℕ} [NeZero p] (hp : p = 2 * m + 1)

include hp in
lemma rep_le (x : ZMod p) : rep x ≤ m := by
  have := x.val_lt
  unfold rep
  omega

omit [NeZero p] in
include hp in
lemma rep_cast {i : ℕ} (hi : i ≤ m) : rep (i : ZMod p) = i := by
  rw [rep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

lemma rep_neg (x : ZMod p) : rep (-x) = rep x := by
  by_cases h : x = 0
  · simp [h]
  · let : NeZero x := ⟨h⟩
    rw [rep, rep, ZMod.val_neg_of_ne_zero]
    have := x.val_lt
    omega

lemma cast_rep (x : ZMod p) : (rep x : ZMod p) = x ∨ (rep x : ZMod p) = -x := by
  by_cases h : x.val ≤ p - x.val
  · exact Or.inl (by rw [rep, min_eq_left h, ZMod.natCast_zmod_val])
  · have he : p - x.val + x.val = p := by have := x.val_lt; omega
    have he' := congrArg (fun i : ℕ => (i : ZMod p)) he
    push_cast at he'
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at he'
    exact Or.inr (by rw [rep, min_eq_right (by omega)]; exact eq_neg_of_add_eq_zero_left he')

include hp in
theorem rep_abs_eq_min (x y : ZMod p) :
    Int.natAbs ((rep x : ℤ) - (rep y : ℤ)) = min (rep (x - y)) (rep (x + y)) := by
  have core (u v : ℕ) (hu : u ≤ m) (hv : v ≤ m) :
      Int.natAbs ((u : ℤ) - (v : ℤ)) =
        min (rep ((u : ZMod p) - (v : ZMod p))) (rep ((u : ZMod p) + (v : ZMod p))) := by
    wlog huv : v ≤ u generalizing u v
    · rw [← Int.natAbs_neg, neg_sub, ← rep_neg ((u : ZMod p) - (v : ZMod p)), neg_sub, add_comm]
      exact this v u hv hu (by omega)
    rw [← Nat.cast_sub huv, Int.natAbs_natCast, ← Nat.cast_sub huv,
      rep_cast hp (show u - v ≤ m by omega), ← Nat.cast_add, rep,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have h := core (rep x) (rep y) (rep_le hp x) (rep_le hp y)
  rcases cast_rep x with hx | hx <;> rcases cast_rep y with hy | hy
  · simpa [hx, hy] using h
  · rw [hx, hy, sub_neg_eq_add, ← sub_eq_add_neg, min_comm] at h
    exact h
  · have h₁ : -x - y = -(x + y) := by abel
    have h₂ : -x + y = -(x - y) := by abel
    rw [hx, hy, h₁, h₂, rep_neg, rep_neg, min_comm] at h
    exact h
  · have h₁ : -x - -y = -(x - y) := by abel
    have h₂ : -x + -y = -(x + y) := by abel
    rw [hx, hy, h₁, h₂, rep_neg, rep_neg] at h
    exact h

lemma rep_eq_iff (x y : ZMod p) : rep x = rep y ↔ x = y ∨ x = -y := by
  refine ⟨fun h => ?_, ?_⟩
  · have he : (rep x : ZMod p) = (rep y : ZMod p) := congrArg Nat.cast h
    rcases cast_rep x with hx | hx <;> rcases cast_rep y with hy | hy <;>
      rw [hx, hy] at he
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr (by simpa using congrArg Neg.neg he)
    · exact Or.inl (neg_injective he)
  · rintro (rfl | h)
    · rfl
    · rw [h, rep_neg]

lemma rep_mul_rep (a x : ZMod p) : rep (a * (rep x : ZMod p)) = rep (a * x) := by
  rcases cast_rep x with h | h <;> simp [h, rep_neg]

end Fold

section Prime
variable {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)
abbrev Half (size : ℕ) := {i : ℕ // i ∈ Finset.Icc 1 size}

include hp in
lemma half_ne_zero (i : Half m) : (i.val : ZMod p) ≠ 0 := by
  have hi := Finset.mem_Icc.mp i.property
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

lemma rep_pos {x : ZMod p} (hx : x ≠ 0) : 0 < rep x := by
  have hv : x.val ≠ 0 := fun h => hx (by simpa [h] using (ZMod.natCast_zmod_val x).symm)
  have := x.val_lt
  unfold rep
  omega

def fold (x : ZMod p) (hx : x ≠ 0) : Half m :=
  ⟨rep x, Finset.mem_Icc.mpr ⟨rep_pos hx, rep_le hp x⟩⟩

noncomputable def scale (a : ZMod p) (ha : a ≠ 0) : Half m ≃ Half m :=
  Equiv.ofBijective (fun i => fold hp (a * (i.val : ZMod p)) (mul_ne_zero ha (half_ne_zero hp i))) <| by
    apply Finite.injective_iff_bijective.mp
    intro i j h
    have he := congrArg Subtype.val h
    change rep (a * (i.val : ZMod p)) = rep (a * (j.val : ZMod p)) at he
    apply Subtype.ext
    apply Eq.trans (rep_cast hp (Finset.mem_Icc.mp i.property).2).symm
    refine Eq.trans ((rep_eq_iff _ _).mpr ?_) (rep_cast hp (Finset.mem_Icc.mp j.property).2)
    rcases (rep_eq_iff _ _).mp he with h | h
    · exact Or.inl (mul_left_cancel₀ ha h)
    · exact Or.inr (mul_left_cancel₀ ha (by simpa only [mul_neg] using h))

def T (m : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  ∑ c ∈ Finset.Icc 1 m, Int.natAbs ((c : ℤ) - (rep ((a : ZMod p) * (c : ZMod p)) : ℤ))

def M (m : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  ∑ c ∈ Finset.Icc 1 m, min c (rep ((a : ZMod p) * (c : ZMod p)))

lemma half_sum (f : ℕ → ℕ) :
    (∑ c : Half m, f c.val) = ∑ c ∈ Finset.Icc 1 m, f c := by
  exact Finset.sum_attach _ _

lemma twice_sum_Icc (m : ℕ) : 2 * (∑ c ∈ Finset.Icc 1 m, c) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp)]
    nlinarith

include hp in
theorem T_add_two_M (a : (ZMod p)ˣ) : T m a + 2 * M m a = m * (m + 1) := by
  have he := Equiv.sum_comp (scale hp (a : ZMod p) a.ne_zero) (fun i : Half m => i.val)
  change (∑ c : Half m, rep ((a : ZMod p) * (c.val : ZMod p))) = ∑ c : Half m, c.val at he
  rw [half_sum (fun c => rep ((a : ZMod p) * (c : ZMod p))), half_sum (fun c => c)] at he
  rw [T, M, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ c ∈ Finset.Icc 1 m, (c + rep ((a : ZMod p) * (c : ZMod p))) := by
      apply Finset.sum_congr rfl
      intro c _
      generalize rep ((a : ZMod p) * (c : ZMod p)) = d
      omega
    _ = _ := by rw [Finset.sum_add_distrib, he, ← two_mul, twice_sum_Icc]

include hp in
lemma cayley_sum (a : (ZMod p)ˣ) (ha : (a : ZMod p) ≠ 1)
    (b : (ZMod p)ˣ) (hb : (b : ZMod p) = (1 + (a : ZMod p)) * (1 - (a : ZMod p))⁻¹) :
    T m a = M m b := by
  have hn : (1 - (a : ZMod p)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have he := Equiv.sum_comp (scale hp _ hn)
    (fun c : Half m => min c.val (rep ((b : ZMod p) * (c.val : ZMod p))))
  change (∑ c : Half m, min (rep ((1 - (a : ZMod p)) * (c.val : ZMod p)))
      (rep ((b : ZMod p) * (rep ((1 - (a : ZMod p)) * (c.val : ZMod p)) : ZMod p)))) =
      ∑ c : Half m, min c.val (rep ((b : ZMod p) * (c.val : ZMod p))) at he
  rw [half_sum (fun c => min (rep ((1 - (a : ZMod p)) * (c : ZMod p)))
    (rep ((b : ZMod p) * (rep ((1 - (a : ZMod p)) * (c : ZMod p)) : ZMod p)))),
    half_sum (fun c => min c (rep ((b : ZMod p) * (c : ZMod p))))] at he
  rw [M, ← he, T]
  apply Finset.sum_congr rfl
  intro c hc
  have h := rep_abs_eq_min hp (c : ZMod p) ((a : ZMod p) * (c : ZMod p))
  rw [rep_cast hp (Finset.mem_Icc.mp hc).2] at h
  rw [h, rep_mul_rep, hb]
  congr 1
  · congr 1
    ring
  · congr 1
    field_simp

include hp in
private lemma two_ne_zero : (2 : ZMod p) ≠ 0 := by
  have hprime := (Fact.out (p := p.Prime)).two_le
  have hp2 : 2 < p := by omega
  intro h
  have hv := congrArg ZMod.val h
  change ( (2 : ℕ) : ZMod p).val = (0 : ZMod p).val at hv
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp2, ZMod.val_zero] at hv
  contradiction

include hp in
/-- Every positive folded representative has precisely the two preimages given by its signs. -/
theorem rep_two_to_one (i : Half m) :
    (i.val : ZMod p) ≠ -(i.val : ZMod p) ∧
      ∀ x : ZMod p, rep x = i.val ↔ x = (i.val : ZMod p) ∨ x = -(i.val : ZMod p) := by
  refine ⟨?_, fun x => ?_⟩
  · intro he
    apply mul_ne_zero (two_ne_zero hp) (half_ne_zero hp i)
    linear_combination he
  · rw [← rep_eq_iff, rep_cast hp (Finset.mem_Icc.mp i.property).2]

include hp in
theorem leBras_involution (a : (ZMod p)ˣ) (ha : a ≠ 1) (ha' : a ≠ -1) :
    ∃ b : (ZMod p)ˣ, (b : ZMod p) = (1 + (a : ZMod p)) * (1 - (a : ZMod p))⁻¹ ∧
      b ≠ 1 ∧ b ≠ -1 ∧ (1 + (b : ZMod p)) * (1 - (b : ZMod p))⁻¹ = -((a : ZMod p)⁻¹) ∧
      T m a = M m b ∧ T m b = M m a := by
  let A := (a : ZMod p)
  have hA : A ≠ 1 := fun h => ha (Units.ext h)
  have hA' : A ≠ -1 := fun h => ha' (Units.ext h)
  have hAz : A ≠ 0 := a.ne_zero
  have hminus : 1 - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have hplus : 1 + A ≠ 0 := fun h => hA' (eq_neg_of_add_eq_zero_right h)
  have htwo := two_ne_zero hp
  let B := (1 + A) * (1 - A)⁻¹
  let b := Units.mk0 B (mul_ne_zero hplus (inv_ne_zero hminus))
  have hB : B * (1 - A) = 1 + A := by dsimp [B]; field_simp
  have hb : B ≠ 1 := by
    intro h
    rw [h] at hB
    apply mul_ne_zero htwo hAz
    linear_combination -hB
  have hb' : B ≠ -1 := by
    intro h
    rw [h] at hB
    apply htwo
    linear_combination -hB
  have hc : (1 + B) * (1 - B)⁻¹ = -A⁻¹ := by
    have hn : 1 - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    field_simp
    linear_combination -hB
  refine ⟨b, rfl, fun h => hb (congrArg Units.val h),
    fun h => hb' (congrArg Units.val h), hc, cayley_sum hp a hA b rfl, ?_⟩
  have hval : ((-a⁻¹ : (ZMod p)ˣ) : ZMod p) = -A⁻¹ := by
    rw [Units.val_neg, Units.val_inv_eq_inv_val]
  have h := cayley_sum hp b hb (-a⁻¹) (hval.trans hc.symm)
  rwa [show M m (-a⁻¹) = M m a from ?_] at h
  have he := Equiv.sum_comp (scale hp A hAz)
    (fun c : Half m => min c.val (rep (-A⁻¹ * (c.val : ZMod p))))
  change (∑ c : Half m, min (rep (A * (c.val : ZMod p)))
      (rep (-A⁻¹ * (rep (A * (c.val : ZMod p)) : ZMod p)))) = _ at he
  rw [half_sum (fun c => min (rep (A * (c : ZMod p)))
    (rep (-A⁻¹ * (rep (A * (c : ZMod p)) : ZMod p)))),
    half_sum (fun c => min c (rep (-A⁻¹ * (c : ZMod p))))] at he
  unfold M at ⊢
  rw [hval]
  rw [← he]
  apply Finset.sum_congr rfl
  intro c hc
  rw [rep_mul_rep, neg_mul, rep_neg, ← mul_assoc, inv_mul_cancel₀ hAz, one_mul,
    rep_cast hp (Finset.mem_Icc.mp hc).2, min_comm]

include hp in
theorem leBras_T_eq (a : (ZMod p)ˣ) (ha : a ≠ 1) (ha' : a ≠ -1) :
    3 * T m a = m * (m + 1) := by
  obtain ⟨b, _, _, _, _, hab, hba⟩ := leBras_involution hp a ha ha'
  have h₁ := T_add_two_M hp a
  have h₂ := T_add_two_M hp b
  omega

end Prime

def finHalf (size : ℕ) : Fin size ≃ Half size where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩⟩
  invFun i := ⟨i.val - 1, by have := Finset.mem_Icc.mp i.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    have := Finset.mem_Icc.mp i.property
    change i.val - 1 + 1 = i.val
    omega

section Prime
variable {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)

def scalar (r : Fin m) : ZMod p := ((r.val + 1 : ℕ) : ZMod p)

include hp in
lemma scalar_ne_zero (r : Fin m) : scalar (p := p) r ≠ 0 :=
  half_ne_zero hp (finHalf m r)

noncomputable def positions (r : Fin m) : Fin m ≃ Fin m :=
  (finHalf m).trans ((scale hp (scalar r) (scalar_ne_zero hp r)).trans (finHalf m).symm)

lemma positions_val (r s : Fin m) :
    (positions hp r s).val = rep (scalar (p := p) r * scalar s) - 1 := rfl

lemma scalar_positions (r s : Fin m) :
    scalar (p := p) (positions hp r s) = (rep (scalar (p := p) r * scalar s) : ZMod p) := by
  have h := rep_pos (mul_ne_zero (scalar_ne_zero hp r) (scalar_ne_zero hp s))
  have he : (positions hp r s).val + 1 = rep (scalar (p := p) r * scalar s) := by
    rw [positions_val]; omega
  exact congrArg Nat.cast he

lemma positions_comm (r s : Fin m) : positions hp r s = positions hp s r := by
  apply Fin.ext
  rw [positions_val, positions_val, mul_comm]

noncomputable def leBras (r c : Fin m) : Fin m := (positions hp r).symm c

theorem leBras_isLatin : IsLatin (leBras (p := p) hp) := by
  refine ⟨fun r => (positions hp r).symm.bijective, fun c => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro r t h
  have hr := (positions hp r).apply_symm_apply c
  have ht := (positions hp t).apply_symm_apply c
  change (positions hp r).symm c = (positions hp t).symm c at h
  rw [h] at hr
  rw [positions_comm hp r] at hr
  rw [positions_comm hp t] at ht
  exact (positions hp _).injective (hr.trans ht.symm)

lemma rowDist_positions {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    rowDist (fun i j => (P i).symm j) r t =
      ∑ s : Fin n, |(P r s : ℤ) - (P t s : ℤ)| := by
  classical
  unfold rowDist
  rw [← Equiv.sum_comp (P r)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (P t)]
  simp

theorem leBras_rowDist_scaled (r t : Fin m) (hrt : r ≠ t) :
    3 * rowDist (leBras hp) r t = (m : ℤ) * (m + 1) := by
  let a := Units.mk0 (scalar (p := p) t / scalar r)
    (div_ne_zero (scalar_ne_zero hp t) (scalar_ne_zero hp r))
  have hs : (a : ZMod p) * scalar r = scalar t := by
    change scalar t / scalar r * scalar r = scalar t
    exact div_mul_cancel₀ _ (scalar_ne_zero hp r)
  have hcast (i : Fin m) : rep (scalar (p := p) i) = i.val + 1 :=
    rep_cast hp i.isLt
  have hsign : (a : ZMod p) ≠ 1 ∧ (a : ZMod p) ≠ -1 := by
    have hn : ¬(scalar (p := p) t = scalar r ∨ scalar (p := p) t = -scalar r) := by
      intro h
      have hh := (rep_eq_iff _ _).mpr h
      rw [hcast, hcast] at hh
      exact hrt (Fin.ext (by omega))
    exact ⟨fun h => hn (Or.inl (by simpa [h] using hs.symm)),
      fun h => hn (Or.inr (by simpa [h] using hs.symm))⟩
  have hT := leBras_T_eq hp a
    (fun h => hsign.1 (congrArg Units.val h)) (fun h => hsign.2 (congrArg Units.val h))
  have he : rowDist (leBras hp) r t = (T m a : ℤ) := by
    unfold leBras
    rw [rowDist_positions, T, Nat.cast_sum]
    let f : ℕ → ℤ := fun c =>
      (Int.natAbs ((c : ℤ) - (rep ((a : ZMod p) * (c : ZMod p)) : ℤ)) : ℤ)
    have hf : (∑ s : Fin m, f ((positions hp r s).val + 1)) =
        ∑ c ∈ Finset.Icc 1 m, f c := by
      rw [Equiv.sum_comp (positions hp r) (fun s => f (s.val + 1))]
      exact (Equiv.sum_comp (finHalf m) (fun c => f c.val)).trans (Finset.sum_attach _ _)
    change _ = ∑ c ∈ Finset.Icc 1 m, f c
    rw [← hf]
    apply Finset.sum_congr rfl
    intro s _
    have hcol := rep_pos (mul_ne_zero (scalar_ne_zero hp t) (scalar_ne_zero hp s))
    have ht : (positions hp t s).val + 1 = rep (scalar (p := p) t * scalar s) := by
      rw [positions_val]; omega
    have hmul : (a : ZMod p) * scalar (positions hp r s) =
        (a : ZMod p) * (rep (scalar (p := p) r * scalar s) : ZMod p) := by
      rw [scalar_positions]
    change _ = ((Int.natAbs (((positions hp r s).val + 1 : ℕ) -
      (rep ((a : ZMod p) * scalar (positions hp r s)) : ℤ))) : ℤ)
    rw [hmul, rep_mul_rep, ← mul_assoc, hs, ← ht, Int.natCast_natAbs]
    congr 1
    push_cast
    ring
  rw [he]
  exact_mod_cast hT

theorem leBras_rowDist (r t : Fin m) (hrt : r ≠ t) :
    rowDist (leBras hp) r t = (m : ℤ) * (m + 1) / 3 := by
  have := leBras_rowDist_scaled hp r t hrt
  omega

theorem leBras_imbalance_zero : imbalance (leBras (p := p) hp) = 0 := by
  classical
  unfold imbalance
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro t _
  split_ifs with h
  · have he := leBras_rowDist_scaled hp r t (ne_of_lt h)
    have hh := congrArg (fun x : ℤ => (x : ℚ)) he
    push_cast at hh
    simp only [Int.cast_natCast, hh, sub_self, abs_zero]
  · rfl

include hp in
theorem leBras_sbls_exists :
    ∃ L : Fin m → Fin m → Fin m, IsLatin L ∧ imbalance L = 0 :=
  ⟨leBras hp, leBras_isLatin hp, leBras_imbalance_zero hp⟩

end Prime

section Transversals
variable {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)

theorem transversal_column_bijective (hm : Odd m) (k : Fin m) :
    Function.Bijective (fun r => positions hp r (positions hp k r)) := by
  have hn : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    obtain ⟨j, hj⟩ := hm
    omega
  apply Finite.injective_iff_bijective.mp
  intro r t he
  have form (r : Fin m) : (positions hp r (positions hp k r)).val + 1 =
      rep (scalar (p := p) k * scalar r ^ 2) := by
    have hpos := rep_pos (mul_ne_zero (scalar_ne_zero hp r)
      (scalar_ne_zero hp (positions hp k r)))
    rw [positions_val, Nat.sub_add_cancel hpos, scalar_positions, rep_mul_rep]
    congr 1
    ring
  have hh := congrArg (fun i : Fin m => i.val + 1) he
  rw [form, form, rep_eq_iff] at hh
  rcases hh with hh | hh
  · have hs := mul_left_cancel₀ (scalar_ne_zero hp k) hh
    have hr := (rep_eq_iff _ _).2 (sq_eq_sq_iff_eq_or_eq_neg.1 hs)
    unfold scalar at hr
    rw [rep_cast hp r.isLt, rep_cast hp t.isLt] at hr
    exact Fin.ext (by omega)
  · have hs : scalar (p := p) r ^ 2 = -(scalar t ^ 2) :=
      mul_left_cancel₀ (scalar_ne_zero hp k) (by simpa only [mul_neg] using hh)
    exfalso
    apply hn
    refine ⟨scalar r / scalar t, ?_⟩
    rw [← sq, div_pow, hs, neg_div, div_self (pow_ne_zero _ (scalar_ne_zero hp t))]

theorem leBras_transversal (hm : Odd m) (k : Fin m) :
    Function.Bijective (fun r => positions hp k r) ∧
    Function.Bijective (fun r => positions hp r (positions hp k r)) ∧
    ∀ r, leBras hp r (positions hp r (positions hp k r)) = positions hp k r :=
  ⟨(positions hp k).bijective, transversal_column_bijective hp hm k,
    fun r => (positions hp r).symm_apply_apply _⟩

theorem leBras_transversals_disjoint (r : Fin m) :
    Function.Injective (fun k => positions hp r (positions hp k r)) := by
  intro k l h
  have hh := (positions hp r).injective h
  rw [positions_comm hp k, positions_comm hp l] at hh
  exact (positions hp r).injective hh

end Transversals

section Paley

def paley19Perm : Fin 19 → Fin 19 :=
  ![10, 4, 13, 9, 6, 1, 7, 2, 16, 5, 12, 8, 11, 18, 15, 14, 3, 0, 17]

def paley19Inv : Fin 19 → Fin 19 :=
  ![17, 5, 7, 16, 1, 9, 4, 6, 11, 3, 0, 12, 10, 2, 15, 14, 8, 18, 13]

def QR19 (x : Fin 19) : Prop :=
  ∃ y : Fin 19, y ≠ 0 ∧ y * y = x

theorem paley19_two_band : ∀ x : Fin 19, QR19 x ↔ paley19Perm x < 9 := by
  unfold QR19
  decide +kernel

def paley19Square (r c : Fin 19) : Fin 19 := paley19Inv c - r

theorem paley19_isLatin : IsLatin paley19Square := by
  unfold IsLatin
  simp only [Fintype.bijective_iff_injective_and_card, and_true]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem paley19_imbalance : imbalance paley19Square = 4 * 19 * 18 / 9 := by
  have h : (∑ r : Fin 19, ∑ t : Fin 19,
      if r < t then |3 * rowDist paley19Square r t - (19 : ℤ) * 20| else 0) = 456 := by
    decide +kernel
  have hh := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at hh
  unfold imbalance
  norm_num at hh ⊢
  rw [hh]
  norm_num

end Paley


section Prolongation
variable {m k : ℕ}

structure Transversals (P : Fin m → Fin m ≃ Fin m) where
  symbol : Fin k → Fin m ≃ Fin m
  column : Fin k → Fin m ≃ Fin m
  incidence : ∀ i r, column i r = P r (symbol i r)
  disjoint : ∀ r, Function.Injective (fun i => column i r)

private noncomputable def exchangeFun (f : Fin k ↪ Fin m) :
    Fin m ⊕ Fin k → Fin m ⊕ Fin k := by
  classical
  exact Sum.elim (fun x => if h : ∃ i, f i = x then Sum.inr h.choose else Sum.inl x)
    (fun i => Sum.inl (f i))

private lemma exchange_hit (f : Fin k ↪ Fin m) (i : Fin k) :
    exchangeFun f (Sum.inl (f i)) = Sum.inr i := by
  classical
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  simp only [exchangeFun, Sum.elim_inl, dif_pos h, Sum.inr.injEq]
  exact f.injective h.choose_spec

private lemma exchange_miss (f : Fin k ↪ Fin m) (x : Fin m) (h : ¬ ∃ i, f i = x) :
    exchangeFun f (Sum.inl x) = Sum.inl x := by
  classical
  simp [exchangeFun, h]

private noncomputable def exchange (f : Fin k ↪ Fin m) : Equiv.Perm (Fin m ⊕ Fin k) :=
  Function.Involutive.toPerm (f := exchangeFun f) (by
    intro x
    cases x with
    | inr i => exact exchange_hit f i
    | inl x =>
      by_cases h : ∃ i, f i = x
      · obtain ⟨i, rfl⟩ := h
        rw [exchange_hit]
        rfl
      · rw [exchange_miss f x h, exchange_miss f x h])

private def addRightFin (i : Fin k) : Fin k ≃ Fin k := by
  let : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact Equiv.addRight i

variable {P : Fin m → Fin m ≃ Fin m} (A : Transversals (k := k) P)

private def rowEmbedding (r : Fin m) : Fin k ↪ Fin m :=
  ⟨fun i => A.column i r, A.disjoint r⟩

private def symbolEmbedding
    (hP : ∀ s, Function.Injective (fun r => P r s)) (s : Fin m) : Fin k ↪ Fin m :=
  ⟨fun i => A.column i ((A.symbol i).symm s), by
    intro i j h
    have hi := A.incidence i ((A.symbol i).symm s)
    have hj := A.incidence j ((A.symbol j).symm s)
    rw [Equiv.apply_symm_apply] at hi hj
    have hrow : (A.symbol i).symm s = (A.symbol j).symm s := by
      exact hP s (hi.symm.trans (h.trans hj))
    exact A.disjoint _ (by simpa only [hrow] using h)⟩

noncomputable def prolongedPositionsSum :
    Fin m ⊕ Fin k → Equiv.Perm (Fin m ⊕ Fin k)
  | Sum.inl r => (Equiv.sumCongr (P r) (Equiv.refl _)).trans (exchange (rowEmbedding A r))
  | Sum.inr i => Equiv.sumCongr ((A.symbol i).symm.trans (A.column i)) (addRightFin i)

noncomputable def prolongedPositions (r : Fin (m + k)) : Fin (m + k) ≃ Fin (m + k) :=
  finSumFinEquiv.symm.trans ((prolongedPositionsSum A (finSumFinEquiv.symm r)).trans finSumFinEquiv)

noncomputable def prolong (r c : Fin (m + k)) : Fin (m + k) :=
  (prolongedPositions A r).symm c

lemma latin_of_positions {n : ℕ} (Q : Fin n → Fin n ≃ Fin n)
    (hQ : ∀ s, Function.Injective (fun r => Q r s)) :
    IsLatin (fun r c => (Q r).symm c) := by
  refine ⟨fun r => (Q r).symm.bijective, fun c => Finite.injective_iff_bijective.mp ?_⟩
  intro r t h
  change (Q r).symm c = (Q t).symm c at h
  apply hQ ((Q t).symm c)
  change Q r ((Q t).symm c) = Q t ((Q t).symm c)
  rw [← h, (Q r).apply_symm_apply, h, (Q t).apply_symm_apply]

theorem prolong_isLatin (hP : ∀ s, Function.Injective (fun r => P r s)) :
    IsLatin (prolong A) := by
  apply latin_of_positions
  intro s
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  suffices h : Function.Injective (fun r => prolongedPositionsSum A r s) by
    intro r t he
    apply finSumFinEquiv.symm.injective
    apply h
    simpa only [prolongedPositions, Equiv.trans_apply, Equiv.symm_apply_apply] using
      finSumFinEquiv.injective he
  cases s with
  | inr i =>
    let e := Equiv.sumCongr (A.column i) (addRightFin i)
    convert e.injective using 1
    funext r
    cases r with
    | inl r => rfl
    | inr j =>
      change Sum.inr (i + j) = Sum.inr (j + i)
      let : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      rw [add_comm]
  | inl s =>
    let e := (Equiv.sumCongr (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hP s)))
      (Equiv.refl _)).trans (exchange (symbolEmbedding A hP s))
    convert e.injective using 1
    funext r
    cases r with
    | inr i => rfl
    | inl r =>
      change exchangeFun (rowEmbedding A r) (Sum.inl (P r s)) =
        exchangeFun (symbolEmbedding A hP s) (Sum.inl (P r s))
      by_cases he : ∃ i, A.column i r = P r s
      · obtain ⟨i, hi⟩ := he
        have hs : (A.symbol i).symm s = r := by
          apply (A.symbol i).injective
          rw [Equiv.apply_symm_apply]
          exact ((P r).injective ((A.incidence i r).symm.trans hi)).symm
        have hl : rowEmbedding A r i = P r s := hi
        have hr : symbolEmbedding A hP s i = P r s := by
          change A.column i ((A.symbol i).symm s) = P r s
          rwa [hs]
        rw [← hl, exchange_hit, hl, ← hr, exchange_hit]
      · rw [exchange_miss _ _ he, exchange_miss]
        rintro ⟨i, hi⟩
        have hp : P ((A.symbol i).symm s) s = P r s := by
          have hh := A.incidence i ((A.symbol i).symm s)
          rw [Equiv.apply_symm_apply] at hh
          exact hh.symm.trans hi
        change A.column i ((A.symbol i).symm s) = P r s at hi
        exact he ⟨i, by rwa [hP s hp] at hi⟩


private abbrev old (i : Fin m) : Fin (m + k) := Fin.castAdd k i
private abbrev new (i : Fin k) : Fin (m + k) := Fin.natAdd m i

private lemma prolong_old_hit (r : Fin m) (i : Fin k) :
    prolongedPositions A (old r) (old (A.symbol i r)) = new i := by
  simp only [prolongedPositions, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change finSumFinEquiv (exchangeFun (rowEmbedding A r) (Sum.inl (P r (A.symbol i r)))) = new i
  rw [← A.incidence]
  exact congrArg finSumFinEquiv (exchange_hit (rowEmbedding A r) i)

private lemma prolong_old_miss (r s : Fin m) (h : ¬ ∃ i, A.symbol i r = s) :
    prolongedPositions A (old r) (old s) = old (P r s) := by
  simp only [prolongedPositions, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change finSumFinEquiv (exchangeFun (rowEmbedding A r) (Sum.inl (P r s))) = old (P r s)
  have hn : ¬ ∃ i, rowEmbedding A r i = P r s := by
    rintro ⟨i, hi⟩
    exact h ⟨i, (P r).injective ((A.incidence i r).symm.trans hi)⟩
  rw [exchange_miss _ _ hn]
  rfl

private lemma prolong_new_symbol (r : Fin m) (i : Fin k) :
    prolongedPositions A (old r) (new i) = old (A.column i r) := by
  simp only [prolongedPositions, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem prolong_old_cell (r s : Fin m) (h : ¬ ∃ i, A.symbol i r = s) :
    prolong A (old r) (old (P r s)) = old s := by
  exact (prolongedPositions A (old r)).symm_apply_eq.mpr (prolong_old_miss A r s h).symm

theorem prolong_replaced_cell (r : Fin m) (i : Fin k) :
    prolong A (old r) (old (A.column i r)) = new i := by
  exact (prolongedPositions A (old r)).symm_apply_eq.mpr (prolong_new_symbol A r i).symm

theorem prolong_end_cell (r : Fin m) (i : Fin k) :
    prolong A (old r) (new i) = old (A.symbol i r) := by
  exact (prolongedPositions A (old r)).symm_apply_eq.mpr (prolong_old_hit A r i).symm

theorem prolong_bottom_old_cell (r : Fin m) (i : Fin k) :
    prolong A (new i) (old (A.column i r)) = old (A.symbol i r) := by
  apply (prolongedPositions A (new i)).symm_apply_eq.mpr
  symm
  simp only [prolongedPositions, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd]
  change finSumFinEquiv (Sum.inl (A.column i ((A.symbol i).symm (A.symbol i r)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem prolong_bottom_right_cell (i j : Fin k) :
    prolong A (new i) (new (j + i)) = new j := by
  apply (prolongedPositions A (new i)).symm_apply_eq.mpr
  symm
  simp only [prolongedPositions, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

private lemma old_movement (r : Fin m) :
    (∑ s : Fin m, |(prolongedPositions A (old r) (old s) : ℤ) - (P r s : ℤ)|) =
      ∑ i : Fin k, ((m + (i : ℤ)) - (A.column i r : ℤ)) := by
  classical
  let f (s : Fin m) := |(prolongedPositions A (old r) (old s) : ℤ) - (P r s : ℤ)|
  let u := Finset.univ.image (fun i : Fin k => A.symbol i r)
  have hi : Function.Injective (fun i => A.symbol i r) :=
    fun i j h => A.disjoint r ((A.incidence i r).trans
      ((congrArg (P r) h).trans (A.incidence j r).symm))
  change ∑ s, f s = _
  rw [← Finset.sum_subset (Finset.subset_univ u) (f := f)]
  · rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [prolong_old_hit, ← A.incidence]
    change |(m + (i : ℤ)) - (A.column i r : ℤ)| = _
    have hc := (A.column i r).isLt
    rw [abs_of_nonneg (by omega)]
  · intro s _ hs
    have hn : ¬ ∃ i, A.symbol i r = s := by simpa [u] using hs
    simp [f, prolong_old_miss A r s hn]

private lemma abs_gap (a b c d : ℤ) :
    abs (|a - b| - |c - d|) ≤ |a - c| + |b - d| := by
  have h₁ := abs_abs_sub_abs_le_abs_sub (a - b) (c - d)
  have h₂ := abs_sub_le (a - c) 0 (b - d)
  simp only [sub_zero, zero_sub, abs_neg] at h₂
  exact h₁.trans (by convert h₂ using 2; ring)

/-- For each transversal, its new-symbol distance and the two old-symbol movements
sum to twice the distance from the smaller selected column to the appended column. -/
theorem prolong_old_distance (r t : Fin m) :
    |rowDist (prolong A) (old r) (old t) -
      rowDist (fun i j => (P i).symm j) r t| ≤ 2 * (k : ℤ) * (m + k) := by
  unfold prolong
  rw [rowDist_positions, rowDist_positions, Fin.sum_univ_add]
  simp_rw [prolong_new_symbol]
  let f (s : Fin m) := |(prolongedPositions A (old r) (old s) : ℤ) -
      (prolongedPositions A (old t) (old s) : ℤ)|
  let g (s : Fin m) := |(P r s : ℤ) - (P t s : ℤ)|
  let z (i : Fin k) := |(A.column i r : ℤ) - (A.column i t : ℤ)|
  change |(∑ s, f s) + (∑ i, z i) - ∑ s, g s| ≤ _
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ s, |f s - g s|) + ∑ i, z i := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (show 0 ≤ ∑ i, z i from Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
      exact add_le_add_left (Finset.abs_sum_le_sum_abs (fun s : Fin m => f s - g s) Finset.univ) (∑ i, z i)
    _ ≤ ((∑ s : Fin m, |(prolongedPositions A (old r) (old s) : ℤ) - (P r s : ℤ)|) +
        ∑ s : Fin m, |(prolongedPositions A (old t) (old s) : ℤ) - (P t s : ℤ)|) +
        ∑ i, z i := by
      gcongr
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun _ _ => abs_gap _ _ _ _)
    _ ≤ _ := by
      rw [old_movement, old_movement, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _ : Fin k, 2 * ((m : ℤ) + k) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := i.isLt
          have hr := (A.column i r).isLt
          have ht := (A.column i t).isLt
          dsimp only [z]
          rw [abs_eq_max_neg]
          omega
        _ = _ := by simp; ring

end Prolongation

private lemma midpoint_sum (n : ℕ) :
    (∑ i : Fin n, |2 * (i : ℤ) - ((n : ℤ) - 1)|) ≤ (n : ℤ)^2 / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    have he (i : Fin n) : 2 * ((i : ℤ) + 1) - ((n : ℤ) + 1 + 1 - 1) =
        2 * (i : ℤ) - ((n : ℤ) - 1) := by ring
    change |2 * 0 - ((n : ℤ) + 1 + 1 - 1)| +
      ((∑ i : Fin n, |2 * ((i : ℤ) + 1) - ((n : ℤ) + 1 + 1 - 1)|) +
      |2 * ((n : ℤ) + 1) - ((n : ℤ) + 1 + 1 - 1)|) ≤ ((n : ℤ) + 1 + 1)^2 / 2
    simp_rw [he]
    have hn : (0 : ℤ) ≤ n := by positivity
    have h₀ : 2 * 0 - ((n : ℤ) + 1 + 1 - 1) ≤ 0 := by omega
    have h₁ : 0 ≤ 2 * ((n : ℤ) + 1) - ((n : ℤ) + 1 + 1 - 1) := by omega
    rw [abs_of_nonpos h₀, abs_of_nonneg h₁]
    have hs : ((n : ℤ) + 1 + 1)^2 = (n : ℤ)^2 + 2 * (2 * n + 2) := by ring
    rw [hs]
    omega

private lemma rowDist_bounds {n : ℕ} (Q : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    0 ≤ rowDist (fun i j => (Q i).symm j) r t ∧
    2 * rowDist (fun i j => (Q i).symm j) r t ≤ (n : ℤ)^2 := by
  rw [rowDist_positions]
  refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  let f (i : Fin n) := |2 * (i : ℤ) - ((n : ℤ) - 1)|
  calc
    _ ≤ ∑ s : Fin n, (f (Q r s) + f (Q t s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      dsimp only [f]
      have h := abs_sub_le (2 * (Q r s : ℤ)) ((n : ℤ) - 1) (2 * (Q t s : ℤ))
      rw [show 2 * (Q r s : ℤ) - 2 * (Q t s : ℤ) = 2 * ((Q r s : ℤ) - (Q t s : ℤ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_sub_comm ((n : ℤ) - 1)] at h
      exact h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp (Q r) f, Equiv.sum_comp (Q t) f]
      have h := midpoint_sum n
      change (∑ s, f s) ≤ _ at h
      omega

private lemma triangle_count (m : ℕ) :
    2 * (∑ r : Fin m, ∑ t : Fin m, if r < t then (1 : ℤ) else 0) ≤ (m : ℤ)^2 := by
  let f (r t : Fin m) : ℤ := if r < t then 1 else 0
  change 2 * (∑ r, ∑ t, f r t) ≤ _
  have hswap : (∑ r, ∑ t, f r t) = ∑ r, ∑ t, f t r := Finset.sum_comm
  have he : 2 * (∑ r, ∑ t, f r t) = ∑ r, ∑ t, (f r t + f t r) := by
    simp only [Finset.sum_add_distrib, ← hswap, two_mul]
  rw [he]
  calc
    _ ≤ ∑ _r : Fin m, ∑ _t : Fin m, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro t _
      unfold f
      split_ifs <;> omega
    _ = _ := by simp [pow_two]

section Bounds
variable {m k : ℕ} {P : Fin m → Fin m ≃ Fin m} (A : Transversals (k := k) P)

/-- For an exactly balanced base square, adjoining `k` end columns bounds the
scaled deviation by `8kn` per old pair and `n(n+1)` per pair involving a new row. -/
theorem prolong_imbalance_le
    (hP : ∀ r t : Fin m, r ≠ t →
      3 * rowDist (fun i j => (P i).symm j) r t = (m : ℤ) * (m + 1)) :
    imbalance (prolong A) ≤ (5 / 3 : ℚ) * k * ((m + k : ℕ) : ℚ)^3 := by
  let n := m + k
  let L := prolong A
  let B (r t : Fin n) : ℤ :=
    if r < t then |3 * rowDist L r t - (n : ℤ) * (n + 1)| else 0
  have hb (r t : Fin n) : B r t ≤ (n : ℤ) * (n + 1) := by
    have h := rowDist_bounds (prolongedPositions A) r t
    change 0 ≤ rowDist L r t ∧ 2 * rowDist L r t ≤ (n : ℤ)^2 at h
    unfold B
    split_ifs
    · apply abs_le.mpr
      constructor <;> nlinarith [h.1, h.2, Nat.cast_nonneg (α := ℤ) n]
    · positivity
  have hoo (r t : Fin m) :
      B (old (k := k) r) (old (k := k) t) ≤
        (if r < t then (1 : ℤ) else 0) * (8 * (k : ℤ) * n) := by
    have hc : old (k := k) r < old (k := k) t ↔ r < t := Iff.rfl
    unfold B
    by_cases h : r < t
    · rw [if_pos (hc.mpr h), if_pos h, one_mul]
      have hd := prolong_old_distance A r t
      have he := hP r t (ne_of_lt h)
      change |rowDist L (old r) (old t) - _| ≤ _ at hd
      rw [abs_le] at hd ⊢
      dsimp only [n] at *
      push_cast at *
      have hk : (k : ℤ) ≤ (k : ℤ)^2 := by
        have hk₀ := Nat.cast_nonneg (α := ℤ) k
        by_cases hz : k = 0
        · simp [hz]
        · have hk₁ : (1 : ℤ) ≤ k := by omega
          nlinarith [mul_nonneg hk₀ (sub_nonneg.mpr hk₁)]
      constructor <;> nlinarith [hd.1, hd.2, Nat.cast_nonneg (α := ℤ) m,
        Nat.cast_nonneg (α := ℤ) k, mul_nonneg (Nat.cast_nonneg (α := ℤ) m)
          (Nat.cast_nonneg (α := ℤ) k)]
    · rw [if_neg (mt hc.mp h), if_neg h, zero_mul]
  have hold : (∑ r : Fin m, ∑ t : Fin m, B (old r) (old t)) ≤
      4 * (k : ℤ) * n * (m : ℤ)^2 := by
    calc
      _ ≤ ∑ r : Fin m, ∑ t : Fin m,
          (if r < t then (1 : ℤ) else 0) * (8 * (k : ℤ) * n) :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun t _ => hoo r t))
      _ ≤ _ := by
        simp_rw [← Finset.sum_mul]
        have h := mul_le_mul_of_nonneg_right (triangle_count m)
          (show (0 : ℤ) ≤ 4 * (k : ℤ) * n by positivity)
        calc
          _ = (2 * (∑ r : Fin m, ∑ t : Fin m, if r < t then (1 : ℤ) else 0)) *
                (4 * (k : ℤ) * n) := by ring
          _ ≤ _ := by simpa only [mul_comm ((m : ℤ)^2)] using h
  have hnew (i : Fin k) : (∑ r : Fin n, B r (new i)) ≤
      ((n : ℤ) - 1) * ((n : ℤ) * (n + 1)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (new i))]
    have hdiag : B (new i) (new i) = 0 := by simp [B]
    rw [hdiag, add_zero]
    calc
      _ ≤ ∑ _r ∈ Finset.univ.erase (new i), (n : ℤ) * (n + 1) :=
        Finset.sum_le_sum (fun r _ => hb r (new i))
      _ = _ := by
        have hn : 1 ≤ n := by have := i.isLt; dsimp [n]; omega
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        exact congrArg (fun x : ℤ => x * ((n : ℤ) * (n + 1))) (Nat.cast_sub hn)
  have hsum : (∑ r : Fin n, ∑ t : Fin n, B r t) ≤ 5 * (k : ℤ) * (n : ℤ)^3 := by
    rw [Finset.sum_comm, Fin.sum_univ_add]
    have hleft : (∑ t : Fin m, ∑ r : Fin n, B r (old t)) ≤
        4 * (k : ℤ) * n * (m : ℤ)^2 := by
      have hz (r : Fin k) (t : Fin m) : B (new r) (old t) = 0 := by
        unfold B
        have hr : ¬ new (m := m) r < old (k := k) t := by
          change ¬ m + r.val < t.val
          have := t.isLt
          omega
        rw [if_neg hr]
      have he (t : Fin m) : (∑ r : Fin n, B r (old t)) = ∑ r : Fin m, B (old r) (old t) := by
        change (∑ r : Fin (m + k), B r (old t)) = _
        rw [Fin.sum_univ_add]
        simp [hz]
      simp_rw [he]
      rw [Finset.sum_comm]
      exact hold
    have hright : (∑ t : Fin k, ∑ r : Fin n, B r (new t)) ≤
        (k : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) * (n + 1))) := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hnew i)
    have hm : (m : ℤ) ≤ n := by dsimp [n]; omega
    have hmn : (m : ℤ)^2 ≤ (n : ℤ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (n : ℤ) + m by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hmn (show (0 : ℤ) ≤ 4 * (k : ℤ) * n by positivity)
    have h₂ : (k : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) * (n + 1))) ≤ (k : ℤ) * (n : ℤ)^3 := by
      nlinarith [show (0 : ℤ) ≤ (k : ℤ) * n by positivity]
    linarith
  have hq := (Int.cast_le (R := ℚ)).mpr hsum
  push_cast at hq
  unfold imbalance
  have hrew : (∑ r : Fin n, ∑ t : Fin n, (B r t : ℚ)) =
      ∑ r : Fin n, ∑ t : Fin n,
        if r < t then |3 * (rowDist L r t : ℚ) - ((n : ℤ) : ℚ) * (n + 1)| else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    unfold B
    split_ifs <;> push_cast <;> rfl
  rw [hrew] at hq
  change (1 / 3 : ℚ) * _ ≤ _
  linarith

end Bounds

section PrimeFamilies
variable {p m k : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)

noncomputable def leBrasTransversals (hm : Odd m) (hk : k ≤ m) :
    Transversals (k := k) (positions hp) where
  symbol i := positions hp (Fin.castLE hk i)
  column i := Equiv.ofBijective _ (transversal_column_bijective hp hm (Fin.castLE hk i))
  incidence _ _ := rfl
  disjoint r := by
    intro i j h
    have he : Fin.castLE hk i = Fin.castLE hk j := leBras_transversals_disjoint hp r h
    exact Fin.ext (congrArg (fun x : Fin m => x.val) he)

noncomputable def prolong1 (hm : Odd m) (h : 1 ≤ m) : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) :=
  prolong (leBrasTransversals hp hm h)

noncomputable def prolong2 (hm : Odd m) (h : 2 ≤ m) : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) :=
  prolong (leBrasTransversals hp hm h)

private lemma positions_col_injective (s : Fin m) :
    Function.Injective (fun r => positions hp r s) := by
  intro r t h
  change positions hp r s = positions hp t s at h
  rw [positions_comm hp r s, positions_comm hp t s] at h
  exact (positions hp s).injective h

theorem prolong1_isLatin (hm : Odd m) (h : 1 ≤ m) : IsLatin (prolong1 hp hm h) :=
  prolong_isLatin _ (positions_col_injective hp)

theorem prolong2_isLatin (hm : Odd m) (h : 2 ≤ m) : IsLatin (prolong2 hp hm h) :=
  prolong_isLatin _ (positions_col_injective hp)

theorem prolong1_imbalance_le (hm : Odd m) (h : 1 ≤ m) :
    imbalance (prolong1 hp hm h) ≤ (5 / 3 : ℚ) * ((m + 1 : ℕ) : ℚ)^3 := by
  simpa only [prolong1, Nat.cast_one, mul_one] using
    prolong_imbalance_le (leBrasTransversals hp hm h) (leBras_rowDist_scaled hp)

theorem prolong2_imbalance_le (hm : Odd m) (h : 2 ≤ m) :
    imbalance (prolong2 hp hm h) ≤ (10 / 3 : ℚ) * ((m + 2 : ℕ) : ℚ)^3 := by
  unfold prolong2
  have hb := prolong_imbalance_le (leBrasTransversals hp hm h) (leBras_rowDist_scaled hp)
  norm_num at hb ⊢
  linarith

end PrimeFamilies

theorem even_prime_imbalance_le (q : ℕ) (hp : (12 * q + 7).Prime) :
    ∃ L : Fin (6 * q + 4) → Fin (6 * q + 4) → Fin (6 * q + 4),
      IsLatin L ∧ imbalance L ≤ (5 / 3 : ℚ) * ((6 * q + 4 : ℕ) : ℚ)^3 := by
  let : Fact (12 * q + 7).Prime := ⟨hp⟩
  have h : 12 * q + 7 = 2 * (6 * q + 3) + 1 := by omega
  have hm : Odd (6 * q + 3) := ⟨3 * q + 1, by omega⟩
  exact ⟨prolong1 h hm (by omega), prolong1_isLatin h hm (by omega),
    prolong1_imbalance_le h hm (by omega)⟩

theorem odd_prime_imbalance_le (q : ℕ) (hq : 1 ≤ q) (hp : (12 * q - 1).Prime) :
    ∃ L : Fin (6 * q + 1) → Fin (6 * q + 1) → Fin (6 * q + 1),
      IsLatin L ∧ imbalance L ≤ (10 / 3 : ℚ) * ((6 * q + 1 : ℕ) : ℚ)^3 := by
  let : Fact (12 * q - 1).Prime := ⟨hp⟩
  have h : 12 * q - 1 = 2 * (6 * q - 1) + 1 := by omega
  have hm : Odd (6 * q - 1) := ⟨3 * q - 1, by omega⟩
  have hn : (6 * q - 1) + 2 = 6 * q + 1 := by omega
  rw [← hn]
  exact ⟨prolong2 h hm (by omega), prolong2_isLatin h hm (by omega),
    prolong2_imbalance_le h hm (by omega)⟩

theorem paley19_inverse :
    Function.LeftInverse paley19Inv paley19Perm ∧ Function.RightInverse paley19Inv paley19Perm := by
  change (∀ x, paley19Inv (paley19Perm x) = x) ∧ (∀ x, paley19Perm (paley19Inv x) = x)
  decide +kernel

end LeBrasProlongation

/-! The lower-bound proof below is reproduced from
`proofs/aist-latin-square-imbalance-1-mod-3.R1.H1.lean` for a standalone kernel check. -/

namespace LeBrasProlongation.LowerBound

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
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

variable {n : ℕ} {L : Fin n → Fin n → Fin n}

/-- Position of symbol `s` in row `r`. -/
noncomputable def pos (h : IsLatin L) (r s : Fin n) : Fin n := (Equiv.ofBijective _ (h.1 r)).symm s

theorem L_pos (h : IsLatin L) (r s : Fin n) : L r (pos h r s) = s :=
  Equiv.ofBijective_apply_symm_apply _ (h.1 r) s

theorem rowDist_eq (h : IsLatin L) (r₁ r₂ : Fin n) :
    rowDist L r₁ r₂ = ∑ s, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n, (∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
      = |(c₁ : ℤ) - (pos h r₂ (L r₁ c₁) : ℕ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n, (L r₁ c₁ = L r₂ c₂) ↔ (pos h r₂ (L r₁ c₁) = c₂) := by
      intro c₂
      unfold pos
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    simp_rw [hc]
    simp
  simp_rw [hin]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm
    (fun c₁ => |(c₁ : ℤ) - (pos h r₂ (L r₁ c₁) : ℕ)|)).symm.trans (by
      apply sum_congr rfl; intro s _
      have : L r₁ ((Equiv.ofBijective _ (h.1 r₁)).symm s) = s := L_pos h r₁ s
      simp only [this]; rfl)

theorem pos_bij (h : IsLatin L) (s : Fin n) : Function.Bijective (fun r => pos h r s) := by
  rw [← Finite.injective_iff_bijective]
  intro r r' hr
  have h1 := L_pos h r s
  have h2 := L_pos h r' s
  simp only at hr
  rw [hr] at h1
  exact (h.2 (pos h r' s)).1 (h1.trans h2.symm)

theorem rowDist_even (h : IsLatin L) (r₁ r₂ : Fin n) : 2 ∣ rowDist L r₁ r₂ := by
  rw [rowDist_eq h]
  have hab : ∀ a b : ℤ, |a - b| = a + b - 2 * min a b := by
    intro a b
    rcases le_total a b with hh | hh
    · rw [abs_of_nonpos (by linarith), min_eq_left hh]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hh]; ring
  simp_rw [hab, sum_sub_distrib, sum_add_distrib]
  have e1 : ∑ s, ((pos h r₁ s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  have e2 : ∑ s, ((pos h r₂ s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₂)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  rw [e1, e2, ← mul_sum]
  exact ⟨(∑ c : Fin n, ((c : ℕ) : ℤ)) - ∑ s, min ((pos h r₁ s : ℕ) : ℤ) (pos h r₂ s : ℕ),
    by ring⟩

theorem total (h : IsLatin L) :
    3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n) := by
  simp_rw [rowDist_eq h]
  have hs : ∀ s : Fin n, ∑ r₁, ∑ r₂, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| =
      ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)| := by
    intro s
    let e := Equiv.ofBijective _ (pos_bij h s)
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)|)]
    apply sum_congr rfl; intro r₁ _
    exact (Equiv.sum_comp e (fun j => |((e r₁ : ℕ) : ℤ) - (j : ℕ)|)).symm.trans rfl |>.symm
  have hre : ∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ s : Fin n,
      |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| =
      ∑ s : Fin n, ∑ r₁ : Fin n, ∑ r₂ : Fin n, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| := by
    rw [sum_congr rfl (fun r₁ _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [hre, sum_congr rfl (fun s _ => hs s), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

theorem main_ineq (h : IsLatin L) (hn : n % 3 = 1) :
    (4 * n * (n - 1) / 9 : ℚ) ≤ imbalance L := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hx
  have hN : ((n : ℤ) * (n + 1)) % 6 = 2 := by
    have hn6 : (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 4 := by omega
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  have hpt : ∀ r₁ r₂, 8 + x r₁ r₂ ≤ 3 * |x r₁ r₂| := by
    intro r₁ r₂
    obtain ⟨t, ht⟩ := rowDist_even h r₁ r₂
    have hx6 : x r₁ r₂ = 6 * t - (n : ℤ) * (n + 1) := by simp only [hx, ht]; ring
    rcases abs_cases (x r₁ r₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  -- sums over r₁ < r₂
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hsymD : ∀ a b, rowDist L a b = rowDist L b a := by
    intro a b; rw [rowDist_eq h, rowDist_eq h]; apply sum_congr rfl; intro s _; rw [abs_sub_comm]
  have hdiag : ∀ a, rowDist L a a = 0 := by intro a; rw [rowDist_eq h]; simp
  have hD := symm_split (fun a b => rowDist L a b) hsymD
  simp only [hdiag, sum_const_zero, add_zero] at hD
  have hT := total h
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  -- hM : n * n = 2 * P 1 + n
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hx, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have e2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; linarith
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) = 0 := by
      have := hT
      nlinarith [e1, e2, hT]
    linarith
  have hineq : 8 * P (fun _ _ => 1) + P x ≤ 3 * P (fun a b => |x a b|) := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
    split_ifs
    · linarith [hpt a b]
    · simp
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; linarith
  have hfin : (8 : ℤ) * (n * n - n) ≤ 6 * P (fun a b => |x a b|) := by nlinarith [hineq, hx0, hM2]
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hx]
    push_cast
    rfl
  rw [himb]
  have hq : (8 : ℚ) * (n * n - n) ≤ 6 * (P (fun a b => |x a b|) : ℚ) := by exact_mod_cast hfin
  nlinarith [hq]

end LeBrasProlongation.LowerBound


namespace LeBrasProlongation
open OMA.S_aist_latin_square_imbalance_1_mod_3

theorem paley19_optimal :
    IsLeast {I : ℚ | ∃ L : Fin 19 → Fin 19 → Fin 19, IsLatin L ∧ imbalance L = I} 152 := by
  refine ⟨⟨paley19Square, paley19_isLatin, by rw [paley19_imbalance]; norm_num⟩, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  have h := LowerBound.main_ineq hL (by decide : 19 % 3 = 1)
  norm_num at h
  exact h

end LeBrasProlongation

/-! ## Kernel axiom audit -/

