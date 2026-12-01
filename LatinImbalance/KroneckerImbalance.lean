import Mathlib

/-! # Kronecker products of perfectly balanced Latin squares

The folded prime construction is adapted from the Le Bras formalization
in `claude_track7/LeBrasProlongation.lean`.
-/

namespace KroneckerImbalance
open scoped BigOperators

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

end Prime

section Kronecker

variable {a b : ℕ} {La : Fin a → Fin a → Fin a} {Lb : Fin b → Fin b → Fin b}

def kronecker (La : Fin a → Fin a → Fin a) (Lb : Fin b → Fin b → Fin b)
    (r c : Fin (a * b)) : Fin (a * b) :=
  let x := finProdFinEquiv.symm r
  let y := finProdFinEquiv.symm c
  finProdFinEquiv (La x.1 y.1, Lb x.2 y.2)

theorem kronecker_isLatin (ha : IsLatin La) (hb : IsLatin Lb) :
    IsLatin (kronecker La Lb) := by
  constructor
  · intro r
    let x := finProdFinEquiv.symm r
    exact finProdFinEquiv.bijective.comp
      (((ha.1 x.1).prodMap (hb.1 x.2)).comp finProdFinEquiv.symm.bijective)
  · intro c
    let y := finProdFinEquiv.symm c
    exact finProdFinEquiv.bijective.comp
      (((ha.2 y.1).prodMap (hb.2 y.2)).comp finProdFinEquiv.symm.bijective)

private noncomputable def rowEquiv {n : ℕ} {L : Fin n → Fin n → Fin n}
    (h : IsLatin L) (r : Fin n) : Fin n ≃ Fin n := Equiv.ofBijective (L r) (h.1 r)

private theorem rowDist_rowEquiv {n : ℕ} {L : Fin n → Fin n → Fin n}
    (h : IsLatin L) (r t : Fin n) :
    rowDist L r t = ∑ s : Fin n, |((rowEquiv h r).symm s : ℤ) - ((rowEquiv h t).symm s : ℤ)| :=
  rowDist_positions (fun i => (rowEquiv h i).symm) r t

private theorem prod_rowDist (ha : IsLatin La) (hb : IsLatin Lb)
    (r t : Fin a × Fin b) :
    rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) =
      ∑ s : Fin a, ∑ z : Fin b,
        |(b : ℤ) * ((↑((rowEquiv ha r.1).symm s) : ℤ) - ↑((rowEquiv ha t.1).symm s)) +
          ((↑((rowEquiv hb r.2).symm z) : ℤ) - ↑((rowEquiv hb t.2).symm z))| := by
  classical
  let P (x : Fin (a * b)) : Fin (a * b) ≃ Fin (a * b) :=
    let i := finProdFinEquiv.symm x
    (finProdFinEquiv.symm.trans
      ((rowEquiv ha i.1).symm.prodCongr (rowEquiv hb i.2).symm)).trans finProdFinEquiv
  change rowDist (fun x y => (P x).symm y) _ _ = _
  rw [rowDist_positions]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro z _
  have encode (x : Fin a × Fin b) :
      ((finProdFinEquiv x : Fin (a * b)) : ℤ) = ((x.2.val + b * x.1.val : ℕ) : ℤ) := rfl
  simp only [P, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    encode, Prod.map_apply, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

private theorem sum_abs_block {b : ℕ} (d : ℤ) (hd : d ≠ 0)
    (u v : Fin b ≃ Fin b) :
    (∑ z : Fin b, |(b : ℤ) * d + ((u z : ℤ) - (v z : ℤ))|) =
      (b : ℤ) * b * |d| := by
  have hsum : (∑ z : Fin b, ((u z : ℤ) - (v z : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp u (fun z => (z : ℤ)),
      Equiv.sum_comp v (fun z => (z : ℤ)), sub_self]
  rcases lt_or_gt_of_ne hd with h | h
  · have hsign (z : Fin b) : (b : ℤ) * d + ((u z : ℤ) - (v z : ℤ)) < 0 := by
      have hu : (u z : ℤ) < (b : ℤ) := by exact_mod_cast (u z).isLt
      have hv : 0 ≤ (v z : ℤ) := by positivity
      have hd' : d ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (b : ℤ) by positivity)
      linarith
    simp_rw [abs_of_neg (hsign _), Finset.sum_neg_distrib, Finset.sum_add_distrib,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_zero, abs_of_neg h]
    ring
  · have hsign (z : Fin b) : 0 < (b : ℤ) * d + ((u z : ℤ) - (v z : ℤ)) := by
      have hv : (v z : ℤ) < (b : ℤ) := by exact_mod_cast (v z).isLt
      have hu : 0 ≤ (u z : ℤ) := by positivity
      have hd' : 1 ≤ d := by omega
      have hh := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (b : ℤ) by positivity)
      linarith
    simp_rw [abs_of_pos (hsign _), Finset.sum_add_distrib, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero, abs_of_pos h]
    ring

/-- Different first coordinates give a factor of `b²` in the row distance. -/
theorem kronecker_rowDist_ne (ha : IsLatin La) (hb : IsLatin Lb)
    (r t : Fin a × Fin b) (h : r.1 ≠ t.1) :
    rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) =
      (b : ℤ) * b * rowDist La r.1 t.1 := by
  rw [prod_rowDist ha hb]
  rw [rowDist_rowEquiv ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply sum_abs_block
  intro hz
  have he : (rowEquiv ha r.1).symm s = (rowEquiv ha t.1).symm s := by
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp hz
  have hr := (rowEquiv ha r.1).apply_symm_apply s
  have ht := (rowEquiv ha t.1).apply_symm_apply s
  change La r.1 _ = s at hr
  change La t.1 _ = s at ht
  rw [← he] at ht
  exact h ((ha.2 _).1 (hr.trans ht.symm))

/-- Equal first coordinates give a factor of `a` in the row distance. -/
theorem kronecker_rowDist_eq (ha : IsLatin La) (hb : IsLatin Lb)
    (r t : Fin a × Fin b) (h : r.1 = t.1) :
    rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) =
      (a : ℤ) * rowDist Lb r.2 t.2 := by
  rw [prod_rowDist ha hb]
  rw [rowDist_rowEquiv hb]
  simp [h]


private theorem balanced_distance {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatin L) (h0 : imbalance L = 0) {r t : Fin n} (hne : r ≠ t) :
    3 * rowDist L r t = (n : ℤ) * (n + 1) := by
  have hlt (i j : Fin n) (h : i < j) :
      3 * rowDist L i j = (n : ℤ) * (n + 1) := by
    classical
    let f (x y : Fin n) : ℚ :=
      if x < y then (|3 * rowDist L x y - (n : ℤ) * (n + 1)| : ℚ) else 0
    have hn (x y : Fin n) : 0 ≤ f x y := by unfold f; split <;> positivity
    change (1 / 3 : ℚ) * (∑ x, ∑ y, f x y) = 0 at h0
    have hz : (∑ x, ∑ y, f x y) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg (fun y _ => hn x y))).mp hz i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => hn i y)).mp hi j (Finset.mem_univ j)
    have hj' : |3 * (rowDist L i j : ℚ) - (n : ℚ) * (n + 1)| = 0 := by
      simpa [f, h] using hj
    exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp hj')
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt r t h
  · rw [rowDist_rowEquiv hL r t]
    simp_rw [abs_sub_comm (↑((rowEquiv hL r).symm _) : ℤ)]
    rw [← rowDist_rowEquiv hL t r]
    exact hlt t r h

theorem kronecker_rowDist_ne_scaled (ha : IsLatin La) (hb : IsLatin Lb)
    (ha0 : imbalance La = 0) (r t : Fin a × Fin b) (h : r.1 ≠ t.1) :
    3 * rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) =
      ((a * b : ℕ) : ℤ) * (((a * b : ℕ) : ℤ) + b) := by
  rw [kronecker_rowDist_ne ha hb r t h]
  push_cast
  linear_combination (b : ℤ)^2 * balanced_distance ha ha0 h

theorem kronecker_rowDist_eq_scaled (ha : IsLatin La) (hb : IsLatin Lb)
    (hb0 : imbalance Lb = 0) (r t : Fin a × Fin b) (h : r.1 = t.1) (hne : r.2 ≠ t.2) :
    3 * rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) =
      ((a * b : ℕ) : ℤ) * (b + 1) := by
  rw [kronecker_rowDist_eq ha hb r t h]
  push_cast
  linear_combination (a : ℤ) * balanced_distance hb hb0 hne

private theorem sum_ordered_pairs {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℚ) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have h (i j : ι) :
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.asymm]
    · simp [hd]
    · simp [h, h.asymm, hs i j]
  calc
    ∑ i, ∑ j, f i j =
        ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
      ring

/-- A row has `a * b - b` non-twins and `b - 1` other twins, weighted by `C` and `D`. -/
private theorem sum_product_classes (r : Fin a × Fin b) (C D : ℚ) :
    (∑ t : Fin a × Fin b, if r = t then 0 else if r.1 = t.1 then D else C) =
      ((a : ℚ) * b - b) * C + ((b : ℚ) - 1) * D := by
  classical
  have h (t : Fin a × Fin b) :
      (if r = t then 0 else if r.1 = t.1 then D else C) =
        C + (if r.1 = t.1 then D - C else 0) - (if r = t then D else 0) := by
    by_cases h₁ : r = t
    · subst t
      simp
    · by_cases h₂ : r.1 = t.1 <;> simp [h₁, h₂]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type (f := fun t : Fin a × Fin b =>
    if r.1 = t.1 then D - C else 0)]
  have inner (i : Fin a) :
      (∑ _ : Fin b, if r.1 = i then D - C else 0) =
        if r.1 = i then (b : ℚ) * (D - C) else 0 := by
    by_cases hi : r.1 = i <;> simp [hi, mul_sub]
  simp_rw [inner]
  simp [Fintype.card_prod]
  ring

/-- Each unordered non-twin pair contributes `(b - 1) * n / 3`, and each unordered
twin pair contributes `n * (n - b) / 3`. -/
theorem kronecker_imbalance_eq (ha : IsLatin La) (hb : IsLatin Lb)
    (ha0 : imbalance La = 0) (hb0 : imbalance Lb = 0) (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b) :
    imbalance (kronecker La Lb) =
      ((b : ℚ) - 1) / 3 * ((a * b : ℕ) : ℚ)^2 * (((a * b : ℕ) : ℚ) - b) := by
  classical
  let n : ℚ := (a * b : ℕ)
  let C : ℚ := ((b : ℚ) - 1) * n
  let D : ℚ := n * (n - b)
  let f (i j : Fin (a * b)) : ℚ :=
    if i = j then 0 else if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      then D else C
  have hs (i j : Fin (a * b)) : f i j = f j i := by
    simp only [f, eq_comm]
  have hd (i : Fin (a * b)) : f i i = 0 := by simp [f]
  have hC : 0 ≤ C := by
    have : (1 : ℚ) ≤ b := by exact_mod_cast hb_pos
    dsimp [C, n]
    positivity
  have hD : 0 ≤ D := by
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha_pos
    have hb' : (0 : ℚ) ≤ b := by positivity
    have hn : (b : ℚ) ≤ n := by
      dsimp [n]
      push_cast
      simpa using mul_le_mul_of_nonneg_right ha' hb'
    dsimp [D]
    positivity
  have hf (i j : Fin (a * b)) (hij : i < j) :
      (|3 * rowDist (kronecker La Lb) i j - ((a * b : ℕ) : ℤ) * ((a * b : ℕ) + 1)| : ℚ) =
        f i j := by
    obtain ⟨r, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨t, rfl⟩ := finProdFinEquiv.surjective j
    have hrt : r ≠ t := fun h => hij.ne (congrArg finProdFinEquiv h)
    simp only [f, if_neg hij.ne, Equiv.symm_apply_apply, Int.cast_natCast]
    by_cases h : r.1 = t.1
    · have hne : r.2 ≠ t.2 := fun he => hrt (Prod.ext h he)
      have he := congrArg (fun x : ℤ => (x : ℚ)) (kronecker_rowDist_eq_scaled ha hb hb0 r t h hne)
      push_cast at he
      rw [if_pos h]
      change |3 * (rowDist _ _ _ : ℚ) - n * (n + 1)| = D
      rw [show 3 * (rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) : ℚ) =
          n * (b + 1) by simpa [n, Nat.cast_mul] using he]
      rw [show n * (b + 1) - n * (n + 1) = -D by dsimp [D]; ring, abs_neg, abs_of_nonneg hD]
    · have he := congrArg (fun x : ℤ => (x : ℚ)) (kronecker_rowDist_ne_scaled ha hb ha0 r t h)
      push_cast at he
      rw [if_neg h]
      change |3 * (rowDist _ _ _ : ℚ) - n * (n + 1)| = C
      rw [show 3 * (rowDist (kronecker La Lb) (finProdFinEquiv r) (finProdFinEquiv t) : ℚ) =
          n * (n + b) by simpa [n, Nat.cast_mul] using he]
      rw [show n * (n + b) - n * (n + 1) = C by dsimp [C]; ring, abs_of_nonneg hC]
  have hsum (i : Fin (a * b)) : (∑ j, f i j) = (n - b) * C + (b - 1) * D := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    obtain ⟨r, rfl⟩ := finProdFinEquiv.surjective i
    simpa only [f, n, Nat.cast_mul, Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply] using
      sum_product_classes r C D
  have ht := sum_ordered_pairs f hs hd
  simp_rw [hsum] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  unfold imbalance
  have hreplace :
      (∑ i : Fin (a * b), ∑ j : Fin (a * b),
        if i < j then (|3 * rowDist (kronecker La Lb) i j - ((a * b : ℕ) : ℤ) *
          ((a * b : ℕ) + 1)| : ℚ) else 0) =
        ∑ i, ∑ j, if i < j then f i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · exact hf i j h
    · rfl
  rw [hreplace]
  change n * ((n - b) * C + (b - 1) * D) = _ at ht
  change _ = ((b : ℚ) - 1) / 3 * n^2 * (n - b)
  unfold C D at ht
  linear_combination -ht / 6

end Kronecker

/-- The order-two square with rows `[0, 1]` and `[1, 0]`. -/
def orderTwo (r c : Fin 2) : Fin 2 := r + c

theorem orderTwo_isLatin : IsLatin orderTwo := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem orderTwo_imbalance_zero : imbalance orderTwo = 0 := by
  have h : (0 : Fin 2) = 1 + 1 := by decide
  norm_num [imbalance, rowDist, Fin.sum_univ_two, orderTwo]
  rw [if_pos h]
  norm_num

noncomputable def orderFive : Fin 5 → Fin 5 → Fin 5 :=
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  leBras (p := 11) (m := 5) rfl

theorem orderFive_isLatin : IsLatin orderFive := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact leBras_isLatin (p := 11) (m := 5) rfl

theorem orderFive_imbalance_zero : imbalance orderFive = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact leBras_imbalance_zero (p := 11) (m := 5) rfl

theorem even_kronecker_prime_family (q : ℕ) (hp : (6 * q + 5).Prime) :
    ∃ L : Fin (6 * q + 4) → Fin (6 * q + 4) → Fin (6 * q + 4),
      IsLatin L ∧ imbalance L = (1 / 3 : ℚ) * ((6 * q + 4 : ℕ) : ℚ)^2 *
        (((6 * q + 4 : ℕ) : ℚ) - 2) := by
  let : Fact (Nat.Prime (6 * q + 5)) := ⟨hp⟩
  have h : 6 * q + 5 = 2 * (3 * q + 2) + 1 := by omega
  have hn : 6 * q + 4 = (3 * q + 2) * 2 := by omega
  rw [hn]
  exact ⟨kronecker (leBras h) orderTwo, kronecker_isLatin (leBras_isLatin h) orderTwo_isLatin,
    by simpa only [Nat.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num] using
        kronecker_imbalance_eq (leBras_isLatin h) orderTwo_isLatin
        (leBras_imbalance_zero h) orderTwo_imbalance_zero (by omega) (by decide)⟩

theorem odd_kronecker_prime_family (q : ℕ) (hp : (12 * q + 11).Prime) :
    ∃ L : Fin (30 * q + 25) → Fin (30 * q + 25) → Fin (30 * q + 25),
      IsLatin L ∧ imbalance L = (4 / 3 : ℚ) * ((30 * q + 25 : ℕ) : ℚ)^2 *
        (((30 * q + 25 : ℕ) : ℚ) - 5) := by
  let : Fact (Nat.Prime (12 * q + 11)) := ⟨hp⟩
  have h : 12 * q + 11 = 2 * (6 * q + 5) + 1 := by omega
  have hn : 30 * q + 25 = (6 * q + 5) * 5 := by omega
  rw [hn]
  exact ⟨kronecker (leBras h) orderFive, kronecker_isLatin (leBras_isLatin h) orderFive_isLatin,
    by simpa only [Nat.cast_ofNat, show (5 : ℚ) - 1 = 4 by norm_num] using
        kronecker_imbalance_eq (leBras_isLatin h) orderFive_isLatin
        (leBras_imbalance_zero h) orderFive_imbalance_zero (by omega) (by decide)⟩

theorem even_kronecker_primes_infinite : {q : ℕ | (6 * q + 5).Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro q
  obtain ⟨p, hgt, hp, hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (6 * q + 5) (q := 6) (a := 5) (by decide) (by decide)
  change p % 6 = 5 % 6 at hm
  refine ⟨p / 6, ?_, ?_⟩
  · change (6 * (p / 6) + 5).Prime
    convert hp using 1
    omega
  · omega

theorem odd_kronecker_primes_infinite : {q : ℕ | (12 * q + 11).Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro q
  obtain ⟨p, hgt, hp, hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (12 * q + 11) (q := 12) (a := 11) (by decide) (by decide)
  change p % 12 = 11 % 12 at hm
  refine ⟨p / 12, ?_, ?_⟩
  · change (12 * (p / 12) + 11).Prime
    convert hp using 1
    omega
  · omega


end KroneckerImbalance
