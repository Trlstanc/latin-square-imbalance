import Mathlib

/-! # The folded-unit Latin square modulo `3 * p`

The Latin square, row distance, and imbalance definitions are from
`statements/aist-latin-square-imbalance-1-mod-3.lean`. The folding lemmas follow
`claude_track8/KroneckerImbalance.lean`.
-/

namespace FoldUnits3p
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

end Fold

/-- The positive folded representatives, ordered by their natural-number values. -/
def representatives (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((3 * p - 1) / 2)).filter (fun s => s.Coprime (3 * p))

abbrev U (p : ℕ) := ↥(representatives p)

private def step (i : ℕ) : ℕ := 3 * (i / 2) + i % 2 + 1

private theorem step_injective : Function.Injective step := by
  intro i j h
  unfold step at h
  omega

private theorem coprime_iff {p s : ℕ} (hp : p.Prime) :
    s.Coprime (3 * p) ↔ s % 3 ≠ 0 ∧ ¬ p ∣ s := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (n := s) (m := 3),
    Nat.coprime_comm (n := s) (m := p), Nat.prime_three.coprime_iff_not_dvd,
    hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero (m := 3)]

theorem representatives_eq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    representatives p = ((Finset.range p).image step).erase p := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  ext s
  simp only [representatives, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase,
    Finset.mem_image, Finset.mem_range, coprime_iff hp]
  constructor
  · rintro ⟨⟨hl, hs⟩, h3, hd⟩
    refine ⟨fun h => hd (h ▸ dvd_rfl), 2 * (s / 3) + s % 3 - 1, ?_, ?_⟩
    · omega
    · unfold step
      by_cases h : s % 3 = 1
      · omega
      · have : s % 3 = 2 := by omega
        omega
  · rintro ⟨hne, i, hi, rfl⟩
    unfold step at *
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    rintro ⟨k, hk⟩
    have hlt : 3 * (i / 2) + i % 2 + 1 < 2 * p := by omega
    have hk' : k < 2 := by
      by_contra! hc
      have := Nat.mul_le_mul_left p hc
      omega
    interval_cases k <;> simp_all

theorem representatives_card {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    (representatives p).card = p - 1 := by
  rw [representatives_eq hp hm hb, Finset.card_erase_of_mem, Finset.card_image_of_injective _
    step_injective, Finset.card_range]
  apply Finset.mem_image.mpr
  refine ⟨2 * (p / 3) + 1, Finset.mem_range.mpr (by omega), ?_⟩
  unfold step
  omega

noncomputable def rank {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    U p ≃o Fin (p - 1) :=
  ((representatives p).orderIsoOfFin (representatives_card hp hm hb)).symm

private def index (p s : ℕ) : ℕ :=
  2 * (s / 3) + s % 3 - 1 - (if p < s then 1 else 0)

private theorem representative_spec {p : ℕ} (hp : p.Prime) (s : U p) :
    1 ≤ s.val ∧ s.val ≤ (3 * p - 1) / 2 ∧ s.val % 3 ≠ 0 ∧ s.val ≠ p := by
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp s.property
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hm, hd⟩ := (coprime_iff hp).mp hc
  exact ⟨hl, hu, hm, fun h => hd (by rw [h])⟩

/-- Zero-based rank among the nonmultiples of three, with the missing point removed. -/
theorem rank_val {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (s : U p) :
    (rank hp hm hb s).val = 2 * (s.val / 3) + s.val % 3 - 1 -
      (if p < s.val then 1 else 0) := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hlt (t : U p) : index p t.val < p - 1 := by
    obtain ⟨hl, hu, ht, he⟩ := representative_spec hp t
    unfold index
    split_ifs <;> omega
  let f (t : U p) : Fin (p - 1) := ⟨index p t.val, hlt t⟩
  have hmono : StrictMono f := by
    intro a b hab
    obtain ⟨hal, hau, ha, hpa⟩ := representative_spec hp a
    obtain ⟨hbl, hbu, hb', hpb⟩ := representative_spec hp b
    change a.val < b.val at hab
    change index p a.val < index p b.val
    unfold index
    split_ifs <;> omega
  let emb := OrderEmbedding.ofStrictMono f hmono
  have hf := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hmono.injective, by rw [Fintype.card_coe, Fintype.card_fin, representatives_card hp hm hb]⟩
  let iso := OrderIso.ofSurjective emb hf.surjective
  have he : rank hp hm hb = iso := Subsingleton.elim _ _
  rw [he]
  rfl

abbrev fold {p : ℕ} (y : ZMod (3 * p)) : ℕ := rep y

private theorem odd_modulus {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) :
    3 * p = 2 * ((3 * p - 1) / 2) + 1 := by
  have := hp.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem rep_member {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p)
    {x : ZMod (3 * p)} (hx : IsUnit x) : rep x ∈ representatives p := by
  let : NeZero (3 * p) := ⟨by omega⟩
  let : Fact (1 < 3 * p) := ⟨by omega⟩
  have hu : IsUnit ((rep x : ℕ) : ZMod (3 * p)) := by
    rcases cast_rep x with h | h
    · rwa [h]
    · rw [h]
      exact hx.neg
  have hc := (ZMod.isUnit_iff_coprime _ _).mp hu
  have hval : x.val ≠ 0 := fun h => hx.ne_zero ((ZMod.val_eq_zero x).mp h)
  have hlt := x.val_lt
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by unfold rep; omega, rep_le (odd_modulus hp hb) x⟩, hc⟩

private theorem cast_unit {p : ℕ} (s : U p) : IsUnit (s.val : ZMod (3 * p)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (Finset.mem_filter.mp s.property).2

private theorem rep_representative {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (s : U p) :
    rep (s.val : ZMod (3 * p)) = s.val :=
  rep_cast (odd_modulus hp hb) (Finset.mem_Icc.mp (Finset.mem_filter.mp s.property).1).2

/-- Fold a unit to its unique positive representative. -/
def foldUnit {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (x : (ZMod (3 * p))ˣ) : U p :=
  ⟨fold (x : ZMod (3 * p)), rep_member hp hb x.isUnit⟩

theorem foldUnit_eq_iff {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p)
    (x y : (ZMod (3 * p))ˣ) :
    foldUnit hp hb x = foldUnit hp hb y ↔ x = y ∨ x = -y := by
  let : NeZero (3 * p) := ⟨by omega⟩
  constructor
  · intro h
    rcases (rep_eq_iff (x : ZMod (3 * p)) (y : ZMod (3 * p))).mp
        (congrArg Subtype.val h) with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (rep_neg (y : ZMod (3 * p)))

/-- The setoid in this quotient identifies precisely a unit and its negative. -/
def quotientEquiv {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) :
    Quotient (Setoid.ker (foldUnit hp hb)) ≃ U p :=
  Setoid.quotientKerEquivOfRightInverse (foldUnit hp hb)
    (fun s : U p => ZMod.unitOfCoprime s.val (Finset.mem_filter.mp s.property).2)
    (fun s => Subtype.ext (by
      change rep (↑(ZMod.unitOfCoprime s.val (Finset.mem_filter.mp s.property).2) : ZMod (3 * p)) =
        s.val
      rw [ZMod.coe_unitOfCoprime, rep_representative hp hb]))

/-- Multiplication of folded residues. -/
def foldedMul {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a b : U p) : U p :=
  ⟨rep ((a.val : ZMod (3 * p)) * (b.val : ZMod (3 * p))), rep_member hp hb ((cast_unit a).mul (cast_unit b))⟩

private theorem foldedMul_comm {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a b : U p) :
    foldedMul hp hb a b = foldedMul hp hb b a := by
  apply Subtype.ext
  exact congrArg rep (mul_comm _ _)

private theorem foldedMul_injective {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a : U p) :
    Function.Injective (foldedMul hp hb a) := by
  let : NeZero (3 * p) := ⟨by omega⟩
  intro b c h
  have h' := congrArg Subtype.val h
  change rep ((a.val : ZMod (3 * p)) * (b.val : ZMod (3 * p))) =
    rep ((a.val : ZMod (3 * p)) * (c.val : ZMod (3 * p))) at h'
  apply Subtype.ext
  rw [← rep_representative hp hb b, ← rep_representative hp hb c]
  apply (rep_eq_iff _ _).mpr
  rcases (rep_eq_iff _ _).mp h' with h' | h'
  · exact Or.inl ((cast_unit a).mul_left_cancel h')
  · exact Or.inr ((cast_unit a).mul_left_cancel (by simpa only [mul_neg] using h'))

/-- The permutation from symbols to columns in a row. -/
noncomputable def positions {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (r : Fin (p - 1)) : Fin (p - 1) ≃ Fin (p - 1) :=
  let e := (rank hp hm hb).toEquiv
  e.symm.trans ((Equiv.ofBijective (foldedMul hp hb (e.symm r))
    (Finite.injective_iff_bijective.mp (foldedMul_injective hp hb _))).trans e)

/-- The entry in a column is the inverse of its row's placement permutation. -/
noncomputable def square {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (r c : Fin (p - 1)) : Fin (p - 1) :=
  (positions hp hm hb r).symm c

theorem foldUnits3p_isLatin {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    IsLatin (square hp hm hb) := by
  refine ⟨fun r => (positions hp hm hb r).symm.bijective, fun c => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro r t h
  have hr := (positions hp hm hb r).apply_symm_apply c
  have ht := (positions hp hm hb t).apply_symm_apply c
  change (positions hp hm hb r).symm c = (positions hp hm hb t).symm c at h
  rw [← h] at ht
  let e := (rank hp hm hb).toEquiv
  let s := e.symm ((positions hp hm hb r).symm c)
  have hc : e (foldedMul hp hb (e.symm r) s) = e (foldedMul hp hb (e.symm t) s) :=
    hr.trans ht.symm
  have he := e.injective hc
  rw [foldedMul_comm hp hb (e.symm r), foldedMul_comm hp hb (e.symm t)] at he
  exact e.symm.injective (foldedMul_injective hp hb s he)

private theorem rep_mul_rep {N : ℕ} [NeZero N] (a x : ZMod N) :
    rep (a * (rep x : ZMod N)) = rep (a * x) := by
  rcases cast_rep x with h | h <;> simp [h, rep_neg]

private theorem foldedMul_assoc {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a b c : U p) :
    foldedMul hp hb (foldedMul hp hb a b) c = foldedMul hp hb a (foldedMul hp hb b c) := by
  let : NeZero (3 * p) := ⟨by omega⟩
  apply Subtype.ext
  change rep (((rep ((a.val : ZMod (3 * p)) * (b.val : ZMod (3 * p))) : ℕ) :
    ZMod (3 * p)) * (c.val : ZMod (3 * p))) =
    rep ((a.val : ZMod (3 * p)) * (rep ((b.val : ZMod (3 * p)) *
      (c.val : ZMod (3 * p))) : ZMod (3 * p)))
  rw [rep_mul_rep, mul_comm _ (c.val : ZMod (3 * p)), rep_mul_rep, mul_left_comm,
    mul_comm (c.val : ZMod (3 * p))]

/-- The distance associated with multiplication by one folded ratio. -/
noncomputable def shiftDist {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (u : U p) : ℤ :=
  ∑ s : U p, |((rank hp hm hb s : Fin (p - 1)) : ℤ) -
    ((rank hp hm hb (foldedMul hp hb u s) : Fin (p - 1)) : ℤ)|

private theorem rowDist_positions {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    rowDist (fun i j => (P i).symm j) r t =
      ∑ s : Fin n, |(P r s : ℤ) - (P t s : ℤ)| := by
  classical
  unfold rowDist
  rw [← Equiv.sum_comp (P r)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (P t)]
  simp

theorem rowDist_ratio {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (a u : U p) :
    rowDist (square hp hm hb) (rank hp hm hb a)
      (rank hp hm hb (foldedMul hp hb u a)) = shiftDist hp hm hb u := by
  classical
  let e := (rank hp hm hb).toEquiv
  let r := e a
  let t := e (foldedMul hp hb u a)
  change rowDist (square hp hm hb) r t = _
  rw [show rowDist (square hp hm hb) r t = _ from rowDist_positions (positions hp hm hb) r t]
  conv_lhs => rw [← Equiv.sum_comp e]
  let scale := Equiv.ofBijective (foldedMul hp hb a)
    (Finite.injective_iff_bijective.mp (foldedMul_injective hp hb a))
  unfold shiftDist
  conv_rhs => rw [← Equiv.sum_comp scale]
  apply Finset.sum_congr rfl
  intro s _
  change |(e (foldedMul hp hb (e.symm (e a)) (e.symm (e s))) : ℤ) -
    (e (foldedMul hp hb (e.symm (e (foldedMul hp hb u a))) (e.symm (e s))) : ℤ)| =
    |(e (foldedMul hp hb a s) : ℤ) -
      (e (foldedMul hp hb u (foldedMul hp hb a s)) : ℤ)|
  simp only [Equiv.symm_apply_apply, foldedMul_assoc]

/-- The representative of the nonidentity order-two multiplier. -/
def involution {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) : U p :=
  ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    (coprime_iff hp).mpr ⟨by omega, fun h => by
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
      omega⟩⟩⟩

theorem involution_action {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (s : U p) :
    (foldedMul hp hb (involution hp hm hb) s).val =
      if s.val % 3 = 1 then
        if s.val ≤ p then p - s.val else s.val - p
      else
        if 2 * s.val ≤ p then p + s.val else 2 * p - s.val := by
  let : NeZero (3 * p) := ⟨by omega⟩
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp s.property
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  have hs := ((coprime_iff hp).mp hc).1
  have hcast : ((p - 1 : ℕ) : ZMod (3 * p)) = (p : ZMod (3 * p)) - 1 :=
    (Nat.cast_sub (by omega : 1 ≤ p)).trans (by simp)
  have hmultiple (t : ℕ) (ht : s.val = 3 * (s.val / 3) + t) :
      (p : ZMod (3 * p)) * (s.val : ZMod (3 * p)) =
        (p : ZMod (3 * p)) * (t : ZMod (3 * p)) := by
    conv_lhs => rw [ht]
    push_cast
    have hz : (3 : ZMod (3 * p)) * (p : ZMod (3 * p)) = 0 := by
      exact_mod_cast ZMod.natCast_self (3 * p)
    linear_combination (s.val / 3 : ℕ) * hz
  change rep (((p - 1 : ℕ) : ZMod (3 * p)) * (s.val : ZMod (3 * p))) = _
  rw [hcast, sub_mul, one_mul]
  by_cases h : s.val % 3 = 1
  · rw [if_pos h, hmultiple 1 (by omega)]
    simp only [Nat.cast_one, mul_one]
    by_cases hle : s.val ≤ p
    · rw [if_pos hle, ← Nat.cast_sub hle]
      exact rep_cast (odd_modulus hp hb) (by omega)
    · rw [if_neg hle, ← rep_neg, neg_sub, ← Nat.cast_sub (by omega : p ≤ s.val)]
      exact rep_cast (odd_modulus hp hb) (by omega)
  · rw [if_neg h, hmultiple 2 (by omega)]
    by_cases hle : 2 * s.val ≤ p
    · rw [if_pos hle]
      have hz : (3 : ZMod (3 * p)) * (p : ZMod (3 * p)) = 0 := by
        exact_mod_cast ZMod.natCast_self (3 * p)
      have he : (p : ZMod (3 * p)) * (2 : ℕ) - (s.val : ZMod (3 * p)) =
          -((p + s.val : ℕ) : ZMod (3 * p)) := by
        push_cast
        linear_combination hz
      rw [he, rep_neg]
      exact rep_cast (odd_modulus hp hb) (by omega)
    · rw [if_neg hle]
      have he : (p : ZMod (3 * p)) * (2 : ℕ) - (s.val : ZMod (3 * p)) =
          ((2 * p - s.val : ℕ) : ZMod (3 * p)) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [he]
      exact rep_cast (odd_modulus hp hb) (by omega)

private theorem three_mul_cast {p : ℕ} :
    (3 : ZMod (3 * p)) * (p : ZMod (3 * p)) = 0 := by
  exact_mod_cast ZMod.natCast_self (3 * p)

theorem involution_sq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    (foldedMul hp hb (involution hp hm hb) (involution hp hm hb)).val = 1 := by
  have he : (((p - 1 : ℕ) : ZMod (3 * p))) = (p : ZMod (3 * p)) - 1 :=
    (Nat.cast_sub (by omega : 1 ≤ p)).trans (by simp)
  have he' : (p : ZMod (3 * p)) = 3 * ((p / 3 : ℕ) : ZMod (3 * p)) + 2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (3 * p)))
      (show p = 3 * (p / 3) + 2 by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hs : (((p - 1 : ℕ) : ZMod (3 * p))) * (((p - 1 : ℕ) : ZMod (3 * p))) = 1 := by
    rw [he]
    linear_combination (p : ZMod (3 * p)) * he' +
      ((p / 3 : ℕ) : ZMod (3 * p)) * three_mul_cast
  change rep (((p - 1 : ℕ) : ZMod (3 * p)) * ((p - 1 : ℕ) : ZMod (3 * p))) = 1
  rw [hs, ← Nat.cast_one]
  exact rep_cast (odd_modulus hp hb) (by omega)

theorem involution_unique {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (s : U p) (hs : (foldedMul hp hb s s).val = 1) :
    s.val = 1 ∨ s = involution hp hm hb := by
  let : NeZero (3 * p) := ⟨by omega⟩
  let : Fact p.Prime := ⟨hp⟩
  let red3 := ZMod.castHom (show 3 ∣ 3 * p from dvd_mul_right 3 p) (ZMod 3)
  let redp := ZMod.castHom (show p ∣ 3 * p from dvd_mul_left p 3) (ZMod p)
  have hr : rep (1 : ZMod (3 * p)) = 1 := by
    rw [← Nat.cast_one]
    exact rep_cast (odd_modulus hp hb) (by omega)
  change rep ((s.val : ZMod (3 * p)) * (s.val : ZMod (3 * p))) = 1 at hs
  rw [← hr] at hs
  have hex : (s.val : ZMod (3 * p)) * (s.val : ZMod (3 * p)) = 1 := by
    rcases (rep_eq_iff _ _).mp hs with h | h
    · exact h
    · have hz := congrArg red3 h
      simp only [map_mul, map_natCast, map_neg, map_one] at hz
      have hnone : ∀ z : ZMod 3, z * z ≠ -1 := by decide
      exact (hnone _ hz).elim
  have hz := congrArg redp hex
  simp only [map_mul, map_natCast, map_one] at hz
  have hzero : ((s.val : ZMod p) - 1) * ((s.val : ZMod p) + 1) = 0 := by
    linear_combination hz
  obtain ⟨hl, hu, h3, _⟩ := representative_spec hp s
  have hlt : s.val < 2 * p - 1 := by omega
  rcases mul_eq_zero.mp hzero with h | h
  · have he : (s.val : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_one] using sub_eq_zero.mp h
    have hmod := (ZMod.natCast_eq_natCast_iff s.val 1 p).mp he
    change s.val % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    have hh : s.val = 1 ∨ s.val = p + 1 := by
      by_cases hsp : s.val < p
      · rw [Nat.mod_eq_of_lt hsp] at hmod
        exact Or.inl hmod
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ s.val),
          Nat.mod_eq_of_lt (by omega : s.val - p < p)] at hmod
        exact Or.inr (by omega)
    rcases hh with hh | hh
    · exact Or.inl hh
    · omega
  · have he : (s.val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
      exact eq_neg_of_add_eq_zero_left h
    have hmod := (ZMod.natCast_eq_natCast_iff s.val (p - 1) p).mp he
    change s.val % p = (p - 1) % p at hmod
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hmod
    right
    apply Subtype.ext
    change s.val = p - 1
    by_cases hsp : s.val < p
    · rwa [Nat.mod_eq_of_lt hsp] at hmod
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ s.val),
        Nat.mod_eq_of_lt (by omega : s.val - p < p)] at hmod
      omega

private theorem sum_band {p a b r : ℕ} (hr : r < 3)
    (hm : ∀ j < b, 3 * (a + j) + r ∈ representatives p) (f : ℕ → ℤ) :
    (∑ s : U p, if s.val % 3 = r ∧ a ≤ s.val / 3 ∧ s.val / 3 < a + b
      then f (s.val / 3 - a) else 0) = ∑ j ∈ Finset.range b, f j := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j hj => (⟨3 * (a + j) + r,
    hm j (Finset.mem_range.mp hj)⟩ : U p)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i hi j hj h
    have := congrArg Subtype.val h
    dsimp at this
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨s.val / 3 - a, Finset.mem_range.mpr (by omega), Subtype.ext ?_⟩
    change 3 * (a + (s.val / 3 - a)) + r = s.val
    omega
  · intro j hj
    change f j = f ((3 * (a + j) + r) / 3 - a)
    congr 1
    omega

private theorem mem_representatives_of_bounds {p s : ℕ} (hp : p.Prime)
    (hl : 1 ≤ s) (hu : s ≤ (3 * p - 1) / 2) (h3 : s % 3 ≠ 0) (hne : s ≠ p) :
    s ∈ representatives p := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩,
    (coprime_iff hp).mpr ⟨h3, ?_⟩⟩
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp_all
  have hq2 : q < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have : q = 1 := by omega
  simp_all

set_option maxHeartbeats 1200000 in
/-- The exact scaled distance of the distinguished involution. -/
theorem foldUnits3p_involution_dist {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    9 * shiftDist hp hm hb (involution hp hm hb) =
      3 * ((p : ℤ) - 1) * p + ((p : ℤ) - 2)^2 + 3 := by
  classical
  let k := p / 6
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hpk : p = 6 * k + 5 := by dsimp [k]; omega
  let swap := foldedMul hp hb (involution hp hm hb)
  let rk (s : U p) : ℤ := (rank hp hm hb s).val
  let d (s : U p) := rk s - rk (swap s)
  let f₁ (j : ℕ) : ℤ := 4 * j + 2
  let f₂ (_ : ℕ) : ℤ := 4 * k + 2
  let f₃ (j : ℕ) : ℤ := 4 * j + 3
  let b₁ (s : U p) := s.val % 3 = 1 ∧ k + 1 ≤ s.val / 3 ∧ s.val / 3 < (k + 1) + (k + 1)
  let b₂ (s : U p) := s.val % 3 = 1 ∧ 2*k+2 ≤ s.val / 3 ∧ s.val / 3 < (2*k+2) + (k+1)
  let b₃ (s : U p) := s.val % 3 = 2 ∧ 2*k+2 ≤ s.val / 3 ∧ s.val / 3 < (2*k+2) + k
  have hterm (s : U p) :
      max 0 (d s) =
        (if b₁ s then f₁ (s.val / 3 - (k + 1)) else 0) +
        (if b₂ s then f₂ (s.val / 3 - (2*k+2)) else 0) +
        (if b₃ s then f₃ (s.val / 3 - (2*k+2)) else 0) := by
    obtain ⟨hl, hu, h3, hne⟩ := representative_spec hp s
    have hact := involution_action hp hm hb s
    change (swap s).val = _ at hact
    have hleft := rank_val hp hm hb s
    have hright := rank_val hp hm hb (swap s)
    have hd : d s = ((rank hp hm hb s).val : ℤ) - ((rank hp hm hb (swap s)).val : ℤ) := rfl
    rw [hd, hleft, hright]
    simp only [b₁, b₂, b₃, f₁, f₂, f₃, max_def]
    generalize s.val = x at hl hu h3 hne hact ⊢
    by_cases h : x % 3 = 1
    · simp only [h, if_true] at hact
      by_cases hxp : x ≤ p
      · rw [if_pos hxp] at hact
        rw [hact]
        split_ifs <;> omega
      · rw [if_neg hxp] at hact
        rw [hact]
        split_ifs <;> omega
    · simp only [h, if_false] at hact
      by_cases hxp : 2 * x ≤ p
      · rw [if_pos hxp] at hact
        rw [hact]
        split_ifs <;> omega
      · rw [if_neg hxp] at hact
        rw [hact]
        split_ifs <;> omega
  have hsumd : ∑ s : U p, d s = 0 := by
    let e := Equiv.ofBijective swap (Finite.injective_iff_bijective.mp
      (foldedMul_injective hp hb _))
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp e rk).symm
  have hsumabs : shiftDist hp hm hb (involution hp hm hb) =
      2 * ∑ s : U p, max 0 (d s) := by
    change (∑ s : U p, |d s|) = _
    have h (s : U p) : |d s| = 2 * max 0 (d s) - d s := by
      by_cases h : 0 ≤ d s
      · rw [abs_of_nonneg h, max_eq_right h]
        ring
      · rw [abs_of_neg (by omega), max_eq_left (by omega)]
        ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib, hsumd, sub_zero, Finset.mul_sum]
  rw [hsumabs]
  simp_rw [hterm, Finset.sum_add_distrib]
  unfold b₁ b₂ b₃
  rw [sum_band (by decide : 1 < 3) (a := k+1) (b := k+1)
      (fun j hj => mem_representatives_of_bounds hp (by omega) (by omega) (by omega) (by omega)),
    sum_band (by decide : 1 < 3) (a := 2*k+2) (b := k+1)
      (fun j hj => mem_representatives_of_bounds hp (by omega) (by omega) (by omega) (by omega)),
    sum_band (by decide : 2 < 3) (a := 2*k+2) (b := k)
      (fun j hj => mem_representatives_of_bounds hp (by omega) (by omega) (by omega) (by omega))]
  have arithmetic_sum (m : ℕ) (c : ℤ) :
      (∑ j ∈ Finset.range m, (4 * (j : ℤ) + c)) = 2 * m * ((m : ℤ) - 1) + m * c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  unfold f₁ f₂ f₃
  rw [arithmetic_sum, arithmetic_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hpk]
  push_cast
  ring

/-- The rank before the single multiple of `p` is deleted. -/
def uncompressedRank (s : ℕ) : ℕ := 2 * (s / 3) + s % 3 - 1

/-- The shift distance when column coordinates still count the deleted point. -/
noncomputable def uncompressedShiftDist {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p)
    (u : U p) : ℤ :=
  ∑ s : U p, |(uncompressedRank s.val : ℤ) -
    uncompressedRank (foldedMul hp hb u s).val|

/-- The number of directed movements that cross the deleted point. -/
def deletionCrossings {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (u : U p) : ℤ :=
  ∑ s : U p, if (p < s.val ↔ p < (foldedMul hp hb u s).val) then 0 else 1

theorem uncompressed_shiftDist_eq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (u : U p) :
    uncompressedShiftDist hp hb u = shiftDist hp hm hb u + deletionCrossings hp hb u := by
  unfold uncompressedShiftDist shiftDist deletionCrossings
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let t := foldedMul hp hb u s
  change |(uncompressedRank s.val : ℤ) - uncompressedRank t.val| =
    |((rank hp hm hb s).val : ℤ) - (rank hp hm hb t).val| +
      if (p < s.val ↔ p < t.val) then 0 else 1
  have hs := rank_val hp hm hb s
  have ht := rank_val hp hm hb t
  obtain ⟨hsl, _, hs3, hsp⟩ := representative_spec hp s
  obtain ⟨htl, _, ht3, htp⟩ := representative_spec hp t
  rw [hs, ht]
  unfold uncompressedRank
  by_cases h₁ : p < s.val <;> by_cases h₂ : p < t.val <;>
    simp [h₁, h₂] <;>
    simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> omega

/-- The uncompressed distance and the crossing bound imply the strict scaled deficit. -/
theorem foldUnits3p_non_inv_le_of_uncompressed {p : ℕ}
    (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    (hfull : 3 * uncompressedShiftDist hp hb u = (p : ℤ)^2 - 1)
    (hcross : (p : ℤ) + 1 ≤ 3 * deletionCrossings hp hb u) :
    3 * shiftDist hp hm hb u ≤ ((p : ℤ) - 1) * p - 2 := by
  rw [uncompressed_shiftDist_eq hp hm hb] at hfull
  linarith

private def identity {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) : U p :=
  ⟨1, mem_representatives_of_bounds hp (by omega) (by omega) (by decide) (by omega)⟩

private theorem foldedMul_identity {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a : U p) :
    foldedMul hp hb (identity hp hb) a = a := by
  apply Subtype.ext
  change rep (((1 : ℕ) : ZMod (3 * p)) * (a.val : ZMod (3 * p))) = a.val
  rw [Nat.cast_one, one_mul, rep_representative hp hb]

private noncomputable def multiplier {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (a : U p) : U p ≃ U p :=
  Equiv.ofBijective (fun u => foldedMul hp hb u a) <|
    Finite.injective_iff_bijective.mp (by
      intro x y h
      change foldedMul hp hb x a = foldedMul hp hb y a at h
      rw [foldedMul_comm hp hb x a, foldedMul_comm hp hb y a] at h
      exact foldedMul_injective hp hb a h)

open Finset in
private theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h (i : ℕ) (hi : i ∈ range k) : |(i : ℤ) - (k + 1)| = |(i : ℤ) - k| + 1 := by
      have hlt : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      omega
    rw [sum_range_succ]
    push_cast
    rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range]
    simp only [nsmul_eq_mul, mul_one]
    have ht : |(k : ℤ) - ((k : ℤ) + 1)| = 1 := by
      rw [abs_of_neg (by omega)]
      omega
    rw [ht]
    nlinarith

open Finset in
/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
private theorem double_sum (n : ℕ) :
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

open Finset in
private theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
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

private theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : L a y = L b x
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun he => h he.symm)]

theorem foldUnits3p_primes_infinite :
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  have hu : IsUnit (2 : ZMod 3) := by
    exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  obtain ⟨p, hgt, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max a 4)
  change (p : ZMod 3) = ((2 : ℕ) : ZMod 3) at he
  have hm : p % 3 = 2 := (ZMod.natCast_eq_natCast_iff p 2 3).mp he
  exact ⟨p, ⟨hp, hm, by omega⟩, by omega⟩

/-! ## The periodic quadratic weight -/

/-- The periodic quadratic weight modulo `4p`. -/
def Qw (p : ℕ) (w : ℤ) : ℤ := (w % (4 * p)) * (4 * p - w % (4 * p))

lemma Qw_of_bounds (p : ℕ) {w : ℤ} (h0 : 0 ≤ w) (h1 : w < 4 * p) :
    Qw p w = w * (4 * p - w) := by
  unfold Qw; rw [Int.emod_eq_of_lt h0 h1]

lemma Qw_add_mul (p : ℕ) (w c : ℤ) : Qw p (w + 4 * p * c) = Qw p w := by
  unfold Qw; rw [Int.add_mul_emod_self_left]

lemma Qw_neg (p : ℕ) (hp : 0 < p) (w : ℤ) : Qw p (-w) = Qw p w := by
  have hM : (0 : ℤ) < 4 * p := by positivity
  have hw : w = w % (4 * p) + 4 * p * (w / (4 * p)) := (Int.emod_add_mul_ediv w (4 * p)).symm
  have hr0 := Int.emod_nonneg w hM.ne'
  have hr1 := Int.emod_lt_of_pos w hM
  generalize w % (4 * p) = r at hw hr0 hr1
  generalize w / (4 * p) = q at hw
  subst hw
  have e1 : Qw p (r + 4 * p * q) = Qw p r := Qw_add_mul p r q
  have e2 : Qw p (-(r + 4 * p * q)) = Qw p (-r) := by
    rw [show -(r + 4 * p * q) = -r + 4 * p * (-q) by ring, Qw_add_mul]
  rw [e1, e2]
  by_cases h : r = 0
  · rw [h, neg_zero]
  · have : -r = (4 * p - r) + 4 * p * (-1) := by ring
    rw [this, Qw_add_mul, Qw_of_bounds p (by omega) (by omega), Qw_of_bounds p hr0 hr1]
    ring

/-- The pointwise quadratic identity for the minimum. -/
lemma Qw_abs (p : ℕ) (hp : 0 < p) {v v' : ℤ} (h0 : 0 ≤ v) (h0' : 0 ≤ v')
    (h1 : v + v' < 4 * p) :
    4 * p * |v - v'| = 4 * p * (v + v') - 2 * Qw p v - 2 * Qw p v' +
      Qw p (v - v') + Qw p (v + v') := by
  rw [Qw_of_bounds p h0 (by omega), Qw_of_bounds p h0' (by omega),
    Qw_of_bounds p (by omega) h1]
  rcases le_total v v' with h | h
  · rw [show v - v' = -(v' - v) by ring, Qw_neg p hp, Qw_of_bounds p (by omega) (by omega),
      abs_of_nonpos (by omega)]
    ring
  · rw [Qw_of_bounds p (by omega) (by omega), abs_of_nonneg (by omega)]
    ring

/-- Signed odd coordinate attached to rank `i`. -/
def Ysg (i : ℕ) : ℤ := if i % 2 = 0 then 2 * i + 1 else -(2 * i + 1)

lemma Ysg_mod_four (i : ℕ) : Ysg i % 4 = 1 := by
  unfold Ysg; split_ifs <;> omega

lemma Qw_Ysg (p : ℕ) (hp : 0 < p) (i j : ℕ) :
    Qw p (Ysg i - Ysg j) + Qw p (Ysg i + Ysg j) =
      Qw p ((2 * i + 1 : ℤ) - (2 * j + 1)) + Qw p ((2 * i + 1 : ℤ) + (2 * j + 1)) := by
  unfold Ysg
  split_ifs
  · rfl
  · rw [show (2 * (i : ℤ) + 1) - -(2 * j + 1) = (2 * i + 1) + (2 * j + 1) by ring,
      show (2 * (i : ℤ) + 1) + -(2 * j + 1) = (2 * i + 1) - (2 * j + 1) by ring, add_comm]
  · rw [show -(2 * (i : ℤ) + 1) - (2 * j + 1) = -((2 * i + 1) + (2 * j + 1)) by ring,
      show -(2 * (i : ℤ) + 1) + (2 * j + 1) = -((2 * i + 1) - (2 * j + 1)) by ring,
      Qw_neg p hp, Qw_neg p hp, add_comm]
  · rw [show -(2 * (i : ℤ) + 1) - -(2 * j + 1) = -((2 * i + 1) - (2 * j + 1)) by ring,
      show -(2 * (i : ℤ) + 1) + -(2 * j + 1) = -((2 * i + 1) + (2 * j + 1)) by ring,
      Qw_neg p hp, Qw_neg p hp]

lemma sum_j_mul (p n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (j : ℤ) * (p - j) =
      3 * p * n * (n - 1) - (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sum_Qw_eq (p : ℕ) (f : ℕ → ℤ) (hf : ∀ j < p, 0 ≤ f j ∧ f j < 4 * p) :
    ∑ j ∈ Finset.range p, Qw p (f j) = ∑ j ∈ Finset.range p, f j * (4 * p - f j) := by
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨h0, h1⟩ := hf j (Finset.mem_range.mp hj)
  exact Qw_of_bounds p h0 h1

lemma closedA (p n : ℕ) :
    3 * ∑ j ∈ Finset.range n, (2 * (j : ℤ) + 1) * (4 * p - (2 * j + 1)) =
      12 * p * n ^ 2 - n * (4 * n ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma closedB (p n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (4 * (j : ℤ)) * (4 * p - 4 * j) =
      16 * (3 * p * n * (n - 1) - (n - 1) * n * (2 * n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma closedC (p n : ℕ) :
    3 * ∑ j ∈ Finset.range n, (4 * (j : ℤ) + 2) * (4 * p - (4 * j + 2)) =
      24 * p * n ^ 2 - 4 * n * (4 * n ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma closedD (n : ℕ) : ∑ j ∈ Finset.range n, (2 * (j : ℤ) + 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Reindexing a sum along an injection of `range p` into itself. -/
lemma sum_reindex {p : ℕ} (φ : ℕ → ℕ) (hφ : ∀ i < p, φ i < p)
    (hinj : ∀ i < p, ∀ j < p, φ i = φ j → i = j) (F : ℕ → ℤ) :
    ∑ i ∈ Finset.range p, F (φ i) = ∑ i ∈ Finset.range p, F i := by
  have hI : Set.InjOn φ (Finset.range p : Set ℕ) := by
    intro i hi j hj h
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have himg : (Finset.range p).image φ = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hφ i (Finset.mem_range.mp hi))
    · rw [Finset.card_image_of_injOn hI]
  rw [← Finset.sum_image (f := F) hI, himg]

/-- Injectivity of the signed coordinate modulo `p`. -/
lemma Ysg_inj {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : ((3 * Ysg i + 1 : ℤ) : ZMod p) = ((3 * Ysg j + 1 : ℤ) : ZMod p)) : i = j := by
  have hdiv : (p : ℤ) ∣ 3 * (Ysg i - Ysg j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢
    linear_combination h
  have hp3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have hpd : (p : ℤ) ∣ Ysg i - Ysg j := by
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpr.dvd_or_dvd hdiv with h3 | h3
    · exact absurd h3 hp3
    · exact h3
  have h4 : (4 : ℤ) ∣ Ysg i - Ysg j := by
    have := Ysg_mod_four i; have := Ysg_mod_four j; omega
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left (by omega))
  have hcop : IsCoprime (4 : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Int.gcd 4 p = Nat.gcd 4 p := rfl
    rw [this]
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact Nat.Coprime.pow_left 2 h2
  obtain ⟨c, hc⟩ := hcop.mul_dvd h4 hpd
  have hb : -(4 * (p : ℤ)) < Ysg i - Ysg j ∧ Ysg i - Ysg j < 4 * p := by
    unfold Ysg; split_ifs <;> constructor <;> omega
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith [hb.1]
    · exact h
    · nlinarith [hb.2]
  rw [hc0, mul_zero] at hc
  unfold Ysg at hc
  split_ifs at hc <;> omega

/-- **Abstract distance identity.** If a permutation `σ` of `range p` multiplies the
signed coordinates by `c ≠ ±1` modulo `p`, its total displacement is `(p^2 - 1)/3`. -/
theorem abstract_dist {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (σ : ℕ → ℕ)
    (hσ : ∀ i < p, σ i < p) (hinj : ∀ i < p, ∀ j < p, σ i = σ j → i = j)
    (c : ZMod p) (hc1 : c ≠ 1) (hc2 : c ≠ -1)
    (hmul : ∀ i < p, ((3 * Ysg (σ i) + 1 : ℤ) : ZMod p) = c * ((3 * Ysg i + 1 : ℤ) : ZMod p)) :
    3 * ∑ i ∈ Finset.range p, |(i : ℤ) - σ i| = (p : ℤ) ^ 2 - 1 := by
  have hp0 : 0 < p := hp.pos
  let _ : Fact p.Prime := ⟨hp⟩
  -- pointwise identity
  have hpt (i : ℕ) (hi : i < p) :
      8 * p * |(i : ℤ) - σ i| = 4 * p * ((2 * i + 1 : ℤ) + (2 * σ i + 1)) -
        2 * Qw p (2 * i + 1) - 2 * Qw p (2 * σ i + 1) +
        Qw p (Ysg i - Ysg (σ i)) + Qw p (Ysg i + Ysg (σ i)) := by
    have hs := hσ i hi
    have h := Qw_abs p hp0 (v := 2 * i + 1) (v' := 2 * σ i + 1) (by positivity) (by positivity)
      (by omega)
    rw [add_assoc (_ - _ - _), Qw_Ysg p hp0, ← add_assoc]
    rw [← h]
    rw [show (2 * (i : ℤ) + 1) - (2 * σ i + 1) = 2 * ((i : ℤ) - σ i) by ring, abs_mul]
    norm_num
    ring
  -- the two cross sums
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hcross (s : ℤ) (e : ZMod p) (he : e ≠ 0) (off : ZMod p)
      (G : ℕ → ℤ) (hG : ∀ i, 4 ∣ Ysg i + s * Ysg (σ i) - (1 + s))
      (hGv : ∀ i < p, ((3 * ((Ysg i + s * Ysg (σ i) - (1 + s)) / 4) : ℤ) : ZMod p) =
        e * ((3 * Ysg i + 1 : ℤ) : ZMod p) + off)
      (hper : ∀ m : ℤ, Qw p (4 * m + (1 + s)) = Qw p (4 * (m % p) + (1 + s))) :
      ∑ i ∈ Finset.range p, Qw p (Ysg i + s * Ysg (σ i)) =
        ∑ j ∈ Finset.range p, Qw p (4 * j + (1 + s)) := by
    let g (i : ℕ) : ℤ := (Ysg i + s * Ysg (σ i) - (1 + s)) / 4
    let φ (i : ℕ) : ℕ := (g i % p).toNat
    have hgp (i : ℕ) : 0 ≤ g i % p := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
    have hgp' (i : ℕ) : g i % p < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
    have hφ (i : ℕ) : (φ i : ℤ) = g i % p := Int.toNat_of_nonneg (hgp i)
    have hval (i : ℕ) : Ysg i + s * Ysg (σ i) = 4 * g i + (1 + s) := by
      have := Int.ediv_mul_cancel (hG i)
      simp only [g]; linarith
    have hcast (i : ℕ) : ((φ i : ℕ) : ZMod p) = ((g i : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, hφ, ZMod.intCast_mod]
    calc ∑ i ∈ Finset.range p, Qw p (Ysg i + s * Ysg (σ i))
        = ∑ i ∈ Finset.range p, Qw p (4 * (φ i : ℤ) + (1 + s)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hval, hper, hφ]
      _ = ∑ j ∈ Finset.range p, Qw p (4 * j + (1 + s)) := by
          apply sum_reindex (F := fun j : ℕ => Qw p (4 * (j : ℤ) + (1 + s)))
          · intro i _
            have := hgp' i
            have h2 := hφ i
            omega
          · intro i hi j hj hij
            apply Ysg_inj hp hp5 hi hj
            have h1 := hGv i hi
            have h2 := hGv j hj
            have hc : ((g i : ℤ) : ZMod p) = ((g j : ℤ) : ZMod p) := by
              rw [← hcast, ← hcast, hij]
            have : e * ((3 * Ysg i + 1 : ℤ) : ZMod p) = e * ((3 * Ysg j + 1 : ℤ) : ZMod p) := by
              have h1' : ((3 * g i : ℤ) : ZMod p) = e * ((3 * Ysg i + 1 : ℤ) : ZMod p) + off := h1
              have h2' : ((3 * g j : ℤ) : ZMod p) = e * ((3 * Ysg j + 1 : ℤ) : ZMod p) + off := h2
              push_cast at h1' h2' hc ⊢
              rw [hc] at h1'
              linear_combination h2' - h1'
            exact mul_left_cancel₀ he this
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 : p ∣ 2 * 2 := by simpa using this
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h <;>
      · have := Nat.le_of_dvd (by norm_num) h; omega
  have h44 : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
  have hper (t m : ℤ) : Qw p (4 * m + t) = Qw p (4 * (m % p) + t) := by
    have hm : m = m % p + p * (m / p) := (Int.emod_add_mul_ediv m p).symm
    conv_lhs => rw [hm]
    rw [show 4 * (m % p + p * (m / p)) + t = (4 * (m % p) + t) + 4 * p * (m / p) by ring,
      Qw_add_mul]
  have hminus := hcross (-1) ((1 - c) * 4⁻¹)
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hc1)) (inv_ne_zero h4)) 0 (fun _ => 0)
    (by
      intro i
      have := Ysg_mod_four i; have := Ysg_mod_four (σ i)
      omega)
    (by
      intro i hi
      have hd : (4 : ℤ) ∣ Ysg i + -1 * Ysg (σ i) - (1 + -1) := by
        have := Ysg_mod_four i; have := Ysg_mod_four (σ i)
        omega
      have hq := Int.ediv_mul_cancel hd
      set g := (Ysg i + -1 * Ysg (σ i) - (1 + -1)) / 4
      have hq' : (4 : ZMod p) * (g : ZMod p) = (Ysg i : ZMod p) - (Ysg (σ i) : ZMod p) := by
        have := congrArg (fun z : ℤ => (z : ZMod p)) hq
        push_cast at this
        linear_combination this
      have hm := hmul i hi
      push_cast at hm ⊢
      linear_combination (3 * 4⁻¹) * hq' - 4⁻¹ * hm - 3 * (g : ZMod p) * h44)
    (hper (1 + -1))
  have hplus := hcross 1 ((1 + c) * 4⁻¹)
    (mul_ne_zero (fun h => hc2 (eq_neg_of_add_eq_zero_right h)) (inv_ne_zero h4)) (-2)
    (fun _ => 0)
    (by
      intro i
      have := Ysg_mod_four i; have := Ysg_mod_four (σ i)
      omega)
    (by
      intro i hi
      have hd : (4 : ℤ) ∣ Ysg i + 1 * Ysg (σ i) - (1 + 1) := by
        have := Ysg_mod_four i; have := Ysg_mod_four (σ i)
        omega
      have hq := Int.ediv_mul_cancel hd
      set g := (Ysg i + 1 * Ysg (σ i) - (1 + 1)) / 4
      have hq' : (4 : ZMod p) * (g : ZMod p) =
          (Ysg i : ZMod p) + (Ysg (σ i) : ZMod p) - 2 := by
        have := congrArg (fun z : ℤ => (z : ZMod p)) hq
        push_cast at this
        linear_combination this
      have hm := hmul i hi
      push_cast at hm ⊢
      linear_combination (3 * 4⁻¹) * hq' + 4⁻¹ * hm - (3 * (g : ZMod p) + 2) * h44)
    (hper (1 + 1))
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hminus hplus
  norm_num at hminus hplus
  have hsum : 8 * (p : ℤ) * ∑ i ∈ Finset.range p, |(i : ℤ) - σ i| =
      4 * p * (∑ i ∈ Finset.range p, (2 * (i : ℤ) + 1) +
        ∑ i ∈ Finset.range p, (2 * (σ i : ℤ) + 1)) -
      2 * ∑ i ∈ Finset.range p, Qw p (2 * (i : ℤ) + 1) -
      2 * ∑ i ∈ Finset.range p, Qw p (2 * (σ i : ℤ) + 1) +
      ∑ i ∈ Finset.range p, Qw p (Ysg i - Ysg (σ i)) +
      ∑ i ∈ Finset.range p, Qw p (Ysg i + Ysg (σ i)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i hi => hpt i (Finset.mem_range.mp hi))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hminus, hplus,
    sum_reindex σ hσ hinj (fun j => ((2 * (j : ℤ) + 1))),
    sum_reindex σ hσ hinj (fun j => Qw p (2 * (j : ℤ) + 1))] at hsum
  rw [sum_Qw_eq p _ (fun j hj => ⟨by positivity, by omega⟩),
    sum_Qw_eq p _ (fun j hj => ⟨by positivity, by omega⟩),
    sum_Qw_eq p _ (fun j hj => ⟨by positivity, by omega⟩)] at hsum
  have hA := closedA p p
  have hB := closedB p p
  have hC := closedC p p
  have hD := closedD p
  have hfinal : 8 * (p : ℤ) * (3 * ∑ i ∈ Finset.range p, |(i : ℤ) - σ i|) =
      8 * p * ((p : ℤ) ^ 2 - 1) := by
    rw [mul_left_comm, hsum]
    have hB' : 3 * ∑ j ∈ Finset.range p, (4 * (j : ℤ)) * (4 * p - 4 * j) =
        8 * (3 * p * p * (p - 1) - (p - 1) * p * (2 * p - 1)) := by linarith
    linear_combination 24 * (p : ℤ) * hD - 4 * hA + hB' + hC
  have hp8 : (8 * (p : ℤ)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hp8 hfinal


/-! ## Signed lifts and the induced permutation of uncompressed ranks -/

/-- The integer lift of a nonmultiple of three that is congruent to one modulo three. -/
def slift (s : ℕ) : ℤ := if s % 3 = 1 then s else -s

lemma Ysg_rank (n : ℕ) (hn : n % 3 ≠ 0) :
    3 * Ysg (uncompressedRank n) + 1 = 4 * slift n := by
  unfold Ysg uncompressedRank slift
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h <;> split_ifs <;> omega

lemma slift_mul {p : ℕ} (hp : 0 < p) (u s : ℕ) (hu : u % 3 ≠ 0) (hs : s % 3 ≠ 0) :
    (rep ((u : ZMod (3 * p)) * (s : ZMod (3 * p)))) % 3 ≠ 0 ∧
    ((slift (rep ((u : ZMod (3 * p)) * (s : ZMod (3 * p)))) : ℤ) : ZMod (3 * p)) =
      (slift u : ZMod (3 * p)) * (slift s : ZMod (3 * p)) := by
  have : NeZero (3 * p) := ⟨by omega⟩
  have hc := cast_rep ((u : ZMod (3 * p)) * (s : ZMod (3 * p)))
  generalize rep ((u : ZMod (3 * p)) * (s : ZMod (3 * p))) = t at hc ⊢
  have h3 : (3 : ℕ) ∣ 3 * p := dvd_mul_right 3 p
  have hu' : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hs' : s % 3 = 1 ∨ s % 3 = 2 := by omega
  have ht' : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hc with h | h
  · have hmod : ((t % 3 : ℕ) : ZMod 3) = ((u % 3 : ℕ) : ZMod 3) * ((s % 3 : ℕ) : ZMod 3) := by
      simp only [ZMod.natCast_mod]
      have := congrArg (ZMod.castHom h3 (ZMod 3)) h
      simpa using this
    rcases hu' with hu' | hu' <;> rcases hs' with hs' | hs' <;>
      rcases ht' with ht' | ht' | ht' <;> rw [hu', hs', ht'] at hmod <;>
      first
      | (exfalso; revert hmod; decide)
      | (refine ⟨by omega, ?_⟩
         simp only [slift, hu', hs', ht']
         norm_num
         linear_combination h)
  · have hmod : ((t % 3 : ℕ) : ZMod 3) = -(((u % 3 : ℕ) : ZMod 3) * ((s % 3 : ℕ) : ZMod 3)) := by
      simp only [ZMod.natCast_mod]
      have := congrArg (ZMod.castHom h3 (ZMod 3)) h
      simpa using this
    rcases hu' with hu' | hu' <;> rcases hs' with hs' | hs' <;>
      rcases ht' with ht' | ht' | ht' <;> rw [hu', hs', ht'] at hmod <;>
      first
      | (exfalso; revert hmod; decide)
      | (refine ⟨by omega, ?_⟩
         simp only [slift, hu', hs', ht']
         norm_num
         first
         | linear_combination h
         | linear_combination -h)

lemma rep_mul_p {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (u : ℕ) (hu : u % 3 ≠ 0) :
    rep ((u : ZMod (3 * p)) * (p : ZMod (3 * p))) = p := by
  have : NeZero (3 * p) := ⟨by omega⟩
  have hz : (3 : ZMod (3 * p)) * (p : ZMod (3 * p)) = 0 := three_mul_cast
  have hdec : (u : ZMod (3 * p)) =
      3 * ((u / 3 : ℕ) : ZMod (3 * p)) + ((u % 3 : ℕ) : ZMod (3 * p)) := by
    have := congrArg (fun n : ℕ => (n : ZMod (3 * p))) (Nat.div_add_mod u 3).symm
    push_cast at this ⊢
    exact this
  have hrp : rep (p : ZMod (3 * p)) = p := rep_cast (odd_modulus hp hb) (by omega)
  rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
  · have : (u : ZMod (3 * p)) * p = p := by
      rw [hdec, h]; push_cast
      linear_combination ((u / 3 : ℕ) : ZMod (3 * p)) * hz
    rw [this, hrp]
  · have : (u : ZMod (3 * p)) * p = -(p : ZMod (3 * p)) := by
      rw [hdec, h]; push_cast
      linear_combination (((u / 3 : ℕ) : ZMod (3 * p)) + 1) * hz
    rw [this, rep_neg, hrp]

private theorem rank_step (i : ℕ) : uncompressedRank (step i) = i := by
  unfold uncompressedRank step; omega

private theorem step_mod (i : ℕ) : step i % 3 ≠ 0 := by
  unfold step; omega

private theorem image_step_eq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    (Finset.range p).image step = insert p (representatives p) := by
  rw [representatives_eq hp hm hb, Finset.insert_erase]
  apply Finset.mem_image.mpr
  refine ⟨2 * (p / 3) + 1, Finset.mem_range.mpr (by omega), ?_⟩
  unfold step; omega

private theorem p_not_mem {p : ℕ} (hp : p.Prime) : p ∉ representatives p := by
  intro h
  have := ((coprime_iff hp).mp (Finset.mem_filter.mp h).2).2
  exact this dvd_rfl

/-- Multiplication of uncompressed representatives by a fixed folded unit. -/
def mulRep (p u s : ℕ) : ℕ := rep ((u : ZMod (3 * p)) * (s : ZMod (3 * p)))

private theorem mulRep_val {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (u s : U p) :
    (foldedMul hp hb u s).val = mulRep p u.val s.val := rfl

private theorem mulRep_mem {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (u : U p)
    {s : ℕ} (hs : s ∈ insert p (representatives p)) :
    mulRep p u.val s ∈ insert p (representatives p) := by
  rcases Finset.mem_insert.mp hs with h | h
  · subst h
    apply Finset.mem_insert.mpr; left
    exact rep_mul_p hp hb u.val (representative_spec hp u).2.2.1
  · apply Finset.mem_insert.mpr; right
    exact (foldedMul hp hb u ⟨s, h⟩).property

private theorem mulRep_injOn {p : ℕ} (hp : p.Prime) (hb : 5 ≤ p) (u : U p)
    {s s' : ℕ} (hs : s ∈ insert p (representatives p)) (hs' : s' ∈ insert p (representatives p))
    (h : mulRep p u.val s = mulRep p u.val s') : s = s' := by
  have hu3 := (representative_spec hp u).2.2.1
  rcases Finset.mem_insert.mp hs with h1 | h1 <;> rcases Finset.mem_insert.mp hs' with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1] at h
    have hp' : mulRep p u.val p = p := rep_mul_p hp hb u.val hu3
    have hmem := (foldedMul hp hb u ⟨s', h2⟩).property
    change mulRep p u.val s' ∈ representatives p at hmem
    rw [← h, hp'] at hmem
    exact p_not_mem hp hmem
  · exfalso
    rw [h2] at h
    have hp' : mulRep p u.val p = p := rep_mul_p hp hb u.val hu3
    have hmem := (foldedMul hp hb u ⟨s, h1⟩).property
    change mulRep p u.val s ∈ representatives p at hmem
    rw [h, hp'] at hmem
    exact p_not_mem hp hmem
  · have := foldedMul_injective hp hb u
      (show foldedMul hp hb u ⟨s, h1⟩ = foldedMul hp hb u ⟨s', h2⟩ from Subtype.ext h)
    exact congrArg Subtype.val this

/-- The permutation of uncompressed ranks induced by a folded unit. -/
noncomputable def rankPerm (p u : ℕ) (i : ℕ) : ℕ := uncompressedRank (mulRep p u (step i))

private theorem rankPerm_spec {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    {i : ℕ} (hi : i < p) :
    rankPerm p u.val i < p ∧ step (rankPerm p u.val i) = mulRep p u.val (step i) := by
  have hs : step i ∈ insert p (representatives p) := by
    rw [← image_step_eq hp hm hb]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have ht := mulRep_mem hp hb u hs
  rw [← image_step_eq hp hm hb] at ht
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp ht
  unfold rankPerm
  rw [← hj', rank_step]
  exact ⟨Finset.mem_range.mp hj, rfl⟩

private theorem rankPerm_inj {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p) :
    ∀ i < p, ∀ j < p, rankPerm p u.val i = rankPerm p u.val j → i = j := by
  intro i hi j hj h
  have hsi : step i ∈ insert p (representatives p) := by
    rw [← image_step_eq hp hm hb]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hsj : step j ∈ insert p (representatives p) := by
    rw [← image_step_eq hp hm hb]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have e1 := (rankPerm_spec hp hm hb u hi).2
  have e2 := (rankPerm_spec hp hm hb u hj).2
  rw [h] at e1
  have := mulRep_injOn hp hb u hsi hsj (e1.symm.trans e2)
  exact step_injective this

/-- The multiplier modulo `p` attached to a folded unit. -/
def unitMult (p u : ℕ) : ZMod p := (slift u : ZMod p)

private theorem rankPerm_mul {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    {i : ℕ} (hi : i < p) :
    ((slift (step (rankPerm p u.val i)) : ℤ) : ZMod p) =
      unitMult p u.val * ((slift (step i) : ℤ) : ZMod p) := by
  rw [(rankPerm_spec hp hm hb u hi).2]
  have hu3 := (representative_spec hp u).2.2.1
  have h := (slift_mul (p := p) hp.pos u.val (step i) hu3 (step_mod i)).2
  have hd : p ∣ 3 * p := dvd_mul_left p 3
  have := congrArg (ZMod.castHom hd (ZMod p)) h
  simp only [map_mul, map_intCast] at this
  exact this

private theorem rankPerm_Ysg {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    {i : ℕ} (hi : i < p) :
    ((3 * Ysg (rankPerm p u.val i) + 1 : ℤ) : ZMod p) =
      unitMult p u.val * ((3 * Ysg i + 1 : ℤ) : ZMod p) := by
  have e1 := Ysg_rank (step (rankPerm p u.val i)) (step_mod _)
  have e2 := Ysg_rank (step i) (step_mod _)
  rw [rank_step] at e1 e2
  rw [e1, e2]
  push_cast
  rw [rankPerm_mul hp hm hb u hi]
  ring

private theorem unitMult_ne {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    (h1 : u.val ≠ 1) (h2 : u ≠ involution hp hm hb) :
    unitMult p u.val ≠ 1 ∧ unitMult p u.val ≠ -1 := by
  obtain ⟨hl, hu, h3, hne⟩ := representative_spec hp u
  have hlt : u.val < 2 * p - 1 := by omega
  have hmodp (r : ℕ) (hr : r < p) (h : (u.val : ZMod p) = (r : ZMod p)) :
      u.val = r ∨ u.val = r + p := by
    have := (ZMod.natCast_eq_natCast_iff' u.val r p).mp h
    rw [Nat.mod_eq_of_lt hr] at this
    by_cases hup : u.val < p
    · rw [Nat.mod_eq_of_lt hup] at this; exact Or.inl this
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact Or.inr (by omega)
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have hinv : u.val ≠ p - 1 := by
    intro h; apply h2; apply Subtype.ext; exact h
  unfold unitMult slift
  constructor
  · intro h
    split_ifs at h with hu1
    · push_cast at h
      rcases hmodp 1 (by omega) (by exact_mod_cast h) with h' | h' <;> omega
    · push_cast at h
      have h' : (u.val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [hpm1]; linear_combination -h
      rcases hmodp (p - 1) (by omega) h' with h'' | h'' <;> omega
  · intro h
    split_ifs at h with hu1
    · push_cast at h
      have h' : (u.val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [hpm1]; exact h
      rcases hmodp (p - 1) (by omega) h' with h'' | h'' <;> omega
    · push_cast at h
      have h' : (u.val : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; linear_combination -h
      rcases hmodp 1 (by omega) h' with h'' | h'' <;> omega

private theorem sum_U_eq_range {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    (F : ℕ → ℕ → ℤ) (hF : F p (mulRep p u.val p) = 0) :
    ∑ s : U p, F s.val (foldedMul hp hb u s).val =
      ∑ i ∈ Finset.range p, F (step i) (step (rankPerm p u.val i)) := by
  have e1 : ∑ s : U p, F s.val (foldedMul hp hb u s).val =
      ∑ s ∈ representatives p, F s (mulRep p u.val s) :=
    Finset.sum_coe_sort (representatives p) (fun s => F s (mulRep p u.val s))
  rw [e1]
  have e2 : ∑ s ∈ insert p (representatives p), F s (mulRep p u.val s) =
      ∑ s ∈ representatives p, F s (mulRep p u.val s) := by
    rw [Finset.sum_insert (p_not_mem hp), hF, zero_add]
  rw [← e2, ← image_step_eq hp hm hb, Finset.sum_image (fun i _ j _ h => step_injective h)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(rankPerm_spec hp hm hb u (Finset.mem_range.mp hi)).2]

/-- **Exact uncompressed distance.** For every non-involution `u`, `3 D_full(u) = p^2 - 1`. -/
theorem foldUnits3p_uncompressed_eq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (u : U p) (h1 : u.val ≠ 1) (h2 : u ≠ involution hp hm hb) :
    3 * uncompressedShiftDist hp hb u = (p : ℤ) ^ 2 - 1 := by
  have hu3 := (representative_spec hp u).2.2.1
  unfold uncompressedShiftDist
  rw [sum_U_eq_range hp hm hb u (fun s t => |(uncompressedRank s : ℤ) - uncompressedRank t|)
    (by
      show |((uncompressedRank p : ℕ) : ℤ) - uncompressedRank (mulRep p u.val p)| = 0
      rw [show mulRep p u.val p = p from rep_mul_p hp hb u.val hu3]; simp)]
  simp only [rank_step]
  obtain ⟨hc1, hc2⟩ := unitMult_ne hp hm hb u h1 h2
  exact abstract_dist hp hb (rankPerm p u.val) (fun i hi => (rankPerm_spec hp hm hb u hi).1)
    (rankPerm_inj hp hm hb u) (unitMult p u.val) hc1 hc2
    (fun i hi => rankPerm_Ysg hp hm hb u hi)

/-! ## Crossings of the deleted point -/

/-- The overlap of `{1, ..., k}` with its preimage under multiplication by `c`, `k = p / 3`. -/
def overlapCount (p : ℕ) (c : ZMod p) : ℕ :=
  ((Finset.range p).filter
    (fun j => 1 ≤ j ∧ j ≤ p / 3 ∧ 1 ≤ (c * (j : ZMod p)).val ∧ (c * (j : ZMod p)).val ≤ p / 3)).card

/-- Indicator of the overlap condition. -/
def ovInd (p : ℕ) (c : ZMod p) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ p / 3 ∧ 1 ≤ (c * (j : ZMod p)).val ∧ (c * (j : ZMod p)).val ≤ p / 3 then 1 else 0

/-- Explicit value of `-y/3 mod p` for the signed lift `y` of rank `i`. -/
def zval (p i : ℕ) : ℕ :=
  if i % 2 = 0 then 2 * (p / 3) + 1 - i / 2
  else if p / 3 ≤ i / 2 then i / 2 - p / 3 else i / 2 + 2 * (p / 3) + 2

private theorem zval_spec {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) {i : ℕ}
    (hi : i < p) :
    zval p i < p ∧ (zval p i : ZMod p) * 3 = -((slift (step i) : ℤ) : ZMod p) ∧
      (2 * (p / 3) + 1 < i ↔ 1 ≤ zval p i ∧ zval p i ≤ p / 3) := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have key : 3 * (zval p i : ℤ) + slift (step i) = p * 2 ∨
      3 * (zval p i : ℤ) + slift (step i) = p * (-1) := by
    unfold zval slift step
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold zval; split_ifs <;> omega
  · have hc : ((3 * (zval p i : ℤ) + slift (step i) : ℤ) : ZMod p) = 0 := by
      rcases key with h | h <;> rw [h] <;> push_cast <;> rw [ZMod.natCast_self] <;> ring
    push_cast at hc
    linear_combination hc
  · unfold zval; split_ifs <;> omega

private theorem zval_mul {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p)
    {i : ℕ} (hi : i < p) :
    (zval p (rankPerm p u.val i) : ZMod p) = unitMult p u.val * (zval p i : ZMod p) := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have e1 := (zval_spec hp hm hb (rankPerm_spec hp hm hb u hi).1).2.1
  have e2 := (zval_spec hp hm hb hi).2.1
  have e3 := rankPerm_mul hp hm hb u hi
  have : Fact p.Prime := ⟨hp⟩
  apply mul_right_cancel₀ h3
  rw [e1, e3, mul_assoc, e2]
  ring

private theorem zval_inj {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    ∀ i < p, ∀ j < p, zval p i = zval p j → i = j := by
  intro i hi j hj h
  apply Ysg_inj hp hb hi hj
  have e1 := (zval_spec hp hm hb hi).2.1
  have e2 := (zval_spec hp hm hb hj).2.1
  rw [h] at e1
  have hs : ((slift (step i) : ℤ) : ZMod p) = ((slift (step j) : ℤ) : ZMod p) := by
    linear_combination e1 - e2
  have f1 := Ysg_rank (step i) (step_mod i)
  have f2 := Ysg_rank (step j) (step_mod j)
  rw [rank_step] at f1 f2
  rw [f1, f2]
  push_cast
  rw [hs]

/-- Crossings equal twice the deficit of the overlap. -/
theorem deletionCrossings_eq {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) (u : U p) :
    deletionCrossings hp hb u = 2 * ((p / 3 : ℕ) : ℤ) - 2 * overlapCount p (unitMult p u.val) := by
  have hu3 := (representative_spec hp u).2.2.1
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  unfold deletionCrossings
  rw [sum_U_eq_range hp hm hb u (fun s t => if (p < s ↔ p < t) then 0 else 1)
    (by
      show (if (p < p ↔ p < mulRep p u.val p) then (0 : ℤ) else 1) = 0
      rw [show mulRep p u.val p = p from rep_mul_p hp hb u.val hu3]; simp)]
  have hstep (i : ℕ) : p < step i ↔ 2 * (p / 3) + 1 < i := by
    unfold step; omega
  have hpt (i : ℕ) : (if (p < step i ↔ p < step (rankPerm p u.val i)) then (0 : ℤ) else 1) =
      (if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0) +
      (if 2 * (p / 3) + 1 < rankPerm p u.val i then (1 : ℤ) else 0) -
      2 * ((if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0) *
        (if 2 * (p / 3) + 1 < rankPerm p u.val i then (1 : ℤ) else 0)) := by
    by_cases h1 : 2 * (p / 3) + 1 < i <;> by_cases h2 : 2 * (p / 3) + 1 < rankPerm p u.val i <;>
      simp [hstep, h1, h2]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_reindex (rankPerm p u.val) (fun i hi => (rankPerm_spec hp hm hb u hi).1)
    (rankPerm_inj hp hm hb u) (fun i => if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0)]
  have hA : ∑ i ∈ Finset.range p, (if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0) =
      ((p / 3 : ℕ) : ℤ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range p).filter (fun i => 2 * (p / 3) + 1 < i) =
        Finset.Ioo (2 * (p / 3) + 1) p := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [this, Nat.card_Ioo]
    congr 1
    omega
  have hAB : ∑ i ∈ Finset.range p, (if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0) *
        (if 2 * (p / 3) + 1 < rankPerm p u.val i then (1 : ℤ) else 0) =
      (overlapCount p (unitMult p u.val) : ℤ) := by
    have h1 : ∑ i ∈ Finset.range p, (if 2 * (p / 3) + 1 < i then (1 : ℤ) else 0) *
          (if 2 * (p / 3) + 1 < rankPerm p u.val i then (1 : ℤ) else 0) =
        ∑ i ∈ Finset.range p, ovInd p (unitMult p u.val) (zval p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hs := rankPerm_spec hp hm hb u hi'
      have z1 := (zval_spec hp hm hb hi').2.2
      have z2 := (zval_spec hp hm hb hs.1).2.2
      have hz := zval_mul hp hm hb u hi'
      have hv : (unitMult p u.val * (zval p i : ZMod p)).val = zval p (rankPerm p u.val i) := by
        have : NeZero p := ⟨by omega⟩
        rw [← hz, ZMod.val_natCast_of_lt (zval_spec hp hm hb hs.1).1]
      simp only [ovInd, hv]
      by_cases c1 : 2 * (p / 3) + 1 < i <;> by_cases c2 : 2 * (p / 3) + 1 < rankPerm p u.val i <;>
        simp only [c1, c2, if_true, if_false] <;> simp_all
    rw [h1, sum_reindex (zval p) (fun i hi => (zval_spec hp hm hb hi).1) (zval_inj hp hm hb)]
    simp only [overlapCount, ovInd, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  rw [hA, hAB]
  ring

/-- **Crossing bound from the overlap bound.** -/
theorem foldUnits3p_crossings_ge_of_overlap {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2)
    (hb : 5 ≤ p) (u : U p)
    (hov : 2 * overlapCount p (unitMult p u.val) ≤ p / 3 - 1) :
    (p : ℤ) + 1 ≤ 3 * deletionCrossings hp hb u := by
  rw [deletionCrossings_eq hp hm hb u]
  have : 1 ≤ p / 3 := by omega
  have h' : (2 * overlapCount p (unitMult p u.val) : ℤ) ≤ ((p / 3 - 1 : ℕ) : ℤ) := by
    exact_mod_cast hov
  push_cast [Nat.cast_sub this] at h'
  omega



section OverlapBound
open Finset

private theorem chain_bound (s : Finset ℕ) (n : ℕ)
    (hs : ∀ x ∈ s, x < n) (hd : ∀ x ∈ s, x + 1 ∉ s) :
    s.card ≤ (n + 1) / 2 := by
  have h := card_le_card_of_injOn (fun x : ℕ => x / 2)
    (t := range ((n + 1) / 2)) (s := s)
    (by intro x hx; simp only [mem_coe, mem_range]; have := hs x hx; omega)
    (by
      intro x hx y hy h
      change x / 2 = y / 2 at h
      rcases (show x = y ∨ x + 1 = y ∨ y + 1 = x by omega) with e | e | e
      · exact e
      · exact False.elim (hd x hx (e ▸ hy))
      · exact False.elim (hd y hy (e ▸ hx)))
  simpa using h

/-- A maximum subset of an odd-length chain with no adjacent elements contains every even index. -/
private theorem chain_even_mem (s : Finset ℕ) (q : ℕ)
    (hs : ∀ x ∈ s, x < 2 * q + 1) (hd : ∀ x ∈ s, x + 1 ∉ s)
    (hc : q + 1 ≤ s.card) (j : ℕ) (hj : j ≤ q) : 2 * j ∈ s := by
  by_contra hm
  let l := s.filter (· < 2 * j)
  let r := s.filter (fun x => ¬ x < 2 * j)
  have hl : l.card ≤ j := by
    have := chain_bound l (2*j) (fun x hx => (mem_filter.mp hx).2)
      (fun x hx hy => hd x (mem_filter.mp hx).1 (mem_filter.mp hy).1)
    omega
  have hr : r.card ≤ q-j := by
    let t := r.image (· - (2*j+1))
    have he : t.card = r.card := by
      apply card_image_of_injOn
      intro x hx y hy h
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change x - (2*j+1) = y - (2*j+1) at h
      have hne : ∀ z ∈ r, z ≠ 2*j := fun z hz e => hm (e ▸ (mem_filter.mp hz).1)
      have := hne x hx
      have := hne y hy
      omega
    have hmem : ∀ x ∈ t, x + (2*j+1) ∈ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hb := (mem_filter.mp hy).2
      have hn : y ≠ 2*j := fun e => hm (e ▸ (mem_filter.mp hy).1)
      convert (mem_filter.mp hy).1 using 1; omega
    have hh := chain_bound t (2*(q-j))
      (by intro x hx; have := hs _ (hmem x hx); omega)
      (by intro x hx hy; have := hd _ (hmem x hx); have h := hmem _ hy; apply this; convert h using 1; omega)
    omega
  have he : l.card + r.card = s.card := card_filter_add_card_filter_not _
  omega

/-- Count multiples of a fixed step in an interval by indexing from the first hit. -/
private theorem nat_interval_count (s : Finset ℕ) (b L U : ℕ) (hb : 0 < b)
    (hs : ∀ x ∈ s, L ≤ b*x ∧ b*x ≤ U) :
    s.card ≤ (U-L)/b+1 := by
  by_cases h : s.Nonempty
  · let x := s.min' h
    have hx : x ∈ s := min'_mem s h
    apply (card_le_card_of_injOn (fun y : ℕ => y-x) (t := range ((U-L)/b+1)) ?_ ?_).trans_eq
      (card_range _)
    · intro y hy
      have hxy : x ≤ y := min'_le s y hy
      have hh := Nat.mul_sub_left_distrib b y x
      have hh' : b*y-b*x ≤ U-L := by have := hs y hy; have := hs x hx; omega
      simp only [mem_coe, mem_range]
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb, mul_comm, hh]
      exact hh'
    · intro y hy z hz h'
      have := min'_le s y hy
      have := min'_le s z hz
      change y-x = z-x at h'
      omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem nat_fiber_count (s : Finset ℕ) (f : ℕ → ℕ) (M A B : ℕ)
    (hm : ∀ x ∈ s, f x ≤ M)
    (h0 : (s.filter (fun x => f x = 0)).card ≤ A)
    (hh : ∀ m, 0 < m → m ≤ M → (s.filter (fun x => f x = m)).card ≤ B) :
    s.card ≤ A + M*B := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := range (M+1)) (by
    intro x hx; exact mem_range.mpr (Nat.lt_succ_of_le (hm x hx)))]
  rw [sum_range_succ']
  calc
    _ ≤ (∑ _i ∈ range M, B) + A := add_le_add (sum_le_sum fun i hi =>
      hh (i+1) (by omega) (by have := mem_range.mp hi; omega)) h0
    _ = _ := by simp [add_comm]


/-- Index a subset of an arithmetic progression by consecutive natural numbers. -/
private theorem chain_image (s : Finset ℕ) (d c n : ℕ) (hd : 0 < d)
    (hs : ∀ x ∈ s, c ≤ x ∧ x % d = c % d ∧ (x-c)/d < n)
    (hgap : ∀ x ∈ s, x+d ∉ s) :
    ∃ t : Finset ℕ, t.card = s.card ∧ (∀ j, j ∈ t ↔ d*j+c ∈ s) ∧
      (∀ j ∈ t, j < n) ∧ (∀ j ∈ t, j+1 ∉ t) := by
  have hre (x : ℕ) (hx : x ∈ s) : d*((x-c)/d)+c = x := by
    have h := hs x hx
    have hdiv := Nat.mod_add_div x d
    have hdiv' := Nat.mod_add_div c d
    have he : x = d*(x/d-c/d)+c := by
      have hh : c/d ≤ x/d := Nat.div_le_div_right h.1
      rw [Nat.mul_sub_left_distrib]
      omega
    conv_rhs => rw [he]
    have hsub : x-c = d*(x/d-c/d) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ hd]
  let t := s.image (fun x => (x-c)/d)
  have he (j : ℕ) : j ∈ t ↔ d*j+c ∈ s := by
    simp only [t, mem_image]
    constructor
    · rintro ⟨x, hx, h⟩
      rw [← h, hre x hx]
      exact hx
    · intro h
      exact ⟨_, h, by simp [Nat.mul_div_cancel_left _ hd]⟩
  refine ⟨t, card_image_of_injOn ?_, he, ?_, ?_⟩
  · intro x hx y hy h
    change (x-c)/d = (y-c)/d at h
    rw [← hre x hx, ← hre y hy, h]
  · intro j hj
    have h := (hs _ ((he _).mp hj)).2.2
    simpa [Nat.mul_div_cancel_left _ hd] using h
  · intro j hj hj'
    apply hgap _ ((he _).mp hj)
    have h := (he _).mp hj'
    rwa [Nat.mul_succ, add_right_comm] at h

/-- Two hits constrain the modular step to a difference of two values in the interval. -/
private theorem signed_step {p k : ℕ} [NeZero p] (hp : p = 3*k+2)
    (a : ZMod p) (x d : ℕ)
    (hx : 1 ≤ (a*(x : ZMod p)).val ∧ (a*(x : ZMod p)).val ≤ k)
    (hy : 1 ≤ (a*((x+d : ℕ) : ZMod p)).val ∧ (a*((x+d : ℕ) : ZMod p)).val ≤ k) :
    (a*(d : ZMod p)).val ≤ k-1 ∨ p-k+1 ≤ (a*(d : ZMod p)).val := by
  have hlt := ZMod.val_lt (a*(d : ZMod p))
  rw [Nat.cast_add, mul_add, ZMod.val_add] at hy
  generalize (a*(x : ZMod p)).val = v at hx hy
  generalize (a*(d : ZMod p)).val = w at hlt hy ⊢
  by_cases h : v+w < p
  · rw [Nat.mod_eq_of_lt h] at hy
    omega
  · have h' : v+w-p < p := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h'] at hy
    omega

/-- A small positive step cannot wrap while all intermediate points stay in the interval. -/
private theorem pos_step {p k : ℕ} [NeZero p] (hp : p = 3*k+2)
    (a : ZMod p) (c d r q : ℕ) (hr : r ≤ k)
    (hv : (a*(d : ZMod p)).val = r)
    (hh : ∀ j ≤ q, (a*((d*j+c : ℕ) : ZMod p)).val ≤ k) :
    (a*(c : ZMod p)).val + q*r ≤ k := by
  have hrec (j : ℕ) (hj : j ≤ q) :
      (a*((d*j+c : ℕ) : ZMod p)).val = (a*(c : ZMod p)).val + j*r := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show d*(j+1)+c = (d*j+c)+d by ring, Nat.cast_add, mul_add,
        ZMod.val_add, hv, Nat.mod_eq_of_lt (by have := hh j (by omega); omega),
        ih (by omega)]
      ring
  rw [← hrec q le_rfl]
  exact hh q le_rfl

/-- Large steps forbid pairs at distance two. Count the two parity chains separately. -/
private theorem big_overlap {p k b : ℕ} [NeZero p] (hp : p = 3*k+2)
    (hk : k % 2 = 1) (hb : b ≤ k-1) (hbig : k < 2*b)
    (a : ZMod p) (ha : a = (b : ZMod p) ∨ a = -(b : ZMod p))
    (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ k ∧
      1 ≤ (a*(x : ZMod p)).val ∧ (a*(x : ZMod p)).val ≤ k) :
    2*s.card ≤ k-1 := by
  have val_pos (x : ℕ) : ((b : ZMod p)*(x : ZMod p)).val = b*x%p := by
    rw [← Nat.cast_mul, ZMod.val_natCast]
  have val_neg (x : ℕ) (hx : 0 < b*x) (hx' : b*x < p) :
      ((-(b : ZMod p))*(x : ZMod p)).val = p-b*x := by
    rw [neg_mul, ← Nat.cast_mul, ← show ((p-b*x : ℕ) : ZMod p) = -(↑(b*x) : ZMod p) by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub],
      ZMod.val_natCast_of_lt (by omega)]
  have htwo : k < (a*(2 : ℕ)).val ∧ (a*(2 : ℕ)).val < p-k+1 := by
    rcases ha with h | h
    · rw [h, val_pos, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h, val_neg _ (by omega) (by omega)]; omega
  have h2 : 2 ∉ s := fun h => (Nat.not_lt_of_ge (hs 2 h).2.2.2) htwo.1
  have hgap : ∀ x ∈ s, x+2 ∉ s := by
    intro x hx hy
    obtain h | h := signed_step hp a x 2 (hs x hx).2.2 (hs _ hy).2.2
    · exact (by omega : False)
    · exact (not_lt_of_ge h) htwo.2
  let o := s.filter (fun x => x % 2 = 1)
  let e := s.filter (fun x => ¬ x % 2 = 1)
  have hsplit : o.card + e.card = s.card := card_filter_add_card_filter_not _
  have he : ∀ x ∈ e, 4 ≤ x := by
    intro x hx
    obtain ⟨h, hx'⟩ := mem_filter.mp hx
    have := (hs x h).1
    have hn : x ≠ 2 := fun eq => h2 (eq ▸ h)
    omega
  obtain ⟨E, hE, hEm, hEb, hEg⟩ := chain_image e 2 4 ((k-1)/2-1) (by decide)
    (by intro x hx; have := he x hx; obtain ⟨h, h'⟩ := mem_filter.mp hx
        have := (hs x h).2.1; omega)
    (fun x hx hy => hgap x (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have hEc := chain_bound E _ hEb hEg
  by_cases h1 : 1 ∈ s
  · have hap : a = (b : ZMod p) := by
      rcases ha with h | h
      · exact h
      · have hh := (hs 1 h1).2.2.2
        rw [h, val_neg _ (by omega) (by omega)] at hh
        omega
    obtain ⟨O, hO, hOm, hOb, hOg⟩ := chain_image o 2 1 ((k+1)/2) (by decide)
      (by intro x hx; obtain ⟨h, h'⟩ := mem_filter.mp hx; have := hs x h; omega)
      (fun x hx hy => hgap x (mem_filter.mp hx).1 (mem_filter.mp hy).1)
    have hOc := chain_bound O _ hOb hOg
    by_contra hc
    let q := k/4
    have hk' : k = 4*q+1 := by dsimp [q]; omega
    have hq : 1 ≤ q := by omega
    have hmO (j : ℕ) (hj : j ≤ q) : 4*j+1 ∈ s := by
      have hh := (hOm _).mp (chain_even_mem O q (by intro x hx; have := hOb x hx; omega)
        hOg (by omega) j hj)
      exact (mem_filter.mp (by convert hh using 1; omega : 4*j+1 ∈ o)).1
    have hmE : 4 ∈ s := by
      have hh := (hEm _).mp (chain_even_mem E (q-1) (by intro x hx; have := hEb x hx; omega)
        hEg (by omega) 0 (by omega))
      exact (mem_filter.mp (by simpa using hh : 4 ∈ e)).1
    let r := 4*b-p
    have h4 : (a*(4 : ℕ)).val = r := by
      have hh := (hs 4 hmE).2.2
      rw [hap, val_pos] at hh
      have ht : p ≤ b*4 := by
        by_contra! ht
        rw [Nat.mod_eq_of_lt ht] at hh
        omega
      rw [hap, val_pos, Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (by omega)]
      dsimp [r]
      omega
    have hr : 1 ≤ r ∧ r ≤ k := by
      have := (hs 4 hmE).2.2
      rwa [h4] at this
    have hbr : 4*b = p+r := by dsimp [r] at *; omega
    have hv := pos_step hp a 1 4 r q hr.2 h4 (fun j hj => (hs _ (hmO j hj)).2.2.2)
    rw [hap, val_pos, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hv
    have hqr : q ≤ q*r := Nat.le_mul_of_pos_right _ hr.1
    omega
  · obtain ⟨O, hO, _, hOb, hOg⟩ := chain_image o 2 3 ((k-1)/2) (by decide)
      (by intro x hx; obtain ⟨h, h'⟩ := mem_filter.mp hx; have := hs x h
          have hn : x ≠ 1 := fun eq => h1 (eq ▸ h); omega)
      (fun x hx hy => hgap x (mem_filter.mp hx).1 (mem_filter.mp hy).1)
    have hOc := chain_bound O _ hOb hOg
    omega


/-- For smaller steps, count hits by the quotient of the integer product upon division by `p`. -/
private theorem medium_overlap {p k b : ℕ} [NeZero p] (hp : p = 3*k+2)
    (hprime : p.Prime) (hk : k % 2 = 1) (hb : 2 ≤ b) (hsmall : 2*b ≤ k)
    (a : ZMod p) (ha : a = (b : ZMod p) ∨ a = -(b : ZMod p))
    (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ k ∧
      1 ≤ (a*(x : ZMod p)).val ∧ (a*(x : ZMod p)).val ≤ k) :
    2*s.card ≤ k-1 := by
  let t := k/b
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 hsmall
  have htb : t*b ≤ k := Nat.div_mul_le_self _ _
  have hkt : k < (t+1)*b := (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
  have hb0 : 0 < b := by omega
  have hp0 : 0 < p := by omega
  have val_pos (x : ℕ) : ((b : ZMod p)*(x : ZMod p)).val = b*x%p := by
    rw [← Nat.cast_mul, ZMod.val_natCast]
  have h65 : k ≠ 21 := by
    intro h
    have hp' : p = 65 := by omega
    exact (by decide : ¬ Nat.Prime 65) (hp' ▸ hprime)
  rcases ha with ha | ha
  · let f (x : ℕ) := b*x/p
    let M := b*k/p
    have hM : 3*M ≤ b-1 := by
      have h := Nat.div_mul_le_self (b*k) p
      change M*p ≤ b*k at h
      by_contra! hn
      have hh := Nat.mul_le_mul_right k (show b ≤ 3*M by omega)
      have hpos : 0 < M := by omega
      nlinarith
    have hf : ∀ x ∈ s, f x ≤ M := by
      intro x hx
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (hs x hx).2.1)
    have hpos (x : ℕ) (hx : x ∈ s) :
        f x*p+1 ≤ b*x ∧ b*x ≤ f x*p+k := by
      have h := (hs x hx).2.2
      rw [ha, val_pos] at h
      have he := Nat.mod_add_div (b*x) p
      change b*x%p + p*f x = b*x at he
      rw [mul_comm p] at he
      omega
    have h0 : (s.filter (fun x => f x = 0)).card ≤ t := by
      have hsub : s.filter (fun x => f x = 0) ⊆ Icc 1 t := by
        intro x hx
        obtain ⟨hm, hz⟩ := mem_filter.mp hx
        have hh := hpos x hm
        simp only [hz, zero_mul, zero_add] at hh
        exact mem_Icc.mpr ⟨(hs x hm).1,
          (Nat.le_div_iff_mul_le hb0).2 (by rw [mul_comm]; exact hh.2)⟩
      simpa using card_le_card hsub
    have hgen (m : ℕ) : (s.filter (fun x => f x = m)).card ≤ t+1 := by
      refine (nat_interval_count _ b (m*p+1) (m*p+k) hb0 ?_).trans ?_
      · intro x hx
        obtain ⟨hm, hz⟩ := mem_filter.mp hx
        simpa only [hz] using hpos x hm
      · have he : m*p+k-(m*p+1) ≤ k := by omega
        exact Nat.add_le_add_right (Nat.div_le_div_right he) 1
    have hcount := nat_fiber_count s f M t (t+1) hf h0 (fun m _ _ => hgen m)
    by_cases h4 : b ≤ 4
    · interval_cases b
      · have hz : M = 0 := by omega
        simp only [hz, zero_mul, add_zero] at hcount
        dsimp [t] at *
        omega
      · have hz : M = 0 := by omega
        simp only [hz, zero_mul, add_zero] at hcount
        dsimp [t] at *
        omega
      · have h1 : M ≤ 1 := by omega
        have hx : (s.filter (fun x => f x = 1)).card ≤ k-p/4 := by
          have hsub : s.filter (fun x => f x = 1) ⊆ Icc (p/4+1) k := by
            intro x hx
            obtain ⟨hm, hz⟩ := mem_filter.mp hx
            have hh := (hpos x hm).1
            rw [hz, one_mul] at hh
            exact mem_Icc.mpr ⟨by omega, (hs x hm).2.1⟩
          simpa using card_le_card hsub
        have hc := nat_fiber_count s f M t (k-p/4) hf h0 (by
          intro m hm hm'
          have he : m = 1 := by omega
          subst m
          exact hx)
        dsimp [t] at *
        rcases (show M = 0 ∨ M = 1 by omega) with he | he
        · simp only [he, zero_mul, add_zero] at hc
          omega
        · simp only [he, one_mul] at hc
          omega
    · by_cases htwo : t = 2
      · rw [htwo] at hcount htb
        have hc : s.card ≤ 2+3*M := by omega
        by_contra! hn
        have hb' : b = 3*M+1 := by omega
        have hk' : k = 2*b+1 := by omega
        have hM0 : 0 < M := by omega
        -- At the boundary the last quotient interval is shorter than two steps.
        have hlast : (s.filter (fun x => f x = M)).card ≤ 2 := by
          have hh : b*k < M*p+1+2*b := by
            have hh' : b*k = M*p+k-2*M := by
              have hh'' : b*k+2*M = M*p+k := by
                calc
                  b*k+2*M = (3*M+1)*k+2*M := by rw [← hb']
                  _ = M*(3*k+2)+k := by ring
                  _ = M*p+k := by rw [← hp]
              omega
            omega
          refine (nat_interval_count _ b (M*p+1) (b*k) hb0 ?_).trans ?_
          · intro x hx
            obtain ⟨hm, hz⟩ := mem_filter.mp hx
            exact ⟨hz ▸ (hpos x hm).1, Nat.mul_le_mul_left _ (hs x hm).2.1⟩
          · have hlt : b*k-(M*p+1) < 2*b := by omega
            have := (Nat.div_lt_iff_lt_mul hb0).2 hlt
            omega
        have hsplit := card_eq_sum_card_fiberwise (f := f) (s := s) (t := range (M+1))
          (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hf x hx)))
        rw [sum_range_succ] at hsplit
        have hpre : (∑ m ∈ range M, (s.filter (fun x => f x = m)).card) ≤ 2+(M-1)*3 := by
          obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
          rw [hN, sum_range_succ']
          have hs' : (∑ i ∈ range N, (s.filter (fun x => f x = i+1)).card) ≤ ∑ _i ∈ range N, 3 :=
            sum_le_sum fun i _ => by simpa only [htwo] using hgen (i+1)
          simp only [sum_const, card_range, smul_eq_mul] at hs'
          have : (s.filter (fun x => f x = 0)).card ≤ 2 := htwo ▸ h0
          omega
        omega
      · have ht3 : 3 ≤ t := by omega
        by_cases h10 : 10 ≤ b
        · have hh := Nat.mul_le_mul_right (t+1) (show 3*M+1 ≤ b by omega)
          have hh' : 10*t+3*b ≤ b*t+30 := by
            have he := Nat.mul_le_mul_left (b-10) ht3
            rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at he
            have := Nat.mul_le_mul_right t h10
            have := Nat.mul_le_mul_right 3 h10
            omega
          have hn : 2*(t+M*(t+1)) ≤ k := by nlinarith
          omega
        · have small (B : ℕ) (hB : M ≤ B) : M*(t+1) ≤ B*(t+1) :=
            Nat.mul_le_mul_right (t+1) hB
          interval_cases b
          · have := small 1 (by omega)
            omega
          · have := small 1 (by omega)
            omega
          · have := small 2 (by omega)
            omega
          · have := small 2 (by omega)
            omega
          · have := small 2 (by omega)
            omega
  · let f (x : ℕ) := b*x/p+1
    let M := (b*k+k)/p
    have hM : 3*M ≤ b := by
      have h := Nat.div_mul_le_self (b*k+k) p
      change M*p ≤ b*k+k at h
      by_contra! hn
      have hh := Nat.mul_le_mul_right k (show b+1 ≤ 3*M by omega)
      have hpos : 0 < M := by omega
      nlinarith
    have hneg (x : ℕ) (hx : x ∈ s) : b*x+1 ≤ f x*p ∧ f x*p ≤ b*x+k := by
      let r := b*x%p
      have hr : r < p := Nat.mod_lt _ hp0
      have he := Nat.mod_add_div (b*x) p
      change r + p*(b*x/p) = b*x at he
      have hv : ((b : ZMod p)*(x : ZMod p)).val = r := val_pos x
      have h := (hs x hx).2.2
      rw [ha, neg_mul] at h
      have hn : (b : ZMod p)*(x : ZMod p) ≠ 0 := by
        intro hz
        simp [hz] at h
      let : NeZero ((b : ZMod p)*(x : ZMod p)) := ⟨hn⟩
      rw [ZMod.val_neg_of_ne_zero, hv] at h
      dsimp [f]
      rw [Nat.add_mul, one_mul, mul_comm (b*x/p) p]
      omega
    have hf : ∀ x ∈ s, f x ≤ M := by
      intro x hx
      apply (Nat.le_div_iff_mul_le hp0).2
      exact (hneg x hx).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hs x hx).2.1) _)
    have hl (m : ℕ) (hm : 0 < m) :
        (s.filter (fun x => f x = m)).card ≤ t+1 := by
      refine (nat_interval_count _ b (m*p-k) (m*p-1) hb0 ?_).trans ?_
      · intro x hx
        obtain ⟨hh, hz⟩ := mem_filter.mp hx
        have h := hneg x hh
        rw [hz] at h
        omega
      · have hmp := Nat.le_mul_of_pos_left p hm
        exact Nat.add_le_add_right (Nat.div_le_div_right (by omega : m*p-1-(m*p-k) ≤ k)) _
    have hz : (s.filter (fun x => f x = 0)).card ≤ 0 := by simp [f]
    have hc := nat_fiber_count s f M 0 (t+1) hf hz (fun m hm _ => hl m hm)
    have hh := Nat.mul_le_mul_right (t+1) hM
    have hh' := Nat.mul_le_mul_left b (show 2*(t+1) ≤ 3*t by omega)
    have hn : 2*(M*(t+1)) ≤ k := by nlinarith
    omega


/-- A nonzero, nonidentity dilation hits at most half the interval rounded down. -/
theorem overlapCount_bound {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (a : ZMod p) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    2 * overlapCount p a ≤ p / 3 - 1 := by
  let : NeZero p := ⟨by omega⟩
  let k := p/3
  have hp' : p = 3*k+2 := by dsimp [k]; omega
  have hk : k % 2 = 1 := by
    have hh := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hh
    omega
  let s := (range p).filter (fun j => 1 ≤ j ∧ j ≤ k ∧
    1 ≤ (a*(j : ZMod p)).val ∧ (a*(j : ZMod p)).val ≤ k)
  change 2*s.card ≤ k-1
  have hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ k ∧
    1 ≤ (a*(x : ZMod p)).val ∧ (a*(x : ZMod p)).val ≤ k :=
    fun _ hx => (mem_filter.mp hx).2
  have hne (x : ℕ) (hx : x ∈ s) : a ≠ -1 := by
    intro he
    have hh := hs x hx
    have hcast : ((p-x : ℕ) : ZMod p) = -(x : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hy := hh.2.2.2
    rw [he, neg_mul, one_mul, ← hcast, ZMod.val_natCast_of_lt (by omega)] at hy
    omega
  by_cases hgap : ∀ x ∈ s, x+1 ∉ s
  · by_contra! hc
    let q := (k-1)/2
    obtain ⟨T, hT, hTm, hTb, hTg⟩ := chain_image s 1 1 k (by decide)
      (by intro x hx; have := hs x hx; omega) hgap
    have hodd (j : ℕ) (hj : j ≤ q) : 2*j+1 ∈ s := by
      have hh := (hTm _).mp (chain_even_mem T q (by intro x hx; have := hTb x hx; omega)
        hTg (by omega) j hj)
      simpa using hh
    let b := a.val
    have ha : (b : ZMod p) = a := ZMod.natCast_zmod_val a
    have h1 := (hs 1 (hodd 0 (by omega))).2.2
    simp only [Nat.cast_one, mul_one] at h1
    change 1 ≤ b ∧ b ≤ k at h1
    have hb2 : 2 ≤ b := by
      by_contra! hh
      have he : b = 1 := by omega
      rw [he, Nat.cast_one] at ha
      exact ha1 ha.symm
    have hq : 1 ≤ q := by omega
    have htwo : (a*(2 : ℕ)).val = 2*b := by
      rw [← ha, ← Nat.cast_mul, ZMod.val_natCast_of_lt (by omega)]
      omega
    have hstep := signed_step hp' a 1 2 (hs 1 (hodd 0 (by omega))).2.2
      (hs 3 (hodd 1 hq)).2.2
    rw [htwo] at hstep
    have hv := pos_step hp' a 1 2 (2*b) q (by omega) htwo
      (fun j hj => (hs _ (hodd j hj)).2.2.2)
    simp only [Nat.cast_one, mul_one] at hv
    change b + q*(2*b) ≤ k at hv
    have := Nat.mul_le_mul_left q (show 4 ≤ 2*b by omega)
    omega
  · push Not at hgap
    obtain ⟨x, hx, hy⟩ := hgap
    have hstep := signed_step hp' a x 1 (hs x hx).2.2 (hs _ hy).2.2
    simp only [Nat.cast_one, mul_one] at hstep
    have hlt := ZMod.val_lt a
    have hval := ZMod.natCast_zmod_val a
    have hcast : (((p-a.val : ℕ) : ZMod p)) = -a := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, hval]
    have hex : ∃ b : ℕ, 2 ≤ b ∧ b ≤ k-1 ∧
        (a = (b : ZMod p) ∨ a = -(b : ZMod p)) := by
      rcases hstep with h | h
      · have h0 : a.val ≠ 0 := by intro hh; apply ha0; simpa [hh] using hval.symm
        have h1 : a.val ≠ 1 := by intro hh; apply ha1; simpa [hh] using hval.symm
        exact ⟨a.val, by omega, h, Or.inl hval.symm⟩
      · have h' : a = -((p-a.val : ℕ) : ZMod p) := by rw [hcast, neg_neg]
        have hh : p-a.val ≠ 1 := by
          intro he
          apply hne x hx
          simpa only [he, Nat.cast_one] using h'
        exact ⟨p-a.val, by omega, by omega, Or.inr h'⟩
    obtain ⟨b, hb', hbk, ha⟩ := hex
    by_cases h : 2*b ≤ k
    · exact medium_overlap hp' hp hk hb' h a ha s hs
    · exact big_overlap hp' hk hbk (by omega) a ha s hs

end OverlapBound

/-- Deleting the point contributes at least `(p + 1) / 3` directed crossings. -/
theorem foldUnits3p_crossings_ge {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (u : U p) (h1 : u.val ≠ 1) (h2 : u ≠ involution hp hm hb) :
    (p : ℤ) + 1 ≤ 3 * deletionCrossings hp hb u := by
  apply foldUnits3p_crossings_ge_of_overlap hp hm hb u
  by_cases hzero : unitMult p u.val = 0
  · simp [hzero, overlapCount]
  · exact overlapCount_bound hp hm hb _ hzero (unitMult_ne hp hm hb u h1 h2).1

/-- Every nonidentity, non-involution ratio is below the row-distance threshold. -/
theorem foldUnits3p_non_inv_le {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p)
    (u : U p) (h1 : u.val ≠ 1) (h2 : u ≠ involution hp hm hb) :
    3 * shiftDist hp hm hb u ≤ ((p : ℤ) - 1) * p - 2 :=
  foldUnits3p_non_inv_le_of_uncompressed hp hm hb u
    (foldUnits3p_uncompressed_eq hp hm hb u h1 h2)
    (foldUnits3p_crossings_ge hp hm hb u h1 h2)

/-- The exact imbalance of the folded-unit Latin square. -/
theorem foldUnits3p_imbalance_eq {p : ℕ}
    (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    imbalance (square hp hm hb) =
      (((p : ℚ) - 1) * (((p : ℚ) - 2)^2 + 3)) / 9 := by
  classical
  let n := p - 1
  have hn : (n : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ p)
  have hnq : (n : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega : 1 ≤ p)
  let e := (rank hp hm hb).toEquiv
  let i := involution hp hm hb
  let o := identity hp hb
  let C := ((p : ℤ) - 2)^2 + 3
  let A := ((p : ℤ) - 1) * p
  let f (u : U p) : ℤ := 3 * shiftDist hp hm hb u - A
  let d (u : U p) : ℤ := if u = o then 0 else f u
  have hco : i ≠ o := by
    intro h
    have hv := congrArg Subtype.val h
    change p - 1 = 1 at hv
    omega
  have hzero : shiftDist hp hm hb o = 0 := by
    unfold shiftDist
    simp [o, foldedMul_identity]
  have hsum : 3 * ∑ u : U p, shiftDist hp hm hb u = (n : ℤ)^3 - n := by
    unfold shiftDist
    rw [Finset.sum_comm]
    have hperm (s : U p) :
        (∑ u : U p, |(e s : ℤ) - (e (foldedMul hp hb u s) : ℤ)|) =
        ∑ j : Fin n, |(e s : ℤ) - (j : ℤ)| :=
      Equiv.sum_comp ((multiplier hp hb s).trans e) (fun j : Fin n => |(e s : ℤ) - (j : ℤ)|)
    change 3 * (∑ s : U p, ∑ u : U p, |(e s : ℤ) -
      (e (foldedMul hp hb u s) : ℤ)|) = _
    simp_rw [hperm]
    rw [Equiv.sum_comp e (fun a : Fin n => ∑ j : Fin n, |(a : ℤ) - (j : ℤ)|)]
    have hd := double_sum n
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, |(i : ℤ) - j|)] at hd
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
    exact hd
  have hdsum : ∑ u : U p, d u = 0 := by
    have hpoint (u : U p) : d u = f u + (if u = o then A else 0) := by
      by_cases hu : u = o
      · subst u
        simp [d, f, hzero]
      · simp [d, hu]
    simp_rw [hpoint, Finset.sum_add_distrib]
    unfold f
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, representatives_card hp hm hb,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (n : ℤ)^3 - n - (n : ℤ) * A + A = 0
    rw [hn]
    unfold A
    ring
  have hpos : 3 * d i = C := by
    dsimp only [d]
    rw [if_neg hco]
    have h := foldUnits3p_involution_dist hp hm hb
    dsimp only [f, A, C, i]
    linarith
  have hneg (u : U p) (hu : u ≠ i) : d u ≤ 0 := by
    by_cases he : u = o
    · simp [d, he]
    · have hv : u.val ≠ 1 := fun h => he (Subtype.ext h)
      simpa only [d, if_neg he, f, sub_nonpos] using (foldUnits3p_non_inv_le hp hm hb u hv hu).trans (sub_le_self _ (by decide))
  have hdabs : 3 * ∑ u : U p, |d u| = 2 * C := by
    have hpt (u : U p) : 3 * |d u| = (if u = i then 2 * C else 0) - 3 * d u := by
      by_cases he : u = i
      · subst u
        have hc : 0 ≤ C := by dsimp [C]; positivity
        rw [if_pos rfl, abs_of_nonneg (by omega)]
        omega
      · rw [if_neg he, abs_of_nonpos (hneg u he)]
        ring
    rw [Finset.mul_sum]
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hdsum]
    simp
  let x (r t : Fin n) : ℤ := if r = t then 0 else 3 * rowDist (square hp hm hb) r t - A
  have hxrow (r : Fin n) : ∑ t : Fin n, |x r t| = ∑ u : U p, |d u| := by
    let a := e.symm r
    let q := (multiplier hp hb a).trans e
    have hq : q o = r := by
      change e (foldedMul hp hb o a) = r
      rw [show foldedMul hp hb o a = a from foldedMul_identity hp hb a]
      exact e.apply_symm_apply r
    rw [← Equiv.sum_comp q]
    apply Finset.sum_congr rfl
    intro u _
    have hdist : rowDist (square hp hm hb) r (q u) = shiftDist hp hm hb u := by
      have h := rowDist_ratio hp hm hb a u
      change rowDist (square hp hm hb) (e a) (q u) = _ at h
      rwa [show e a = r from e.apply_symm_apply r] at h
    have he : r = q u ↔ u = o := by
      rw [← hq, q.injective.eq_iff, eq_comm]
    simp only [x, d, f, he, hdist]
  have hsymm (r t : Fin n) : |x r t| = |x t r| := by
    simp only [x, eq_comm (a := r), rowDist_symm (square hp hm hb) r t]
  have htotal := symm_split (fun r t => |x r t|) hsymm
  simp only [hxrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    x, if_true, abs_zero, mul_zero, add_zero] at htotal
  let raw : ℤ := ∑ r : Fin n, ∑ t : Fin n,
    if r < t then |3 * rowDist (square hp hm hb) r t - A| else 0
  have hraw : (n : ℤ) * (∑ u : U p, |d u|) = 2 * raw := by
    convert htotal using 1
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : r < t
    · rw [if_pos h, if_pos h, if_neg h.ne]
    · rw [if_neg h, if_neg h]
  have hraw' : 3 * raw = (n : ℤ) * C := by
    have h := congrArg (fun a : ℤ => 3 * a) hraw
    rw [mul_left_comm, hdabs] at h
    linarith
  have hh : (n : ℤ) * (n + 1) = A := by rw [hn]; unfold A; ring
  have hc : imbalance (square hp hm hb) = (1 / 3 : ℚ) * (raw : ℚ) := by
    unfold imbalance
    congr 1
    simp only [raw, Int.cast_sum, apply_ite Int.cast, Int.cast_zero]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    split_ifs
    · rw [← hh]
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one, n]
    · rfl
  rw [hc]
  have hrat : 3 * (raw : ℚ) = (n : ℚ) * (C : ℚ) := by exact_mod_cast hraw'
  push_cast [C, hnq] at hrat
  linarith

/-- The folded-unit Latin square has imbalance strictly below the Kronecker bound. -/
theorem foldUnits3p_imbalance_lt_kronecker {p : ℕ}
    (hp : p.Prime) (hm : p % 3 = 2) (hb : 5 ≤ p) :
    imbalance (square hp hm hb) < (1 / 3 : ℚ) * ((p : ℚ) - 1)^2 * ((p : ℚ) - 3) := by
  rw [foldUnits3p_imbalance_eq hp hm hb]
  have hb' : (5 : ℚ) ≤ p := by exact_mod_cast hb
  have h : ((p : ℚ) - 2)^2 + 3 < 3 * ((p : ℚ) - 1) * ((p : ℚ) - 3) := by
    nlinarith [sq_nonneg ((p : ℚ) - 5)]
  have h' := mul_lt_mul_of_pos_left h (show 0 < (p : ℚ) - 1 by linarith)
  nlinarith


end FoldUnits3p
