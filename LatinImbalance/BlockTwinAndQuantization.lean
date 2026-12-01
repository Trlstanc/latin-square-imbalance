import LatinImbalance.Defs
import Mathlib

/-! # Block twins, coarse quantization, Kronecker products and coset twists -/

namespace BlockTwin
open scoped BigOperators
open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

-- The total-distance calculation follows Track 5.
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


/-- `x(r₁,r₂) = 3 d(r₁,r₂) - n(n+1)`. -/
def xval (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ := 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)

def P (f : Fin n → Fin n → ℤ) : ℤ := ∑ a, ∑ b, if a < b then f a b else 0

theorem P_x_zero (h : IsLatin L) : P (xval L) = 0 ∧ 2 * P (n := n) (fun _ _ => (1 : ℤ)) = n * n - n := by
  have hsymD : ∀ a b, rowDist L a b = rowDist L b a := by
    intro a b; rw [rowDist_eq h, rowDist_eq h]; apply sum_congr rfl; intro s _; rw [abs_sub_comm]
  have hdiag : ∀ a, rowDist L a a = 0 := by intro a; rw [rowDist_eq h]; simp
  have hD := symm_split (fun a b => rowDist L a b) hsymD
  simp only [hdiag, sum_const_zero, add_zero] at hD
  have hT := total h
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hM2 : (2 : ℤ) * P (n := n) (fun _ _ => 1) = n * n - n := by simp only [P]; linarith
  refine ⟨?_, hM2⟩
  have hsumx : P (xval L) = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (n := n) (fun _ _ => 1) := by
    simp only [P, xval, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  rw [hsumx]
  have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
  have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (n := n) (fun _ _ => 1)) = 0 := by
    nlinarith [e1, hM2, hT]
  linarith


-- The product distance calculation follows Track 8.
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
def L2 (r c : Fin 2) : Fin 2 := r + c

theorem isLatin_L2 : IsLatin L2 := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem L2_imbalance_zero : imbalance L2 = 0 := by
  have h : (0 : Fin 2) = 1 + 1 := by decide
  norm_num [imbalance, rowDist, Fin.sum_univ_two, L2]
  rw [if_pos h]
  norm_num


private def ascendingPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun q => q.1 < q.2

private theorem sum_ascending (f : Fin n × Fin n → ℤ) :
    ∑ q ∈ ascendingPairs n, f q = P (fun r t => f (r, t)) := by
  simp only [ascendingPairs, sum_filter, P, Fintype.sum_prod_type]

/-- A uniform deficit on a subset of ascending row pairs bounds imbalance below. -/
theorem imbalance_ge_deficit (h : IsLatin L) (T : Finset (Fin n × Fin n))
    (hT : ∀ q ∈ T, q.1 < q.2) (δ : ℤ)
    (hδ : ∀ q ∈ T, 3 * rowDist L q.1 q.2 ≤ (n : ℤ) * (n + 1) - δ) :
    (2 / 3 : ℚ) * (T.card : ℚ) * (δ : ℚ) ≤ imbalance L := by
  let x (q : Fin n × Fin n) := xval L q.1 q.2
  have hzero : ∑ q ∈ ascendingPairs n, x q = 0 := by
    rw [sum_ascending]
    exact (P_x_zero h).1
  have habs : (∑ q ∈ ascendingPairs n, |x q|) =
      2 * ∑ q ∈ ascendingPairs n, max 0 (-x q) := by
    have hpt (z : ℤ) : |z| = z + 2 * max 0 (-z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, max_eq_left (by omega)]
        ring
      · rw [abs_of_nonpos hz, max_eq_right (by omega)]
        ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hzero, zero_add]
  have hbound : (T.card : ℤ) * δ ≤ ∑ q ∈ ascendingPairs n, max 0 (-x q) := calc
    _ = ∑ _q ∈ T, δ := by simp
    _ ≤ ∑ q ∈ T, max 0 (-x q) := sum_le_sum fun q hq =>
      (by have := hδ q hq; dsimp [x, xval]; omega : δ ≤ -x q) |>.trans (le_max_right _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun q hq => mem_filter.mpr ⟨mem_univ q, hT q hq⟩) (fun _ _ _ => le_max_left _ _)
  have hint : 2 * (T.card : ℤ) * δ ≤ ∑ q ∈ ascendingPairs n, |x q| := by
    rw [habs]
    linarith
  unfold imbalance
  rw [sum_ascending] at hint
  have hh : (2 : ℚ) * T.card * δ ≤ ((P (fun r t => |xval L r t|) : ℤ) : ℚ) := by
    exact_mod_cast hint
  have he : ((P (fun r t => |xval L r t|) : ℤ) : ℚ) =
      ∑ r : Fin n, ∑ t : Fin n, if r < t then (|xval L r t| : ℚ) else 0 := by
    simp only [P, Int.cast_sum, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, Int.cast_abs]
  rw [he] at hh
  simp only [xval, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hh ⊢
  linarith only [hh]

/-- The index of the width-`b` column block containing a symbol. -/
noncomputable def coarse (h : IsLatin L) (b : ℕ) (r s : Fin n) : ℕ :=
  (pos h r s : ℕ) / b

def Twin (h : IsLatin L) (b : ℕ) (r₁ r₂ : Fin n) : Prop :=
  ∀ s, coarse h b r₁ s = coarse h b r₂ s

private theorem abs_error {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (x y : R) :
    |(|x| - |y|)| ≤ |x - y| := by
  apply abs_le.mpr
  constructor
  · have hh := abs_add_le (y - x) x
    rw [sub_add_cancel, abs_sub_comm y x] at hh
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, sub_le_iff_le_add, add_comm]
    exact hh
  · have hh := abs_add_le (x - y) y
    rw [sub_add_cancel] at hh
    exact sub_le_iff_le_add.mpr hh

private theorem block_point_error (x y : ℕ) {b : ℕ} (hb : 0 < b) :
    |(|(x : ℤ) - y| - (b : ℤ) * |((x / b : ℕ) : ℤ) - (y / b : ℕ)|)| ≤ (b : ℤ) - 1 := by
  have hx := congrArg (fun z : ℕ => (z : ℤ)) (Nat.div_add_mod x b)
  have hy := congrArg (fun z : ℕ => (z : ℤ)) (Nat.div_add_mod y b)
  simp only [Nat.cast_add, Nat.cast_mul] at hx hy
  have hrem : |((x % b : ℕ) : ℤ) - (y % b : ℕ)| ≤ (b : ℤ) - 1 := by
    have hx' := Nat.mod_lt x hb
    have hy' := Nat.mod_lt y hb
    apply abs_le.mpr
    omega
  rw [show (b : ℤ) * |((x / b : ℕ) : ℤ) - (y / b : ℕ)| =
    |(b : ℤ) * (((x / b : ℕ) : ℤ) - (y / b : ℕ))| by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℤ))]]
  apply (abs_error _ _).trans
  rw [show (x : ℤ) - y - (b : ℤ) * (((x / b : ℕ) : ℤ) - (y / b : ℕ)) =
      ((x % b : ℕ) : ℤ) - (y % b : ℕ) by linear_combination -hx + hy]
  exact hrem

theorem rowDist_quantized (h : IsLatin L) {b : ℕ} (hb : 0 < b) (r₁ r₂ : Fin n) :
    |rowDist L r₁ r₂ - (b : ℤ) * (∑ s : Fin n,
      |(coarse h b r₁ s : ℤ) - (coarse h b r₂ s : ℤ)|)| ≤ (n : ℤ) * (b - 1) := by
  rw [rowDist_eq h, mul_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s : Fin n, ((b : ℤ) - 1) :=
      sum_le_sum fun s _ => block_point_error (pos h r₁ s) (pos h r₂ s) hb
    _ = _ := by simp [mul_sub]

theorem twin_rowDist_le (h : IsLatin L) {b : ℕ} (hb : 0 < b) {r₁ r₂ : Fin n}
    (ht : Twin h b r₁ r₂) : rowDist L r₁ r₂ ≤ (n : ℤ) * (b - 1) := by
  have he (s : Fin n) := ht s
  have hq := rowDist_quantized h hb r₁ r₂
  simp only [he, sub_self, abs_zero, sum_const_zero, mul_zero, sub_zero] at hq
  exact (le_abs_self _).trans hq

theorem imbalance_coarse_quantized (h : IsLatin L) {b : ℕ} (hb : 0 < b) :
    (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then
      max (0 : ℚ) (|(b : ℚ) * (↑(∑ s : Fin n,
        |(coarse h b r₁ s : ℤ) - (coarse h b r₂ s : ℤ)|) : ℚ) -
        (n : ℚ) * (n + 1) / 3| - (n : ℚ) * (b - 1)) else 0) ≤ imbalance L := by
  unfold imbalance
  simp only [mul_sum]
  refine sum_le_sum fun r₁ _ => sum_le_sum fun r₂ _ => ?_
  split_ifs with hlt
  · let d : ℚ := rowDist L r₁ r₂
    let c : ℚ := (b : ℚ) * (↑(∑ s : Fin n,
      |(coarse h b r₁ s : ℤ) - (coarse h b r₂ s : ℤ)|) : ℚ)
    let μ : ℚ := (n : ℚ) * (n + 1) / 3
    let err : ℚ := (n : ℚ) * (b - 1)
    have hq : |d - c| ≤ err := by
      dsimp [d, c, err]
      exact_mod_cast rowDist_quantized h hb r₁ r₂
    have ht := abs_error (c - μ) (d - μ)
    rw [show c - μ - (d - μ) = c - d by ring, abs_sub_comm c d] at ht
    have hs : (1 / 3 : ℚ) * (|xval L r₁ r₂| : ℚ) = |d - μ| := by
      push_cast [xval]
      rw [show (1 / 3 : ℚ) = |(1 / 3 : ℚ)| by norm_num, ← abs_mul]
      congr 1
      dsimp [d, μ]
      ring
    simp only [xval, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] at hs ⊢
    rw [hs]
    exact max_le (abs_nonneg _) (by linarith [le_abs_self (|c - μ| - |d - μ|)])
  · simp

private theorem twice_card_classPairs {a b : ℕ} (cls : Fin n → Fin a)
    (hcard : ∀ i, (univ.filter (fun r => cls r = i)).card = b) :
    2 * ((univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ cls q.1 = cls q.2)).card : ℤ) =
      (n : ℤ) * (b - 1) := by
  classical
  let f (r t : Fin n) : ℤ := if cls r = cls t then 1 else 0
  have hs (r : Fin n) : ∑ t, f r t = (b : ℤ) := by
    have hc := congrArg (fun z : ℕ => (z : ℤ)) (hcard (cls r))
    have he (t : Fin n) : (cls r = cls t) ↔ (cls t = cls r) := eq_comm
    simpa only [f, he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using hc
  have hdiag (r : Fin n) : f r r = 1 := by simp [f]
  have h := symm_split f (fun r t => by simp only [f, eq_comm])
  simp_rw [hs, hdiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hc :
      ((univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ cls q.1 = cls q.2)).card : ℤ) =
        ∑ r, ∑ t, if r < t then f r t else 0 := by
    calc
      _ = ∑ _q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ cls q.1 = cls q.2), (1 : ℤ) := by simp
      _ = _ := by simp only [sum_filter, Fintype.sum_prod_type, f, ite_and]
  rw [hc]
  linarith

theorem blockTwin_imbalance_ge (h : IsLatin L) {a b : ℕ} (hb : 0 < b) (_hn : n = a * b)
    (cls : Fin n → Fin a) (hcard : ∀ i, (univ.filter (fun r => cls r = i)).card = b)
    (htw : ∀ r₁ r₂, r₁ ≠ r₂ → cls r₁ = cls r₂ → Twin h b r₁ r₂) :
    (n : ℚ) * (b - 1) / 3 * ((n : ℚ) * (n + 1) - 3 * n * (b - 1)) ≤ imbalance L := by
  classical
  let T := univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ cls q.1 = cls q.2)
  let δ : ℤ := (n : ℤ) * (n + 1) - 3 * n * (b - 1)
  have hc : (2 : ℚ) * T.card = (n : ℚ) * (b - 1) := by
    exact_mod_cast twice_card_classPairs cls hcard
  have hh := imbalance_ge_deficit h T (fun q hq => (mem_filter.mp hq).2.1) δ (by
    intro q hq
    obtain ⟨hlt, he⟩ := (mem_filter.mp hq).2
    have := twin_rowDist_le h hb (htw q.1 q.2 hlt.ne he)
    dsimp [δ]
    linarith)
  calc
    _ = (2 / 3 : ℚ) * T.card * (δ : ℚ) := by
      push_cast [δ]
      rw [show (2 / 3 : ℚ) * T.card = (n : ℚ) * (b - 1) / 3 by linarith]
    _ ≤ _ := hh

section ProductLayout

variable {a b : ℕ} {La : Fin a → Fin a → Fin a} {Lb : Fin b → Fin b → Fin b}

private theorem kronecker_pos (ha : IsLatin La) (hb : IsLatin Lb)
    (r s : Fin a × Fin b) :
    pos (kronecker_isLatin ha hb) (finProdFinEquiv r) (finProdFinEquiv s) =
      finProdFinEquiv (pos ha r.1 s.1, pos hb r.2 s.2) := by
  apply ((kronecker_isLatin ha hb).1 _).1
  rw [L_pos (kronecker_isLatin ha hb)]
  simp [kronecker, L_pos ha, L_pos hb, Prod.mk.eta]

private theorem kronecker_coarse (ha : IsLatin La) (hb : IsLatin Lb)
    (r s : Fin a × Fin b) :
    coarse (kronecker_isLatin ha hb) b (finProdFinEquiv r) (finProdFinEquiv s) =
      (pos ha r.1 s.1 : ℕ) := by
  rw [coarse, kronecker_pos ha hb]
  change ((pos hb r.2 s.2 : ℕ) + b * (pos ha r.1 s.1 : ℕ)) / b = _
  have hlt := (pos hb r.2 s.2).isLt
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

theorem kronecker_twin (ha : IsLatin La) (hb : IsLatin Lb) (r : Fin a) (i j : Fin b) :
    Twin (kronecker_isLatin ha hb) b (finProdFinEquiv (r, i)) (finProdFinEquiv (r, j)) := by
  intro s
  obtain ⟨s, rfl⟩ := finProdFinEquiv.surjective s
  rw [kronecker_coarse ha hb, kronecker_coarse ha hb]

private theorem product_fibre_card (i : Fin a) :
    (univ.filter (fun r : Fin (a * b) => (finProdFinEquiv.symm r).1 = i)).card = b := by
  classical
  let T := univ.filter (fun r : Fin (a * b) => (finProdFinEquiv.symm r).1 = i)
  have h : T = univ.map
      (⟨fun j : Fin b => finProdFinEquiv (i, j), fun x y hxy =>
        congrArg Prod.snd (finProdFinEquiv.injective hxy)⟩) := by
    ext r
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective r
    simp only [T, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_map]
    constructor
    · intro h
      subst x
      exact ⟨y, rfl⟩
    · rintro ⟨j, hj⟩
      exact (congrArg Prod.fst (finProdFinEquiv.injective hj)).symm
  change T.card = b
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- The order-two product minimizes imbalance among squares with its coarse layout. -/
theorem kronecker_two_optimal_in_class (ha : IsLatin La) (ha0 : imbalance La = 0)
    (L' : Fin (a * 2) → Fin (a * 2) → Fin (a * 2)) (h' : IsLatin L')
    (hc : coarse h' 2 = coarse (kronecker_isLatin ha isLatin_L2) 2) :
    imbalance (kronecker La L2) ≤ imbalance L' := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [imbalance]
  rw [kronecker_imbalance_eq ha isLatin_L2 ha0 L2_imbalance_zero ha_pos (by decide)]
  have h := blockTwin_imbalance_ge h' (b := 2) (by decide) rfl
    (fun r => (finProdFinEquiv.symm r).1) product_fibre_card (by
      intro r t _ he
      obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨y, j⟩, rfl⟩ := finProdFinEquiv.surjective t
      simp only [Equiv.symm_apply_apply] at he
      change x = y at he
      subst y
      intro s
      rw [hc]
      exact kronecker_twin ha isLatin_L2 x i j s)
  convert h using 1
  ring

end ProductLayout

section ProductImbalance

variable {a b : ℕ} {La : Fin a → Fin a → Fin a} {Lb : Fin b → Fin b → Fin b}

private theorem encode_lt (r t : Fin a × Fin b) :
    finProdFinEquiv r < finProdFinEquiv t ↔ r.1 < t.1 ∨ r.1 = t.1 ∧ r.2 < t.2 := by
  have hlt (x y : Fin a × Fin b) (h : x.1 < y.1) :
      finProdFinEquiv x < finProdFinEquiv y := by
    change x.2.val + b * x.1.val < y.2.val + b * y.1.val
    have hm := Nat.mul_le_mul_left b (show x.1.val + 1 ≤ y.1.val from h)
    rw [Nat.mul_succ] at hm
    have hx := x.2.isLt
    omega
  rcases lt_trichotomy r.1 t.1 with h | h | h
  · simp [h, hlt r t h]
  · change r.2.val + b * r.1.val < t.2.val + b * t.1.val ↔ _
    rw [h]
    simp
  · simp [h.not_gt, h.ne.symm, (hlt t r h).not_gt]

private theorem sum_product_ascending (A : Fin a → Fin a → ℚ) (B : Fin b → Fin b → ℚ) :
    (∑ r : Fin a × Fin b, ∑ t : Fin a × Fin b,
      ((if r.1 < t.1 then A r.1 t.1 else 0) +
        (if r.1 = t.1 then (if r.2 < t.2 then B r.2 t.2 else 0) else 0))) =
      (b : ℚ)^2 * (∑ r : Fin a, ∑ t : Fin a, if r < t then A r t else 0) +
      (a : ℚ) * (∑ r : Fin b, ∑ t : Fin b, if r < t then B r t else 0) := by
  simp only [sum_add_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum]
    rw [pow_two, mul_assoc]
  · have hin (r : Fin a × Fin b) (t : Fin b) :
        (∑ i : Fin a, if r.1 = i then (if r.2 < t then B r.2 t else 0) else 0) =
          if r.2 < t then B r.2 t else 0 := by simp
    have hout (r : Fin a × Fin b) :
        (∑ t : Fin a × Fin b, if r.1 = t.1 then
          (if r.2 < t.2 then B r.2 t.2 else 0) else 0) =
          ∑ t : Fin b, if r.2 < t then B r.2 t else 0 := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp_rw [hin]
    simp only [hout, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact imbalance of a product of arbitrary Latin squares. -/
theorem kronecker_imbalance_general (ha : IsLatin La) (hb : IsLatin Lb) :
    3 * imbalance (kronecker La Lb) =
      (b : ℚ)^2 * (∑ r : Fin a, ∑ t : Fin a, if r < t then
        |(b : ℚ)^2 * (3 * (rowDist La r t : ℚ) - a * (a + 1)) + (a : ℚ) * b * (b - 1)|
        else 0) +
      (a : ℚ) * (∑ r : Fin b, ∑ t : Fin b, if r < t then
        |(a : ℚ) * (3 * (rowDist Lb r t : ℚ) - b * (b + 1)) -
          (a : ℚ) * (b : ℚ)^2 * (a - 1)| else 0) := by
  let A (r t : Fin a) : ℚ :=
    |(b : ℚ)^2 * (3 * (rowDist La r t : ℚ) - a * (a + 1)) + (a : ℚ) * b * (b - 1)|
  let B (r t : Fin b) : ℚ :=
    |(a : ℚ) * (3 * (rowDist Lb r t : ℚ) - b * (b + 1)) -
      (a : ℚ) * (b : ℚ)^2 * (a - 1)|
  unfold imbalance
  rw [← mul_assoc, show (3 : ℚ) * (1 / 3) = 1 by norm_num, one_mul,
    ← Equiv.sum_comp finProdFinEquiv]
  simp_rw [← Equiv.sum_comp finProdFinEquiv]
  change _ = (b : ℚ)^2 * (∑ r, ∑ t, if r < t then A r t else 0) +
    (a : ℚ) * (∑ r, ∑ t, if r < t then B r t else 0)
  rw [← sum_product_ascending]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  simp only [encode_lt]
  rcases lt_trichotomy r.1 t.1 with hr | hr | hr
  · simp only [hr, true_or, if_true, hr.ne, if_false, add_zero]
    rw [kronecker_rowDist_ne ha hb r t hr.ne]
    push_cast
    dsimp [A]
    congr 1
    ring
  · simp only [hr, lt_irrefl, false_or, true_and, if_false, if_true, zero_add]
    split_ifs
    · rw [kronecker_rowDist_eq ha hb r t hr]
      push_cast
      dsimp [B]
      congr 1
      ring
    · rfl
  · simp [hr.not_gt, hr.ne.symm]

end ProductImbalance

section CosetTwist

variable {n k : ℕ}

private def twistValue (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n) (A B : ZMod n) : ZMod n :=
  A + B + (k : ZMod n) * J (ZMod.castHom hk (ZMod k) A) (ZMod.castHom hk (ZMod k) (A + B))

/-- The position of symbol `B` in row `A` after twisting. -/
def twistPos (lab : ZMod n ≃ Fin n) (hk : k ∣ n)
    (J : ZMod k → ZMod k → ZMod n) (A B : ZMod n) : Fin n :=
  lab (twistValue hk J A B)

private theorem twistValue_residue (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    (A B : ZMod n) :
    ZMod.castHom hk (ZMod k) (twistValue hk J A B) = ZMod.castHom hk (ZMod k) (A + B) := by
  unfold twistValue
  rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

private theorem twistValue_cancel (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    {A B C D : ZMod n} (hAC : ZMod.castHom hk (ZMod k) A = ZMod.castHom hk (ZMod k) C)
    (h : twistValue hk J A B = twistValue hk J C D) : A + B = C + D := by
  have he := congrArg (ZMod.castHom hk (ZMod k)) h
  rw [twistValue_residue, twistValue_residue] at he
  unfold twistValue at h
  rw [hAC, he] at h
  exact add_right_cancel h

private theorem twistValue_row_injective (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    (A : ZMod n) : Function.Injective (twistValue hk J A) :=
  fun _ _ h => add_left_cancel (twistValue_cancel hk J rfl h)

private theorem twistValue_col_injective (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    (B : ZMod n) : Function.Injective (fun A => twistValue hk J A B) := by
  intro A C h
  have he := congrArg (ZMod.castHom hk (ZMod k)) h
  rw [twistValue_residue, twistValue_residue, map_add, map_add] at he
  exact add_right_cancel (twistValue_cancel hk J (add_right_cancel he) h)

private noncomputable def twistRow (e : Fin n ≃ ZMod n) (lab : ZMod n ≃ Fin n)
    (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n) (r : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun s => twistPos lab hk J (e r) (e s))
    (Finite.injective_iff_bijective.mp
      (lab.injective.comp ((twistValue_row_injective hk J (e r)).comp e.injective)))

/-- Invert the symbol-to-column map of each row to obtain square entries. -/
noncomputable def cosetTwistSquare (e : Fin n ≃ ZMod n) (lab : ZMod n ≃ Fin n)
    (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n) (r c : Fin n) : Fin n :=
  (twistRow e lab hk J r).symm c

theorem cosetTwist_isLatin (e : Fin n ≃ ZMod n) (lab : ZMod n ≃ Fin n)
    (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n) :
    IsLatin (cosetTwistSquare e lab hk J) := by
  refine ⟨fun r => (twistRow e lab hk J r).symm.bijective, fun c => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro r t h
  change (twistRow e lab hk J r).symm c = (twistRow e lab hk J t).symm c at h
  let s := (twistRow e lab hk J t).symm c
  have hr : twistRow e lab hk J r s = c := by
    rw [← show (twistRow e lab hk J r).symm c = s from h, Equiv.apply_symm_apply]
  have ht : twistRow e lab hk J t s = c := Equiv.apply_symm_apply _ _
  exact e.injective (twistValue_col_injective hk J (e s) (lab.injective (hr.trans ht.symm)))

private theorem twistValue_shift (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    (A B u : ZMod n) (hu : ZMod.castHom hk (ZMod k) u = 0) :
    twistValue hk J (A + u) B = twistValue hk J A B + u := by
  unfold twistValue
  have he : A + u + B = A + B + u := by abel
  rw [he, map_add _ A u, map_add _ (A + B) u, hu, add_zero, add_zero]
  abel

/-- Shifting between rows by an element of the residue kernel preserves their untwisted distance. -/
theorem cosetTwist_rowDist_invariant (e : Fin n ≃ ZMod n) (lab : ZMod n ≃ Fin n)
    (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n)
    (A u : ZMod n) (hu : ZMod.castHom hk (ZMod k) u = 0) :
    rowDist (cosetTwistSquare e lab hk J) (e.symm A) (e.symm (A + u)) =
      rowDist (cosetTwistSquare e lab hk (fun _ _ => 0)) (e.symm A) (e.symm (A + u)) := by
  let : Fintype (ZMod n) := Fintype.ofEquiv (Fin n) e
  let f (z : ZMod n) : ℤ := |(lab z : ℤ) - (lab (z + u) : ℤ)|
  have hJ (K : ZMod k → ZMod k → ZMod n) :
      rowDist (cosetTwistSquare e lab hk K) (e.symm A) (e.symm (A + u)) = ∑ z, f z := by
    change rowDist (fun r c => (twistRow e lab hk K r).symm c) _ _ = _
    rw [rowDist_positions]
    change (∑ s : Fin n, |(twistPos lab hk K (e (e.symm A)) (e s) : ℤ) -
      (twistPos lab hk K (e (e.symm (A + u))) (e s) : ℤ)|) = _
    simp only [Equiv.apply_symm_apply, twistPos, twistValue_shift hk K A _ u hu]
    exact Equiv.sum_comp (e.trans (Equiv.ofBijective (twistValue hk K A)
      (Finite.injective_iff_bijective.mp (twistValue_row_injective hk K A)))) f
  exact (hJ J).trans (hJ fun _ _ => 0).symm

theorem cosetTwist_involution_rowDist_invariant (e : Fin n ≃ ZMod n) (lab : ZMod n ≃ Fin n)
    (hk : k ∣ n) (J : ZMod k → ZMod k → ZMod n) (A : ZMod n)
    {m : ℕ} (_hn : n = 2 * m) (hm : k ∣ m) :
    rowDist (cosetTwistSquare e lab hk J) (e.symm A) (e.symm (A + (m : ZMod n))) =
      rowDist (cosetTwistSquare e lab hk (fun _ _ => 0))
        (e.symm A) (e.symm (A + (m : ZMod n))) := by
  apply cosetTwist_rowDist_invariant
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact hm

end CosetTwist


end BlockTwin
