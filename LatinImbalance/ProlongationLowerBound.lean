import LatinImbalance.Defs
import Mathlib

open OMA.S_aist_latin_square_imbalance_1_mod_3
open scoped BigOperators

namespace ProlongationLowerBound

variable {a : ℕ} {L : Fin a → Fin a → Fin a}

/-- The columns and displaced symbols of a transversal each form a permutation. -/
structure Transversal (L : Fin a → Fin a → Fin a) where
  column : Fin a ≃ Fin a
  symbol : Fin a ≃ Fin a
  incidence : ∀ r, L r (column r) = symbol r

noncomputable def position (hL : IsLatin L) (r : Fin a) : Fin a ≃ Fin a :=
  (Equiv.ofBijective _ (hL.1 r)).symm

private theorem position_apply (hL : IsLatin L) (r s : Fin a) :
    L r (position hL r s) = s :=
  (position hL r).symm_apply_apply s

private theorem position_bijective (hL : IsLatin L) (s : Fin a) :
    Function.Bijective (fun r => position hL r s) := by
  apply Finite.injective_iff_bijective.mp
  intro r t h
  change position hL r s = position hL t s at h
  have hr := position_apply hL r s
  rw [h] at hr
  exact (hL.2 (position hL t s)).1
    (hr.trans (position_apply hL t s).symm)

private def extend (e : Fin a ≃ Fin a) : Fin (a + 1) ≃ Fin (a + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

@[simp] private theorem extend_old (e : Fin a ≃ Fin a) (i : Fin a) :
    extend e i.castSucc = (e i).castSucc := by simp [extend]

@[simp] private theorem extend_last (e : Fin a ≃ Fin a) :
    extend e (Fin.last a) = Fin.last a := by simp [extend]

private theorem extend_symm (e : Fin a ≃ Fin a) : (extend e).symm = extend e.symm := rfl

variable (hL : IsLatin L) (T : Transversal L)

private theorem transversal_position (r : Fin a) : position hL r (T.symbol r) = T.column r :=
  (hL.1 r).1 ((position_apply hL r _).trans (T.incidence r).symm)

private noncomputable def rows (r : Fin (a + 1)) : Fin (a + 1) ≃ Fin (a + 1) :=
  Fin.lastCases (extend (T.column.symm.trans T.symbol))
    (fun i => (Equiv.swap (T.column i).castSucc (Fin.last a)).trans
      (extend (position hL i).symm)) r

/-- End-column prolongation along the transversal. -/
noncomputable def prolong1 (r j : Fin (a + 1)) : Fin (a + 1) := rows hL T r j

theorem prolong1_old (r j : Fin a) :
    prolong1 hL T r.castSucc j.castSucc =
      if j = T.column r then Fin.last a else (L r j).castSucc := by
  unfold prolong1 rows
  rw [Fin.lastCases_castSucc]
  by_cases h : j = T.column r
  · subst j
    simp
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, extend_old, if_neg h]
    · rfl
    · exact fun he => h (Fin.castSucc_injective _ he)
    · exact Fin.castSucc_ne_last _

theorem prolong1_end (r : Fin a) :
    prolong1 hL T r.castSucc (Fin.last a) = (T.symbol r).castSucc := by
  simp [prolong1, rows, position, T.incidence]

theorem prolong1_bottom (j : Fin a) :
    prolong1 hL T (Fin.last a) j.castSucc = (L (T.column.symm j) j).castSucc := by
  simpa [prolong1, rows] using congrArg Fin.castSucc (T.incidence (T.column.symm j)).symm

@[simp] theorem prolong1_corner :
    prolong1 hL T (Fin.last a) (Fin.last a) = Fin.last a := by simp [prolong1, rows]

theorem prolong1_isLatin : IsLatin (prolong1 hL T) := by
  refine ⟨fun r => (rows hL T r).bijective, fun j => ?_⟩
  induction j using Fin.lastCases with
  | last =>
    convert (extend T.symbol).bijective using 1
    funext r
    induction r using Fin.lastCases <;> simp [prolong1_end]
  | cast j =>
    let e := (Equiv.swap (T.column.symm j).castSucc (Fin.last a)).trans
      (extend (Equiv.ofBijective _ (hL.2 j)))
    convert e.bijective using 1
    funext r
    induction r using Fin.lastCases with
    | last => simp [e, prolong1_bottom]
    | cast r =>
      rw [prolong1_old]
      by_cases h : j = T.column r
      · subst j
        simp [e]
      · rw [if_neg h]
        have hr : r.castSucc ≠ (T.column.symm j).castSucc := by
          intro he
          apply h
          rw [Fin.castSucc_injective _ he, Equiv.apply_symm_apply]
        simp [e, Equiv.swap_apply_of_ne_of_ne hr (Fin.castSucc_ne_last r)]

private theorem rowDist_eq {n : ℕ} (R : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    rowDist (fun i j => R i j) r t =
      ∑ s : Fin n, |((R r).symm s : ℤ) - ((R t).symm s : ℤ)| := by
  unfold rowDist
  rw [← Equiv.sum_comp (R r).symm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (R t).symm]
  simp

private theorem base_dist (r t : Fin a) :
    rowDist L r t = ∑ s : Fin a, |(position hL r s : ℤ) - (position hL t s : ℤ)| :=
  rowDist_eq (fun i => (position hL i).symm) r t

private theorem moved_position (r s : Fin a) :
    (rows hL T r.castSucc).symm s.castSucc =
      if s = T.symbol r then Fin.last a else (position hL r s).castSucc := by
  have hc := transversal_position hL T r
  unfold rows
  rw [Fin.lastCases_castSucc]
  simp only [Equiv.symm_trans, Equiv.trans_apply, extend_symm, extend_old, Equiv.symm_symm,
    Equiv.symm_swap]
  by_cases h : s = T.symbol r
  · simp [h, hc]
  · rw [if_neg h, Equiv.swap_apply_of_ne_of_ne _ (Fin.castSucc_ne_last _)]
    exact fun he => h ((position hL r).injective ((Fin.castSucc_injective _ he).trans hc.symm))

private theorem new_position (r : Fin a) :
    (rows hL T r.castSucc).symm (Fin.last a) = (T.column r).castSucc := by
  simp [rows, extend_symm]

/-- The two displaced symbols and the new symbol account for the full change. -/
theorem prolong1_rowDist_diff (r t : Fin a) (hrt : r ≠ t) :
    let p := (position hL t (T.symbol r) : ℤ)
    let q := (position hL r (T.symbol t) : ℤ)
    rowDist (prolong1 hL T) r.castSucc t.castSucc - rowDist L r t =
      (a - p) - |(T.column r : ℤ) - p| +
      ((a - q) - |(T.column t : ℤ) - q|) + |(T.column r : ℤ) - (T.column t : ℤ)| := by
  dsimp only
  have hst : T.symbol r ≠ T.symbol t := fun h => hrt (T.symbol.injective h)
  have hc := transversal_position hL T
  unfold prolong1
  rw [rowDist_eq, base_dist hL, Fin.sum_univ_castSucc, new_position, new_position,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  let f (s : Fin a) : ℤ :=
    |((rows hL T r.castSucc).symm s.castSucc : ℤ) -
      ((rows hL T t.castSucc).symm s.castSucc : ℤ)| -
      |(position hL r s : ℤ) - (position hL t s : ℤ)|
  change ∑ s, f s = _
  have hzero (s : Fin a) (hr : s ≠ T.symbol r) (ht : s ≠ T.symbol t) : f s = 0 := by
    simp [f, moved_position, hr, ht]
  rw [← Finset.sum_subset (Finset.subset_univ ({T.symbol r, T.symbol t} : Finset (Fin a)))
    (f := f)]
  · rw [Finset.sum_insert (by simpa using hst), Finset.sum_singleton]
    dsimp only [f]
    simp only [moved_position, if_true, if_neg hst, if_neg hst.symm, hc,
      Fin.val_castSucc, Fin.val_last]
    rw [abs_sub_comm (position hL r (T.symbol t) : ℤ) (a : ℤ),
      abs_sub_comm (position hL r (T.symbol t) : ℤ) (T.column t : ℤ)]
    have hp : 0 ≤ (a : ℤ) - (position hL t (T.symbol r) : ℤ) := by
      have := (position hL t (T.symbol r)).isLt
      omega
    have hq : 0 ≤ (a : ℤ) - (position hL r (T.symbol t) : ℤ) := by
      have := (position hL r (T.symbol t)).isLt
      omega
    rw [abs_of_nonneg hp, abs_of_nonneg hq]
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact hzero s hs.1 hs.2

private theorem delta_le (r t : Fin a) (hrt : r ≠ t) :
    rowDist (prolong1 hL T) r.castSucc t.castSucc - rowDist L r t ≤
      2 * a - 2 * (position hL t (T.symbol r) : ℤ) + 2 * (T.column r : ℤ) := by
  rw [prolong1_rowDist_diff hL T r t hrt]
  have h₁ := neg_abs_le ((T.column r : ℤ) - (position hL t (T.symbol r) : ℤ))
  have h₂ := le_abs_self ((T.column t : ℤ) - (position hL r (T.symbol t) : ℤ))
  have h₃ : |(T.column r : ℤ) - (T.column t : ℤ)| ≤
      (T.column r : ℤ) + (T.column t : ℤ) := by
    apply abs_le.mpr
    constructor <;> omega
  omega

private theorem sum_embedding_le {m n : ℕ} (e : Fin m ↪ Fin n) (f : Fin n → ℤ)
    (hf : ∀ i, 0 ≤ f i) : (∑ i, f (e i)) ≤ ∑ i, f i := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

/-- A balanced base square of order at least nine acquires cubic imbalance under
every one-step end-column prolongation. -/
theorem prolong1_imbalance_lower_bound (ha : 9 ≤ a)
    (hbal : ∀ r t : Fin a, r ≠ t → 3 * rowDist L r t = (a : ℤ) * (a + 1)) :
    (a : ℚ)^3 / 3072 ≤ imbalance (prolong1 hL T) := by
  classical
  let k := a / 8
  let n := a + 1
  let low : Fin k ↪ Fin a :=
    ⟨Fin.castLE (by dsimp [k]; omega), Fin.castLE_injective _⟩
  let high : Fin k ↪ Fin a :=
    ⟨fun j => ⟨a - 1 - j.val, by have := j.isLt; dsimp [k] at *; omega⟩,
      by
        intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        have h := congrArg Fin.val hij
        change a - 1 - i.val = a - 1 - j.val at h
        apply Fin.ext
        dsimp [k] at *
        omega⟩
  -- Index the first rows by their transversal columns and the second by symbol positions.
  let first : Fin k ↪ Fin a := low.trans T.column.symm.toEmbedding
  let second (r : Fin a) : Fin k ↪ Fin a :=
    high.trans (Equiv.ofBijective _ (position_bijective hL (T.symbol r))).symm.toEmbedding
  have hfirst (i : Fin k) : (T.column (first i)).val = i.val := by
    change (T.column (T.column.symm (low i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hsecond (r : Fin a) (j : Fin k) :
      (position hL (second r j) (T.symbol r)).val = a - 1 - j.val := by
    let e := Equiv.ofBijective _ (position_bijective hL (T.symbol r))
    change (e (e.symm (high j))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  let D (r t : Fin n) : ℤ := |3 * rowDist (prolong1 hL T) r t - (n : ℤ) * (n + 1)|
  let A (r t : Fin n) : ℤ := if r < t then D r t else 0
  let F (r t : Fin n) : ℤ := if r = t then 0 else D r t
  have hF (r t : Fin n) : 0 ≤ F r t := by unfold F D; split_ifs <;> positivity
  have hsym (r t : Fin n) : D r t = D t r := by
    unfold D prolong1
    rw [rowDist_eq, rowDist_eq]
    congr 3
    apply Finset.sum_congr rfl
    intro s _
    exact abs_sub_comm _ _
  have hsplit (r t : Fin n) : F r t = A r t + A t r := by
    rcases lt_trichotomy r t with h | rfl | h
    · simp [F, A, h, h.ne, not_lt_of_ge h.le]
    · simp [F, A]
    · simp [F, A, h, h.ne', not_lt_of_ge h.le, hsym r t]
  -- Every unordered pair contributes twice to the sum over distinct ordered pairs.
  have hsum : (∑ r, ∑ t, F r t) = 2 * ∑ r, ∑ t, A r t := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r t => A t r), two_mul]
  have hdeficit (i j : Fin k) : (a : ℤ) ≤ 2 * F (first i).castSucc (second (first i) j).castSucc := by
    let r := first i
    let t := second r j
    have hi := i.isLt
    have hj := j.isLt
    have hc : (T.column r).val = i.val := hfirst i
    have hp : (position hL t (T.symbol r)).val = a - 1 - j.val := hsecond r j
    have hrt : r ≠ t := by
      intro h
      rw [← h, transversal_position hL T, hc] at hp
      dsimp [k] at *
      omega
    have hbound := delta_le hL T r t hrt
    have hsmall :
        rowDist (prolong1 hL T) r.castSucc t.castSucc - rowDist L r t ≤ 4 * (k : ℤ) := by
      change _ ≤ 2 * (a : ℤ) - 2 * ((position hL t (T.symbol r)).val : ℤ) +
        2 * ((T.column r).val : ℤ) at hbound
      rw [hc, hp] at hbound
      dsimp [k] at *
      omega
    have hk : 8 * (k : ℤ) ≤ a := by dsimp [k]; omega
    have hb := hbal r t hrt
    change (a : ℤ) ≤ 2 * F r.castSucc t.castSucc
    rw [show F r.castSucc t.castSucc = D r.castSucc t.castSucc by
      exact if_neg (fun h => hrt (Fin.castSucc_injective _ h))]
    unfold D
    have habs := neg_abs_le (3 * rowDist (prolong1 hL T) r.castSucc t.castSucc -
      (n : ℤ) * (n + 1))
    dsimp [n] at habs ⊢
    nlinarith only [habs, hk, hb, hsmall]
  let old : Fin a ↪ Fin n := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have hcount : (a : ℤ) * k * k ≤ 2 * ∑ r, ∑ t, F r t := by
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ _i : Fin k, ∑ _j : Fin k, (a : ℤ) := by
        simp
        ring
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, 2 * F (first i).castSucc (second (first i) j).castSucc :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hdeficit i j))
      _ ≤ ∑ i : Fin k, ∑ t : Fin n, 2 * F (first i).castSucc t :=
        Finset.sum_le_sum (fun i _ => sum_embedding_le ((second (first i)).trans old) _
          (fun t => mul_nonneg (by norm_num) (hF _ t)))
      _ ≤ _ := sum_embedding_le (first.trans old) _
        (fun r => Finset.sum_nonneg (fun t _ => mul_nonneg (by norm_num) (hF r t)))
  have hk : (a : ℤ) ≤ 16 * (k : ℤ) := by dsimp [k]; omega
  have hsq := mul_le_mul hk hk (Nat.cast_nonneg (α := ℤ) a)
    (show 0 ≤ 16 * (k : ℤ) by positivity)
  have hcube : (a : ℤ)^3 ≤ 256 * ((a : ℤ) * k * k) := by
    calc
      (a : ℤ)^3 = (a : ℤ) * ((a : ℤ) * a) := by ring
      _ ≤ (a : ℤ) * ((16 * (k : ℤ)) * (16 * (k : ℤ))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have htotal : (a : ℤ)^3 ≤ 1024 * ∑ r, ∑ t, A r t := by
    rw [hsum] at hcount
    linarith
  have hq : (a : ℚ)^3 ≤ 1024 * ((∑ r, ∑ t, A r t : ℤ) : ℚ) := by exact_mod_cast htotal
  have himb : imbalance (prolong1 hL T) = (1 / 3 : ℚ) * ((∑ r, ∑ t, A r t : ℤ) : ℚ) := by
    unfold imbalance
    congr 1
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : r < t <;> simp [A, D, h, n]
  rw [himb]
  calc
    _ ≤ (1024 * ((∑ r, ∑ t, A r t : ℤ) : ℚ)) / 3072 :=
      div_le_div_of_nonneg_right hq (by norm_num)
    _ = _ := by ring

end ProlongationLowerBound
