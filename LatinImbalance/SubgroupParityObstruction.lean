import LatinImbalance.Defs
import Mathlib

/-!
# Subgroup parity and the dihedral obstruction for Cayley Latin squares

The project definitions of row distance and imbalance are used throughout.
The equality argument for general Latin squares follows `HalfSwitchAndPotential.lean`.
-/

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

namespace SubgroupParityObstruction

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

theorem symm_split {α : Type*} [Fintype α] [LinearOrder α] (f : α → α → ℤ) (hf : ∀ a b, f a b = f b a) :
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
  have hd : (∑ a : α, ∑ b : α, if a = b then f a b else 0) = ∑ a, f a a := by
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

private theorem rowDist_symm (h : IsLatin L) (a b : Fin n) : rowDist L a b = rowDist L b a := by
  simp only [rowDist_eq h]
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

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

/-! ## Theorem 2: quadratic potential -/

/-- `x(r₁,r₂) = 3 d(r₁,r₂) - n(n+1)`. -/
def xval (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ := 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)

theorem x_mod_six (h : IsLatin L) (hn : n % 3 = 1) (r₁ r₂ : Fin n) :
    ∃ m : ℤ, 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 6 * m + 4 := by
  obtain ⟨t, ht⟩ := rowDist_even h r₁ r₂
  have hn6 : (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 4 := by omega
  have hN : ((n : ℤ) * (n + 1)) % 6 = 2 := by
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  refine ⟨t - ((n : ℤ) * (n + 1)) / 6 - 1, ?_⟩
  rw [ht]; omega

/-- For `x ≡ 4 (mod 6)`: `3|x| - x - 8 ≥ 0`, with equality iff `x ∈ {-2, 4}`. -/
theorem abs_pt (x : ℤ) (hx : ∃ m, x = 6 * m + 4) :
    0 ≤ 3 * |x| - x - 8 ∧ (3 * |x| - x - 8 = 0 ↔ x = -2 ∨ x = 4) := by
  obtain ⟨m, rfl⟩ := hx
  rcases abs_cases (6 * m + 4) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
    refine ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- Sum over pairs `r₁ < r₂`. -/
def P (f : Fin n → Fin n → ℤ) : ℤ := ∑ a, ∑ b, if a < b then f a b else 0

theorem P_nonneg_eq_zero (f : Fin n → Fin n → ℤ) (hf : ∀ a b, a < b → 0 ≤ f a b) :
    0 ≤ P f ∧ (P f = 0 ↔ ∀ a b, a < b → f a b = 0) := by
  have hnn : ∀ a b, 0 ≤ (if a < b then f a b else 0) := by
    intro a b; split_ifs with h
    · exact hf a b h
    · exact le_rfl
  refine ⟨sum_nonneg fun a _ => sum_nonneg fun b _ => hnn a b, ?_⟩
  unfold P
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ => hnn a b)]
  constructor
  · intro H a b hab
    have := (sum_eq_zero_iff_of_nonneg (fun b _ => hnn a b)).mp (H a (mem_univ _)) b (mem_univ _)
    simpa [hab] using this
  · intro H a _
    apply sum_eq_zero; intro b _
    split_ifs with hab
    · exact H a b hab
    · rfl

/-- `∑_{r₁<r₂} x = 0` and `2 ∑_{r₁<r₂} 1 = n(n-1)`. -/
theorem P_x_zero (h : IsLatin L) : P (xval L) = 0 ∧ 2 * P (n := n) (fun _ _ => (1 : ℤ)) = n * n - n := by
  have hdiag : ∀ a, rowDist L a a = 0 := by intro a; rw [rowDist_eq h]; simp
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm h)
  simp only [hdiag, sum_const_zero, add_zero] at hD
  have hT := total h
  have hM := symm_split (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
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

/-- `3 · (3 · imbalance) - 4n(n-1) = ∑_{r₁<r₂} (3|x| - x - 8)`, as integers. -/
theorem imb_sub (h : IsLatin L) :
    imbalance L = ((P (fun a b => |xval L a b|) : ℤ) : ℚ) / 3 ∧
    3 * P (fun a b => |xval L a b|) - 4 * (n : ℤ) * (n - 1) =
      P (fun a b => 3 * |xval L a b| - xval L a b - 8) := by
  obtain ⟨h0, h1⟩ := P_x_zero h
  refine ⟨?_, ?_⟩
  · simp only [imbalance, P, xval]; push_cast; ring
  · have : P (fun a b => 3 * |xval L a b| - xval L a b - 8) =
        3 * P (fun a b => |xval L a b|) - P (xval L) - 8 * P (n := n) (fun _ _ => 1) := by
      simp only [P, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split_ifs <;> ring
    rw [this, h0]; nlinarith [h1]

theorem imbalance_eq_iff_two_values (hn : n % 3 = 1) (h : IsLatin L) :
    imbalance L = (4 * n * (n - 1) / 9 : ℚ) ↔
      ∀ r₁ r₂ : Fin n, r₁ < r₂ → xval L r₁ r₂ = -2 ∨ xval L r₁ r₂ = 4 := by
  obtain ⟨himb, hs⟩ := imb_sub h
  have H := (P_nonneg_eq_zero (fun a b => 3 * |xval L a b| - xval L a b - 8)
    (fun a b _ => (abs_pt _ (x_mod_six h hn a b)).1)).2
  have key : imbalance L = (4 * n * (n - 1) / 9 : ℚ) ↔
      3 * P (fun a b => |xval L a b|) - 4 * (n : ℤ) * (n - 1) = 0 := by
    rw [himb, sub_eq_zero]
    constructor
    · intro e
      have : ((3 * P (fun a b => |xval L a b|) : ℤ) : ℚ) = ((4 * (n : ℤ) * (n - 1) : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    · intro e
      have : ((3 * P (fun a b => |xval L a b|) : ℤ) : ℚ) = ((4 * (n : ℤ) * (n - 1) : ℤ) : ℚ) := by
        rw [e]
      push_cast at this; linarith
  rw [key, hs, H]
  exact ⟨fun H' a b hab => (abs_pt _ (x_mod_six h hn a b)).2.mp (H' a b hab),
    fun H' a b hab => (abs_pt _ (x_mod_six h hn a b)).2.mpr (H' a b hab)⟩

def dLo (n : ℕ) : ℤ := ((n : ℤ) * (n + 1) - 2) / 3

def dHi (n : ℕ) : ℤ := ((n : ℤ) * (n + 1) + 4) / 3

theorem optimal_rowDist_two_values (hn : n % 3 = 1) (h : IsLatin L)
    (hopt : imbalance L = (4 * n * (n - 1) / 9 : ℚ)) (a b : Fin n) (hab : a ≠ b) :
    3 * rowDist L a b = (n : ℤ) * (n + 1) - 2 ∨
    3 * rowDist L a b = (n : ℤ) * (n + 1) + 4 := by
  have hv := (imbalance_eq_iff_two_values hn h).mp hopt
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · specialize hv a b hlt
    unfold xval at hv
    omega
  · specialize hv b a hgt
    unfold xval at hv
    rw [rowDist_symm h b a] at hv
    omega

/-- The sum over unordered pairs of rows has the same value in every Latin square. -/
theorem unordered_rowDist_sum (h : IsLatin L) :
    (P (fun a b => rowDist L a b) : ℚ) =
      ((n : ℚ) * (n - 1) / 2) * ((n : ℚ) * (n + 1) / 3) := by
  have hd := symm_split (fun a b => rowDist L a b) (rowDist_symm h)
  have hdiag (a : Fin n) : rowDist L a a = 0 := by rw [rowDist_eq h]; simp
  simp only [hdiag, sum_const_zero, add_zero] at hd
  have ht := total h
  rw [hd] at ht
  have hcast : ((3 * (2 * P (fun a b => rowDist L a b)) : ℤ) : ℚ) =
      (((n : ℤ) * ((n : ℤ)^3 - n) : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) ht
  push_cast at hcast
  linarith only [hcast, show (n : ℚ) * ((n : ℚ)^3 - n) =
    6 * (((n : ℚ) * (n - 1) / 2) * ((n : ℚ) * (n + 1) / 3)) by ring]

def highPairs (L : Fin n → Fin n → Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ rowDist L p.1 p.2 = dHi n

/-- At equality in the imbalance bound, exactly one third of unordered row pairs are high. -/
theorem optimal_highPairs_card (hn : n % 3 = 1) (h : IsLatin L)
    (hopt : imbalance L = (4 * n * (n - 1) / 9 : ℚ)) :
    (highPairs L).card = n * (n - 1) / 6 := by
  obtain ⟨hz, hc⟩ := P_x_zero h
  have hp : P (xval L) = 6 * (highPairs L).card - 2 * P (n := n) (fun _ _ => 1) := by
    have he : ∀ a b : Fin n, a < b →
        xval L a b = (if rowDist L a b = dHi n then 6 else 0) - 2 := by
      intro a b hab
      rcases optimal_rowDist_two_values hn h hopt a b hab.ne with hlo | hhi
      · have hne : rowDist L a b ≠ dHi n := by unfold dHi; omega
        simp only [hne, if_false, xval]
        omega
      · have heq : rowDist L a b = dHi n := by unfold dHi; omega
        simp only [heq, if_true, xval]
        omega
    have hcard : ((highPairs L).card : ℤ) =
        P (fun a b => if rowDist L a b = dHi n then 1 else 0) := by
      simp only [highPairs, P, ← sum_boole, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases hab : a < b <;> simp [hab]
    rw [hcard]
    simp only [P, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hab : a < b
    · simp only [hab, if_true, mul_one, he a b hab]
      split_ifs <;> norm_num
    · simp [hab]
  have hnpos : 1 ≤ n := by omega
  have hcast : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n - 1) := by
    push_cast [Nat.cast_sub hnpos]
    rfl
  have hcount : 6 * ((highPairs L).card : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
    rw [hcast]
    linarith [hp, hz, hc]
  omega

section Group

variable {G : Type*} [Group G] [Fintype G]
local notation "N" => Fintype.card G

/-- The Cayley table with rows and symbols indexed by `e` and columns ordered by `π`. -/
def cayleySquare (e : Fin N ≃ G) (π : G ≃ Fin N) (r c : Fin N) : Fin N :=
  e.symm (e r * π.symm c)

/-- The sum of column displacements under left multiplication by `t`. -/
def cayleyDist (π : G ≃ Fin N) (t : G) : ℤ :=
  ∑ x : G, |(π x : ℤ) - (π (t * x) : ℤ)|

theorem cayleySquare_isLatin (e : Fin N ≃ G) (π : G ≃ Fin N) :
    IsLatin (cayleySquare e π) :=
  ⟨fun r => (π.symm.trans ((Equiv.mulLeft (e r)).trans e.symm)).bijective,
    fun c => (e.trans ((Equiv.mulRight (π.symm c)).trans e.symm)).bijective⟩

theorem rowDist_cayleySquare (e : Fin N ≃ G) (π : G ≃ Fin N) (g t : G) :
    rowDist (cayleySquare e π) (e.symm g) (e.symm (g * t)) = cayleyDist π t := by
  unfold rowDist cayleyDist
  rw [sum_comm]
  have hm (c : Fin N) : ∀ a : Fin N,
      cayleySquare e π (e.symm g) a = cayleySquare e π (e.symm (g * t)) c ↔
        π (t * π.symm c) = a := by
    intro a
    simp only [cayleySquare, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq,
      mul_assoc, mul_left_cancel_iff]
    exact eq_comm.trans π.eq_symm_apply
  simp_rw [hm]
  simp only [sum_ite_eq, mem_univ, if_true, abs_sub_comm]
  simpa using Equiv.sum_comp π.symm (fun x => |(π x : ℤ) - (π (t * x) : ℤ)|)

theorem cayleyDist_inv (π : G ≃ Fin N) (t : G) : cayleyDist π t⁻¹ = cayleyDist π t := by
  unfold cayleyDist
  rw [← Equiv.sum_comp (Equiv.mulLeft t)]
  simp [abs_sub_comm]

omit [Group G] in
private theorem twice_sum_labels (π : G ≃ Fin N) :
    2 * ∑ x, (π x : ℤ) = (N : ℤ) * (N - 1) := by
  rw [Equiv.sum_comp π (fun c : Fin N => (c : ℤ)), Fin.sum_univ_eq_sum_range]
  induction (Fintype.card G) with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    linarith [ih]

/-- Reindex ordered pairs by the first element and their right displacement. -/
private theorem sum_displacements (e : Fin N ≃ G) (f : G → G → ℤ) :
    (∑ a : Fin N, ∑ b : Fin N, f (e a) ((e a)⁻¹ * e b)) =
      ∑ x : G, ∑ t : G, f x t := by
  rw [← Equiv.sum_comp e (fun x => ∑ t, f x t)]
  apply sum_congr rfl
  intro a _
  exact Equiv.sum_comp (e.trans (Equiv.mulLeft (e a)⁻¹)) (f (e a))

/-- In an inverse-closed set of nonidentity displacements, every undirected edge
contributes twice. The minimum-label correction therefore vanishes modulo four. -/
private theorem displacement_parity (π : G ≃ Fin N) (S : Finset G)
    (h₁ : (1 : G) ∉ S) (hinv : ∀ t : G, t⁻¹ ∈ S ↔ t ∈ S) :
    (∑ t ∈ S, cayleyDist π t) ≡ (S.card : ℤ) * ((N : ℤ) * (N - 1)) [ZMOD 4] := by
  classical
  let w (x y : G) : ℤ := min (π x : ℤ) (π y : ℤ)
  let f (a b : Fin N) : ℤ :=
    if π.symm b * (π.symm a)⁻¹ ∈ S then w (π.symm a) (π.symm b) else 0
  have hsym (a b : Fin N) : f a b = f b a := by
    have hi := hinv (π.symm b * (π.symm a)⁻¹)
    simp only [mul_inv_rev, inv_inv] at hi
    simp only [f, hi, w, min_comm]
  have hdiag (a : Fin N) : f a a = 0 := by simp [f, h₁]
  have hmin : (∑ t ∈ S, ∑ x, w x (t * x)) = ∑ a, ∑ b, f a b := by
    rw [sum_comm, ← Equiv.sum_comp π.symm (fun x => ∑ t ∈ S, w x (t * x))]
    apply sum_congr rfl
    intro a _
    rw [← Equiv.sum_comp ((Equiv.mulRight (π.symm a)).trans π) (f a)]
    simp [f]
  have hm := symm_split f hsym
  simp only [hdiag, sum_const_zero, add_zero] at hm
  have hab (a b : ℤ) : |a - b| = a + b - 2 * min a b := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by omega), min_eq_left h]; omega
    · rw [abs_of_nonneg (by omega), min_eq_right h]; omega
  have hdist (t : G) : cayleyDist π t = (N : ℤ) * (N - 1) - 2 * ∑ x, w x (t * x) := by
    unfold cayleyDist
    simp only [hab, sum_sub_distrib, sum_add_distrib, ← mul_sum, w]
    have he : (∑ x, (π (t * x) : ℤ)) = ∑ x, (π x : ℤ) :=
      Equiv.sum_comp (Equiv.mulLeft t) (fun x => (π x : ℤ))
    rw [he]
    linarith [twice_sum_labels π]
  simp_rw [hdist, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hmin, hm]
  exact Int.modEq_iff_dvd.mpr ⟨∑ a, ∑ b, if a < b then f a b else 0, by ring⟩

/-- The sum of distances over nonidentity elements of a subgroup, modulo four. -/
theorem subgroup_sum_cayleyDist_mod_four [DecidableEq G] (π : G ≃ Fin N)
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    (∑ t ∈ (univ.filter fun t : G => t ∈ H ∧ t ≠ 1), cayleyDist π t) ≡
      2 * ((Fintype.card H : ℤ) - 1) * ((N : ℤ) * (N - 1) / 2) [ZMOD 4] := by
  let S : Finset G := univ.filter fun t : G => t ∈ H ∧ t ≠ 1
  have hS : S = (univ.filter (· ∈ H)).erase 1 := by
    ext t
    simp [S, and_comm]
  have hc : (S.card : ℤ) = (Fintype.card H : ℤ) - 1 := by
    rw [hS, card_erase_of_mem (by simp), ← Fintype.card_subtype]
    have := Fintype.card_pos (α := H)
    omega
  have htri : (N : ℤ) * (N - 1) = 2 * ((N : ℤ) * (N - 1) / 2) := by
    have := twice_sum_labels π
    omega
  have hh := displacement_parity π S (by simp [S]) (by intro t; simp [S, H.inv_mem_iff])
  rw [hc, htri, ← mul_assoc, mul_comm ((Fintype.card H : ℤ) - 1) 2] at hh
  exact hh

omit [Fintype G] in
private theorem inv_eq_of_mul_self {t : G} (ht : t * t = 1) : t⁻¹ = t := by
  calc
    t⁻¹ = t⁻¹ * (t * t) := by rw [ht, mul_one]
    _ = t := by simp [← mul_assoc]

omit [Fintype G] in
private theorem involution_singleton_inv_mem [DecidableEq G] {t : G} (ht₂ : t * t = 1)
    (x : G) : x⁻¹ ∈ ({t} : Finset G) ↔ x ∈ ({t} : Finset G) := by
  simp only [mem_singleton]
  constructor
  · intro h
    simpa [inv_eq_of_mul_self ht₂] using congrArg Inv.inv h
  · rintro rfl
    exact inv_eq_of_mul_self ht₂

/-- Every nonidentity involution has the same distance residue modulo four. -/
theorem involution_cayleyDist_mod_four (π : G ≃ Fin N) {t : G} (ht : t ≠ 1)
    (ht₂ : t * t = 1) : cayleyDist π t ≡ (N : ℤ) * (N - 1) [ZMOD 4] := by
  classical
  simpa using displacement_parity π {t} (by simpa [eq_comm] using ht)
    (involution_singleton_inv_mem ht₂)

theorem dHi_spec (hn : n % 3 = 1) : 3 * dHi n = (n : ℤ) * (n + 1) + 4 := by
  have hm : (n : ℤ) % 3 = 1 := by omega
  have hr : ((n : ℤ) * (n + 1) + 4) % 3 = 0 := by
    rw [Int.add_emod, Int.mul_emod, Int.add_emod, hm]
    norm_num
    omega
  unfold dHi
  omega

theorem dLo_spec (hn : n % 3 = 1) : 3 * dLo n = (n : ℤ) * (n + 1) - 2 := by
  have := dHi_spec hn
  unfold dLo dHi at *
  omega

theorem optimal_rowDist_eq_lo_or_hi (hn : n % 3 = 1) (h : IsLatin L)
    (hopt : imbalance L = (4 * n * (n - 1) / 9 : ℚ)) (a b : Fin n) (hab : a ≠ b) :
    rowDist L a b = dLo n ∨ rowDist L a b = dHi n := by
  have hv := optimal_rowDist_two_values hn h hopt a b hab
  have hl := dLo_spec hn
  have hh := dHi_spec hn
  omega

theorem distance_levels_mod_four (hn : n % 3 = 1) (he : Even n) :
    dHi n ≡ (n : ℤ) * (n - 1) [ZMOD 4] ∧
    dLo n ≡ (n : ℤ) * (n - 1) + 2 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := he
  have hk' : (n : ℤ) = 2 * (k : ℤ) := by omega
  have hh := dHi_spec hn
  have hl := dLo_spec hn
  have hpoly : (n : ℤ) * (n + 1) + 4 - 3 * ((n : ℤ) * (n - 1)) =
      4 * (-2 * (k : ℤ)^2 + 2 * k + 1) := by rw [hk']; ring
  unfold Int.ModEq
  omega

/-- Every nonidentity involution contributes the high distance at optimal imbalance. -/
theorem optimal_cayley_involution_eq_hi (e : Fin N ≃ G) (π : G ≃ Fin N)
    (hn : N % 3 = 1) (hopt : imbalance (cayleySquare e π) = (4 * N * (N - 1) / 9 : ℚ))
    {t : G} (ht : t ≠ 1) (ht₂ : t * t = 1) : cayleyDist π t = dHi N := by
  have ho : orderOf t = 2 := orderOf_eq_prime (by simpa [pow_two] using ht₂) ht
  have hd := orderOf_dvd_card (x := t)
  rw [ho] at hd
  have he := (distance_levels_mod_four hn (even_iff_two_dvd.mpr hd)).2
  have hp := involution_cayleyDist_mod_four π ht ht₂
  have hv := optimal_rowDist_eq_lo_or_hi hn (cayleySquare_isLatin e π) hopt
    (e.symm 1) (e.symm (1 * t)) (by simpa using Ne.symm ht)
  rw [rowDist_cayleySquare] at hv
  unfold Int.ModEq at he hp
  omega

noncomputable def displacementPairs (e : Fin N ≃ G) (S : Finset G) : Finset (Fin N × Fin N) := by
  classical
  exact univ.filter fun p => p.1 < p.2 ∧ (e p.1)⁻¹ * e p.2 ∈ S

theorem twice_card_displacementPairs (e : Fin N ≃ G) (S : Finset G)
    (h₁ : (1 : G) ∉ S) (hinv : ∀ t : G, t⁻¹ ∈ S ↔ t ∈ S) :
    2 * (displacementPairs e S).card = N * S.card := by
  classical
  let f (a b : Fin N) : ℤ := if (e a)⁻¹ * e b ∈ S then 1 else 0
  have hsym (a b : Fin N) : f a b = f b a := by
    have hi := hinv ((e a)⁻¹ * e b)
    simp only [mul_inv_rev, inv_inv] at hi
    simp only [f, hi]
  have hdiag (a : Fin N) : f a a = 0 := by simp [f, h₁]
  have hsplit := symm_split f hsym
  simp only [hdiag, sum_const_zero, add_zero] at hsplit
  have htotal : (∑ a, ∑ b, f a b) = (N : ℤ) * S.card := by
    unfold f
    rw [sum_displacements e (fun _ t => if t ∈ S then 1 else 0)]
    rw [← sum_filter]
    simp
  have hfiltered : (∑ a : Fin N, ∑ b : Fin N, if a < b then f a b else 0) =
      ((displacementPairs e S).card : ℤ) := by
    simp only [displacementPairs, ← sum_boole, Fintype.sum_prod_type, f]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hab : a < b <;> simp [hab]
  rw [htotal, hfiltered] at hsplit
  exact_mod_cast hsplit.symm

theorem involution_displacementPairs_card [DecidableEq G] (e : Fin N ≃ G)
    {t : G} (ht : t ≠ 1) (ht₂ : t * t = 1) :
    (displacementPairs e {t}).card = N / 2 := by
  have h := twice_card_displacementPairs e {t} (by simpa [eq_comm] using ht)
    (involution_singleton_inv_mem ht₂)
  simp at h
  omega

theorem noninvolution_displacementPairs_card [DecidableEq G] (e : Fin N ≃ G)
    {t : G} (ht : t ≠ 1) (ht₂ : t ≠ t⁻¹) :
    (displacementPairs e {t, t⁻¹}).card = N := by
  have hi (x : G) : x⁻¹ ∈ ({t, t⁻¹} : Finset G) ↔ x ∈ ({t, t⁻¹} : Finset G) := by
    simp only [mem_insert, mem_singleton, inv_eq_iff_eq_inv, inv_inv, or_comm]
  have h := twice_card_displacementPairs e {t, t⁻¹} (by simp [eq_comm, ht]) hi
  simp [ht₂] at h
  omega

theorem displacementPairs_rowDist (e : Fin N ≃ G) (π : G ≃ Fin N)
    {a b : Fin N} {t : G} (h : (e a)⁻¹ * e b = t ∨ (e a)⁻¹ * e b = t⁻¹) :
    rowDist (cayleySquare e π) a b = cayleyDist π t := by
  have hrow : rowDist (cayleySquare e π) a b = cayleyDist π ((e a)⁻¹ * e b) := by
    simpa using rowDist_cayleySquare e π (e a) ((e a)⁻¹ * e b)
  rcases h with h | h <;> simp [hrow, h, cayleyDist_inv]

def involutions [DecidableEq G] : Finset G :=
  univ.filter fun t => t ≠ 1 ∧ t * t = 1

/-- The involution pairs fit inside the exact budget of high-distance row pairs. -/
theorem optimal_cayley_card_involutions_le [DecidableEq G] (e : Fin N ≃ G) (π : G ≃ Fin N)
    (hn : N % 3 = 1) (hopt : imbalance (cayleySquare e π) = (4 * N * (N - 1) / 9 : ℚ)) :
    (involutions (G := G)).card ≤ (N - 1) / 3 := by
  have hsym (t : G) : t⁻¹ ∈ involutions ↔ t ∈ involutions := by
    simp [involutions, ← mul_inv_rev]
  have hle : displacementPairs e involutions ⊆ highPairs (cayleySquare e π) := by
    rintro ⟨a, b⟩ hp
    simp only [displacementPairs, highPairs, mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have ht := hp.2
    simp only [involutions, mem_filter, mem_univ, true_and] at ht
    rw [displacementPairs_rowDist e π (Or.inl rfl)]
    exact optimal_cayley_involution_eq_hi e π hn hopt ht.1 ht.2
  have hd := twice_card_displacementPairs e involutions (by simp [involutions]) hsym
  have hh := optimal_highPairs_card hn (cayleySquare_isLatin e π) hopt
  have hc := card_le_card hle
  have hmul : N * (3 * (involutions (G := G)).card) ≤ N * (N - 1) := by
    rw [← mul_assoc, mul_comm N 3, mul_assoc, ← hd]
    omega
  have hpos : 0 < N := Fintype.card_pos
  have := Nat.le_of_mul_le_mul_left hmul hpos
  omega

end Group

theorem dihedral_card_involutions_ge (m : ℕ) [NeZero m] :
    m ≤ (involutions (G := DihedralGroup m)).card := by
  classical
  let f : ZMod m ↪ DihedralGroup m := ⟨DihedralGroup.sr, fun _ _ h => DihedralGroup.sr.inj h⟩
  have hs : univ.map f ⊆ involutions := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    simp only [involutions, mem_filter, mem_univ, true_and]
    refine ⟨?_, DihedralGroup.sr_mul_self i⟩
    change DihedralGroup.sr i ≠ DihedralGroup.r 0
    intro h
    cases h
  simpa [ZMod.card] using card_le_card hs

/-- Dihedral Cayley tables cannot attain the imbalance bound at orders congruent to one modulo three. -/
theorem dihedral_no_optimal_cayley (m : ℕ) (hm : 2 ≤ m) (hn : (2 * m) % 3 = 1) :
    letI : NeZero m := ⟨by omega⟩
    ∀ (e : Fin (Fintype.card (DihedralGroup m)) ≃ DihedralGroup m)
      (π : DihedralGroup m ≃ Fin (Fintype.card (DihedralGroup m))),
      imbalance (cayleySquare e π) ≠ (4 * (2 * m : ℕ) * ((2 * m : ℕ) - 1) / 9 : ℚ) := by
  let : NeZero m := ⟨by omega⟩
  intro e π h
  have hn' : Fintype.card (DihedralGroup m) % 3 = 1 := by simpa [DihedralGroup.card] using hn
  have hopt : imbalance (cayleySquare e π) =
      (4 * Fintype.card (DihedralGroup m) * (Fintype.card (DihedralGroup m) - 1) / 9 : ℚ) := by
    simpa [DihedralGroup.card] using h
  have hu := optimal_cayley_card_involutions_le e π hn' hopt
  rw [DihedralGroup.card] at hu
  have hl := dihedral_card_involutions_ge m
  omega


end SubgroupParityObstruction
