import Mathlib
import LatinImbalance.Defs

/-!
# Paley / Hadamard two-band exact zero-drift theorem

Order `n ≡ 7 (mod 12)`, `b₀ = (n-1)/2`, `b₁ = (n+1)/2`.  A symmetric `(n, b₀, (n-3)/4)`-design
`G₀` on rows (row `r` places the symbols of `G₀ r` in columns `0..b₀-1`) together with the
complementary band `G₁ r = univ \ G₀ r` (columns `b₀..n-1`) gives, under uniform proper
colourings, conditional expected row distance **exactly** `n(n+1)/3` for every pair of rows.

* Part 1: general two-band identities (`compl_card`, `compl_inter_card`, `uniform_pair_abs_avg`,
  `cross_band_avg`, `two_band_exact_zero_drift`, `two_band_rowDist_avg_eq`).
* Part 2: the Paley QR design is such a design for every prime `p ≡ 7 (mod 12)`
  (`paley_is_bibd`, `paley_two_band_zero_drift`), via the Jacobsthal sum.
* Part 3: a concrete optimal order-7 Latin square inside the Paley `3+4` fiber.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

namespace PaleyTwoBand

/-! ## Part 1. General two-band theory -/

/-- `G` is a symmetric `(n, k, λ)`-design on the rows `Fin n`: every block has `k` points and two
distinct blocks meet in `λ` points. -/
def IsSymBIBD (n k lam : ℕ) (G : Fin n → Finset (Fin n)) : Prop :=
  (∀ r, (G r).card = k) ∧ ∀ r₁ r₂, r₁ ≠ r₂ → (G r₁ ∩ G r₂).card = lam

/-- The complementary band `G₁ r = univ \ G₀ r`. -/
def compl {n : ℕ} (G₀ : Fin n → Finset (Fin n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ \ G₀ r

section General

variable {n : ℕ} {G₀ : Fin n → Finset (Fin n)}

theorem compl_card_aux (G₀ : Fin n → Finset (Fin n)) (r : Fin n) :
    (compl G₀ r).card = n - (G₀ r).card := by
  rw [compl, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]

theorem compl_card (hb : IsSymBIBD n ((n - 1) / 2) ((n - 3) / 4) G₀) (hn : n % 12 = 7)
    (r : Fin n) : (compl G₀ r).card = (n + 1) / 2 := by
  rw [compl_card_aux, hb.1]; omega

theorem compl_inter_card (hb : IsSymBIBD n ((n - 1) / 2) ((n - 3) / 4) G₀) (hn : n % 12 = 7)
    {r₁ r₂ : Fin n} (h : r₁ ≠ r₂) :
    (compl G₀ r₁ ∩ compl G₀ r₂).card = (n + 1) / 4 ∧
    (G₀ r₁ ∩ compl G₀ r₂).card + (compl G₀ r₁ ∩ G₀ r₂).card = (n + 1) / 2 := by
  have h1 := hb.1 r₁
  have h2 := hb.1 r₂
  have h12 := hb.2 r₁ r₂ h
  have hu := Finset.card_union_add_card_inter (G₀ r₁) (G₀ r₂)
  have hcu : compl G₀ r₁ ∩ compl G₀ r₂ = (G₀ r₁ ∪ G₀ r₂)ᶜ := by
    ext s; simp [compl]
  have hx1 : G₀ r₁ ∩ compl G₀ r₂ = G₀ r₁ \ G₀ r₂ := by ext s; simp [compl]
  have hx2 : compl G₀ r₁ ∩ G₀ r₂ = G₀ r₂ \ G₀ r₁ := by ext s; simp [compl]; tauto
  have hs1 := Finset.card_sdiff_add_card_inter (G₀ r₁) (G₀ r₂)
  have hs2 := Finset.card_sdiff_add_card_inter (G₀ r₂) (G₀ r₁)
  rw [Finset.inter_comm] at hs2
  have hcard : (G₀ r₁ ∪ G₀ r₂).card ≤ n := by
    simpa using Finset.card_le_univ (G₀ r₁ ∪ G₀ r₂)
  rw [hcu, Finset.card_compl, Fintype.card_fin, hx1, hx2]
  omega

/-! ### Elementary sums -/

theorem gauss_sum (b : ℕ) : ∑ i ∈ range b, (i : ℚ) = (b : ℚ) * (b - 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_abs_sub_last (b : ℕ) : ∑ i ∈ range b, |(i : ℚ) - b| = (b : ℚ) * (b + 1) / 2 := by
  have : ∀ i ∈ range b, |(i : ℚ) - b| = b - i := by
    intro i hi
    have : (i : ℚ) ≤ b := by exact_mod_cast (mem_range.mp hi).le
    rw [abs_of_nonpos (by linarith)]; ring
  rw [sum_congr rfl this, sum_sub_distrib, gauss_sum]; simp; ring

/-- `∑_{i,j<b} |i - j| = b(b-1)(b+1)/3`. -/
theorem range_pair_abs (b : ℕ) :
    ∑ i ∈ range b, ∑ j ∈ range b, |(i : ℚ) - j| = (b : ℚ) * (b - 1) * (b + 1) / 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |(_ : ℚ) - (j : ℚ)|) b, sum_add_distrib]
    rw [ih, sum_abs_sub_last]
    have : ∑ j ∈ range b, |(b : ℚ) - j| = (b : ℚ) * (b + 1) / 2 := by
      rw [← sum_abs_sub_last]; exact sum_congr rfl (fun j _ => abs_sub_comm _ _)
    rw [this]; simp; ring

theorem fin_sum2 {b b' : ℕ} (F : ℕ → ℕ → ℚ) :
    ∑ i : Fin b, ∑ j : Fin b', F i j = ∑ i ∈ range b, ∑ j ∈ range b', F i j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin b', F i j)]
  exact sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (F i) b')

/-- **`uniform_pair_abs_avg`** (sum form): `∑_{i,j : Fin b} |i - j| = b(b-1)(b+1)/3`. -/
theorem uniform_pair_abs_sum (b : ℕ) :
    ∑ i : Fin b, ∑ j : Fin b, |((i : ℕ) : ℚ) - ((j : ℕ) : ℚ)| = (b : ℚ) * (b - 1) * (b + 1) / 3 := by
  exact (fin_sum2 (fun i j => |(i : ℚ) - (j : ℚ)|)).trans (range_pair_abs b)

theorem range_offdiag_count (b : ℕ) :
    ∑ i ∈ range b, ∑ j ∈ range b, (if i ≠ j then (1 : ℚ) else 0) = (b : ℚ) * (b - 1) := by
  have : ∀ i ∈ range b, ∑ j ∈ range b, (if i ≠ j then (1 : ℚ) else 0) = b - 1 := by
    intro i hi
    have e : ∀ j, (if i ≠ j then (1 : ℚ) else 0) = 1 - if i = j then 1 else 0 := by
      intro j; split_ifs <;> simp_all
    simp_rw [e]; rw [sum_sub_distrib, sum_ite_eq]; simp [hi]
  rw [sum_congr rfl this]; simp; ring

theorem range_offdiag_abs (b : ℕ) :
    ∑ i ∈ range b, ∑ j ∈ range b, (if i ≠ j then |(i : ℚ) - j| else 0) =
      (b : ℚ) * (b - 1) * (b + 1) / 3 := by
  have e : ∀ i j : ℕ, (if i ≠ j then |(i : ℚ) - j| else 0) = |(i : ℚ) - j| := by
    intro i j; split_ifs with h
    · rfl
    · simp at h; simp [h]
  simp_rw [e]; exact range_pair_abs b

/-- **`uniform_pair_abs_avg`**: the average of `|i - j|` over the `b(b-1)` ordered pairs of
distinct columns `i ≠ j` of `Fin b` is exactly `(b+1)/3`. -/
theorem uniform_pair_abs_avg (b : ℕ) (hb : 2 ≤ b) :
    (∑ i : Fin b, ∑ j : Fin b, |((i : ℕ) : ℚ) - ((j : ℕ) : ℚ)|) /
      ((Finset.univ.filter (fun ij : Fin b × Fin b => ij.1 ≠ ij.2)).card : ℚ) =
      ((b : ℚ) + 1) / 3 := by
  have hc : ((Finset.univ.filter (fun ij : Fin b × Fin b => ij.1 ≠ ij.2)).card : ℚ) =
      (b : ℚ) * (b - 1) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    push_cast
    simp_rw [← Fin.val_ne_iff]
    exact (fin_sum2 (fun i j => if i ≠ j then (1 : ℚ) else 0)).trans (range_offdiag_count b)
  rw [uniform_pair_abs_sum, hc]
  have : (b : ℚ) * (b - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    apply mul_ne_zero <;> linarith
  rw [div_eq_iff this]; ring

/-- Cross-band sum: `∑_{i<b₀} ∑_{j<b₁} ((b₀ + j) - i) = b₀ b₁ (b₀ + b₁) / 2`. -/
theorem cross_sum (b₀ b₁ : ℕ) :
    ∑ i ∈ range b₀, ∑ j ∈ range b₁, (((b₀ : ℚ) + j) - i) =
      (b₀ : ℚ) * b₁ * (b₀ + b₁) / 2 := by
  have h : ∀ i : ℕ, ∑ j ∈ range b₁, (((b₀ : ℚ) + j) - i) =
      (b₁ : ℚ) * b₀ + (b₁ : ℚ) * (b₁ - 1) / 2 - b₁ * i := by
    intro i; rw [sum_sub_distrib, sum_add_distrib, gauss_sum]; simp
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, gauss_sum]; simp; ring

/-- **`cross_band_avg`**: the average of `(b₀ + j) - i` over `Fin b₀ × Fin b₁` is `n/2`. -/
theorem cross_band_avg (hn : n % 12 = 7) :
    (∑ i : Fin ((n - 1) / 2), ∑ j : Fin ((n + 1) / 2),
        ((((n - 1) / 2 : ℕ) : ℚ) + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ))) /
      ((((n - 1) / 2 : ℕ) : ℚ) * (((n + 1) / 2 : ℕ) : ℚ)) = (n : ℚ) / 2 := by
  rw [fin_sum2 (fun i j => ((((n - 1) / 2 : ℕ) : ℚ) + (j : ℚ) - (i : ℚ))), cross_sum]
  obtain ⟨q, rfl⟩ : ∃ q, n = 12 * q + 7 := ⟨n / 12, by omega⟩
  have e0 : (12 * q + 7 - 1) / 2 = 6 * q + 3 := by omega
  have e1 : (12 * q + 7 + 1) / 2 = 6 * q + 4 := by omega
  rw [e0, e1]; push_cast
  have : ((6 : ℚ) * q + 3) * (6 * q + 4) ≠ 0 := by positivity
  field_simp; ring

/-! ### The conditional expected distance -/

/-- Conditional expected row distance under independent uniform proper colourings of the two
bands: in-band symbols contribute `(bᵢ+1)/3`, cross-band symbols contribute `n/2`. -/
def condExpDist (G₀ : Fin n → Finset (Fin n)) (r₁ r₂ : Fin n) : ℚ :=
  ((G₀ r₁ ∩ G₀ r₂).card : ℚ) * (((((n - 1) / 2 : ℕ) : ℚ) + 1) / 3) +
  ((compl G₀ r₁ ∩ compl G₀ r₂).card : ℚ) * (((((n + 1) / 2 : ℕ) : ℚ) + 1) / 3) +
  (((G₀ r₁ ∩ compl G₀ r₂).card + (compl G₀ r₁ ∩ G₀ r₂).card : ℕ) : ℚ) * ((n : ℚ) / 2)

/-- **Main exact zero-drift theorem.** -/
theorem two_band_exact_zero_drift (hb : IsSymBIBD n ((n - 1) / 2) ((n - 3) / 4) G₀)
    (hn : n % 12 = 7) {r₁ r₂ : Fin n} (h : r₁ ≠ r₂) :
    condExpDist G₀ r₁ r₂ = (n : ℚ) * (n + 1) / 3 := by
  obtain ⟨h11, hx⟩ := compl_inter_card hb hn h
  have h00 := hb.2 r₁ r₂ h
  unfold condExpDist
  rw [h00, h11, hx]
  obtain ⟨q, rfl⟩ : ∃ q, n = 12 * q + 7 := ⟨n / 12, by omega⟩
  have e0 : (12 * q + 7 - 1) / 2 = 6 * q + 3 := by omega
  have e1 : (12 * q + 7 + 1) / 2 = 6 * q + 4 := by omega
  have e2 : (12 * q + 7 - 3) / 4 = 3 * q + 1 := by omega
  have e3 : (12 * q + 7 + 1) / 4 = 3 * q + 2 := by omega
  rw [e0, e1, e2, e3]; push_cast; ring

/-! ### Fiber-averaged row distance -/

/-- Valid ordered column pair `(c₁, c₂)` for a symbol that lies in band `x₁` of row `r₁` and band
`x₂` of row `r₂` (`xᵢ = True` means band `G₀`, i.e. columns `< b₀`).  The two columns are distinct
because two rows of a Latin square never carry the same symbol in the same column. -/
abbrev vp (b₀ : ℕ) (x₁ x₂ : Prop) (c₁ c₂ : ℕ) : Prop :=
  (c₁ < b₀ ↔ x₁) ∧ (c₂ < b₀ ↔ x₂) ∧ c₁ ≠ c₂

/-- Valid column pairs for symbol `s` in rows `r₁, r₂` of the `(G₀, G₁)` two-band fiber. -/
abbrev validPair (G₀ : Fin n → Finset (Fin n)) (r₁ r₂ s c₁ c₂ : Fin n) : Prop :=
  vp ((n - 1) / 2) (s ∈ G₀ r₁) (s ∈ G₀ r₂) (c₁ : ℕ) (c₂ : ℕ)

theorem split1 (b₀ b₁ : ℕ) (x : Prop) [Decidable x] (g : ℕ → ℚ) :
    ∑ c ∈ range (b₀ + b₁), (if (c < b₀ ↔ x) then g c else 0) =
      if x then ∑ i ∈ range b₀, g i else ∑ j ∈ range b₁, g (b₀ + j) := by
  rw [sum_range_add]
  by_cases hx : x
  · simp only [hx, iff_true, if_true]
    rw [sum_congr rfl (fun i hi => if_pos (mem_range.mp hi)),
      sum_eq_zero (fun j _ => if_neg (by omega))]; simp
  · simp only [hx, iff_false, if_false, not_lt]
    rw [sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)),
      sum_congr rfl (fun j _ => if_pos (by omega))]; simp

theorem split2 (b₀ b₁ : ℕ) (x₁ x₂ : Prop) [Decidable x₁] [Decidable x₂] (f : ℕ → ℕ → ℚ) :
    ∑ c₁ ∈ range (b₀ + b₁), ∑ c₂ ∈ range (b₀ + b₁),
        (if vp b₀ x₁ x₂ c₁ c₂ then f c₁ c₂ else 0) =
      if x₁ then
        (if x₂ then ∑ i ∈ range b₀, ∑ j ∈ range b₀, (if i ≠ j then f i j else 0)
         else ∑ i ∈ range b₀, ∑ j ∈ range b₁, (if i ≠ b₀ + j then f i (b₀ + j) else 0))
      else
        (if x₂ then ∑ i ∈ range b₁, ∑ j ∈ range b₀, (if b₀ + i ≠ j then f (b₀ + i) j else 0)
         else ∑ i ∈ range b₁, ∑ j ∈ range b₁,
           (if b₀ + i ≠ b₀ + j then f (b₀ + i) (b₀ + j) else 0)) := by
  have inner : ∀ c₁ : ℕ, ∑ c₂ ∈ range (b₀ + b₁), (if vp b₀ x₁ x₂ c₁ c₂ then f c₁ c₂ else 0) =
      if (c₁ < b₀ ↔ x₁) then
        ∑ c₂ ∈ range (b₀ + b₁), (if (c₂ < b₀ ↔ x₂) then (if c₁ ≠ c₂ then f c₁ c₂ else 0) else 0)
      else 0 := by
    intro c₁
    by_cases h : (c₁ < b₀ ↔ x₁)
    · rw [if_pos h]; refine sum_congr rfl (fun c₂ _ => ?_)
      by_cases h2 : (c₂ < b₀ ↔ x₂) <;> by_cases h3 : c₁ ≠ c₂ <;> simp [vp, h, h2, h3]
    · rw [if_neg h]; exact sum_eq_zero (fun c₂ _ => by simp [vp, h])
  simp_rw [inner, split1]
  by_cases h1 : x₁ <;> by_cases h2 : x₂ <;> simp [h1, h2]

theorem cross_abs (b₀ b₁ : ℕ) :
    ∑ i ∈ range b₀, ∑ j ∈ range b₁,
        (if i ≠ b₀ + j then |(i : ℚ) - ((b₀ + j : ℕ) : ℚ)| else 0) =
      (b₀ : ℚ) * b₁ * (b₀ + b₁) / 2 := by
  rw [← cross_sum]
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j _ => ?_))
  have hi' := mem_range.mp hi
  rw [if_pos (by omega)]
  have : (i : ℚ) ≤ b₀ + j := by exact_mod_cast (by omega : i ≤ b₀ + j)
  push_cast; rw [abs_of_nonpos (by linarith)]; ring

theorem cross_cnt (b₀ b₁ : ℕ) :
    ∑ i ∈ range b₀, ∑ j ∈ range b₁, (if i ≠ b₀ + j then (1 : ℚ) else 0) = (b₀ : ℚ) * b₁ := by
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j _ =>
    if_pos (by have := mem_range.mp hi; omega)))]
  simp

theorem cross_abs' (b₀ b₁ : ℕ) :
    ∑ i ∈ range b₁, ∑ j ∈ range b₀,
        (if b₀ + i ≠ j then |((b₀ + i : ℕ) : ℚ) - (j : ℚ)| else 0) =
      (b₀ : ℚ) * b₁ * (b₀ + b₁) / 2 := by
  rw [sum_comm, ← cross_abs]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [abs_sub_comm]; exact if_congr ne_comm rfl rfl

theorem cross_cnt' (b₀ b₁ : ℕ) :
    ∑ i ∈ range b₁, ∑ j ∈ range b₀, (if b₀ + i ≠ j then (1 : ℚ) else 0) = (b₀ : ℚ) * b₁ := by
  rw [sum_comm, ← cross_cnt]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  exact if_congr ne_comm rfl rfl

/-- Per-symbol band value: `(b₀+1)/3` in `G₀ ∩ G₀`, `(b₁+1)/3` in `G₁ ∩ G₁`, `n/2` across. -/
def bandVal (n b₀ b₁ : ℕ) (x₁ x₂ : Prop) [Decidable x₁] [Decidable x₂] : ℚ :=
  if x₁ then (if x₂ then ((b₀ : ℚ) + 1) / 3 else (n : ℚ) / 2)
  else (if x₂ then (n : ℚ) / 2 else ((b₁ : ℚ) + 1) / 3)

/-- For every band class, the sum of `|c₁ - c₂|` over valid pairs is the band value times the
number of valid pairs (i.e. the uniform average over valid pairs is the band value). -/
theorem class_identity (n b₀ b₁ : ℕ) (hn : n = b₀ + b₁) (x₁ x₂ : Prop) [Decidable x₁]
    [Decidable x₂] :
    ∑ c₁ ∈ range n, ∑ c₂ ∈ range n, (if vp b₀ x₁ x₂ c₁ c₂ then |(c₁ : ℚ) - c₂| else 0) =
      bandVal n b₀ b₁ x₁ x₂ *
        ∑ c₁ ∈ range n, ∑ c₂ ∈ range n, (if vp b₀ x₁ x₂ c₁ c₂ then (1 : ℚ) else 0) := by
  subst hn
  rw [split2 b₀ b₁ x₁ x₂ (fun c₁ c₂ => |(c₁ : ℚ) - c₂|), split2 b₀ b₁ x₁ x₂ (fun _ _ => (1 : ℚ))]
  have hFF : ∑ i ∈ range b₁, ∑ j ∈ range b₁,
      (if b₀ + i ≠ b₀ + j then |((b₀ + i : ℕ) : ℚ) - ((b₀ + j : ℕ) : ℚ)| else 0) =
      (b₁ : ℚ) * (b₁ - 1) * (b₁ + 1) / 3 := by
    rw [← range_offdiag_abs]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    push_cast; simp only [ne_eq, Nat.add_left_cancel_iff, add_sub_add_left_eq_sub]
  have hFFc : ∑ i ∈ range b₁, ∑ j ∈ range b₁, (if b₀ + i ≠ b₀ + j then (1 : ℚ) else 0) =
      (b₁ : ℚ) * (b₁ - 1) := by
    rw [← range_offdiag_count]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    simp only [ne_eq, Nat.add_left_cancel_iff]
  unfold bandVal
  by_cases h1 : x₁ <;> by_cases h2 : x₂ <;> simp only [h1, h2, if_true, if_false]
  · rw [range_offdiag_abs, range_offdiag_count]; ring
  · rw [cross_abs, cross_cnt]; push_cast; ring
  · rw [cross_abs', cross_cnt']; push_cast; ring
  · rw [hFF, hFFc]; ring

/-- Expanding the row distance symbol by symbol (valid for any square). -/
theorem rowDist_eq_sum_symbols (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) :
    (rowDist L r₁ r₂ : ℚ) = ∑ s : Fin n, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
      (if L r₁ c₁ = s ∧ L r₂ c₂ = s then |((c₁ : ℕ) : ℚ) - ((c₂ : ℕ) : ℚ)| else 0) := by
  simp only [rowDist, Int.cast_sum]
  symm
  rw [sum_comm]; refine sum_congr rfl (fun c₁ _ => ?_)
  rw [sum_comm]; refine sum_congr rfl (fun c₂ _ => ?_)
  by_cases heq : L r₁ c₁ = L r₂ c₂
  · rw [if_pos heq, sum_eq_single (L r₁ c₁)]
    · simp [heq]
    · intro s _ hs; rw [if_neg]; rintro ⟨h1, _⟩; exact hs h1.symm
    · simp
  · rw [if_neg heq]; apply sum_eq_zero; intro s _; rw [if_neg]
    rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)

/-- In a Latin square each symbol occurs once in each row, so it contributes exactly one column
pair to `rowDist`. -/
theorem latin_pair_count (L : Fin n → Fin n → Fin n) (hL : IsLatin L) (r₁ r₂ s : Fin n) :
    ∑ c₁ : Fin n, ∑ c₂ : Fin n, (if L r₁ c₁ = s ∧ L r₂ c₂ = s then (1 : ℚ) else 0) = 1 := by
  have row : ∀ r, ∑ c : Fin n, (if L r c = s then (1 : ℚ) else 0) = 1 := by
    intro r
    rw [Fintype.sum_bijective (L r) (hL.1 r) (fun c => if L r c = s then (1 : ℚ) else 0)
      (fun y => if y = s then (1 : ℚ) else 0) (fun _ => rfl)]
    simp
  have e : ∀ c₁ c₂ : Fin n, (if L r₁ c₁ = s ∧ L r₂ c₂ = s then (1 : ℚ) else 0) =
      (if L r₁ c₁ = s then (1 : ℚ) else 0) * (if L r₂ c₂ = s then (1 : ℚ) else 0) := by
    intro c₁ c₂; split_ifs <;> simp_all
  simp_rw [e]; rw [← sum_mul_sum, row, row, one_mul]

theorem count_swap {ι : Type*} [Fintype ι] (P : ι → Fin n → Fin n → Prop)
    [∀ k c₁ c₂, Decidable (P k c₁ c₂)] (g : Fin n → Fin n → ℚ) :
    ∑ k : ι, ∑ c₁ : Fin n, ∑ c₂ : Fin n, (if P k c₁ c₂ then g c₁ c₂ else 0) =
      ∑ c₁ : Fin n, ∑ c₂ : Fin n,
        ((Finset.univ.filter (fun k => P k c₁ c₂)).card : ℚ) * g c₁ c₂ := by
  rw [sum_comm]; refine sum_congr rfl (fun c₁ _ => ?_)
  rw [sum_comm]; refine sum_congr rfl (fun c₂ _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **`two_band_rowDist_avg_eq`**: for any (nonempty, finite) family of Latin squares whose
per-symbol marginal on the column pair `(pos(r₁,s), pos(r₂,s))` is uniform over the valid pairs of
the `(G₀, G₁)` two-band fiber (distinct columns of `G₀` / of `G₁` for in-band symbols, `Fin b₀ ×
Fin b₁` for cross-band symbols), the family average of `rowDist L r₁ r₂` is exactly `n(n+1)/3`. -/
theorem two_band_rowDist_avg_eq (hb : IsSymBIBD n ((n - 1) / 2) ((n - 3) / 4) G₀)
    (hn : n % 12 = 7) {r₁ r₂ : Fin n} (h : r₁ ≠ r₂)
    {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → Fin n → Fin n → Fin n)
    (hL : ∀ k, IsLatin (L k))
    (hunif : ∀ s : Fin n, ∃ m : ℕ, ∀ c₁ c₂ : Fin n,
      (Finset.univ.filter (fun k => L k r₁ c₁ = s ∧ L k r₂ c₂ = s)).card =
        if validPair G₀ r₁ r₂ s c₁ c₂ then m else 0) :
    (∑ k : ι, (rowDist (L k) r₁ r₂ : ℚ)) / (Fintype.card ι : ℚ) = (n : ℚ) * (n + 1) / 3 := by
  choose m hm using hunif
  have hnb : n = (n - 1) / 2 + (n + 1) / 2 := by omega
  -- per symbol: `W s = bandVal * V s`
  let V : Fin n → ℚ := fun s => ∑ c₁ : Fin n, ∑ c₂ : Fin n,
    (if validPair G₀ r₁ r₂ s c₁ c₂ then (1 : ℚ) else 0)
  let W : Fin n → ℚ := fun s => ∑ c₁ : Fin n, ∑ c₂ : Fin n,
    (if validPair G₀ r₁ r₂ s c₁ c₂ then |((c₁ : ℕ) : ℚ) - ((c₂ : ℕ) : ℚ)| else 0)
  let val : Fin n → ℚ := fun s =>
    bandVal n ((n - 1) / 2) ((n + 1) / 2) (s ∈ G₀ r₁) (s ∈ G₀ r₂)
  have hWV : ∀ s, W s = val s * V s := by
    intro s
    have := class_identity n ((n - 1) / 2) ((n + 1) / 2) hnb (s ∈ G₀ r₁) (s ∈ G₀ r₂)
    rw [← fin_sum2 (fun c₁ c₂ => if vp ((n - 1) / 2) (s ∈ G₀ r₁) (s ∈ G₀ r₂) c₁ c₂
          then |(c₁ : ℚ) - c₂| else 0),
      ← fin_sum2 (fun c₁ c₂ => if vp ((n - 1) / 2) (s ∈ G₀ r₁) (s ∈ G₀ r₂) c₁ c₂
          then (1 : ℚ) else 0)] at this
    exact this
  -- the family size is `m s * V s` for every symbol
  have hcard : ∀ s, (Fintype.card ι : ℚ) = (m s : ℚ) * V s := by
    intro s
    have h1 := count_swap (fun k c₁ c₂ => L k r₁ c₁ = s ∧ L k r₂ c₂ = s) (fun _ _ => (1 : ℚ))
    simp only [latin_pair_count _ (hL _), sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
    rw [h1, mul_sum]; refine sum_congr rfl (fun c₁ _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun c₂ _ => ?_)
    rw [hm]; split_ifs <;> simp
  -- total row distance is `∑ m s * W s`
  have htot : ∑ k : ι, (rowDist (L k) r₁ r₂ : ℚ) = ∑ s, (m s : ℚ) * W s := by
    simp_rw [rowDist_eq_sum_symbols]
    rw [sum_comm]; refine sum_congr rfl (fun s _ => ?_)
    rw [count_swap (fun k c₁ c₂ => L k r₁ c₁ = s ∧ L k r₂ c₂ = s)
      (fun c₁ c₂ => |((c₁ : ℕ) : ℚ) - ((c₂ : ℕ) : ℚ)|), mul_sum]
    refine sum_congr rfl (fun c₁ _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun c₂ _ => ?_)
    rw [hm]; split_ifs <;> simp
  -- sum of band values is `condExpDist`
  have hval : ∑ s, val s = condExpDist G₀ r₁ r₂ := by
    have e : ∀ s, val s =
        (if s ∈ G₀ r₁ ∩ G₀ r₂ then (((((n - 1) / 2 : ℕ) : ℚ) + 1) / 3) else 0) +
        (if s ∈ compl G₀ r₁ ∩ compl G₀ r₂ then (((((n + 1) / 2 : ℕ) : ℚ) + 1) / 3) else 0) +
        (if s ∈ G₀ r₁ ∩ compl G₀ r₂ then (n : ℚ) / 2 else 0) +
        (if s ∈ compl G₀ r₁ ∩ G₀ r₂ then (n : ℚ) / 2 else 0) := by
      intro s
      simp only [val, bandVal, compl, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases h1 : s ∈ G₀ r₁ <;> by_cases h2 : s ∈ G₀ r₂ <;> simp [h1, h2]
    simp_rw [e]
    simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, condExpDist]
    push_cast; ring
  have hne : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [htot, ← two_band_exact_zero_drift hb hn h, ← hval, div_eq_iff hne, sum_mul]
  refine sum_congr rfl (fun s _ => ?_)
  rw [hWV, hcard s]; ring

end General

/-! ## Part 2. The Paley QR design for primes `p ≡ 7 (mod 12)` -/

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

instance neZero_of_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- The Paley QR design on `Fin p`: `s ∈ paleyG0 p r ↔ s - r` is a nonzero square mod `p`. -/
def paleyG0 (p : ℕ) [NeZero p] : Fin p → Finset (Fin p) := fun r =>
  Finset.univ.filter (fun s => IsSquare (((s : ℕ) : ZMod p) - ((r : ℕ) : ZMod p)) ∧ s ≠ r)

section PaleyZMod

variable (p : ℕ) [Fact p.Prime]

theorem finCast_bijective : Function.Bijective (fun s : Fin p => ((s : ℕ) : ZMod p)) := by
  rw [Fintype.bijective_iff_injective_and_card, ZMod.card, Fintype.card_fin]
  refine ⟨fun a b h => ?_, rfl⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at this
  exact Fin.ext this

theorem paley_card_int (r : Fin p) :
    ((paleyG0 p r).card : ℤ) = ∑ x : ZMod p, Jsq x := by
  have hinj := (finCast_bijective p).injective
  rw [paleyG0, card_filter, Nat.cast_sum]
  rw [Fintype.sum_bijective _ (finCast_bijective p) _
    (fun x : ZMod p => Jsq (x - ((r : ℕ) : ZMod p))) ?_]
  · exact Fintype.sum_equiv (Equiv.subRight ((r : ℕ) : ZMod p)) _ _ (fun _ => rfl)
  · intro s
    have : s ≠ r ↔ ((s : ℕ) : ZMod p) - ((r : ℕ) : ZMod p) ≠ 0 := by
      rw [sub_ne_zero]; exact hinj.ne_iff.symm
    simp only [Jsq, this]; split_ifs <;> simp

theorem paley_inter_card_int {r₁ r₂ : Fin p} (h : r₁ ≠ r₂) :
    ((paleyG0 p r₁ ∩ paleyG0 p r₂).card : ℤ) =
      ∑ y : ZMod p, Jsq y * Jsq (y + (((r₁ : ℕ) : ZMod p) - ((r₂ : ℕ) : ZMod p))) := by
  have hinj := (finCast_bijective p).injective
  rw [paleyG0, paleyG0, ← filter_and, card_filter, Nat.cast_sum]
  rw [Fintype.sum_bijective _ (finCast_bijective p) _
    (fun x : ZMod p => Jsq (x - ((r₁ : ℕ) : ZMod p)) * Jsq (x - ((r₂ : ℕ) : ZMod p))) ?_]
  · refine Fintype.sum_equiv (Equiv.subRight ((r₁ : ℕ) : ZMod p)) _ _ (fun x => ?_)
    simp only [Equiv.subRight_apply]
    rw [show x - ((r₁ : ℕ) : ZMod p) + (((r₁ : ℕ) : ZMod p) - ((r₂ : ℕ) : ZMod p)) =
      x - ((r₂ : ℕ) : ZMod p) by ring]
  · intro s
    have h1 : s ≠ r₁ ↔ ((s : ℕ) : ZMod p) - ((r₁ : ℕ) : ZMod p) ≠ 0 := by
      rw [sub_ne_zero]; exact hinj.ne_iff.symm
    have h2 : s ≠ r₂ ↔ ((s : ℕ) : ZMod p) - ((r₂ : ℕ) : ZMod p) ≠ 0 := by
      rw [sub_ne_zero]; exact hinj.ne_iff.symm
    simp only [Jsq, h1, h2]
    split_ifs <;> simp_all

/-- **`paley_is_bibd`**: for every prime `p ≡ 7 (mod 12)` the Paley QR design is a symmetric
`(p, (p-1)/2, (p-3)/4)`-design. (Only `p ≡ 3 (mod 4)` is used.) -/
theorem paley_is_bibd (hp : p % 12 = 7) : IsSymBIBD p ((p - 1) / 2) ((p - 3) / 4) (paleyG0 p) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  refine ⟨fun r => ?_, fun r₁ r₂ h => ?_⟩
  · have h1 := paley_card_int p r
    have h2 := sum_Jsq hF
    rw [ZMod.card, ← h1] at h2
    omega
  · have hinj := (finCast_bijective p).injective
    have ht : ((r₁ : ℕ) : ZMod p) - ((r₂ : ℕ) : ZMod p) ≠ 0 := by
      rw [sub_ne_zero]; exact hinj.ne h
    have h1 := paley_inter_card_int p h
    have h2 := sum_JJ hF hneg _ ht
    rw [ZMod.card, ← h1] at h2
    omega

/-- **`paley_two_band_zero_drift`**: for every prime `p ≡ 7 (mod 12)` and every pair of distinct
rows, the two-band conditional expected row distance of the Paley design is exactly
`p(p+1)/3`. -/
theorem paley_two_band_zero_drift (hp : p % 12 = 7) {r₁ r₂ : Fin p} (h : r₁ ≠ r₂) :
    condExpDist (paleyG0 p) r₁ r₂ = (p : ℚ) * (p + 1) / 3 :=
  two_band_exact_zero_drift (paley_is_bibd p hp) hp h

/-- Fiber-averaged version for the Paley design. -/
theorem paley_two_band_rowDist_avg_eq (hp : p % 12 = 7) {r₁ r₂ : Fin p} (h : r₁ ≠ r₂)
    {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → Fin p → Fin p → Fin p)
    (hL : ∀ k, IsLatin (L k))
    (hunif : ∀ s : Fin p, ∃ m : ℕ, ∀ c₁ c₂ : Fin p,
      (Finset.univ.filter (fun k => L k r₁ c₁ = s ∧ L k r₂ c₂ = s)).card =
        if validPair (paleyG0 p) r₁ r₂ s c₁ c₂ then m else 0) :
    (∑ k : ι, (rowDist (L k) r₁ r₂ : ℚ)) / (Fintype.card ι : ℚ) = (p : ℚ) * (p + 1) / 3 :=
  two_band_rowDist_avg_eq (paley_is_bibd p hp) hp h L hL hunif

end PaleyZMod

/-! ## Part 3. Concrete Fano `(7,3,1)` two-band optimal witness -/

/-- An optimal Latin square of order 7 inside the Paley `3 + 4` fiber
(row `r` has the symbols `{r+1, r+2, r+4}` in columns `0, 1, 2`). -/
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

theorem fano_in_paley_fiber : ∀ r c : Fin 7, ((c : ℕ) < 3 ↔ fanoL r c ∈ paleyG0 7 r) := by
  decide +kernel

theorem fano_imbalance : imbalance fanoL = 4 * 7 * 6 / 9 := by
  have h : (∑ r₁ : Fin 7, ∑ r₂ : Fin 7,
      if r₁ < r₂ then |3 * rowDist fanoL r₁ r₂ - ((7 : ℕ) : ℤ) * ((7 : ℕ) + 1)| else 0) = 56 := by
    decide +kernel
  unfold imbalance
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h' ⊢
  rw [show (7 : ℚ) * (7 + 1) = 56 by norm_num, h']; norm_num

/-- **Fano bonus**: an explicit optimal (`I = 4·7·6/9`) Latin square of order 7 lying in the
Paley `3 + 4` two-band fiber. -/
theorem fano_two_band_optimal :
    IsLatin fanoL ∧ (∀ r c : Fin 7, ((c : ℕ) < 3 ↔ fanoL r c ∈ paleyG0 7 r)) ∧
      imbalance fanoL = 4 * 7 * 6 / 9 :=
  ⟨fano_isLatin, fano_in_paley_fiber, fano_imbalance⟩

end PaleyTwoBand

/-! ## Axiom audit -/
