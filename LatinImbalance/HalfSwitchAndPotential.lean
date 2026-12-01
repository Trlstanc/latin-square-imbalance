import LatinImbalance.Defs

/-!
# Claude track 5: half-switch theorem, quadratic potential, reversible-trade inequality

Target: `aist-latin-square-imbalance-1-mod-3.R1.H2`. Uses the exact definitions `IsLatin`,
`rowDist`, `imbalance` of `OMAStatements.S_aist_latin_square_imbalance_1_mod_3`.
Sorry-free, no native kernel shortcuts; axioms `[propext, Classical.choice, Quot.sound]` only.

## Theorem 1 (central-involution half-switch)
`G` is a group, `g : Fin n ≃ G` a column ordering, `cayley g r c = r * g c`.
`gN g k = g ⟨k, _⟩`. For `j < a` (`2a < n`) the columns `2j+1, 2j+2` form a `z`-pair
(`hpair`), and `tP g j = g(2j+1) · g(0)⁻¹` is an involution different from `z` (`hT2`, `hTz`;
`tP g j ≠ 1` holds automatically). The selector `ch j : G → Bool` is `z`-invariant and
`ch j (r * tⱼ) = !ch j r` (`selector_exists` shows such a selector always exists).
`halfSwitch hn g S ch` swaps columns `2i+1 ↔ 2i+2` in row `r` iff `i ∈ S ∧ ch i r`.
* `halfSwitch_isLatin`: the result is Latin.
* `halfSwitch_rowDist`: `d'(r₁,r₂) = d(r₁,r₂) + ∑_{i∈S} εᵢ(r₁⁻¹ r₂)`, where `εᵢ(t) = +2` if
  `t = tᵢ`, `-2` if `t = z tᵢ`, `0` otherwise (`eps`). With `tP_disjoint`, this gives
  `halfSwitch_rowDist_cases`.

Proof idea: `d = ∑_c |c - π c|` for the matching permutation `π`. A single transposition
`(p p+1)` changes this sum by `sd(π p) - sd(π (p+1))` (`sum_swap_left/right`). Here `sd` is
the side (left or right) of the pair. Because every earlier/later `z`-pair stays inside its own
pair of columns, it never changes sides. So only column `0` (symbol `g 0`) and the far-right
position of `z · g 0` can contribute (`key_K`). The two toggles of pair `i` add up to `εᵢ`
(`contrib`).

## Theorem 2 (quadratic potential)
`quadPot L = ∑_{r₁<r₂} (3d - n(n+1))²`, `Ψ L = quadPot L / 9`.
`rowDist_parity`, `x_mod_six`, `quadPot_ge`, `quadPot_eq_iff`, `Ψ_ge`, `Ψ_eq_iff`.
The lemmas `row_sum`, `double_sum`, `symm_split`, `pos`, `rowDist_eq`, `pos_bij`,
`rowDist_even`, `total` are copied verbatim from the merged proof
`proofs/aist-latin-square-imbalance-1-mod-3.R1.H1.lean`.

## Theorem 3 (reversible trade local minimality)
`trade_local_min` (ℚ), `trade_local_min_int` (ℤ), `trade_four_cycle`.
-/

namespace ClaudeTrack5

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

/-! # Part 1: half-switch -/

section HalfSwitch

/-- `swapNat a b c`: swap columns `2j+1 ↔ 2j+2` (`j < a`) whenever `b j = true`. -/
def swapNat (a : ℕ) (b : ℕ → Bool) (c : ℕ) : ℕ :=
  if 1 ≤ c ∧ c ≤ 2 * a ∧ b ((c - 1) / 2) = true then
    (if c % 2 = 1 then c + 1 else c - 1) else c

lemma swapNat_odd {a j : ℕ} (b : ℕ → Bool) (hj : j < a) :
    swapNat a b (2 * j + 1) = if b j then 2 * j + 2 else 2 * j + 1 := by
  have h1 : (2 * j + 1 - 1) / 2 = j := by omega
  unfold swapNat; rw [h1]
  cases b j
  · simp
  · simp; omega

lemma swapNat_even {a j : ℕ} (b : ℕ → Bool) (hj : j < a) :
    swapNat a b (2 * j + 2) = if b j then 2 * j + 1 else 2 * j + 2 := by
  have h1 : (2 * j + 2 - 1) / 2 = j := by omega
  unfold swapNat; rw [h1]
  cases b j
  · simp
  · simp; omega

lemma swapNat_out {a c : ℕ} (b : ℕ → Bool) (hc : c = 0 ∨ 2 * a < c) : swapNat a b c = c := by
  unfold swapNat; rw [if_neg (by omega)]

lemma cases_col (a c : ℕ) : c = 0 ∨ 2 * a < c ∨ ∃ j < a, (c = 2 * j + 1 ∨ c = 2 * j + 2) := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  by_cases h1 : 2 * a < c
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr ⟨(c - 1) / 2, by omega, by omega⟩)

lemma swapNat_invol (a : ℕ) (b : ℕ → Bool) (c : ℕ) : swapNat a b (swapNat a b c) = c := by
  rcases cases_col a c with h | h | ⟨j, hj, rfl | rfl⟩
  · rw [swapNat_out b (Or.inl h), swapNat_out b (Or.inl h)]
  · rw [swapNat_out b (Or.inr h), swapNat_out b (Or.inr h)]
  · cases hbj : b j <;> simp [swapNat_odd b hj, swapNat_even b hj, hbj]
  · cases hbj : b j <;> simp [swapNat_odd b hj, swapNat_even b hj, hbj]

lemma swapNat_lt {a n c : ℕ} (b : ℕ → Bool) (hn : 2 * a < n) (hc : c < n) : swapNat a b c < n := by
  unfold swapNat; split_ifs <;> omega

lemma swapNat_false (a c : ℕ) : swapNat a (fun _ => false) c = c := by
  unfold swapNat; simp

/-- the transposition `2i+1 ↔ 2i+2` on `ℕ`. -/
def tauNat (i c : ℕ) : ℕ := if c = 2 * i + 1 then 2 * i + 2 else if c = 2 * i + 2 then 2 * i + 1 else c

lemma swapNat_update {a i : ℕ} {b : ℕ → Bool} (hi : i < a) (hb : b i = false) (c : ℕ) :
    swapNat a (Function.update b i true) c = swapNat a b (tauNat i c) ∧
    swapNat a (Function.update b i true) c = tauNat i (swapNat a b c) := by
  rcases cases_col a c with h | h | ⟨j, hj, rfl | rfl⟩
  · have ht : tauNat i c = c := by unfold tauNat; split_ifs <;> omega
    rw [ht, swapNat_out _ (Or.inl h), swapNat_out _ (Or.inl h), ht]; exact ⟨rfl, rfl⟩
  · have ht : tauNat i c = c := by unfold tauNat; split_ifs <;> omega
    rw [ht, swapNat_out _ (Or.inr h), swapNat_out _ (Or.inr h), ht]; exact ⟨rfl, rfl⟩
  · by_cases hji : j = i
    · subst hji
      have ht : tauNat j (2 * j + 1) = 2 * j + 2 := by unfold tauNat; simp
      rw [ht, swapNat_odd _ hj, swapNat_even _ hj, swapNat_odd _ hj, hb]
      simp [tauNat]
    · have ht : tauNat i (2 * j + 1) = 2 * j + 1 := by unfold tauNat; split_ifs <;> omega
      rw [ht, swapNat_odd _ hj, swapNat_odd _ hj, Function.update_of_ne hji]
      refine ⟨rfl, ?_⟩
      split_ifs <;> (unfold tauNat; split_ifs <;> omega)
  · by_cases hji : j = i
    · subst hji
      have ht : tauNat j (2 * j + 2) = 2 * j + 1 := by unfold tauNat; simp
      rw [ht, swapNat_odd _ hj, swapNat_even _ hj, swapNat_even _ hj, hb]
      simp [tauNat]
    · have ht : tauNat i (2 * j + 2) = 2 * j + 2 := by unfold tauNat; split_ifs <;> omega
      rw [ht, swapNat_even _ hj, swapNat_even _ hj, Function.update_of_ne hji]
      refine ⟨rfl, ?_⟩
      split_ifs <;> (unfold tauNat; split_ifs <;> omega)

variable {n : ℕ}

/-- Row column-permutation on `Fin n`. -/
def sw {a : ℕ} (hn : 2 * a < n) (b : ℕ → Bool) (c : Fin n) : Fin n :=
  ⟨swapNat a b c, swapNat_lt b hn c.2⟩

lemma sw_invol {a : ℕ} (hn : 2 * a < n) (b : ℕ → Bool) (c : Fin n) : sw hn b (sw hn b c) = c :=
  Fin.ext (swapNat_invol a b c)

/-- the side function `sd q x = 1` if `x ≤ q`, else `-1`. -/
def sd (q x : ℤ) : ℤ := if x ≤ q then 1 else -1

lemma phi_eval (q x : ℤ) : |x - (q + 1)| - |x - q| = sd q x := by
  unfold sd
  split_ifs with h
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Core swap lemma. -/
lemma sum_swap_core (τ : Fin n → Fin n) (p p' : Fin n) (hpp : (p' : ℤ) = (p : ℤ) + 1)
    (h1 : τ p = p') (h2 : τ p' = p) (h3 : ∀ c, c ≠ p → c ≠ p' → τ c = c) (f : Fin n → ℤ) :
    ∑ c, |f c - (τ c : ℤ)| = ∑ c, |f c - (c : ℤ)| + (sd p (f p) - sd p (f p')) := by
  have hne : p ≠ p' := by intro h; rw [h] at hpp; omega
  have key : ∑ c, (|f c - (τ c : ℤ)| - |f c - (c : ℤ)|) =
      (|f p - (τ p : ℤ)| - |f p - (p : ℤ)|) + (|f p' - (τ p' : ℤ)| - |f p' - (p' : ℤ)|) :=
    Fintype.sum_eq_add p p' hne (fun c ⟨hc, hc'⟩ => by rw [h3 c hc hc']; ring)
  rw [sum_sub_distrib, h1, h2, hpp] at key
  have e1 := phi_eval (p : ℤ) (f p)
  have e2 := phi_eval (p : ℤ) (f p')
  linarith

/-- Toggling the left row. -/
lemma sum_swap_left (τ : Fin n → Fin n) (hτ : ∀ c, τ (τ c) = c) (p p' : Fin n)
    (hpp : (p' : ℤ) = (p : ℤ) + 1)
    (h1 : τ p = p') (h2 : τ p' = p) (h3 : ∀ c, c ≠ p → c ≠ p' → τ c = c) (π : Fin n → Fin n) :
    ∑ c : Fin n, |((c : ℕ) : ℤ) - (π (τ c) : ℤ)| = ∑ c : Fin n, |((c : ℕ) : ℤ) - (π c : ℤ)| + (sd p (π p) - sd p (π p')) := by
  let E : Fin n ≃ Fin n := ⟨τ, τ, hτ, hτ⟩
  rw [← Equiv.sum_comp E]
  have : ∀ c, |((E c : Fin n) : ℤ) - (π (τ (E c)) : ℤ)| = |(π c : ℤ) - (τ c : ℤ)| := by
    intro c; simp only [E, Equiv.coe_fn_mk, hτ]; rw [abs_sub_comm]
  simp_rw [this]
  rw [sum_swap_core τ p p' hpp h1 h2 h3 (fun c => (π c : ℤ))]
  congr 1; apply sum_congr rfl; intro c _; rw [abs_sub_comm]

/-- Toggling the right row. -/
lemma sum_swap_right (τ : Fin n → Fin n) (p p' : Fin n)
    (hpp : (p' : ℤ) = (p : ℤ) + 1)
    (h1 : τ p = p') (h2 : τ p' = p) (h3 : ∀ c, c ≠ p → c ≠ p' → τ c = c) (π π' : Fin n → Fin n)
    (hl : ∀ c, π' (π c) = c) (hr : ∀ c, π (π' c) = c) :
    ∑ c : Fin n, |((c : ℕ) : ℤ) - (τ (π c) : ℤ)| = ∑ c : Fin n, |((c : ℕ) : ℤ) - (π c : ℤ)| + (sd p (π' p) - sd p (π' p')) := by
  let E : Fin n ≃ Fin n := ⟨π', π, hr, hl⟩
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E (fun c : Fin n => |((c : ℕ) : ℤ) - (π c : ℤ)|)]
  simp only [E, Equiv.coe_fn_mk, hr]
  exact sum_swap_core τ p p' hpp h1 h2 h3 (fun c => (π' c : ℤ))


section Group

variable {G : Type*} [Group G]

/-- `gN g k = g k` for `k < n` (junk `1` otherwise). -/
def gN (g : Fin n ≃ G) (k : ℕ) : G := if h : k < n then g ⟨k, h⟩ else 1

lemma gN_eq (g : Fin n ≃ G) {k : ℕ} (h : k < n) : gN g k = g ⟨k, h⟩ := dif_pos h

lemma g_eq_gN (g : Fin n ≃ G) (c : Fin n) {k : ℕ} (hk : k < n) : g c = gN g k ↔ (c : ℕ) = k := by
  rw [gN_eq g hk, g.apply_eq_iff_eq, Fin.ext_iff]

/-- Row distance of a `G`-valued array (same formula as `rowDist`). -/
def distG [DecidableEq G] (L : G → Fin n → G) (r₁ r₂ : G) : ℤ :=
  ∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |((c₁ : ℕ) : ℤ) - ((c₂ : ℕ) : ℤ)| else 0

lemma distG_perm [DecidableEq G] (g : Fin n ≃ G) (σ : G → Fin n → Fin n) (hσ : ∀ r c, σ r (σ r c) = c)
    (r₁ r₂ : G) :
    distG (fun r c => r * g (σ r c)) r₁ r₂ =
      ∑ c : Fin n, |((c : ℕ) : ℤ) - ((σ r₂ (g.symm (r₂⁻¹ * r₁ * g (σ r₁ c))) : ℕ) : ℤ)| := by
  unfold distG
  apply sum_congr rfl; intro c₁ _
  have hc : ∀ c₂ : Fin n, (r₁ * g (σ r₁ c₁) = r₂ * g (σ r₂ c₂)) ↔
      (σ r₂ (g.symm (r₂⁻¹ * r₁ * g (σ r₁ c₁))) = c₂) := by
    intro c₂
    constructor
    · intro h
      have : r₂⁻¹ * r₁ * g (σ r₁ c₁) = g (σ r₂ c₂) := by rw [mul_assoc, h]; group
      rw [this, Equiv.symm_apply_apply, hσ]
    · intro h
      rw [← h, hσ, Equiv.apply_symm_apply]; group
  simp_rw [hc]; simp

variable {a : ℕ} (hn : 2 * a < n) (g : Fin n ≃ G)

/-- `D(b₁, b₂, w) = ∑_c |c - σ₂ (g⁻¹ (w · g (σ₁ c)))|`. -/
def Dfun (b₁ b₂ : ℕ → Bool) (w : G) : ℤ :=
  ∑ c : Fin n, |((c : ℕ) : ℤ) - ((sw hn b₂ (g.symm (w * g (sw hn b₁ c))) : ℕ) : ℤ)|

include hn in
lemma tau_lt {i : ℕ} (hi : i < a) (c : Fin n) : tauNat i c < n := by
  have := c.2; unfold tauNat; split_ifs <;> omega

/-- the transposition on `Fin n` -/
def tauF {i : ℕ} (hi : i < a) (c : Fin n) : Fin n := ⟨tauNat i c, tau_lt hn hi c⟩

lemma tauF_props {i : ℕ} (hi : i < a) :
    (∀ c, tauF hn hi (tauF hn hi c) = c) ∧
    tauF hn hi ⟨2 * i + 1, by omega⟩ = ⟨2 * i + 2, by omega⟩ ∧
    tauF hn hi ⟨2 * i + 2, by omega⟩ = ⟨2 * i + 1, by omega⟩ ∧
    (∀ c, c ≠ ⟨2 * i + 1, by omega⟩ → c ≠ ⟨2 * i + 2, by omega⟩ → tauF hn hi c = c) := by
  refine ⟨fun c => ?_, ?_, ?_, fun c h1 h2 => ?_⟩
  · apply Fin.ext; simp only [tauF, tauNat]; split_ifs <;> omega
  · apply Fin.ext; simp [tauF, tauNat]
  · apply Fin.ext; simp [tauF, tauNat]
  · apply Fin.ext
    have h1' : (c : ℕ) ≠ 2 * i + 1 := fun h => h1 (Fin.ext h)
    have h2' : (c : ℕ) ≠ 2 * i + 2 := fun h => h2 (Fin.ext h)
    simp only [tauF, tauNat]; split_ifs <;> omega

lemma sw_update {i : ℕ} (hi : i < a) {b : ℕ → Bool} (hb : b i = false) (c : Fin n) :
    sw hn (Function.update b i true) c = sw hn b (tauF hn hi c) ∧
    sw hn (Function.update b i true) c = tauF hn hi (sw hn b c) :=
  ⟨Fin.ext (swapNat_update hi hb c).1, Fin.ext (swapNat_update hi hb c).2⟩

lemma sw_p {i : ℕ} (hi : i < a) {b : ℕ → Bool} (hb : b i = false) :
    sw hn b ⟨2 * i + 1, by omega⟩ = ⟨2 * i + 1, by omega⟩ ∧
    sw hn b ⟨2 * i + 2, by omega⟩ = ⟨2 * i + 2, by omega⟩ := by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · simp only [sw]; rw [swapNat_odd b hi, hb]; rfl
  · simp only [sw]; rw [swapNat_even b hi, hb]; rfl

lemma D_toggle1 {i : ℕ} (hi : i < a) {b₁ : ℕ → Bool} (hb : b₁ i = false) (b₂ : ℕ → Bool) (w : G) :
    Dfun hn g (Function.update b₁ i true) b₂ w = Dfun hn g b₁ b₂ w +
      (sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b₂ (g.symm (w * g ⟨2 * i + 1, by omega⟩)) : ℕ) : ℤ) -
       sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b₂ (g.symm (w * g ⟨2 * i + 2, by omega⟩)) : ℕ) : ℤ)) := by
  obtain ⟨hinv, h1, h2, h3⟩ := tauF_props hn hi
  unfold Dfun
  simp_rw [(sw_update hn hi hb _).1]
  rw [sum_swap_left (tauF hn hi) hinv ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩ (by simp; ring)
    h1 h2 h3 (fun c => sw hn b₂ (g.symm (w * g (sw hn b₁ c))))]
  rw [(sw_p hn hi hb).1, (sw_p hn hi hb).2]

lemma D_toggle2 {i : ℕ} (hi : i < a) (b₁ : ℕ → Bool) {b₂ : ℕ → Bool} (hb : b₂ i = false) (w : G) :
    Dfun hn g b₁ (Function.update b₂ i true) w = Dfun hn g b₁ b₂ w +
      (sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b₁ (g.symm (w⁻¹ * g ⟨2 * i + 1, by omega⟩)) : ℕ) : ℤ) -
       sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b₁ (g.symm (w⁻¹ * g ⟨2 * i + 2, by omega⟩)) : ℕ) : ℤ)) := by
  obtain ⟨_, h1, h2, h3⟩ := tauF_props hn hi
  unfold Dfun
  simp_rw [(sw_update hn hi hb _).2]
  rw [sum_swap_right (tauF hn hi) ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩ (by simp; ring)
    h1 h2 h3 (fun c => sw hn b₂ (g.symm (w * g (sw hn b₁ c))))
    (fun d => sw hn b₁ (g.symm (w⁻¹ * g (sw hn b₂ d))))
    (fun c => by simp [sw_invol]) (fun c => by simp [sw_invol])]
  rw [(sw_p hn hi hb).1, (sw_p hn hi hb).2]


/-- The value of one row-toggle of pair `i` on the distance (`g0 = g 0`, `u = g (2i+1)`). -/
def kval [DecidableEq G] (z g0 u : G) (s : Bool) (y : G) : ℤ :=
  if y = g0 then 2 else if y = z * g0 then -2 else
    if y = u then (if s then -2 else 2) else if y = z * u then (if s then 2 else -2) else 0

section Key

variable {z : G} (hz2 : z * z = 1) (hz1 : z ≠ 1)
  (hpair : ∀ j < a, gN g (2 * j + 2) = z * gN g (2 * j + 1))
  (hzg : ∀ j < a, gN g (2 * j + 1) ≠ z * gN g 0)

include hn hz1 hpair hzg in
lemma pos_zg0 (c : Fin n) (hc : (c : ℕ) ≤ 2 * a) : g c ≠ z * gN g 0 := by
  rcases cases_col a c with h | h | ⟨j, hj, h | h⟩
  · rw [(g_eq_gN g c (by omega)).mpr h]
    intro e
    exact hz1 (by simpa using (mul_eq_right.mp e.symm))
  · omega
  · rw [(g_eq_gN g c (by omega)).mpr h]; exact hzg j hj
  · rw [(g_eq_gN g c (by omega)).mpr h, hpair j hj]
    intro e
    have e' := mul_left_cancel e
    rw [gN_eq g (show 2 * j + 1 < n by omega), g_eq_gN g _ (show 0 < n by omega)] at e'
    simp at e'

lemma sw_val (b : ℕ → Bool) (c : Fin n) : ((sw hn b c : Fin n) : ℕ) = swapNat a b c := rfl

include hz2 hz1 hpair hzg in
lemma key_K [DecidableEq G] (b : ℕ → Bool) {i : ℕ} (hi : i < a) (y : G) :
    sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b (g.symm y) : ℕ) : ℤ) -
      sd ((2 * i + 1 : ℕ) : ℤ) ((sw hn b (g.symm (z * y)) : ℕ) : ℤ) =
      kval z (gN g 0) (gN g (2 * i + 1)) (b i) y := by
  obtain ⟨c, rfl⟩ : ∃ c, g c = y := ⟨g.symm y, g.apply_symm_apply y⟩
  rw [Equiv.symm_apply_apply, sw_val, sw_val]
  have hzz : ∀ x : G, z * (z * x) = x := by intro x; rw [← mul_assoc, hz2, one_mul]
  have F2a : ∀ j (hj : j < a), ∀ c : Fin n, (c : ℕ) = 2 * j + 1 → g.symm (z * g c) = ⟨2 * j + 2, by omega⟩ := by
    intro j hj c h
    rw [Equiv.symm_apply_eq, ← gN_eq g (show 2 * j + 2 < n by omega), hpair j hj,
      (g_eq_gN g c (by omega)).mpr h]
  have F2b : ∀ j (hj : j < a), ∀ c : Fin n, (c : ℕ) = 2 * j + 2 → g.symm (z * g c) = ⟨2 * j + 1, by omega⟩ := by
    intro j hj c h
    rw [Equiv.symm_apply_eq, (g_eq_gN g c (by omega)).mpr h, hpair j hj, hzz, gN_eq g]
  have hzu : z * gN g (2 * i + 1) = gN g (2 * i + 2) := (hpair i hi).symm
  have c2 := c.2
  rcases cases_col a c with h | h | ⟨j, hj, h | h⟩
  · -- c = 0
    have hy0 : g c = gN g 0 := (g_eq_gN g c (by omega)).mpr h
    have hc' : 2 * a < (g.symm (z * g c) : ℕ) := by
      by_contra hcon
      apply pos_zg0 hn g hz1 hpair hzg (g.symm (z * g c)) (by omega)
      rw [g.apply_symm_apply, hy0]
    rw [kval, if_pos hy0, swapNat_out b (Or.inl h), swapNat_out b (Or.inr hc'), h]
    unfold sd; split_ifs <;> omega
  · -- c > 2a
    have hy0 : g c ≠ gN g 0 := by rw [Ne, g_eq_gN g c (by omega)]; omega
    have hyu : g c ≠ gN g (2 * i + 1) := by rw [Ne, g_eq_gN g c (by omega)]; omega
    have hyzu : g c ≠ z * gN g (2 * i + 1) := by rw [Ne, hzu, g_eq_gN g c (by omega)]; omega
    rcases cases_col a (g.symm (z * g c)) with h' | h' | ⟨j, hj, h' | h'⟩
    · have e : z * g c = gN g 0 := by
        rw [← g.apply_symm_apply (z * g c)]; exact (g_eq_gN g _ (by omega)).mpr h'
      have e' : g c = z * gN g 0 := by rw [← e, hzz]
      rw [kval, if_neg hy0, if_pos e', swapNat_out b (Or.inr h), swapNat_out b (Or.inl h'), h']
      unfold sd; split_ifs <;> omega
    · have hyz0 : g c ≠ z * gN g 0 := by
        intro e
        rw [e, hzz, (Equiv.symm_apply_eq g).mpr (gN_eq g (show 0 < n by omega))] at h'
        simp at h'
      rw [kval, if_neg hy0, if_neg hyz0, if_neg hyu, if_neg hyzu, swapNat_out b (Or.inr h),
        swapNat_out b (Or.inr h')]
      unfold sd; split_ifs <;> omega
    · have := F2a j hj _ h'
      rw [g.apply_symm_apply, hzz, Equiv.symm_apply_apply] at this
      rw [this] at h; simp at h; omega
    · have := F2b j hj _ h'
      rw [g.apply_symm_apply, hzz, Equiv.symm_apply_apply] at this
      rw [this] at h; simp at h; omega
  · -- c = 2j+1
    rw [F2a j hj c h]
    have hy0 : g c ≠ gN g 0 := by rw [Ne, g_eq_gN g c (by omega)]; omega
    have hyz0 : g c ≠ z * gN g 0 := pos_zg0 hn g hz1 hpair hzg c (by omega)
    show sd _ ((swapNat a b c : ℕ) : ℤ) - sd _ ((swapNat a b (2 * j + 2) : ℕ) : ℤ) = _
    rw [h, swapNat_odd b hj, swapNat_even b hj]
    by_cases hji : j = i
    · subst hji
      have hyu : g c = gN g (2 * j + 1) := (g_eq_gN g c (by omega)).mpr h
      rw [kval, if_neg hy0, if_neg hyz0, if_pos hyu]
      cases b j <;> simp [sd]
    · have hyu : g c ≠ gN g (2 * i + 1) := by rw [Ne, g_eq_gN g c (by omega)]; omega
      have hyzu : g c ≠ z * gN g (2 * i + 1) := by rw [Ne, hzu, g_eq_gN g c (by omega)]; omega
      rw [kval, if_neg hy0, if_neg hyz0, if_neg hyu, if_neg hyzu]
      cases b j <;> simp only [sd] <;> split_ifs <;> omega
  · -- c = 2j+2
    rw [F2b j hj c h]
    have hy0 : g c ≠ gN g 0 := by rw [Ne, g_eq_gN g c (by omega)]; omega
    have hyz0 : g c ≠ z * gN g 0 := pos_zg0 hn g hz1 hpair hzg c (by omega)
    show sd _ ((swapNat a b c : ℕ) : ℤ) - sd _ ((swapNat a b (2 * j + 1) : ℕ) : ℤ) = _
    rw [h, swapNat_odd b hj, swapNat_even b hj]
    have hyu : g c ≠ gN g (2 * i + 1) := by rw [Ne, g_eq_gN g c (by omega)]; omega
    by_cases hji : j = i
    · subst hji
      have hyzu : g c = z * gN g (2 * j + 1) := by rw [hzu]; exact (g_eq_gN g c (by omega)).mpr h
      rw [kval, if_neg hy0, if_neg hyz0, if_neg hyu, if_pos hyzu]
      cases b j <;> simp [sd]
    · have hyzu : g c ≠ z * gN g (2 * i + 1) := by rw [Ne, hzu, g_eq_gN g c (by omega)]; omega
      rw [kval, if_neg hy0, if_neg hyz0, if_neg hyu, if_neg hyzu]
      cases b j <;> simp only [sd] <;> split_ifs <;> omega

include hz2 hz1 hpair hzg in
lemma toggle1' [DecidableEq G] (hc : ∀ x, z * x = x * z) {i : ℕ} (hi : i < a) {b₁ : ℕ → Bool}
    (hb : b₁ i = false) (b₂ : ℕ → Bool) (w : G) :
    Dfun hn g (Function.update b₁ i true) b₂ w =
      Dfun hn g b₁ b₂ w + kval z (gN g 0) (gN g (2 * i + 1)) (b₂ i) (w * gN g (2 * i + 1)) := by
  rw [D_toggle1 hn g hi hb, ← key_K hn g hz2 hz1 hpair hzg b₂ hi, ← gN_eq g, ← gN_eq g, hpair i hi,
    ← mul_assoc, ← mul_assoc, hc w]

include hz2 hz1 hpair hzg in
lemma toggle2' [DecidableEq G] (hc : ∀ x, z * x = x * z) {i : ℕ} (hi : i < a) (b₁ : ℕ → Bool)
    {b₂ : ℕ → Bool} (hb : b₂ i = false) (w : G) :
    Dfun hn g b₁ (Function.update b₂ i true) w =
      Dfun hn g b₁ b₂ w + kval z (gN g 0) (gN g (2 * i + 1)) (b₁ i) (w⁻¹ * gN g (2 * i + 1)) := by
  rw [D_toggle2 hn g hi b₁ hb, ← key_K hn g hz2 hz1 hpair hzg b₁ hi, ← gN_eq g, ← gN_eq g,
    hpair i hi, ← mul_assoc, ← mul_assoc, hc w⁻¹]

end Key

/-- Exact per-pair contribution: `+2` for shift `t = tᵢ`, `-2` for `t = z tᵢ`, `0` otherwise. -/
def eps [DecidableEq G] (z T t : G) : ℤ := if t = T then 2 else if t = z * T then -2 else 0

/-- `kval` in multiplicative coordinates `y = x * g0`. -/
def kv' [DecidableEq G] (z T : G) (s : Bool) (x : G) : ℤ :=
  if x = 1 then 2 else if x = z then -2 else
    if x = T then (if s then -2 else 2) else if x = z * T then (if s then 2 else -2) else 0

lemma kval_eq [DecidableEq G] (z T g0 : G) (s : Bool) (x : G) :
    kval z g0 (T * g0) s (x * g0) = kv' z T s x := by
  have e1 : x * g0 = g0 ↔ x = 1 := mul_eq_right
  have e2 : x * g0 = z * g0 ↔ x = z := mul_left_inj g0
  have e3 : x * g0 = T * g0 ↔ x = T := mul_left_inj g0
  have e4 : x * g0 = z * (T * g0) ↔ x = z * T := by rw [← mul_assoc]; exact mul_left_inj g0
  simp only [kval, kv', e1, e2, e3, e4]

/-- The group-theoretic heart: the two toggles of pair `i` add up to `eps`. -/
lemma contrib [DecidableEq G] {z T : G} (hz2 : z * z = 1) (hz1 : z ≠ 1) (hc : ∀ x, z * x = x * z)
    (hT2 : T * T = 1) (hT1 : T ≠ 1) (hTz : T ≠ z) (ch : G → Bool)
    (hcz : ∀ r, ch (r * z) = ch r) (hct : ∀ r, ch (r * T) = !ch r) (r₁ r₂ : G) :
    (if ch r₁ then kv' z T false ((r₂⁻¹ * r₁) * T) else 0) +
      (if ch r₂ then kv' z T (ch r₁) ((r₂⁻¹ * r₁)⁻¹ * T) else 0) = eps z T (r₁⁻¹ * r₂) := by
  have hTi : T⁻¹ = T := (eq_inv_of_mul_eq_one_left hT2).symm
  have hzi : z⁻¹ = z := (eq_inv_of_mul_eq_one_left hz2).symm
  have hzT2 : (z * T) * (z * T) = 1 := by
    rw [mul_assoc, ← mul_assoc T, ← hc T, mul_assoc, hT2, mul_one, hz2]
  have hzTi : (z * T)⁻¹ = z * T := (eq_inv_of_mul_eq_one_left hzT2).symm
  have hzT1 : z * T ≠ 1 := fun h => hTz (by rw [← hzi]; exact eq_inv_of_mul_eq_one_right h)
  have hzTz : z * T ≠ z := fun h => hT1 (mul_eq_left.mp h)
  have hzTT : z * T ≠ T := fun h => hz1 (mul_eq_right.mp h)
  -- write r₂ = r₁ * w⁻¹
  set w := r₂⁻¹ * r₁ with hw
  have hr₂ : r₂ = r₁ * w⁻¹ := by rw [hw]; group
  have ht : r₁⁻¹ * r₂ = w⁻¹ := by rw [hw]; group
  rw [ht]
  clear_value w
  subst hr₂
  by_cases h1 : w = T
  · subst h1
    have hsel : ch (r₁ * w⁻¹) = !ch r₁ := by rw [hTi]; exact hct r₁
    rw [hTi, hT2, hTi] at *
    rw [hTi] at hsel
    simp only [eps, kv', if_true]
    cases h : ch r₁ <;> simp [hsel, h]
  by_cases h2 : w = z * T
  · subst h2
    have hsel : ch (r₁ * (z * T)⁻¹) = !ch r₁ := by rw [hzTi, ← mul_assoc, hct, hcz]
    rw [hsel, hzTi]
    have e1 : z * T * T = z := by rw [mul_assoc, hT2, mul_one]
    simp only [eps, kv', e1, if_true, if_neg hzTz.symm, if_neg hz1,
      if_neg (Ne.symm hTz), if_neg hzTT]
    cases h : ch r₁ <;> simp
  by_cases h3 : w = 1
  · subst h3
    simp only [inv_one, mul_one, one_mul, eps, kv', if_neg hT1, if_neg hTz, if_true,
      if_neg (Ne.symm hT1), if_neg (Ne.symm hzT1)]
    cases h : ch r₁ <;> simp
  by_cases h4 : w = z
  · subst h4
    have hsel : ch (r₁ * w⁻¹) = ch r₁ := by rw [hzi]; exact hcz r₁
    rw [hzi] at hsel ⊢
    simp only [hsel, eps, kv', if_neg hzT1, if_neg hzTz, if_neg hzTT, if_true, if_neg hTz.symm,
      if_neg (Ne.symm hzTz)]
    cases h : ch r₁ <;> simp
  -- generic case
  have a1 : w * T ≠ 1 := fun h => h1 (by rw [← hTi]; exact eq_inv_of_mul_eq_one_left h)
  have a2 : w * T ≠ z := fun h => h2 (by rw [← h, mul_assoc, hT2, mul_one])
  have a3 : w * T ≠ T := fun h => h3 (mul_eq_right.mp h)
  have a4 : w * T ≠ z * T := fun h => h4 (mul_left_inj T |>.mp h)
  have b1 : w⁻¹ * T ≠ 1 := fun h => h1 (by
    have := eq_inv_of_mul_eq_one_left h; rw [hTi] at this; rw [← inv_inv w, this, hTi])
  have b2 : w⁻¹ * T ≠ z := fun h => h2 (by
    have : w⁻¹ = z * T := by rw [← h, mul_assoc, hT2, mul_one]
    rw [← inv_inv w, this, hzTi])
  have b3 : w⁻¹ * T ≠ T := fun h => h3 (inv_eq_one.mp (mul_eq_right.mp h))
  have b4 : w⁻¹ * T ≠ z * T := fun h => h4 (by
    have := (mul_left_inj T).mp h; rw [← inv_inv w, this, hzi])
  have e0 : w⁻¹ ≠ T := fun h => h1 (by rw [← inv_inv w, h, hTi])
  have e0' : w⁻¹ ≠ z * T := fun h => h2 (by rw [← inv_inv w, h, hzTi])
  simp only [eps, kv', if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg b1, if_neg b2, if_neg b3,
    if_neg b4, if_neg e0, if_neg e0']
  split_ifs <;> simp

/-! ### The half-switched Cayley square -/

/-- `tᵢ = g(2i+1) · g(0)⁻¹`. -/
def tP (g : Fin n ≃ G) (i : ℕ) : G := gN g (2 * i + 1) * (gN g 0)⁻¹

/-- Row `r` switches pair `i` iff `i ∈ S` and `chooseᵢ r = true`. -/
def bOf (S : Finset ℕ) (ch : ℕ → G → Bool) (r : G) : ℕ → Bool := fun i => decide (i ∈ S) && ch i r

/-- The Cayley table `L(r, c) = r · g(c)`. -/
def cayley (g : Fin n ≃ G) : G → Fin n → G := fun r c => r * g c

/-- The half-switched square: in row `r` swap columns `2i+1 ↔ 2i+2` for every `i ∈ S` with
`chooseᵢ r = true`. -/
def halfSwitch (S : Finset ℕ) (ch : ℕ → G → Bool) : G → Fin n → G :=
  fun r c => r * g (sw hn (bOf S ch r) c)

lemma cayley_eq : cayley g = fun r c => r * g (sw hn (fun _ => false) c) := by
  funext r c; simp only [cayley]; congr 2; exact (Fin.ext (swapNat_false a c)).symm

section Main

variable [DecidableEq G] {z : G} (hz2 : z * z = 1) (hz1 : z ≠ 1) (hc : ∀ x, z * x = x * z)
  (hpair : ∀ j < a, gN g (2 * j + 2) = z * gN g (2 * j + 1))
  (hTz : ∀ j < a, tP g j ≠ z) (hT2 : ∀ j < a, tP g j * tP g j = 1)
  (ch : ℕ → G → Bool) (hcz : ∀ j r, ch j (r * z) = ch j r)
  (hct : ∀ j < a, ∀ r, ch j (r * tP g j) = !ch j r)

omit [DecidableEq G] in
include hn in
lemma tP_ne_one {j : ℕ} (hj : j < a) : tP g j ≠ 1 := by
  intro h
  rw [tP, mul_inv_eq_one, gN_eq g (show 2 * j + 1 < n by omega), g_eq_gN g _ (show 0 < n by omega)] at h
  simp at h

omit [DecidableEq G] in
include hTz in
lemma hzg_of {j : ℕ} (hj : j < a) : gN g (2 * j + 1) ≠ z * gN g 0 := by
  intro h; apply hTz j hj; rw [tP, h, mul_inv_cancel_right]

include hz2 hz1 hc hpair hTz hT2 hcz hct in
lemma step_insert {S : Finset ℕ} {i : ℕ} (hiS : i ∉ S) (hi : i < a) (r₁ r₂ : G) :
    Dfun hn g (bOf (insert i S) ch r₁) (bOf (insert i S) ch r₂) (r₂⁻¹ * r₁) =
      Dfun hn g (bOf S ch r₁) (bOf S ch r₂) (r₂⁻¹ * r₁) + eps z (tP g i) (r₁⁻¹ * r₂) := by
  have hzg : ∀ j < a, gN g (2 * j + 1) ≠ z * gN g 0 := fun j hj => hzg_of g hTz hj
  have hb : ∀ r, bOf (insert i S) ch r =
      if ch i r then Function.update (bOf S ch r) i true else bOf S ch r := by
    intro r; funext k
    by_cases hk : k = i
    · subst hk; split_ifs with h <;> simp [bOf, h, hiS]
    · split_ifs with h <;> simp [bOf, hk]
  have hf : ∀ r, bOf S ch r i = false := by intro r; simp [bOf, hiS]
  have key := contrib hz2 hz1 hc (hT2 i hi) (tP_ne_one hn g hi) (hTz i hi) (ch i) (hcz i)
    (hct i hi) r₁ r₂
  have hu : gN g (2 * i + 1) = tP g i * gN g 0 := by rw [tP, inv_mul_cancel_right]
  have hk : ∀ s (x : G), kval z (gN g 0) (gN g (2 * i + 1)) s (x * gN g (2 * i + 1)) =
      kv' z (tP g i) s (x * tP g i) := by
    intro s x; rw [hu, ← mul_assoc, kval_eq]
  have t1 := fun b₂ w => toggle1' hn g hz2 hz1 hpair hzg hc hi (hf r₁) b₂ w
  have t2 := fun b₁ w => toggle2' hn g hz2 hz1 hpair hzg hc hi b₁ (hf r₂) w
  rw [hb r₁, hb r₂]
  cases h₁ : ch i r₁ <;> cases h₂ : ch i r₂ <;>
    simp only [h₁, h₂, if_true, if_false, Bool.false_eq_true] at key ⊢
  · linarith
  · rw [t2, hf, hk]; linarith
  · rw [t1, hf, hk]; linarith
  · rw [toggle2' hn g hz2 hz1 hpair hzg hc hi _ (hf r₂), t1, Function.update_self, hf, hk, hk]
    linarith

include hz2 hz1 hc hpair hTz hT2 hcz hct in
lemma Dfun_bOf (S : Finset ℕ) (hS : ∀ i ∈ S, i < a) (r₁ r₂ : G) :
    Dfun hn g (bOf S ch r₁) (bOf S ch r₂) (r₂⁻¹ * r₁) =
      Dfun hn g (fun _ => false) (fun _ => false) (r₂⁻¹ * r₁) +
        ∑ i ∈ S, eps z (tP g i) (r₁⁻¹ * r₂) := by
  induction S using Finset.induction_on with
  | empty =>
    have : ∀ r, bOf ∅ ch r = fun _ => false := by intro r; funext k; simp [bOf]
    simp [this]
  | insert i S hiS ih =>
    rw [step_insert hn g hz2 hz1 hc hpair hTz hT2 ch hcz hct hiS (hS i (mem_insert_self _ _)),
      ih (fun j hj => hS j (mem_insert_of_mem hj)), sum_insert hiS]
    ring

include hz2 hz1 hc hpair hTz hT2 hcz hct in
/-- **Exact multi-pair telescoping formula** (group-indexed). -/
theorem halfSwitch_distG (S : Finset ℕ) (hS : ∀ i ∈ S, i < a) (r₁ r₂ : G) :
    distG (halfSwitch hn g S ch) r₁ r₂ =
      distG (cayley g) r₁ r₂ + ∑ i ∈ S, eps z (tP g i) (r₁⁻¹ * r₂) := by
  rw [cayley_eq hn g]
  unfold halfSwitch
  rw [distG_perm g (fun r => sw hn (bOf S ch r)) (fun r c => sw_invol hn _ c),
    distG_perm g (fun _ => sw hn (fun _ => false)) (fun r c => sw_invol hn _ c)]
  exact Dfun_bOf hn g hz2 hz1 hc hpair hTz hT2 ch hcz hct S hS r₁ r₂

end Main

/-! ### Latin property -/

section Latin

variable {z : G} (hz2 : z * z = 1)
  (hpair : ∀ j < a, gN g (2 * j + 2) = z * gN g (2 * j + 1))

include hz2 hpair in
lemma g_sw (b : ℕ → Bool) (c : Fin n) : g (sw hn b c) = g c ∨ g (sw hn b c) = z * g c := by
  have hzz : ∀ x : G, z * (z * x) = x := by intro x; rw [← mul_assoc, hz2, one_mul]
  rcases cases_col a c with h | h | ⟨j, hj, h | h⟩
  · left; congr 1; exact Fin.ext (swapNat_out b (Or.inl h))
  · left; congr 1; exact Fin.ext (swapNat_out b (Or.inr h))
  · have e : (sw hn b c : ℕ) = if b j then 2 * j + 2 else 2 * j + 1 := by
      rw [sw_val, h, swapNat_odd b hj]
    cases hb : b j
    · left; congr 1; apply Fin.ext; rw [e, hb, h]; rfl
    · right
      have : sw hn b c = ⟨2 * j + 2, by omega⟩ := Fin.ext (by rw [e, hb]; rfl)
      rw [this, ← gN_eq g, hpair j hj, (g_eq_gN g c (by omega)).mpr h]
  · have e : (sw hn b c : ℕ) = if b j then 2 * j + 1 else 2 * j + 2 := by
      rw [sw_val, h, swapNat_even b hj]
    cases hb : b j
    · left; congr 1; apply Fin.ext; rw [e, hb, h]; rfl
    · right
      have : sw hn b c = ⟨2 * j + 1, by omega⟩ := Fin.ext (by rw [e, hb]; rfl)
      rw [this, ← gN_eq g, (g_eq_gN g c (by omega)).mpr h, hpair j hj, hzz]

include hz2 hpair in
theorem halfSwitch_rows_cols (S : Finset ℕ) (ch : ℕ → G → Bool)
    (hcz : ∀ j r, ch j (r * z) = ch j r) :
    (∀ r, Function.Bijective (halfSwitch hn g S ch r)) ∧
      ∀ c, Function.Bijective (fun r => halfSwitch hn g S ch r c) := by
  refine ⟨fun r => ?_, fun c => ?_⟩
  · exact (Equiv.mulLeft r).bijective.comp (g.bijective.comp
      (Function.Involutive.bijective (fun c => sw_invol hn _ c)))
  · have : Finite G := Finite.of_equiv _ g
    rw [← Finite.injective_iff_bijective]
    intro r₁ r₂ h
    simp only [halfSwitch] at h
    have hrel : r₁ = r₂ ∨ r₁ = r₂ * z := by
      rcases g_sw hn g hz2 hpair (bOf S ch r₁) c with h1 | h1 <;>
        rcases g_sw hn g hz2 hpair (bOf S ch r₂) c with h2 | h2 <;> rw [h1, h2] at h
      · exact Or.inl (mul_right_cancel h)
      · right; rw [← mul_assoc] at h; exact mul_right_cancel h
      · right
        rw [← mul_assoc] at h
        have := mul_right_cancel h
        rw [← this, mul_assoc, hz2, mul_one]
      · rw [← mul_assoc, ← mul_assoc] at h
        exact Or.inl (mul_right_cancel (mul_right_cancel h))
    have hb : bOf S ch r₁ = bOf S ch r₂ := by
      rcases hrel with e | e
      · rw [e]
      · funext k; simp only [bOf, e, hcz]
    rw [hb] at h
    exact mul_right_cancel h

end Latin

/-! ### Transfer to `Fin n → Fin n → Fin n` -/

/-- Relabel rows and symbols through `e : Fin n ≃ G`. -/
def toFin (e : Fin n ≃ G) (L : G → Fin n → G) : Fin n → Fin n → Fin n :=
  fun r c => e.symm (L (e r) c)

omit [Group G] in
lemma rowDist_toFin [DecidableEq G] (e : Fin n ≃ G) (L : G → Fin n → G) (r₁ r₂ : Fin n) :
    rowDist (toFin e L) r₁ r₂ = distG L (e r₁) (e r₂) := by
  simp [rowDist, distG, toFin]

omit [Group G] in
lemma isLatin_toFin (e : Fin n ≃ G) (L : G → Fin n → G) (hrow : ∀ r, Function.Bijective (L r))
    (hcol : ∀ c, Function.Bijective (fun r => L r c)) : IsLatin (toFin e L) :=
  ⟨fun r => e.symm.bijective.comp (hrow (e r)),
   fun c => e.symm.bijective.comp ((hcol c).comp e.bijective)⟩

/-! ### Existence of a half-switch selector -/

/-- The Klein four-group `{1, z, T, zT}` membership predicate. -/
def inK (z T x : G) : Prop := x = 1 ∨ x = z ∨ x = T ∨ x = z * T

lemma inK_mul {z T : G} (hz2 : z * z = 1) (hc : ∀ x, z * x = x * z) (hT2 : T * T = 1) {x y : G}
    (hx : inK z T x) (hy : inK z T y) : inK z T (x * y) := by
  have e1 : T * z = z * T := (hc T).symm
  have e2 : z * (z * T) = T := by rw [← mul_assoc, hz2, one_mul]
  have e3 : T * (z * T) = z := by rw [← mul_assoc, e1, mul_assoc, hT2, mul_one]
  have e4 : z * T * z = T := by rw [mul_assoc, e1, ← mul_assoc, hz2, one_mul]
  have e5 : z * T * T = z := by rw [mul_assoc, hT2, mul_one]
  have e6 : z * T * (z * T) = 1 := by rw [← mul_assoc, e4, hT2]
  unfold inK at *
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [hz2, hT2, e1, e2, e3, e4, e5, e6]

lemma inK_inv {z T : G} (hz2 : z * z = 1) (hc : ∀ x, z * x = x * z) (hT2 : T * T = 1) {x : G}
    (hx : inK z T x) : inK z T x⁻¹ := by
  have hzT2 : (z * T) * (z * T) = 1 := by
    rw [mul_assoc, ← mul_assoc T, ← hc T, mul_assoc, hT2, mul_one, hz2]
  unfold inK at *
  rcases hx with rfl | rfl | rfl | rfl
  · simp
  · right; left; exact (eq_inv_of_mul_eq_one_left hz2).symm
  · right; right; left; exact (eq_inv_of_mul_eq_one_left hT2).symm
  · right; right; right; exact (eq_inv_of_mul_eq_one_left hzT2).symm

/-- Cosets of `⟨z, T⟩ ≅ ℤ₂ × ℤ₂`. -/
def kleinSetoid {z T : G} (hz2 : z * z = 1) (hc : ∀ x, z * x = x * z) (hT2 : T * T = 1) :
    Setoid G where
  r x y := inK z T (x⁻¹ * y)
  iseqv := ⟨fun x => by simp [inK],
    fun h => by have := inK_inv hz2 hc hT2 h; rwa [mul_inv_rev, inv_inv] at this,
    fun h1 h2 => by
      have := inK_mul hz2 hc hT2 h1 h2
      rwa [mul_assoc, mul_inv_cancel_left] at this⟩

/-- **Selector existence**: for every involution `T ∉ {1, z}` there is a `z`-invariant
`choose : G → Bool` with `choose (r T) = !choose r` (one intercalate per `⟨z,T⟩`-coset). -/
theorem selector_exists [DecidableEq G] {z T : G} (hz2 : z * z = 1) (hz1 : z ≠ 1)
    (hc : ∀ x, z * x = x * z) (hT2 : T * T = 1) (hT1 : T ≠ 1) (hTz : T ≠ z) :
    ∃ ch : G → Bool, (∀ r, ch (r * z) = ch r) ∧ (∀ r, ch (r * T) = !ch r) := by
  classical
  let s := kleinSetoid hz2 hc hT2
  let rep : G → G := fun r => (Quotient.mk s r).out
  have hrep : ∀ r, inK z T ((rep r)⁻¹ * r) := fun r => Quotient.mk_out (s := s) r
  have hz : ∀ r, rep (r * z) = rep r := by
    intro r; simp only [rep]; congr 1; apply Quotient.sound
    show inK z T ((r * z)⁻¹ * r)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    right; left; exact (eq_inv_of_mul_eq_one_left hz2).symm
  have hT : ∀ r, rep (r * T) = rep r := by
    intro r; simp only [rep]; congr 1; apply Quotient.sound
    show inK z T ((r * T)⁻¹ * r)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    right; right; left; exact (eq_inv_of_mul_eq_one_left hT2).symm
  refine ⟨fun r => decide ((rep r)⁻¹ * r = 1 ∨ (rep r)⁻¹ * r = z), fun r => ?_, fun r => ?_⟩
  · simp only [hz, ← mul_assoc]
    rcases hrep r with h | h | h | h <;> rw [h]
    · simp [hz1, hz1.symm]
    · simp [hz2, hz1, hz1.symm]
    · have : T * z ≠ 1 := fun e => hTz (by rw [← (eq_inv_of_mul_eq_one_left hz2).symm]; exact eq_inv_of_mul_eq_one_left e)
      have : T * z ≠ z := fun e => hT1 (mul_eq_right.mp e)
      simp_all
    · have e : z * T * z = T := by rw [mul_assoc, ← hc T, ← mul_assoc, hz2, one_mul]
      have : z * T ≠ 1 := fun e' => hTz (by rw [← (eq_inv_of_mul_eq_one_left hz2).symm]; exact eq_inv_of_mul_eq_one_right e')
      have : z * T ≠ z := fun e' => hT1 (mul_eq_left.mp e')
      simp_all
  · simp only [hT, ← mul_assoc]
    rcases hrep r with h | h | h | h <;> rw [h]
    · simp [hT1, hTz]
    · have : z * T ≠ 1 := fun e' => hTz (by rw [← (eq_inv_of_mul_eq_one_left hz2).symm]; exact eq_inv_of_mul_eq_one_right e')
      have : z * T ≠ z := fun e' => hT1 (mul_eq_left.mp e')
      simp_all
    · simp [hT2, hT1, hTz]
    · have e : z * T * T = z := by rw [mul_assoc, hT2, mul_one]
      have : z * T ≠ 1 := fun e' => hTz (by rw [← (eq_inv_of_mul_eq_one_left hz2).symm]; exact eq_inv_of_mul_eq_one_right e')
      have : z * T ≠ z := fun e' => hT1 (mul_eq_left.mp e')
      simp_all

/-! ### Theorem 1: user-facing statements on `Fin n → Fin n → Fin n` -/

section Final

variable [DecidableEq G] {z : G} (hz2 : z * z = 1) (hz1 : z ≠ 1) (hc : ∀ x, z * x = x * z)
  (hpair : ∀ j < a, gN g (2 * j + 2) = z * gN g (2 * j + 1))
  (hTz : ∀ j < a, tP g j ≠ z) (hT2 : ∀ j < a, tP g j * tP g j = 1)
  (ch : ℕ → G → Bool) (hcz : ∀ j r, ch j (r * z) = ch j r)
  (hct : ∀ j < a, ∀ r, ch j (r * tP g j) = !ch j r)

omit [DecidableEq G] in
include hz2 hpair hcz in
/-- **Theorem 1.1** The half-switched square is Latin. -/
theorem halfSwitch_isLatin (e : Fin n ≃ G) (S : Finset ℕ) :
    IsLatin (toFin e (halfSwitch hn g S ch)) :=
  isLatin_toFin e _ (halfSwitch_rows_cols hn g hz2 hpair S ch hcz).1
    (halfSwitch_rows_cols hn g hz2 hpair S ch hcz).2

omit [DecidableEq G] in
/-- The underlying Cayley table is Latin. -/
theorem cayley_isLatin (e : Fin n ≃ G) : IsLatin (toFin e (cayley g)) :=
  isLatin_toFin e _ (fun r => (Equiv.mulLeft r).bijective.comp g.bijective)
    (fun c => (Equiv.mulRight (g c)).bijective)

include hz2 hz1 hc hpair hTz hT2 hcz hct in
/-- **Theorem 1.2 (exact multi-pair telescoping formula).** For every pair of rows,
`d'(r₁,r₂) = d(r₁,r₂) + ∑_{i∈S} εᵢ(t)`, `t = r₁⁻¹ r₂`, where `εᵢ(t) = +2` if `t = tᵢ`,
`-2` if `t = z tᵢ`, `0` otherwise. -/
theorem halfSwitch_rowDist (e : Fin n ≃ G) (S : Finset ℕ) (hS : ∀ i ∈ S, i < a)
    (r₁ r₂ : Fin n) :
    rowDist (toFin e (halfSwitch hn g S ch)) r₁ r₂ =
      rowDist (toFin e (cayley g)) r₁ r₂ + ∑ i ∈ S, eps z (tP g i) ((e r₁)⁻¹ * e r₂) := by
  rw [rowDist_toFin, rowDist_toFin]
  exact halfSwitch_distG hn g hz2 hz1 hc hpair hTz hT2 ch hcz hct S hS (e r₁) (e r₂)

include hz2 hz1 hc hpair hTz hT2 hcz hct in
/-- **Single pair.** Switching only pair `i`: `+2` iff `r₁⁻¹ r₂ = tᵢ`, `-2` iff `r₁⁻¹ r₂ = z tᵢ`,
`0` for all other row pairs. -/
theorem halfSwitch_rowDist_single (e : Fin n ≃ G) {i : ℕ} (hi : i < a) (r₁ r₂ : Fin n) :
    rowDist (toFin e (halfSwitch hn g {i} ch)) r₁ r₂ - rowDist (toFin e (cayley g)) r₁ r₂ =
      if (e r₁)⁻¹ * e r₂ = tP g i then 2 else if (e r₁)⁻¹ * e r₂ = z * tP g i then -2 else 0 := by
  rw [halfSwitch_rowDist hn g hz2 hz1 hc hpair hTz hT2 ch hcz hct e {i} (by simpa using hi),
    sum_singleton, eps]
  ring

omit [DecidableEq G] in
include hn hpair in
/-- The shift pairs `{tᵢ, z tᵢ}` of distinct `z`-pairs are pairwise disjoint, so the
contributions never interfere: for each shift `t` at most one `i` has `εᵢ(t) ≠ 0`. -/
theorem tP_disjoint {i j : ℕ} (hi : i < a) (hj : j < a) (hij : i ≠ j) :
    tP g i ≠ tP g j ∧ tP g i ≠ z * tP g j := by
  constructor
  · intro h
    rw [tP, tP, mul_left_inj, gN_eq g (show 2 * i + 1 < n by omega),
      g_eq_gN g _ (show 2 * j + 1 < n by omega)] at h
    simp at h; omega
  · intro h
    rw [tP, tP, ← mul_assoc, mul_left_inj, ← hpair j hj, gN_eq g (show 2 * i + 1 < n by omega),
      g_eq_gN g _ (show 2 * j + 2 < n by omega)] at h
    simp at h; omega

include hz2 hz1 hc hpair hTz hT2 hcz hct in
/-- Combining the formula with disjointness: for every shift `t`, the total change is
`+2` if `t = tᵢ` for some active `i`, `-2` if `t = z tᵢ` for some active `i`, else `0`
(zero collateral damage). -/
theorem halfSwitch_rowDist_cases (e : Fin n ≃ G) (S : Finset ℕ) (hS : ∀ i ∈ S, i < a)
    (r₁ r₂ : Fin n) :
    let t := (e r₁)⁻¹ * e r₂
    let δ := rowDist (toFin e (halfSwitch hn g S ch)) r₁ r₂ - rowDist (toFin e (cayley g)) r₁ r₂
    ((∃ i ∈ S, t = tP g i) → δ = 2) ∧ ((∃ i ∈ S, t = z * tP g i) → δ = -2) ∧
      ((∀ i ∈ S, t ≠ tP g i ∧ t ≠ z * tP g i) → δ = 0) := by
  intro t δ
  have hδ : δ = ∑ i ∈ S, eps z (tP g i) t := by
    simp only [δ, t, halfSwitch_rowDist hn g hz2 hz1 hc hpair hTz hT2 ch hcz hct e S hS]; ring
  refine ⟨fun ⟨i, hiS, hti⟩ => ?_, fun ⟨i, hiS, hti⟩ => ?_, fun H => ?_⟩
  · rw [hδ, sum_eq_single_of_mem i hiS]
    · simp [eps, hti]
    · intro j hjS hji
      have hd := tP_disjoint hn g hpair (hS j hjS) (hS i hiS) hji
      have hd' := tP_disjoint hn g hpair (hS i hiS) (hS j hjS) (Ne.symm hji)
      simp only [eps, hti]
      rw [if_neg hd'.1, if_neg hd'.2]
  · rw [hδ, sum_eq_single_of_mem i hiS]
    · have : z * tP g i ≠ tP g i := fun h => hz1 (mul_eq_right.mp h)
      simp [eps, hti, this]
    · intro j hjS hji
      have hd := tP_disjoint hn g hpair (hS j hjS) (hS i hiS) hji
      simp only [eps, hti]
      rw [if_neg, if_neg]
      · intro h; exact hd.1 (mul_left_cancel h).symm
      · intro h; exact hd.2 h.symm
  · rw [hδ]; apply sum_eq_zero; intro i hiS
    simp [eps, (H i hiS).1, (H i hiS).2]

end Final

end Group

end HalfSwitch

/-! # Parts 2 and 3 -/

section Potential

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


/-! ## Theorem 2: quadratic potential -/

/-- `x(r₁,r₂) = 3 d(r₁,r₂) - n(n+1)`. -/
def xval (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ := 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)

/-- Integer quadratic potential. -/
def quadPot (L : Fin n → Fin n → Fin n) : ℤ :=
  ∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)) ^ 2 else 0

/-- Rational quadratic potential `Ψ L = ∑_{r₁<r₂} (d - n(n+1)/3)²`. -/
def Ψ (L : Fin n → Fin n → Fin n) : ℚ :=
  ∑ r₁ : Fin n, ∑ r₂ : Fin n,
    if r₁ < r₂ then ((rowDist L r₁ r₂ : ℚ) - ((n : ℚ) * (n + 1)) / 3) ^ 2 else 0

theorem rowDist_parity (h : IsLatin L) (r₁ r₂ : Fin n) : Even (rowDist L r₁ r₂) :=
  even_iff_two_dvd.mpr (rowDist_even h r₁ r₂)

theorem x_mod_six (h : IsLatin L) (hn : n % 3 = 1) (r₁ r₂ : Fin n) :
    ∃ m : ℤ, 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 6 * m + 4 := by
  obtain ⟨t, ht⟩ := rowDist_even h r₁ r₂
  have hn6 : (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 4 := by omega
  have hN : ((n : ℤ) * (n + 1)) % 6 = 2 := by
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  refine ⟨t - ((n : ℤ) * (n + 1)) / 6 - 1, ?_⟩
  rw [ht]; omega

/-- For `x ≡ 4 (mod 6)`: `(x+2)(x-4) ≥ 0`, with equality iff `x ∈ {-2, 4}`. -/
theorem quad_pt (x : ℤ) (hx : ∃ m, x = 6 * m + 4) :
    0 ≤ (x + 2) * (x - 4) ∧ ((x + 2) * (x - 4) = 0 ↔ x = -2 ∨ x = 4) := by
  obtain ⟨m, rfl⟩ := hx
  refine ⟨?_, ?_⟩
  · have : (6 * m + 4 + 2) * (6 * m + 4 - 4) = 36 * (m * (m + 1)) := by ring
    rw [this]
    rcases le_or_gt 0 m with h | h
    · positivity
    · have : m + 1 ≤ 0 := by omega
      nlinarith
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num

/-- For `x ≡ 4 (mod 6)`: `3|x| - x - 8 ≥ 0`, with equality iff `x ∈ {-2, 4}`. -/
theorem abs_pt (x : ℤ) (hx : ∃ m, x = 6 * m + 4) :
    0 ≤ 3 * |x| - x - 8 ∧ (3 * |x| - x - 8 = 0 ↔ x = -2 ∨ x = 4) := by
  obtain ⟨m, rfl⟩ := hx
  rcases abs_cases (6 * m + 4) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
    refine ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- Sum over pairs `r₁ < r₂`. -/
def P (f : Fin n → Fin n → ℤ) : ℤ := ∑ a, ∑ b, if a < b then f a b else 0

theorem P_sub (f g : Fin n → Fin n → ℤ) : P (fun a b => f a b - g a b) = P f - P g := by
  simp only [P, ← sum_sub_distrib]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split_ifs <;> ring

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

theorem quadPot_eq_P (L : Fin n → Fin n → Fin n) : quadPot L = P (fun a b => xval L a b ^ 2) := rfl

/-- `quadPot L - 4n(n-1) = ∑_{r₁<r₂} (x+2)(x-4)`. -/
theorem quadPot_sub (h : IsLatin L) :
    quadPot L - 4 * (n : ℤ) * (n - 1) = P (fun a b => (xval L a b + 2) * (xval L a b - 4)) := by
  obtain ⟨h0, h1⟩ := P_x_zero h
  have : P (fun a b => (xval L a b + 2) * (xval L a b - 4)) =
      P (fun a b => xval L a b ^ 2) - 2 * P (xval L) - 8 * P (n := n) (fun _ _ => 1) := by
    simp only [P, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split_ifs <;> ring
  rw [this, quadPot_eq_P, h0]; nlinarith [h1]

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

/-- **Theorem 2.2** `quadPot L ≥ 4 n (n-1)`. -/
theorem quadPot_ge (hn : n % 3 = 1) (h : IsLatin L) : 4 * (n : ℤ) * (n - 1) ≤ quadPot L := by
  have := quadPot_sub h
  have hnn := (P_nonneg_eq_zero (fun a b => (xval L a b + 2) * (xval L a b - 4))
    (fun a b _ => (quad_pt _ (x_mod_six h hn a b)).1)).1
  linarith

theorem quadPot_eq_iff_two_values (hn : n % 3 = 1) (h : IsLatin L) :
    quadPot L = 4 * (n : ℤ) * (n - 1) ↔
      ∀ r₁ r₂ : Fin n, r₁ < r₂ → xval L r₁ r₂ = -2 ∨ xval L r₁ r₂ = 4 := by
  have hs := quadPot_sub h
  have H := (P_nonneg_eq_zero (fun a b => (xval L a b + 2) * (xval L a b - 4))
    (fun a b _ => (quad_pt _ (x_mod_six h hn a b)).1)).2
  constructor
  · intro hq a b hab
    have : P (fun a b => (xval L a b + 2) * (xval L a b - 4)) = 0 := by linarith
    exact (quad_pt _ (x_mod_six h hn a b)).2.mp (H.mp this a b hab)
  · intro hx
    have := H.mpr fun a b hab => (quad_pt _ (x_mod_six h hn a b)).2.mpr (hx a b hab)
    linarith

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

/-- **Theorem 2.3** -/
theorem quadPot_eq_iff (hn : n % 3 = 1) (h : IsLatin L) :
    quadPot L = 4 * (n : ℤ) * (n - 1) ↔ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  rw [quadPot_eq_iff_two_values hn h, imbalance_eq_iff_two_values hn h]

theorem Ψ_eq (L : Fin n → Fin n → Fin n) : Ψ L = (quadPot L : ℚ) / 9 := by
  simp only [Ψ, quadPot]; push_cast; rw [sum_div]; apply sum_congr rfl; intro a _
  rw [sum_div]; apply sum_congr rfl; intro b _; split_ifs <;> ring

theorem Ψ_ge (hn : n % 3 = 1) (h : IsLatin L) : (4 : ℚ) * n * (n - 1) / 9 ≤ Ψ L := by
  rw [Ψ_eq]
  have : ((4 * (n : ℤ) * (n - 1) : ℤ) : ℚ) ≤ (quadPot L : ℚ) := by exact_mod_cast quadPot_ge hn h
  push_cast at this; linarith

theorem Ψ_eq_iff (hn : n % 3 = 1) (h : IsLatin L) :
    Ψ L = (4 : ℚ) * n * (n - 1) / 9 ↔ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  rw [← quadPot_eq_iff hn h, Ψ_eq]
  constructor
  · intro e
    have : (quadPot L : ℚ) = ((4 * (n : ℤ) * (n - 1) : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · intro e; rw [e]; push_cast; ring

/-! ## Theorem 3 -/

theorem trade_local_min {m : ℕ} (r Δ : Fin m → ℚ)
    (hp : ∑ i, r i ^ 2 ≤ ∑ i, (r i + Δ i) ^ 2) (hm : ∑ i, r i ^ 2 ≤ ∑ i, (r i - Δ i) ^ 2) :
    2 * |∑ i, r i * Δ i| ≤ ∑ i, Δ i ^ 2 := by
  have e1 : ∑ i, (r i + Δ i) ^ 2 = ∑ i, r i ^ 2 + 2 * ∑ i, r i * Δ i + ∑ i, Δ i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have e2 : ∑ i, (r i - Δ i) ^ 2 = ∑ i, r i ^ 2 - 2 * ∑ i, r i * Δ i + ∑ i, Δ i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  rcases abs_cases (∑ i, r i * Δ i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith

theorem trade_local_min_int {m : ℕ} (r Δ : Fin m → ℤ)
    (hp : ∑ i, r i ^ 2 ≤ ∑ i, (r i + Δ i) ^ 2) (hm : ∑ i, r i ^ 2 ≤ ∑ i, (r i - Δ i) ^ 2) :
    2 * |∑ i, r i * Δ i| ≤ ∑ i, Δ i ^ 2 := by
  have h := trade_local_min (fun i => (r i : ℚ)) (fun i => (Δ i : ℚ))
    (by exact_mod_cast hp) (by exact_mod_cast hm)
  exact_mod_cast h

/-- Minimal 4-cycle trade: `Δ = 2 s` with `s ∈ {±1}⁴`, so `∑ Δ² = 16` and `|∑ r s| ≤ 4`. -/
theorem trade_four_cycle (r s : Fin 4 → ℚ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : ∑ i, r i ^ 2 ≤ ∑ i, (r i + 2 * s i) ^ 2) (hm : ∑ i, r i ^ 2 ≤ ∑ i, (r i - 2 * s i) ^ 2) :
    |∑ i, r i * (2 * s i)| ≤ 8 ∧ |∑ i, r i * s i| ≤ 4 := by
  have h := trade_local_min r (fun i => 2 * s i) hp hm
  have h16 : ∑ i, (2 * s i) ^ 2 = 16 := by
    have : ∀ i, (2 * s i) ^ 2 = 4 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
    simp only [this, sum_const, card_univ, Fintype.card_fin]; norm_num
  rw [h16] at h
  have e : ∑ i, r i * (2 * s i) = 2 * ∑ i, r i * s i := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  refine ⟨by linarith, ?_⟩
  rw [e, abs_mul] at h; norm_num at h; linarith

end Potential

end ClaudeTrack5
