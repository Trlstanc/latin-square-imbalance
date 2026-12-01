import LatinImbalance.Defs
import Mathlib

/-!
# Disjoint-window additivity and band second moments

The row distance and imbalance are those of the OMA Latin square statement.
The Cayley and symbol-position formulas follow `SubgroupParityObstruction.lean`.
The finite permutation orbit calculation follows `CyclicSecondMoment.lean`.
-/

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

set_option warningAsError true

section Windows

variable {n : ℕ} {ι : Type*} (a b : ι → Fin n)

/-- Apply the head swap after applying the swaps in the tail. -/
def compSwap : List ι → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | i :: S => (compSwap S).trans (Equiv.swap (a i) (b i))

private theorem swap_bounds {l r x : Fin n} (hlr : l ≤ r) :
    (x < l → Equiv.swap l r x = x) ∧
    (r < x → Equiv.swap l r x = x) ∧
    (l ≤ x → x ≤ r → l ≤ Equiv.swap l r x ∧ Equiv.swap l r x ≤ r) := by
  refine ⟨fun h => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
    fun h => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ?_⟩
  intro hx hy
  by_cases h : x = l
  · subst x
    simp [hlr]
  by_cases h' : x = r
  · subst x
    simp [hlr]
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact ⟨hx, hy⟩

private theorem compSwap_regions (S : List ι) (hab : ∀ j ∈ S, a j ≤ b j)
    {l r : Fin n} (hlr : l ≤ r) (hsep : ∀ j ∈ S, b j < l ∨ r < a j) (x : Fin n) :
    (x < l → compSwap a b S x < l) ∧
    (r < x → r < compSwap a b S x) ∧
    (l ≤ x → x ≤ r → compSwap a b S x = x) := by
  induction S with
  | nil => exact ⟨id, id, fun _ _ => rfl⟩
  | cons j S ih =>
    have hmem : ∀ k ∈ S, k ∈ j :: S := fun _ hk => List.mem_cons_of_mem _ hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun k hk => hab k (hmem k hk)) (fun k hk => hsep k (hmem k hk))
    obtain ⟨hs₁, hs₂, hs₃⟩ := swap_bounds (x := compSwap a b S x) (hab j (by simp))
    change (_ → Equiv.swap _ _ _ < _) ∧ (_ → _ < Equiv.swap _ _ _) ∧
      (_ → _ → Equiv.swap _ _ _ = _)
    rcases hsep j (by simp) with hj | hj
    · refine ⟨fun hx => ?_, fun hx => ?_, fun hx hy => ?_⟩
      · by_cases hlow : compSwap a b S x < a j
        · rw [hs₁ hlow]; exact h₁ hx
        by_cases hhigh : b j < compSwap a b S x
        · rw [hs₂ hhigh]; exact h₁ hx
        exact lt_of_le_of_lt (hs₃ (by omega) (by omega)).2 hj
      · rw [hs₂ (lt_trans (lt_of_lt_of_le hj hlr) (h₂ hx))]
        exact h₂ hx
      · rw [hs₂ (lt_of_lt_of_le hj (by rw [h₃ hx hy]; exact hx)), h₃ hx hy]
    · refine ⟨fun hx => ?_, fun hx => ?_, fun hx hy => ?_⟩
      · rw [hs₁ (lt_trans (h₁ hx) (lt_of_le_of_lt hlr hj))]
        exact h₁ hx
      · by_cases hlow : compSwap a b S x < a j
        · rw [hs₁ hlow]; exact h₂ hx
        by_cases hhigh : b j < compSwap a b S x
        · rw [hs₂ hhigh]; exact h₂ hx
        exact lt_of_lt_of_le hj (hs₃ (by omega) (by omega)).1
      · rw [hs₁ (lt_of_le_of_lt (by rw [h₃ hx hy]; exact hy) hj), h₃ hx hy]

private def gap (u v : Fin n) : ℤ := |(u : ℤ) - (v : ℤ)|

private theorem swap_gap_increment {l r u v U V : Fin n} (h : l ≤ r)
    (hu : (u < l ∧ U < l) ∨ (r < u ∧ r < U) ∨ (l ≤ u ∧ u ≤ r ∧ U = u))
    (hv : (v < l ∧ V < l) ∨ (r < v ∧ r < V) ∨ (l ≤ v ∧ v ≤ r ∧ V = v)) :
    gap (Equiv.swap l r U) (Equiv.swap l r V) - gap U V =
      gap (Equiv.swap l r u) (Equiv.swap l r v) - gap u v := by
  obtain ⟨a₁,a₂,a₃⟩ := swap_bounds (x := u) h
  obtain ⟨b₁,b₂,b₃⟩ := swap_bounds (x := v) h
  obtain ⟨c₁,c₂,_⟩ := swap_bounds (x := U) h
  obtain ⟨d₁,d₂,_⟩ := swap_bounds (x := V) h
  rcases hu with ⟨hu,hU⟩ | ⟨hu,hU⟩ | ⟨hu,hu',rfl⟩ <;>
    rcases hv with ⟨hv,hV⟩ | ⟨hv,hV⟩ | ⟨hv,hv',rfl⟩
  all_goals try simp only [a₁ hu, b₁ hv, c₁ hU, d₁ hV, sub_self]
  all_goals try simp only [a₁ hu, b₂ hv, c₁ hU, d₂ hV, sub_self]
  all_goals try simp only [a₂ hu, b₁ hv, c₂ hU, d₁ hV, sub_self]
  all_goals try simp only [a₂ hu, b₂ hv, c₂ hU, d₂ hV, sub_self]
  all_goals try rfl
  all_goals
    first | rw [a₁ hu, c₁ hU] | rw [a₂ hu, c₂ hU] |
      rw [b₁ hv, d₁ hV] | rw [b₂ hv, d₂ hV]
    have H (x y : Fin n) : x ≤ y → gap x y = (y : ℤ) - x := by
      intro hxy
      unfold gap
      rw [abs_of_nonpos (by omega)]
      ring
    have H' (x y : Fin n) : y ≤ x → gap x y = (x : ℤ) - y := by
      intro hxy
      exact abs_of_nonneg (by omega)
    first
    | have hl := (a₃ hu hu').1
      have hr := (a₃ hu hu').2
      first
      | rw [H _ _ (by omega), H _ _ (by omega), H _ _ (by omega), H _ _ (by omega)]
        ring
      | rw [H' _ _ (by omega), H' _ _ (by omega), H' _ _ (by omega), H' _ _ (by omega)]
        ring
    | have hl := (b₃ hv hv').1
      have hr := (b₃ hv hv').2
      first
      | rw [H _ _ (by omega), H _ _ (by omega), H _ _ (by omega), H _ _ (by omega)]
        ring
      | rw [H' _ _ (by omega), H' _ _ (by omega), H' _ _ (by omega), H' _ _ (by omega)]
        ring

/-- The distance increment for a pair of labels is additive over disjoint closed windows. -/
theorem disjoint_window_abs_sub_additive (S : List ι)
    (hab : ∀ j ∈ S, a j ≤ b j)
    (hsep : S.Pairwise (fun i j => b i < a j ∨ b j < a i)) (u v : Fin n) :
    gap (compSwap a b S u) (compSwap a b S v) - gap u v =
      (S.map fun j => gap (Equiv.swap (a j) (b j) u) (Equiv.swap (a j) (b j) v) -
        gap u v).sum := by
  induction S with
  | nil => simp [compSwap]
  | cons j S ih =>
    rw [List.pairwise_cons] at hsep
    have hj := hab j (by simp)
    have ht : ∀ k ∈ S, a k ≤ b k := fun k hk => hab k (List.mem_cons_of_mem _ hk)
    have hs : ∀ x, (x < a j ∧ compSwap a b S x < a j) ∨
        (b j < x ∧ b j < compSwap a b S x) ∨
        (a j ≤ x ∧ x ≤ b j ∧ compSwap a b S x = x) := by
      intro x
      obtain ⟨h₁,h₂,h₃⟩ := compSwap_regions a b S ht hj
        (fun k hk => (hsep.1 k hk).symm) x
      by_cases hlow : x < a j
      · exact Or.inl ⟨hlow,h₁ hlow⟩
      by_cases hhigh : b j < x
      · exact Or.inr (Or.inl ⟨hhigh,h₂ hhigh⟩)
      exact Or.inr (Or.inr ⟨by omega, by omega, h₃ (by omega) (by omega)⟩)
    simp only [compSwap, Equiv.trans_apply, List.map_cons, List.sum_cons]
    linarith only [ih ht hsep.2, swap_gap_increment hj (hs u) (hs v)]

def shiftDist {G : Type*} [Fintype G] (π : G → Fin n) (τ : G → G) : ℤ :=
  ∑ x, gap (π x) (π (τ x))

/-- Sum the pointwise distance increments over the domain of the labels. -/
theorem disjoint_window_swap_additive {G : Type*} [Fintype G] (π : G → Fin n)
    (τ : G → G) (S : List ι) (hab : ∀ j ∈ S, a j ≤ b j)
    (hsep : S.Pairwise (fun i j => b i < a j ∨ b j < a i)) :
    shiftDist (compSwap a b S ∘ π) τ - shiftDist π τ =
      (S.map fun j => shiftDist (Equiv.swap (a j) (b j) ∘ π) τ - shiftDist π τ).sum := by
  simp only [shiftDist, ← sum_sub_distrib, Function.comp_apply]
  simp_rw [disjoint_window_abs_sub_additive a b S hab hsep]
  generalize S = T
  induction T with
  | nil => simp
  | cons j T ih => simp [sum_add_distrib, ih]

end Windows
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

theorem cayley_disjoint_window_rowDist_additive {ι : Type*} (e : Fin N ≃ G)
    (π : G ≃ Fin N) (g t : G) (a b : ι → Fin N) (S : List ι)
    (hab : ∀ j ∈ S, a j ≤ b j) (hsep : S.Pairwise (fun i j => b i < a j ∨ b j < a i)) :
    rowDist (cayleySquare e (π.trans (compSwap a b S))) (e.symm g) (e.symm (g * t)) -
      rowDist (cayleySquare e π) (e.symm g) (e.symm (g * t)) =
      (S.map fun j =>
        rowDist (cayleySquare e (π.trans (Equiv.swap (a j) (b j)))) (e.symm g) (e.symm (g * t)) -
          rowDist (cayleySquare e π) (e.symm g) (e.symm (g * t))).sum := by
  simp only [rowDist_cayleySquare]
  exact disjoint_window_swap_additive a b π (t * ·) S hab hsep

end Group

open scoped BigOperators

section Moments
private def labelDist {n : ℕ} (a b : Fin n) : ℚ := |(a.val : ℚ) - b.val|

private theorem w_symm {n : ℕ} (a b : Fin n) : labelDist a b = labelDist b a := abs_sub_comm _ _
@[simp] private theorem w_self {n : ℕ} (a : Fin n) : labelDist a a = 0 := by simp [labelDist]

private theorem sum_diff (k : ℕ) :
    ∑ i ∈ range k, ((k : ℚ) - i) = (k : ℚ) * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_succ, add_sub_cancel_left]
    simp_rw [show ∀ i : ℕ, (↑k + 1 - i : ℚ) = (↑k - i) + 1 by intro; ring,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ih]
    ring

private theorem abs_row (n a : ℕ) (ha : a < n) :
    ∑ b ∈ range n, |(a : ℚ) - b| =
      (a : ℚ) * (a + 1) / 2 + ((n : ℚ) - a - 1) * (n - a) / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : a < n
    · rw [ih h, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h.le))]
      push_cast
      ring
    · have e : a = n := by omega
      subst a
      simp only [sub_self, abs_zero, add_zero]
      rw [← sum_diff n]
      have hsum : (∑ i ∈ range n, |(n : ℚ) - i|) = ∑ i ∈ range n, ((n : ℚ) - i) := by
        apply sum_congr rfl
        intro i hi
        exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le))
      rw [hsum]
      push_cast
      ring

private theorem sum_antidiff (F : ℚ → ℚ) (n : ℕ) :
    ∑ i ∈ range n, (F (i + 1) - F i) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private def rowPoly (n a : ℚ) := a * (a + 1) / 2 + (n - a - 1) * (n - a) / 2

private theorem row_w {n : ℕ} (a : Fin n) : ∑ b, labelDist a b = rowPoly n a.val := by
  unfold labelDist rowPoly
  rw [Fin.sum_univ_eq_sum_range (fun b => |(a.val : ℚ) - b|)]
  exact abs_row n a.val a.isLt

private theorem cyclic_label_pair_sum (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, labelDist a b = (n : ℚ) * (n^2 - 1) / 3 := by
  simp_rw [row_w]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => rowPoly n i)]
  let F (x : ℚ) := x^3/3 - x^2/2 + x/6 + (1-(n : ℚ))*x*(x-1)/2 +
    (n^2-n)*x/2
  have h : ∀ x : ℚ, rowPoly n x = F (x + 1) - F x := by
    intro x
    unfold F rowPoly
    ring
  simp_rw [h, sum_antidiff]
  unfold F
  ring

private abbrev P (n : ℕ) := Equiv.Perm (Fin n)

-- Any two ordered tuples of distinct indices extend to the same permutation orbit.
private theorem perm_invariant {n k : ℕ} (f g : Fin k → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (W : (Fin k → Fin n) → ℚ) :
    (∑ σ : P n, W (σ ∘ f)) = ∑ σ : P n, W (σ ∘ g) := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let E : P n ≃ P n :=
    ⟨fun σ => e.trans σ, fun σ => e.symm.trans σ,
      fun σ => by ext x; simp, fun σ => by ext x; simp⟩
  rw [← Equiv.sum_comp E (fun σ => W (σ ∘ f))]
  apply sum_congr rfl
  intro σ _
  congr 1
  funext x
  exact congrArg σ (he x)

private theorem inj₂ {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem sum_precomp₂ {n : ℕ} (σ : P n) (f : Fin n → Fin n → ℚ) :
    (∑ a, ∑ b, f (σ a) (σ b)) = ∑ a, ∑ b, f a b := by
  have h (a : Fin n) : (∑ b, f a (σ b)) = ∑ b, f a b := Equiv.sum_comp σ (f a)
  simp_rw [h]
  exact Equiv.sum_comp σ (fun a => ∑ b, f a b)

private theorem erase_decompose {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (ha : a ∈ s) (f : α → ℚ) : ∑ i ∈ s, f i = (∑ i ∈ s.erase a, f i) + f a :=
  (sum_erase_add s f ha).symm

private theorem erase_card {n : ℕ} (a : Fin n) :
    (↑((univ : Finset (Fin n)).erase a).card : ℚ) = n - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by have := a.isLt; omega)]
  norm_num

private theorem perm_sum_pair {n : ℕ} (f : Fin n → Fin n → ℚ) (h0 : ∀ a, f a a = 0)
    (a b : Fin n)
    (hconst : ∀ c d, c ≠ d → (∑ σ : P n, f (σ c) (σ d)) = ∑ σ : P n, f (σ a) (σ b)) :
    (n : ℚ) * (n-1) * (∑ σ : P n, f (σ a) (σ b)) =
      (n.factorial : ℚ) * ∑ c : Fin n, ∑ d : Fin n, f c d := by
  have hrow (c : Fin n) : (∑ d, ∑ σ : P n, f (σ c) (σ d)) =
      (n-1 : ℚ) * ∑ σ : P n, f (σ a) (σ b) := by
    rw [erase_decompose univ c (mem_univ c)]
    simp only [h0, sum_const_zero, add_zero]
    rw [sum_congr rfl (fun d hd => hconst c d (mem_erase.mp hd).1.symm)]
    simp only [sum_const, nsmul_eq_mul, erase_card]
  calc
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ σ : P n, f (σ c) (σ d) := by
      simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by
      simp_rw [show (∑ c : Fin n, ∑ d : Fin n, ∑ σ : P n, f (σ c) (σ d)) =
          ∑ σ : P n, ∑ c : Fin n, ∑ d : Fin n, f (σ c) (σ d) by
        simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (P n)))]]
      simp only [sum_precomp₂, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]


private theorem expect_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℚ) : (𝔼 x, f (e x)) = 𝔼 y, f y :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

private theorem eval_expect {b : ℕ} (i : Fin b) (f : Fin b → ℚ) :
    (𝔼 σ : P b, f (σ i)) = 𝔼 j : Fin b, f j := by
  have : Nonempty (Fin b) := ⟨i⟩
  have h (j : Fin b) : (𝔼 σ : P b, f (σ j)) = 𝔼 σ : P b, f (σ i) := by
    let e : P b ≃ P b :=
      ⟨fun σ => (Equiv.swap j i).trans σ, fun σ => (Equiv.swap j i).trans σ,
        fun σ => by ext x; simp, fun σ => by ext x; simp⟩
    rw [← expect_reindex e (fun σ => f (σ j))]
    simp [e]
  calc
    (𝔼 σ : P b, f (σ i)) = 𝔼 j : Fin b, 𝔼 σ : P b, f (σ j) := by
      simp_rw [h, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      simp_rw [expect_reindex, Fintype.expect_const]

private theorem offdiag_expect {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j)
    (f : Fin b → Fin b → ℚ) (hf : ∀ x, f x x = 0) :
    (𝔼 σ : P b, f (σ i) (σ j)) = (∑ x, ∑ y, f x y) / ((b : ℚ) * (b-1)) := by
  have hs := perm_sum_pair f hf i j (fun x y hxy =>
    perm_invariant ![x,y] ![i,j] (inj₂ hxy) (inj₂ hij) (fun v => f (v 0) (v 1)))
  rw [← Fintype.card_mul_expect (fun σ : P b => f (σ i) (σ j)), Fintype.card_perm,
    Fintype.card_fin] at hs
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).2
  apply mul_left_cancel₀ (show (b.factorial : ℚ) ≠ 0 by positivity)
  linear_combination hs

private theorem expected_labelDist {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j) :
    (𝔼 σ : P b, labelDist (σ i) (σ j)) = (b + 1 : ℚ) / 3 := by
  rw [offdiag_expect hb hij labelDist w_self, cyclic_label_pair_sum]
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  field_simp [show (b : ℚ) ≠ 0 by linarith, show (b : ℚ) - 1 ≠ 0 by linarith]
  ring

private theorem prod_expect {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.expect_product]
  simp

private theorem coord_expect {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (i : ι) (f : α → ℚ) :
    (𝔼 σ : ι → α, f (σ i)) = 𝔼 x, f x := by
  rw [← expect_reindex (Equiv.funSplitAt i α).symm (fun σ => f (σ i)), prod_expect]
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

private theorem coord_mul_expect {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] {i j : ι} (hij : i ≠ j) (f g : α → ℚ) :
    (𝔼 σ : ι → α, f (σ i) * g (σ j)) = (𝔼 x, f x) * (𝔼 y, g y) := by
  calc
    _ = 𝔼 p : α × ({k : ι // k ≠ i} → α), f p.1 * g (p.2 ⟨j, hij.symm⟩) := by
      apply Fintype.expect_equiv (Equiv.funSplitAt i α)
      intro σ
      rfl
    _ = _ := by
      rw [prod_expect]
      change (𝔼 x, 𝔼 y : {k : ι // k ≠ i} → α, f x * g (y ⟨j, hij.symm⟩)) = _
      rw [← Fintype.expect_mul_expect, coord_expect]

end Moments

section Bands

variable {m b : ℕ}

abbrev BandPermutations (m b : ℕ) := Fin m → Equiv.Perm (Fin b)

private def bandPairEquiv (σ : BandPermutations m b) : Equiv.Perm (Fin m × Fin b) where
  toFun p := (p.1, σ p.1 p.2)
  invFun p := (p.1, (σ p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def bandColEquiv (σ : BandPermutations m b) : Equiv.Perm (Fin (m*b)) :=
  finProdFinEquiv.symm.trans ((bandPairEquiv σ).trans finProdFinEquiv)

/-- Use the inverse column permutation so that positions move forward by `σ`. -/
def bandPerm (L : Fin (m*b) → Fin (m*b) → Fin (m*b)) (σ : BandPermutations m b)
    (r c : Fin (m*b)) : Fin (m*b) :=
  L r ((bandColEquiv σ).symm c)

theorem bandPerm_isLatin {L : Fin (m*b) → Fin (m*b) → Fin (m*b)}
    (σ : BandPermutations m b) (h : IsLatin L) : IsLatin (bandPerm L σ) :=
  ⟨fun r => (h.1 r).comp (bandColEquiv σ).symm.bijective, fun c => h.2 ((bandColEquiv σ).symm c)⟩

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


private theorem pos_bandPerm {L : Fin (m*b) → Fin (m*b) → Fin (m*b)}
    (h : IsLatin L) (σ : BandPermutations m b) (r s : Fin (m*b)) :
    pos (bandPerm_isLatin σ h) r s = bandColEquiv σ (pos h r s) := by
  apply (bandPerm_isLatin σ h).1 r |>.1
  rw [L_pos (bandPerm_isLatin σ h)]
  simp [bandPerm, L_pos h]

private abbrev bandIndex (c : Fin (m*b)) : Fin m :=
  (finProdFinEquiv.symm c : Fin m × Fin b).1

private abbrev offset (c : Fin (m*b)) : Fin b :=
  (finProdFinEquiv.symm c : Fin m × Fin b).2

private theorem bandColEquiv_val (σ : BandPermutations m b) (c : Fin (m*b)) :
    ((bandColEquiv σ c).val : ℚ) =
      (b : ℚ) * (bandIndex c).val + (σ (bandIndex c) (offset c)).val := by
  change ((↑(σ (bandIndex c) (offset c)) + b * ↑(bandIndex c) : ℕ) : ℚ) = _
  push_cast
  ring

variable {L' : Fin (m*b) → Fin (m*b) → Fin (m*b)}

/-- The zero-based band index of the column containing symbol `s` in row `r`. -/
noncomputable def bandOf (h : IsLatin L') (r s : Fin (m*b)) : ℕ := (bandIndex (pos h r s)).val

theorem bandOf_eq_div (h : IsLatin L') (r s : Fin (m*b)) :
    bandOf h r s = (pos h r s).val / b := rfl

noncomputable def bandW (h : IsLatin L') (r₁ r₂ : Fin (m*b)) : ℤ :=
  ∑ s, |(bandOf h r₁ s : ℤ) - bandOf h r₂ s|

noncomputable def bandCount (h : IsLatin L') (r₁ r₂ : Fin (m*b)) : ℕ :=
  (univ.filter fun s => bandOf h r₁ s = bandOf h r₂ s).card

noncomputable def bandDrift (h : IsLatin L') (r₁ r₂ : Fin (m*b)) : ℚ :=
  b * (bandW h r₁ r₂ : ℚ) + (b + 1 : ℚ) / 3 * bandCount h r₁ r₂ -
    ((m*b : ℕ) : ℚ) * ((m*b : ℕ) + 1 : ℚ) / 3

private def bandSign {m : ℕ} (x y : Fin m) : ℚ :=
  if x < y then -1 else if y < x then 1 else 0

private def centered {b : ℕ} (i : Fin b) : ℚ := i.val - (b - 1 : ℚ) / 2

private def crossTerm (σ : BandPermutations m b) (x y : Fin (m*b)) : ℚ :=
  bandSign (bandIndex x) (bandIndex y) *
    (centered (σ (bandIndex x) (offset x)) - centered (σ (bandIndex y) (offset y)))

private def sameTerm (σ : BandPermutations m b) (x y : Fin (m*b)) : ℚ :=
  if bandIndex x = bandIndex y then
    labelDist (σ (bandIndex x) (offset x)) (σ (bandIndex x) (offset y))
  else 0

private theorem band_distance (σ : BandPermutations m b) (x y : Fin (m*b)) :
    (gap (bandColEquiv σ x) (bandColEquiv σ y) : ℚ) =
    b * labelDist (bandIndex x) (bandIndex y) + crossTerm σ x y + sameTerm σ x y := by
  have ha := (σ (bandIndex x) (offset x)).isLt
  have hd := (σ (bandIndex y) (offset y)).isLt
  have ha' : ((σ (bandIndex x) (offset x)).val : ℚ) < b := by exact_mod_cast ha
  have hd' : ((σ (bandIndex y) (offset y)).val : ℚ) < b := by exact_mod_cast hd
  have hb : (0 : ℚ) ≤ b := by positivity
  simp only [gap, Int.cast_abs, Int.cast_sub, Int.cast_natCast, bandColEquiv_val]
  rcases lt_trichotomy (bandIndex x) (bandIndex y) with h | h | h
  · have hh : ((bandIndex x).val : ℚ) + 1 ≤ (bandIndex y).val := by
      exact_mod_cast (show (bandIndex x).val + 1 ≤ (bandIndex y).val from h)
    have hmul := mul_le_mul_of_nonneg_left hh hb
    simp only [crossTerm, sameTerm, bandSign, h, h.ne, if_true, if_false, centered, labelDist]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · simp [crossTerm, sameTerm, bandSign, h, labelDist]
  · have hh : ((bandIndex y).val : ℚ) + 1 ≤ (bandIndex x).val := by
      exact_mod_cast (show (bandIndex y).val + 1 ≤ (bandIndex x).val from h)
    have hmul := mul_le_mul_of_nonneg_left hh hb
    simp only [crossTerm, sameTerm, bandSign, h, h.not_gt, h.ne', if_true, if_false,
      centered, labelDist]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

end Bands

section LinearMoments

private theorem offset_sum (b : ℕ) :
    (∑ i : Fin b, (i.val : ℚ)) = (b : ℚ) * (b - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ))]
  induction b with
  | zero => norm_num
  | succ b ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem offset_sq_sum (b : ℕ) :
    (∑ i : Fin b, (i.val : ℚ)^2) = (b : ℚ) * (b - 1) * (2*b - 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ)^2)]
  induction b with
  | zero => norm_num
  | succ b ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem centered_sum (b : ℕ) : ∑ i : Fin b, centered i = 0 := by
  simp only [centered, sum_sub_distrib, offset_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem centered_sq_sum (b : ℕ) :
    ∑ i : Fin b, centered i ^ 2 = (b : ℚ) * ((b : ℚ)^2 - 1) / 12 := by
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, offset_sq_sum,
    mul_assoc, ← mul_sum, ← sum_mul, offset_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem expect_fin {b : ℕ} (f : Fin b → ℚ) :
    (𝔼 i, f i) = (∑ i, f i) / b := by
  by_cases hb : b = 0
  · subst b
    simp
  · have h := Fintype.card_mul_expect f
    rw [Fintype.card_fin] at h
    apply (eq_div_iff (by exact_mod_cast hb)).2
    linear_combination h

private theorem centered_eval {b : ℕ} (i : Fin b) :
    (𝔼 σ : P b, centered (σ i)) = 0 := by
  rw [eval_expect, expect_fin, centered_sum, zero_div]

private theorem centered_variance {b : ℕ} (i : Fin b) :
    (𝔼 σ : P b, centered (σ i)^2) = ((b : ℚ)^2 - 1) / 12 := by
  rw [eval_expect i (fun j => centered j ^ 2), expect_fin, centered_sq_sum]
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by have := i.isLt; omega)
  field_simp

private theorem centered_covariance {b : ℕ} (hb : 2 ≤ b) {i j : Fin b} (hij : i ≠ j) :
    (𝔼 σ : P b, centered (σ i) * centered (σ j)) = -((b : ℚ) + 1) / 12 := by
  let f (x y : Fin b) := centered x * centered y - centered x ^ 2
  have hh := offdiag_expect hb hij f (fun x => by dsimp [f]; ring)
  have hsum : (∑ x : Fin b, ∑ y : Fin b, f x y) =
      -(b : ℚ) * ((b : ℚ) * ((b : ℚ)^2 - 1) / 12) := by
    simp only [f, sum_sub_distrib, ← mul_sum, centered_sum, mul_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, centered_sq_sum]
    ring
  rw [hsum] at hh
  dsimp [f] at hh
  rw [expect_sub_distrib, centered_variance] at hh
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  field_simp [show (b : ℚ) ≠ 0 by linarith, show (b : ℚ) - 1 ≠ 0 by linarith] at hh
  have hn : (b : ℚ) - 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ hn
  linear_combination hh / 12

/-- The linear form in the permuted offsets after centering each offset. -/
def linearBand {b : ℕ} (w : Fin b → ℚ) (σ : P b) : ℚ :=
  ∑ j, w j * centered (σ j)

theorem linearBand_mean {b : ℕ} (w : Fin b → ℚ) :
    (𝔼 σ, linearBand w σ) = 0 := by
  simp only [linearBand, expect_sum_comm, ← mul_expect, centered_eval, mul_zero, sum_const_zero]

/-- Exact variance for a linear form in the entries of a uniform permutation.
The centered linear form has mean zero by `linearBand_mean`. -/
theorem permutation_linear_variance {b : ℕ} (hb : 2 ≤ b) (w : Fin b → ℚ) :
    (𝔼 σ, linearBand w σ ^ 2) =
      ((b : ℚ) + 1) / 12 * ((b : ℚ) * (∑ i, w i ^ 2) - (∑ i, w i)^2) := by
  let k : ℚ := (b + 1) / 12
  have h (i j : Fin b) :
      (𝔼 σ : P b, w i * centered (σ i) * (w j * centered (σ j))) =
        -k * (w i * w j) + if i = j then k * b * w i^2 else 0 := by
    simp_rw [show ∀ x y : ℚ, w i * x * (w j * y) = (w i * w j) * (x * y) by
      intros; ring, ← mul_expect]
    by_cases hij : i = j
    · subst j
      simp only [if_true, ← pow_two, centered_variance, k]
      ring
    · simp only [hij, if_false, add_zero, centered_covariance hb hij, k]
      ring
  simp_rw [linearBand, pow_two, sum_mul, mul_sum, expect_sum_comm, h, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul]
  simp only [pow_two]
  ring

private theorem linearBand_variance_le {b : ℕ} (hb : 2 ≤ b) (w : Fin b → ℚ)
    (hw : ∀ j, |w j| ≤ 2) :
    (𝔼 σ, linearBand w σ ^ 2) ≤ (b : ℚ)^2 * (b + 1) / 3 := by
  have hs : (∑ j, w j ^ 2) ≤ 4 * b := by
    calc
      _ ≤ ∑ _j : Fin b, (4 : ℚ) := sum_le_sum fun j _ => by
        have h := abs_le.mp (hw j)
        nlinarith [mul_nonneg (show 0 ≤ 2 - w j by linarith) (show 0 ≤ 2 + w j by linarith)]
      _ = _ := by simp [mul_comm]
  rw [permutation_linear_variance hb]
  have hbq : (0 : ℚ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hbq
  calc
    _ ≤ ((b : ℚ) + 1) / 12 * (b * (4*b)) := by gcongr; linarith [sq_nonneg (∑ i, w i)]
    _ = _ := by ring

private theorem sum_linear_variance_le {m b : ℕ} (hb : 2 ≤ b) (w : Fin m → Fin b → ℚ)
    (hw : ∀ i j, |w i j| ≤ 2) :
    (𝔼 σ : BandPermutations m b, (∑ i, linearBand (w i) (σ i)) ^ 2) ≤
      ((m*b : ℕ) : ℚ) * b * (b + 1) / 3 := by
  have h (i j : Fin m) :
      (𝔼 σ : BandPermutations m b, linearBand (w i) (σ i) * linearBand (w j) (σ j)) =
        if i = j then (𝔼 s, linearBand (w i) s ^ 2) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [if_true, ← pow_two]
      exact coord_expect i (fun s => linearBand (w i) s ^ 2)
    · rw [if_neg hij, coord_mul_expect hij, linearBand_mean, zero_mul]
  simp_rw [pow_two, sum_mul, mul_sum, expect_sum_comm, h]
  simp only [sum_ite_eq, mem_univ, if_true]
  calc
    _ ≤ ∑ _i : Fin m, (b : ℚ)^2 * (b + 1) / 3 :=
      sum_le_sum fun i _ => by simpa only [pow_two] using linearBand_variance_le hb (w i) (hw i)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring

end LinearMoments

section Reduction

variable {m b : ℕ} {L : Fin (m*b) → Fin (m*b) → Fin (m*b)}
variable (h : IsLatin L) (r₁ r₂ : Fin (m*b))

private noncomputable def rowPos (r : Fin (m*b)) : Fin (m*b) ≃ Fin (m*b) :=
  (Equiv.ofBijective _ (h.1 r)).symm

private theorem bandIndex_eq_iff (x y : Fin (m*b)) :
    bandIndex x = bandIndex y ↔ (bandIndex x).val = (bandIndex y).val :=
  ⟨congrArg Fin.val, Fin.ext⟩

private theorem pos_ne (hr : r₁ ≠ r₂) (s : Fin (m*b)) : pos h r₁ s ≠ pos h r₂ s := by
  intro he
  apply hr
  apply (h.2 (pos h r₁ s)).1
  change L r₁ (pos h r₁ s) = L r₂ (pos h r₁ s)
  rw [L_pos h r₁ s, he, L_pos h r₂ s]

private noncomputable def crossSum (σ : BandPermutations m b) : ℚ :=
  ∑ s, crossTerm σ (pos h r₁ s) (pos h r₂ s)

private noncomputable def sameSum (σ : BandPermutations m b) : ℚ :=
  ∑ s, sameTerm σ (pos h r₁ s) (pos h r₂ s)

private theorem rowDist_decompose (σ : BandPermutations m b) :
    (rowDist (bandPerm L σ) r₁ r₂ : ℚ) =
      b * (bandW h r₁ r₂ : ℚ) + crossSum h r₁ r₂ σ + sameSum h r₁ r₂ σ := by
  rw [rowDist_eq (bandPerm_isLatin σ h) r₁ r₂]
  change ((∑ s, gap (pos (bandPerm_isLatin σ h) r₁ s)
    (pos (bandPerm_isLatin σ h) r₂ s) : ℤ) : ℚ) = _
  simp only [pos_bandPerm h σ, Int.cast_sum, band_distance, sum_add_distrib, ← mul_sum,
    bandW, Int.cast_abs, Int.cast_sub, Int.cast_natCast, bandOf, labelDist, crossSum, sameSum]

set_option maxHeartbeats 800000 in
private theorem centered_coord_expect (i : Fin m) (j : Fin b) :
    (𝔼 σ : BandPermutations m b, centered (σ i j)) = 0 :=
  (coord_expect (α := P b) i (fun σ => centered (σ j))).trans (centered_eval j)

private theorem crossSum_mean : (𝔼 σ, crossSum h r₁ r₂ σ) = 0 := by
  simp only [crossSum, expect_sum_comm, crossTerm, ← mul_expect, expect_sub_distrib,
    centered_coord_expect, sub_self, mul_zero, sum_const_zero]

private theorem sameTerm_mean (hb : 2 ≤ b) {x y : Fin (m*b)} (hxy : x ≠ y) :
    (𝔼 σ : BandPermutations m b, sameTerm σ x y) =
      if (bandIndex x).val = (bandIndex y).val then (b + 1 : ℚ) / 3 else 0 := by
  by_cases he : bandIndex x = bandIndex y
  · have ho : offset x ≠ offset y := by
      intro he'
      exact hxy (finProdFinEquiv.symm.injective (Prod.ext he he'))
    rw [if_pos ((bandIndex_eq_iff x y).mp he)]
    simp only [sameTerm, if_pos he]
    exact (coord_expect (α := P b) (bandIndex x)
      (fun σ => labelDist (σ (offset x)) (σ (offset y)))).trans (expected_labelDist hb ho)
  · rw [if_neg (mt (bandIndex_eq_iff x y).mpr he)]
    simp [sameTerm, he]

private theorem sameSum_mean (hb : 2 ≤ b) (hr : r₁ ≠ r₂) :
    (𝔼 σ, sameSum h r₁ r₂ σ) = (b + 1 : ℚ) / 3 * bandCount h r₁ r₂ := by
  have hf (s : Fin (m*b)) :=
    sameTerm_mean hb (pos_ne h r₁ r₂ hr s)
  simp only [sameSum, expect_sum_comm, hf, bandOf, bandCount, sum_ite, sum_const_zero,
    add_zero, sum_const, nsmul_eq_mul, mul_comm]
  congr 2

/-- The exact uniform mean of the distance between distinct rows after band permutation. -/
theorem avg_bandPerm_rowDist (hb : 2 ≤ b) (hr : r₁ ≠ r₂) :
    (𝔼 σ : BandPermutations m b, (rowDist (bandPerm L σ) r₁ r₂ : ℚ)) =
      b * (bandW h r₁ r₂ : ℚ) + (b + 1 : ℚ) / 3 * bandCount h r₁ r₂ := by
  simp only [rowDist_decompose h r₁ r₂, expect_add_distrib, Fintype.expect_const, crossSum_mean,
    add_zero, sameSum_mean h r₁ r₂ hb hr]

private noncomputable def weight (i : Fin m) (j : Fin b) : ℚ :=
  let x := finProdFinEquiv (i,j)
  bandSign i (bandIndex (pos h r₂ (L r₁ x))) -
    bandSign (bandIndex (pos h r₁ (L r₂ x))) i

private theorem bandSign_bound {i j : Fin m} : |bandSign i j| ≤ 1 := by
  unfold bandSign
  split_ifs <;> norm_num

private theorem weight_bound (i : Fin m) (j : Fin b) : |weight h r₁ r₂ i j| ≤ 2 := by
  unfold weight
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ (1 : ℚ) + 1 := add_le_add bandSign_bound bandSign_bound
    _ = 2 := by norm_num

private theorem crossSum_eq_linear (σ : BandPermutations m b) :
    crossSum h r₁ r₂ σ = ∑ i, linearBand (weight h r₁ r₂ i) (σ i) := by
  unfold crossSum crossTerm
  simp_rw [mul_sub, sum_sub_distrib]
  let toCol : Fin m × Fin b ≃ Fin (m*b) := finProdFinEquiv
  have left (p : Fin m × Fin b) :
      (rowPos h r₁) ((rowPos h r₁).symm (toCol p)) = toCol p :=
    Equiv.apply_symm_apply _ _
  have right (p : Fin m × Fin b) :
      (rowPos h r₂) ((rowPos h r₂).symm (toCol p)) = toCol p :=
    Equiv.apply_symm_apply _ _
  rw [← Equiv.sum_comp (toCol.trans (rowPos h r₁).symm),
      ← Equiv.sum_comp (toCol.trans (rowPos h r₂).symm)]
  change (∑ p : Fin m × Fin b, bandSign
        (bandIndex (rowPos h r₁ ((rowPos h r₁).symm (toCol p))))
        (bandIndex (pos h r₂ (L r₁ (toCol p)))) *
      centered (σ (bandIndex (rowPos h r₁ ((rowPos h r₁).symm (toCol p))))
        (offset (rowPos h r₁ ((rowPos h r₁).symm (toCol p)))))) -
    (∑ p : Fin m × Fin b, bandSign
        (bandIndex (pos h r₁ (L r₂ (toCol p))))
        (bandIndex (rowPos h r₂ ((rowPos h r₂).symm (toCol p)))) *
      centered (σ (bandIndex (rowPos h r₂ ((rowPos h r₂).symm (toCol p))))
        (offset (rowPos h r₂ ((rowPos h r₂).symm (toCol p)))))) = _
  have fst (p : Fin m × Fin b) : bandIndex (finProdFinEquiv p) = p.1 :=
    congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv p)
  have snd (p : Fin m × Fin b) : offset (finProdFinEquiv p) = p.2 :=
    congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv p)
  simp only [left, right, toCol, fst, snd, Fintype.sum_prod_type, linearBand,
    weight, sub_mul, sum_sub_distrib]

private theorem crossSum_variance_le (hb : 2 ≤ b) :
    (𝔼 σ, crossSum h r₁ r₂ σ ^ 2) ≤ ((m*b : ℕ) : ℚ) * b * (b + 1) / 3 := by
  simp_rw [crossSum_eq_linear]
  exact sum_linear_variance_le hb _ (weight_bound h r₁ r₂)

private theorem sameTerm_bounds (σ : BandPermutations m b) (x y : Fin (m*b)) :
    0 ≤ sameTerm σ x y ∧ sameTerm σ x y ≤ if bandIndex x = bandIndex y then (b : ℚ) else 0 := by
  unfold sameTerm
  split_ifs
  · refine ⟨abs_nonneg _, ?_⟩
    unfold labelDist
    have hu : ((σ (bandIndex x) (offset x)).val : ℚ) < b := by
      exact_mod_cast (σ (bandIndex x) (offset x)).isLt
    have hv : ((σ (bandIndex x) (offset y)).val : ℚ) < b := by
      exact_mod_cast (σ (bandIndex x) (offset y)).isLt
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℚ) (σ (bandIndex x) (offset x)).val],
      by linarith [Nat.cast_nonneg (α := ℚ) (σ (bandIndex x) (offset y)).val]⟩
  · exact ⟨le_rfl, le_rfl⟩

private theorem sameSum_error (hb : 2 ≤ b) (σ : BandPermutations m b) :
    |sameSum h r₁ r₂ σ - (b + 1 : ℚ) / 3 * bandCount h r₁ r₂| ≤
      b * (bandCount h r₁ r₂ : ℚ) := by
  have hs : 0 ≤ sameSum h r₁ r₂ σ := sum_nonneg fun _ _ => (sameTerm_bounds _ _ _).1
  have ht : sameSum h r₁ r₂ σ ≤ b * (bandCount h r₁ r₂ : ℚ) := by
    calc
      _ ≤ ∑ s, if bandIndex (pos h r₁ s) = bandIndex (pos h r₂ s) then (b : ℚ) else 0 :=
        sum_le_sum fun _ _ => (sameTerm_bounds _ _ _).2
      _ = _ := by
        simp only [bandIndex_eq_iff, bandOf, bandCount, sum_ite, sum_const_zero, add_zero,
          sum_const, nsmul_eq_mul, mul_comm]
        congr 2
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hu := mul_le_mul_of_nonneg_right (show (b + 1 : ℚ) / 3 ≤ b by linarith)
    (Nat.cast_nonneg (α := ℚ) (bandCount h r₁ r₂))
  have hv : 0 ≤ (b + 1 : ℚ) / 3 * bandCount h r₁ r₂ := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Reduction

section Existence

private theorem cast_expect {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ((𝔼 i, f i : ℚ) : ℝ) = 𝔼 i, (f i : ℝ) := by
  change (algebraMap ℚ ℝ) (𝔼 i, f i) = _
  exact map_expect (algebraMap ℚ ℝ) _ _

private theorem expect_abs_le_sqrt {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ)
    {v : ℝ} (hv : 0 ≤ v) (hX : (𝔼 i, X i ^ 2) ≤ v) :
    (𝔼 i, |X i|) ≤ Real.sqrt v := by
  let A : ℝ := 𝔼 i, |X i|
  have hp : 0 ≤ 𝔼 i, (|X i| - A)^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← mul_expect, ← expect_mul,
    Fintype.expect_const, sq_abs] at hp
  change 0 ≤ (𝔼 i, X i ^ 2) - 2 * A * A + A ^ 2 at hp
  change A ≤ Real.sqrt v
  by_contra! hh
  nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v,
    mul_pos (sub_pos.mpr hh) (show 0 < A + Real.sqrt v by linarith [Real.sqrt_nonneg v])]

variable {m b : ℕ} {L : Fin (m*b) → Fin (m*b) → Fin (m*b)}
local notation "N" => (m*b)

private def baseline (n : ℕ) : ℚ := (n : ℚ) * (n + 1) / 3

private theorem imbalance_abs {n : ℕ} (M : Fin n → Fin n → Fin n) :
    (imbalance M : ℝ) = ∑ r₁, ∑ r₂, if r₁ < r₂ then
      ((|(rowDist M r₁ r₂ : ℚ) - baseline n| : ℚ) : ℝ) else 0 := by
  have hq : imbalance M = ∑ r₁, ∑ r₂, if r₁ < r₂ then
      |(rowDist M r₁ r₂ : ℚ) - baseline n| else 0 := by
    unfold imbalance
    simp only [mul_sum]
    apply sum_congr rfl
    intro r₁ _
    apply sum_congr rfl
    intro r₂ _
    split_ifs
    · push_cast
      rw [← abs_of_nonneg (show (0 : ℚ) ≤ 1 / 3 by norm_num), ← abs_mul]
      congr 1
      unfold baseline
      ring
    · simp
  rw [hq]
  push_cast
  apply sum_congr rfl
  intro r₁ _
  apply sum_congr rfl
  intro r₂ _
  split_ifs <;> simp

private theorem row_error_bound (h : IsLatin L) (hb : 2 ≤ b)
    (r₁ r₂ : Fin N) :
    (𝔼 σ : BandPermutations m b, ((|(rowDist (bandPerm L σ) r₁ r₂ : ℚ) -
      baseline N| : ℚ) : ℝ)) ≤
      |(bandDrift h r₁ r₂ : ℝ)| + Real.sqrt ((↑(N : ℕ) : ℝ) * b * (b+1) / 3) +
        (b : ℝ) * bandCount h r₁ r₂ := by
  have he (σ : BandPermutations m b) :
      (rowDist (bandPerm L σ) r₁ r₂ : ℚ) - baseline N =
        bandDrift h r₁ r₂ + crossSum h r₁ r₂ σ +
          (sameSum h r₁ r₂ σ - (b + 1 : ℚ) / 3 * bandCount h r₁ r₂) := by
    rw [rowDist_decompose h r₁ r₂]
    unfold bandDrift baseline
    ring
  have hq := crossSum_variance_le h r₁ r₂ hb
  have hreal : (𝔼 σ : BandPermutations m b, (crossSum h r₁ r₂ σ : ℝ)^2) ≤
      (↑(N : ℕ) : ℝ) * b * (b+1) / 3 := by
    have hh := Rat.cast_le (K := ℝ) |>.2 hq
    rw [cast_expect] at hh
    push_cast at hh ⊢
    exact hh
  have habs := expect_abs_le_sqrt (fun σ => (crossSum h r₁ r₂ σ : ℝ)) (by positivity) hreal
  calc
    _ ≤ 𝔼 σ : BandPermutations m b, (|(bandDrift h r₁ r₂ : ℝ)| +
          |(crossSum h r₁ r₂ σ : ℝ)| + (b : ℝ) * bandCount h r₁ r₂) := by
      apply expect_le_expect
      intro σ _
      rw [he]
      push_cast
      have hh := (Rat.cast_le (K := ℝ)).2 (sameSum_error h r₁ r₂ hb σ)
      push_cast at hh
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hh)
    _ ≤ _ := by
      simp only [expect_add_distrib, Fintype.expect_const]
      exact add_le_add (add_le_add le_rfl habs) le_rfl

/-- Some tuple of within-band permutations satisfies the second-moment bound. -/
theorem exists_bandPerm_imbalance_le (h : IsLatin L) (_hm : 1 ≤ m) (hb : 2 ≤ b) :
    ∃ σ : BandPermutations m b, IsLatin (bandPerm L σ) ∧
      (imbalance (bandPerm L σ) : ℝ) ≤
        ∑ r₁ : Fin N, ∑ r₂ : Fin N, if r₁ < r₂ then
          |(bandDrift h r₁ r₂ : ℝ)| + Real.sqrt ((↑(N : ℕ) : ℝ) * b * (b+1) / 3) +
            (b : ℝ) * bandCount h r₁ r₂ else 0 := by
  classical
  have hmean : (𝔼 σ : BandPermutations m b, (imbalance (bandPerm L σ) : ℝ)) ≤
      ∑ r₁ : Fin N, ∑ r₂ : Fin N, if r₁ < r₂ then
        |(bandDrift h r₁ r₂ : ℝ)| + Real.sqrt ((↑(N : ℕ) : ℝ) * b * (b+1) / 3) +
          (b : ℝ) * bandCount h r₁ r₂ else 0 := by
    simp_rw [imbalance_abs, expect_sum_comm]
    apply sum_le_sum
    intro r₁ _
    apply sum_le_sum
    intro r₂ _
    by_cases hr : r₁ < r₂
    · simpa only [hr, if_true] using row_error_bound h hb r₁ r₂
    · simp [hr]
  obtain ⟨σ, _, hσ⟩ := exists_le_of_expect_le (s := univ) univ_nonempty hmean
  exact ⟨σ, bandPerm_isLatin σ h, hσ⟩

end Existence

theorem band_second_moment_exists {m b : ℕ} {L : Fin (m*b) → Fin (m*b) → Fin (m*b)}
    (h : IsLatin L) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    ∃ σ : BandPermutations m b, IsLatin (bandPerm L σ) ∧
      (imbalance (bandPerm L σ) : ℝ) ≤
        ∑ r₁ : Fin (m*b), ∑ r₂ : Fin (m*b), if r₁ < r₂ then
          |(bandDrift h r₁ r₂ : ℝ)| + Real.sqrt ((↑(m*b : ℕ) : ℝ) * b * (b+1) / 3) +
            (b : ℝ) * bandCount h r₁ r₂ else 0 :=
  exists_bandPerm_imbalance_le h hm hb

