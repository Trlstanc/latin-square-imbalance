import Mathlib

/-!
# Minimum Imbalance of Latin Squares of Order `n ≡ 1 (mod 3)` — Core Definitions

Source: H. Xia, C. P. Gomes, B. Selman, S. Szeider,
*Agentic Neurosymbolic Collaboration for Mathematical Discovery: A Case Study in Combinatorial Design*
(`arXiv:2603.08322v2`, 2026), Sections 2 and 4.

Problem page on Left to Solve:
https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3

Definitions follow the exact statement formalization in `lefttosolve2/open-math-agents`
(`OMA.S_aist_latin_square_imbalance_1_mod_3`) so every module in this repository proves
theorems directly against the official benchmark definitions, with zero `sorry`s.
-/

namespace OMA.S_aist_latin_square_imbalance_1_mod_3

/-- A Latin square of order `n`: each symbol occurs exactly once in every row and in every
column. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (L r)) ∧ ∀ c, Function.Bijective (fun r => L r c)

/-- The distance `d(r₁, r₂) = ∑_s |pos(r₁, s) - pos(r₂, s)|` between rows `r₁` and `r₂`,
written as a sum over the pairs of columns `(c₁, c₂)` carrying the same symbol. -/
def rowDist {n : ℕ} (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ :=
  ∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0

/-- The imbalance `I(L) = (1/3) ∑_{r₁ < r₂} |3·d(r₁, r₂) - n(n+1)|`. -/
def imbalance {n : ℕ} (L : Fin n → Fin n → Fin n) : ℚ :=
  (1 / 3 : ℚ) * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
    if r₁ < r₂ then (|3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| : ℚ) else 0

/-- Open conjecture (`aist-latin-square-imbalance-1-mod-3.R1.H2`):
For every `n ≡ 1 (mod 3)`, there exists a Latin square of order `n` attaining the sharp
lower bound `4n(n-1)/9`. -/
def Conjecture : Prop :=
  ∀ n : ℕ, n % 3 = 1 →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

end OMA.S_aist_latin_square_imbalance_1_mod_3
