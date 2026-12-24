import Mathlib

/-!
# Theorem 1: the statement

Let `V*_N` be the minimal logarithmic energy of `N` points on the unit sphere `S² ⊂ ℝ³`, let
`A_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N` be the three-term Brauchart–Hardin–Saff expression, and
let `D_N = V*_N − A_N`. Then the limit

  `C_1 = lim_{N → ∞} D_N / √N` exists and is positive.

In other words, `V*_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N + C_1 √N + o(√N)` with `C_1 > 0`.

This file contains only definitions and the statement `Theorem_1`. It imports nothing but
Mathlib. The definitions of `V*_N` and `A_N` are those of paper 2 (`Paper2` in its `problem.lean`),
repeated here word for word in the namespace `Paper3`.
-/

open Finset Filter Topology

namespace Paper3

/-- Ambient space `ℝ³` with the Euclidean norm. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `N` points of `ℝ³`. -/
abbrev Config (N : ℕ) := Fin N → R3

/-- Admissible configurations: every point lies exactly on the unit sphere and the points are
pairwise distinct. -/
def Adm (N : ℕ) (X : Config N) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- Logarithmic energy `V_N(X) = ∑_{i<j} log (1 / ‖xᵢ − xⱼ‖)`: natural logarithm, Euclidean
chordal distance, each unordered pair counted once. -/
noncomputable def V (N : ℕ) (X : Config N) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
    Real.log (1 / ‖X p.1 - X p.2‖)

/-- The minimal energy `V*_N = inf { V_N(Y) | Y admissible }`. -/
noncomputable def Vstar (N : ℕ) : ℝ :=
  sInf (V N '' {X : Config N | Adm N X})

/-- The Brauchart–Hardin–Saff constant
`C_BHS = 2 log 2 + ½ log(2/3) + 3 log(√π / Γ(1/3))`. -/
noncomputable def CBHS : ℝ :=
  2 * Real.log 2 + (1 / 2) * Real.log (2 / 3) + 3 * Real.log (√Real.pi / Real.Gamma (1 / 3))

/-- `κ = 1/2 − log 2`. -/
noncomputable def kappa : ℝ := 1 / 2 - Real.log 2

/-- The three-term Brauchart–Hardin–Saff expression, in the unordered-pair normalization of `V`:
`A_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N`. -/
noncomputable def AN (N : ℕ) : ℝ :=
  kappa / 2 * (N : ℝ) ^ 2 - (1 / 4) * N * Real.log N + CBHS / 2 * N

/-- **Theorem 1.** The limit `C_1 = lim_{N → ∞} (V*_N − A_N) / √N` exists and is positive. -/
def Theorem_1 : Prop :=
  ∃ cstar : ℝ, 0 < cstar ∧
    Tendsto (fun N : ℕ => (Vstar N - AN N) / √(N : ℝ)) atTop (𝓝 cstar)

end Paper3
