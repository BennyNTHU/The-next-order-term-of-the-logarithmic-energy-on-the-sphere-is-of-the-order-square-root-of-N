/-
Node C, planar part 3: the statement of the planar energy bound (proved in `C/Energy.lean`).

In unit-area coordinates the cell energy, after replacing the Gram form `Q_z` by its value
`Q = Q_p` at the centre and the chordal ball by the ellipse `{Q(u) < η²}`, is
`planarEnergy α β η = (1/2π) ∫_{𝓗 ∖ {Q < η²}} Q(field) + log η`. Its limit is
`e_hex + Δ` with `|Δ| ≤ C |β|²` (six-fold symmetry kills the term linear in the strain).
-/
import SqrtUpper.C.Weak
import SqrtUpper.Statements

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set

/-- The excised planar energy of the cell field (unit area, ellipse excision). -/
def planarEnergy (α : ℝ) (β : ℂ) (η : ℝ) : ℝ :=
  (∫ u in referenceHexagon \ {u | Qf α β u < η ^ 2}, Qf α β (field α β u)) / (2 * π) + log η

/-- The planar energy bound: the limit exists and is `e_hex + O(|β|²)`. -/
def PlanarEnergyBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ α β, Adm α β → ∃ Δ : ℝ, |Δ| ≤ C * ‖β‖ ^ 2 ∧
    Tendsto (planarEnergy α β) (𝓝[>] 0) (𝓝 (eHex + Δ))

end Paper3.SqrtUpper.C
