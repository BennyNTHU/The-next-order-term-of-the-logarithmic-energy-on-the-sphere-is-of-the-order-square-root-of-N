import SqrtUpper.Assembly
import SqrtUpper.NodeH
import SqrtUpper.NodeC
import SqrtUpper.NodeE
import SqrtUpper.NodeF
import SqrtUpper.P1.Packing
import SqrtUpper.NodeW
import SqrtUpper.A.WallHyps
import SqrtUpper.A.AssemblyA
import SqrtUpper.A.Compat
import SqrtUpper.A.Defect
import SqrtUpper.A.Strain
import SqrtUpper.A.Cover

/-!
# The upper bound of paper 3, without hypotheses

* `Paper3.SqrtUpper.nodeA`: the atlas, from the four parts proved in
  `A/Compat.lean`, `A/Defect.lean`, `A/Strain.lean`, `A/Cover.lean` and the wall hypotheses
  `A/WallHyps.lean`.
* `Paper3.upperTarget`: there is `C > 0` with `D_N ≤ C √N` for all `N ≥ 2`.
-/

namespace Paper3

namespace SqrtUpper

/-- The atlas: a packing by strained hexagons with `Σ (s² + o) ≤ C/ρ`. -/
theorem nodeA : NodeA :=
  A3.nodeA_of A.wallHyps A3.compatProp A3.defectProp A3.strainProp A3.coverProp

end SqrtUpper

open SqrtUpper in
/-- The upper bound `D_N ≤ C √N`, with no hypotheses. -/
theorem upperTarget : UpperTarget :=
  upperTarget_of_nodes nodeH nodeC nodeE nodeF nodeW nodeA

end Paper3
