import SqrtLower.Assembly
import SqrtLower.NodeG
import SqrtLower.NodeD
import SqrtLower.NodeS
import SqrtLower.NodeQ
import SqrtLower.NodeX
import SqrtLower.NodeR
import SqrtLower.NodeK

/-!
# The lower bound of paper 3, without hypotheses

`Paper3.lowerTarget`: there are `c, C > 0` with `c √N − C ≤ D_N` for all `N ≥ 2`.
It is `lowerTarget_of_nodes` applied to the seven proved nodes.
-/

namespace Paper3

open SphericalLogEnergy.Strain.SqrtLower in
/-- The lower bound `c √N − C ≤ D_N`, with no hypotheses. -/
theorem lowerTarget : LowerTarget :=
  lowerTarget_of_nodes nodeG nodeD nodeS nodeQ nodeX nodeR nodeK

end Paper3
