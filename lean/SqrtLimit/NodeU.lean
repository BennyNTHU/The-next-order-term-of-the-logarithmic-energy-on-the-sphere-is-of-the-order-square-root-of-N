import SqrtLimit.U.Assembly
import SqrtLimit.U.Energy
import SqrtLimit.U.Fill
import SqrtLimit.U.Transfer
import SqrtLimit.U.FlatBlocks
import SqrtLimit.U.Skel
import SqrtLimit.U.PatchMain
import SqrtLimit.U.StripMain
import SqrtLimit.U.GlueMain

/-!
# Node U (the upper side) is proved

`U.nodeU_of` (`U/Assembly.lean`) proves `NodeU` from eight sub-props; each of them is proved in its own file.
-/

namespace Paper3.SqrtLimit

open U in
/-- **Node U**: every pattern is realised, up to `ε`, by configurations of `N` points for all large `N`. -/
theorem nodeU : NodeU :=
  nodeU_of energyPieces fillSharp blockTransfer flatBlocks skeletonProp patchProp stripProp glueProp

end Paper3.SqrtLimit
