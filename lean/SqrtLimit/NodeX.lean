import SqrtLimit.X.Assembly
import SqrtLimit.X.Correction
import SqrtLimit.X.Identity
import SqrtLimit.X.PieceMain
import SqrtLimit.X.ChargeMain
import SqrtLimit.X.ExcellentMain
import SqrtLimit.X.CutsMain
import SqrtLimit.X.GlueMain

/-!
# Node X (cutting out a block) is proved

`X.nodeX_of` (`X/Assembly.lean`) proves `NodeX` from seven sub-nodes; each of them is proved in its own file.
-/

namespace Paper3.SqrtLimit

open X in
/-- **Node X**: a box of a minimiser around a wall can be cut out and made into a `Block`. -/
theorem nodeX : NodeX :=
  nodeX_of pieceStatement chargeStatement excellentStatement nodeCuts correctionStatement identityStatement glueStatement

end Paper3.SqrtLimit
