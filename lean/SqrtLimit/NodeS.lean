import SqrtLimit.S.Assembly
import SqrtLimit.S.Window
import SqrtLimit.S.Rot
import SqrtLimit.S.Light
import SqrtLimit.S.Write
import SqrtLimit.S.Fan
import SqrtLimit.S.Align
import SqrtLimit.S.Trace
import SqrtLimit.S.BlockMain

/-!
# Node S (the lower side) is proved

`S.nodeS_of` (`S/Assembly.lean`) proves `NodeS` from twelve sub-nodes (`S/Defs.lean`); each of them is proved in its own
file.
-/

namespace Paper3.SqrtLimit

open S in
/-- **Node S**: a minimiser with `N` points gives, for large `N`, a pattern of cost at most `ρ_N D_N`, up to `ε`. -/
theorem nodeS : NodeS :=
  nodeS_of windowStatement roundStatement rotStatement gridStatement frameStatement lightStatement bvStatement
    alignStatement traceStatement blockStatement fanStatement writeStatement

end Paper3.SqrtLimit
