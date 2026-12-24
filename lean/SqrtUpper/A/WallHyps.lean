import SqrtUpper.A.Holonomy
import SqrtUpper.A.Transition

/-!
# Node A: `WallHyps`

The holonomy lemma (`A/Holonomy.lean`) and the transition maps (`A/Transition.lean`) together.
-/

namespace Paper3.SqrtUpper.A

theorem wallHyps : WallHyps := wallHyps_of (B := 2) Hol.frame_near Hol.holonomy

end Paper3.SqrtUpper.A
