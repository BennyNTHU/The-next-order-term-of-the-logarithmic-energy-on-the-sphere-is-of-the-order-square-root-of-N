import Proof.Bridge
import SqrtLower.Final
import SqrtUpper.Final

/-!
# The two-sided bound of order `√N`

* `Paper3.twoSidedBounds : TwoSidedBounds`, with no hypothesis: there are `c, C > 0` with
  `c √N − C ≤ V*_N − A_N ≤ C √N` for every `N ≥ 2`. The lower bound is `Paper3.lowerTarget`
  (`SqrtLower/Final.lean`), the upper bound is `Paper3.upperTarget` (`SqrtUpper/Final.lean`).

Theorem 1 follows from this bound and `Comparison`, the comparison of two sizes (`theorem_1_of_comparison` in
`Proof/Bridge.lean`). `Comparison` is proved in `SqrtLimit/`; see `Proof/Main.lean`.
-/

namespace Paper3

/-- The two-sided bound of order `√N`, with no hypothesis. -/
theorem twoSidedBounds : TwoSidedBounds :=
  twoSidedBounds_of_targets lowerTarget upperTarget

end Paper3
