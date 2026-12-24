import SqrtLimit.Assembly
import SqrtLimit.NodeP
import SqrtLimit.NodeI
import SqrtLimit.NodeG
import SqrtLimit.NodeB
import SqrtLimit.NodeO
import SqrtLimit.NodeX
import SqrtLimit.NodeS
import SqrtLimit.NodeU

/-!
# Theorem 1

* `Paper3.theorem_1 : Theorem_1`, with no hypothesis: the limit `C_1 = lim (V*_N − A_N)/√N` exists and is positive.
  The proof (`SqrtLimit/Assembly.lean`) compares two sizes `N` and `M` through *patterns*: a minimiser with `N` points
  gives a pattern of cost at most `(8π/√3)^{1/2} D_N/√N + ε` (`nodeS`, from `nodeP`, `nodeI`, `nodeG`, `nodeB`, `nodeO`, `nodeX`), and
  every pattern is realised by `M` points for all large `M` (`nodeU`).
* The two-sided bound `c √N − C ≤ V*_N − A_N ≤ C √N` is `Paper3.twoSidedBounds` (`Proof/TwoSided.lean`).
-/

namespace Paper3

open SqrtLimit in
/-- **Theorem 1.** The limit `C_1 = lim_{N → ∞} (V*_N − A_N)/√N` exists and is positive. -/
theorem theorem_1 : Theorem_1 :=
  theorem_1_of_nodes nodeP nodeI nodeG nodeB nodeO nodeX nodeS nodeU

end Paper3
