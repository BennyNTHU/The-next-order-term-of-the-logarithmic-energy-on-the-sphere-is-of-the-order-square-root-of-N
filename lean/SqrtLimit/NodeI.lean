import SqrtLimit.I.Main

/-!
# Node I (interpolation by overwriting)

The proof is in `SqrtLimit/I/`: `Bump`, `Jet`, `Nets` (copies of `SqrtLower/X/` with `ℂ` instead of
`ℝ³`), `Collapse` (the function `ψ`), `Levels` (the steps and the fold bounds), `Main`.
Constants: `C₁ = 1536 C²`, `C = (4B)^m (2 + 20 m)`, `m = 2·17²`, `B` the bump bound.
-/

namespace Paper3.SqrtLimit

/-- **Node I (interpolation by overwriting).** -/
theorem nodeI : NodeI := I.interp_main

end Paper3.SqrtLimit
