import SqrtLower.Statements
import SqrtLower.X.Main

/-!
# Node X: interpolation by overwriting

The proof is in `SqrtLower/X/`:
`Bump` (the rescaled bump `ζ_{s,z}` and `|Dⁿζ| ≤ B s⁻ⁿ`), `Jet` (one overwriting step and the fold
at a point), `Nets` (nested maximal separated nets, packing, `Σ #(Y_k ∖ Y_{k−5}) ≤ 5 #Y`),
`Levels` (the list of steps, the finest level, `k(x)`), `Main` (`interp_main`).
Constants: `C₁ = C₂ = (4B)^{2·17³} · 14 · 2·17³` (`B` the bump bound), `C₃ = 5`.
-/

namespace SphericalLogEnergy.Strain.SqrtLower

/-- **Node X (interpolation by overwriting).** -/
theorem nodeX : NodeX := by
  obtain ⟨C, hC, h⟩ := NodeXAux.interp_main
  exact ⟨C, C, 5, hC, hC, by norm_num, fun k₀ hk Y hYu hd L hL f hf => h k₀ hk Y hYu hd L hL f hf⟩

end SphericalLogEnergy.Strain.SqrtLower
