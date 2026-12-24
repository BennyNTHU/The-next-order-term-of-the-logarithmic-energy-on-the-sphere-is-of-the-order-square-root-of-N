import SqrtLimit.G.Final

/-!
# Node G: the logarithmic gain

`nodeG : NodeP → NodeI → GainStatement`. Files: `G/Basic` (test functions, Step 1), `G/Partition`,
`G/Field` (the equation at scales `1` and `τ`), `G/Combi` (bad points, Step 2), `G/Block`, `G/Block2` (Step 4),
`G/Weak` (Step 3, choice of the constants), `G/Shift` (translation), `G/Final` (Step 5).
The hypothesis `NodeP` is not used: Step 5 uses `P.dist_moll`, which is proved.
-/

namespace Paper3.SqrtLimit

open MeasureTheory Metric Real

theorem nodeG : NodeG := by
  intro _ hI Λ κ₀ hΛ hκ₀ η hη
  obtain ⟨t₁, C, ht₁, hC, h⟩ := G.gain_zero hI hΛ hκ₀ hη
  refine ⟨t₁, C, ht₁, hC, fun R O z L hL hR hE => ?_⟩
  have e1 : (G.shift O z hR).e.real (ball 0 (16 * L)) = O.e.real (ball z (16 * L)) := by
    change (G.trM O.e z).real _ = _
    rw [G.trM_ball, zero_add]
  obtain ⟨c, hc, h1⟩ := h L hL (G.shift O z hR) (by rw [e1]; exact hE)
  refine ⟨c, hc, ?_⟩
  rw [e1] at h1
  have e2 : ∫ w in ball 0 L, ‖(G.shift O z hR).W w - c‖ = ∫ w in ball z L, ‖O.W w - c‖ := by
    have := G.setIntegral_tr z (ball 0 L) fun w => ‖O.W w - c‖
    rwa [G.tr_ball, zero_add] at this
  rw [← e2]; exact h1

end Paper3.SqrtLimit
