import SqrtLimit.Statements
import Proof.TwoSided

/-!
# Limit theorem: assembly from the nodes

`theorem_1_of_nodes`: the node statements of `StatementsPlane.lean` and `Statements.lean` imply `Paper3.Theorem_1`.
The two-sided bound `Paper3.twoSidedBounds` is proved; the nodes are used only for `Paper3.Comparison`:
the pattern of a minimiser with `N` points has cost `≤ ρ_N D_N + ε`, and every pattern bounds `ρ_M D_M` for large `M`
(`comparison_of_patterns`); `ρ_N = √κ₀ / √N`.
-/

noncomputable section

open Filter Topology Real

namespace Paper3.SqrtLimit

open Paper3.SqrtUpper (rhoN kappa0 kappa0_pos rhoN_eq)

/-- `ρ_N D_N = √κ₀ · D_N/√N`. -/
theorem rho_mul_eq (N : ℕ) : rhoN N * (Vstar N - AN N) = √kappa0 * ratio N := by
  rw [rhoN_eq, ratio]; ring

/-- The two sides give the comparison of two sizes. -/
theorem comparison_of_patterns {K m₀ : ℝ} (hL : LowerPatterns K m₀) (hU : UpperPatterns K m₀) : Comparison := by
  intro ε hε
  have hq : 0 < √kappa0 := Real.sqrt_pos.2 kappa0_pos
  have hδ : 0 < √kappa0 * ε / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := hL _ hδ
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨P, hP, hc⟩ := hN₀ N hN
  filter_upwards [hU P hP _ hδ] with M hM
  rw [rho_mul_eq] at hc hM
  have h : √kappa0 * ratio M ≤ √kappa0 * (ratio N + ε) := by linarith
  exact le_of_mul_le_mul_left h hq

/-- **Theorem 1 from the nodes.** -/
theorem theorem_1_of_nodes (hP : NodeP) (hI : NodeI) (hG : NodeG) (hB : NodeB) (hO : NodeO) (hX : NodeX)
    (hS : NodeS) (hU : NodeU) : Theorem_1 := by
  obtain ⟨K, m₀, hK, hm₀, hU'⟩ := hU
  exact theorem_1_of_comparison twoSidedBounds
    (comparison_of_patterns (hS hP (hG hP hI) hB (hO hP) (hX (hO hP)) K m₀ hK hm₀) hU')

end Paper3.SqrtLimit
