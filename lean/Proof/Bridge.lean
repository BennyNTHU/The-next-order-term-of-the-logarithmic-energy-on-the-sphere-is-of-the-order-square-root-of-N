import problem
import Foundations.Smale7Problem
import HullGeometry.RouteARate

/-!
# From the two bounds to Theorem 1

The statement in `problem.lean` uses its own copies of `V*_N` and `A_N`. They are definitionally
equal to the definitions used in the code of paper 2 (`vstar_eq`, `an_eq`).

* `LowerTarget` and `UpperTarget` are the lower and the upper bound of order `√N`, stated with the
  definitions of paper 2; the first is proved in `SqrtLower/`, the second in `SqrtUpper/`.
* `TwoSidedBounds` is their conjunction, stated with the definitions of `problem.lean`
  (`twoSidedBounds_of_targets`).
* `Comparison` is the comparison of two sizes of `N`: for every `ε > 0`, every large `N` and every
  `M` that is large depending on `N`, `D_M/√M ≤ D_N/√N + ε`.
* `theorem_1_of_comparison`: `TwoSidedBounds` and `Comparison` imply `Theorem_1`.
  `Comparison` is proved in `SqrtLimit/` (`Main.lean` puts the two together).
-/

open Filter Topology

namespace Paper3

theorem vstar_eq (N : ℕ) : Vstar N = Smale7.Vstar N := rfl

theorem an_eq (N : ℕ) : AN N = Smale7.ErrorControl.RouteA.AN N := rfl

/-- Lower bound: `D_N ≥ c √N − C` for every `N ≥ 2`. -/
def LowerTarget : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    c * √(N : ℝ) - C ≤ Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N

/-- Upper bound: `D_N ≤ C √N` for every `N ≥ 2`. -/
def UpperTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N ≤ C * √(N : ℝ)

/-- The two-sided bound: `c √N − C ≤ V*_N − A_N ≤ C √N` for every `N ≥ 2`. -/
def TwoSidedBounds : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → c * √(N : ℝ) - C ≤ Vstar N - AN N ∧ Vstar N - AN N ≤ C * √(N : ℝ)

/-- The two bounds give the two-sided bound, with `C = max C₁ C₂`. -/
theorem twoSidedBounds_of_targets (hL : LowerTarget) (hU : UpperTarget) : TwoSidedBounds := by
  obtain ⟨c, C₁, hc, hC₁, hlow⟩ := hL
  obtain ⟨C₂, hC₂, hup⟩ := hU
  refine ⟨c, max C₁ C₂, hc, lt_max_of_lt_left hC₁, fun N hN => ⟨?_, ?_⟩⟩
  · have h := hlow N hN
    rw [vstar_eq, an_eq]
    have : C₁ ≤ max C₁ C₂ := le_max_left _ _
    linarith
  · have h := hup N hN
    rw [vstar_eq, an_eq]
    have hs : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have : C₂ * √(N : ℝ) ≤ max C₁ C₂ * √(N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hs
    linarith

/-- `D_N / √N`. -/
noncomputable def ratio (N : ℕ) : ℝ := (Vstar N - AN N) / √(N : ℝ)

/-- Comparison of two sizes: for every `ε > 0` and every large `N`, `D_M/√M ≤ D_N/√N + ε` for all
`M` that are large depending on `N`. -/
def Comparison : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ᶠ M : ℕ in atTop, ratio M ≤ ratio N + ε

/-- The two-sided bound and the comparison of two sizes imply Theorem 1. -/
theorem theorem_1_of_comparison (hB : TwoSidedBounds) (hC : Comparison) : Theorem_1 := by
  obtain ⟨c, C, hc, hC0, hb⟩ := hB
  have hsq : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- eventually `c/2 ≤ D_N/√N ≤ C`
  have hlow : ∀ᶠ N : ℕ in atTop, c / 2 ≤ ratio N := by
    filter_upwards [hsq.eventually_ge_atTop (2 * C / c), eventually_ge_atTop 2] with N h1 h2
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    rw [div_le_iff₀ hc] at h1
    rw [ratio, le_div_iff₀ hs]
    linarith [(hb N h2).1]
  have hup : ∀ᶠ N : ℕ in atTop, ratio N ≤ C := by
    filter_upwards [eventually_ge_atTop 2] with N h2
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    rw [ratio, div_le_iff₀ hs]
    exact (hb N h2).2
  have hbdd : IsBoundedUnder (· ≤ ·) atTop ratio := isBoundedUnder_of_eventually_le hup
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop ratio := isBoundedUnder_of_eventually_ge hlow
  -- the comparison gives `limsup ≤ liminf`
  have hle : limsup ratio atTop ≤ liminf ratio atTop := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := hC ε hε
    rw [← sub_le_iff_le_add]
    refine le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [sub_le_iff_le_add]
    exact limsup_le_of_le hbdd'.isCoboundedUnder_le (hN₀ N hN)
  refine ⟨liminf ratio atTop, ?_, tendsto_of_le_liminf_of_limsup_le le_rfl hle hbdd hbdd'⟩
  exact lt_of_lt_of_le (half_pos hc) (le_liminf_of_le hbdd.isCoboundedUnder_ge hlow)

end Paper3
