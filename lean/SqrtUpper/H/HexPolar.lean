/-
Node H, part 2: the excised Dirichlet integral of `thetaPotential` on the reference hexagon,
in polar coordinates.

`∫_{hex ∖ B(0,η)} |∇H|² = 6 ∫_{-π/6}^{π/6} energyRay η θ dθ` (six-fold rotation, as in
Chandler's `reference_sector_green_mean`), and on the reference sector
`energyRay η θ = ∫_η^{L(θ)} r ((q + Re s)² + (Im s)²) dr`, `L(θ) = inradius / cos θ`.
-/
import SqrtUpper.H.Gradient

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set

/-- The hexagon with the open disc `B(0,η)` removed. -/
def excised (η : ℝ) : Set ℂ := referenceHexagon \ ball (0 : ℂ) η

/-- `|∇H|²` on the excised hexagon, `0` outside. -/
def energyDensity (η : ℝ) : ℂ → ℝ :=
  (excised η).indicator fun z => ‖fderiv ℝ thetaPotential z‖ ^ 2

/-- The radial integral of `energyDensity` along the ray of angle `θ`. -/
def energyRay (η θ : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), r * energyDensity η (polarPoint r θ)

theorem excised_measurable (η : ℝ) : MeasurableSet (excised η) :=
  referenceHexagon_closed.measurableSet.diff measurableSet_ball

theorem excised_compact (η : ℝ) : IsCompact (excised η) :=
  referenceHexagon_compact.diff isOpen_ball

theorem mem_excised_spec {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z ∈ excised η) :
    z ≠ 0 ∧ ‖z‖ < spacing := by
  refine ⟨fun h => hz.2 (by simp [h, hη]), norm_lt_spacing_of_mem_hex hz.1⟩

theorem energyDensity_measurable (η : ℝ) : Measurable (energyDensity η) :=
  ((measurable_fderiv ℝ thetaPotential).norm.pow_const 2).indicator (excised_measurable η)

theorem energyDensity_integrable {η : ℝ} (hη : 0 < η) : Integrable (energyDensity η) := by
  have hc : ContinuousOn (fun z => ‖fderiv ℝ thetaPotential z‖ ^ 2) (excised η) := fun z hz =>
    (continuousAt_normSq_fderiv (mem_excised_spec hη hz).1
      (mem_excised_spec hη hz).2).continuousWithinAt
  exact (integrable_indicator_iff (excised_measurable η)).mpr
    (hc.integrableOn_compact (excised_compact η))

theorem integral_excised_eq (η : ℝ) :
    (∫ z in excised η, ‖fderiv ℝ thetaPotential z‖ ^ 2) = ∫ z, energyDensity η z :=
  (integral_indicator (excised_measurable η)).symm

theorem energyDensity_rotate {η : ℝ} (hη : 0 < η) (z : ℂ) :
    energyDensity η (tau * z) = energyDensity η z := by
  have hn : ‖tau * z‖ = ‖z‖ := by rw [norm_mul, norm_tau, one_mul]
  have hmem : tau * z ∈ excised η ↔ z ∈ excised η := by
    simp only [excised, Set.mem_sdiff, referenceHexagon_rotate, mem_ball_zero_iff, hn]
  by_cases hz : z ∈ excised η
  · rw [energyDensity, indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
    exact normSq_fderiv_rotate (mem_excised_spec hη hz).1 (mem_excised_spec hη hz).2
  · rw [energyDensity, indicator_of_notMem (hmem.not.mpr hz), indicator_of_notMem hz]

theorem energyRay_periodic {η : ℝ} (hη : 0 < η) : Function.Periodic (energyRay η) (π / 3) := by
  intro θ
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  have he : polarPoint r (θ + π / 3) = tau * polarPoint r θ := by
    rw [polarPoint, Complex.ofReal_add, add_mul, Complex.exp_add, tau_eq, polarPoint]; ring
  change r * energyDensity η (polarPoint r (θ + π / 3)) = r * energyDensity η (polarPoint r θ)
  rw [he, energyDensity_rotate hη]

/-- The ray integrand on the reference sector. -/
def rayDensity (θ r : ℝ) : ℝ :=
  r * ((qSlope r + (polarSlope r θ).re) ^ 2 + (polarSlope r θ).im ^ 2)

theorem sectorLength_spec {θ : ℝ} (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    inradius ≤ sectorLength inradius θ ∧ sectorLength inradius θ ≤ clipRadius :=
  (sectorLength_bounds hexagon_reference_admissible
    (show θ ∈ Icc (0 - π / 6) (0 + π / 6) by simpa using ht)).2

theorem energyRay_sector {η θ : ℝ} (hη : 0 < η) (hηr : η ≤ inradius)
    (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    energyRay η θ = ∫ r in η..sectorLength inradius θ, rayDensity θ r := by
  set L := sectorLength inradius θ with hLdef
  have hL := sectorLength_spec ht
  have hηL : η ≤ L := hηr.trans hL.1
  calc energyRay η θ = ∫ r in Ioi (0 : ℝ), (Icc η L).indicator (rayDensity θ) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 < r := hr
        change r * energyDensity η (polarPoint r θ) = _
        have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr')
        have hmem : polarPoint r θ ∈ excised η ↔ r ∈ Icc η L := by
          rw [excised, Set.mem_sdiff, referenceHexagon_on_sector hr'.le ht, mem_ball_zero_iff, hn,
            not_lt, mem_Icc, and_comm]
        by_cases hin : r ∈ Icc η L
        · rw [energyDensity, indicator_of_mem (hmem.mpr hin), indicator_of_mem hin, rayDensity,
            normSq_fderiv_polar hr' (hin.2.trans_lt (hL.2.trans_lt clip_below_spacing))]
        · rw [energyDensity, indicator_of_notMem (hmem.not.mpr hin), indicator_of_notMem hin,
            mul_zero]
    _ = ∫ r in Icc η L, rayDensity θ r := by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (show Icc η L ⊆ Ioi 0 from fun r hr => hη.trans_le hr.1)]
    _ = _ := by rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hηL]

/-- Six congruent sectors: `∫ energyDensity = 6 ∫_{-π/6}^{π/6} energyRay`. -/
theorem integral_energyDensity {η : ℝ} (hη : 0 < η) :
    (∫ z, energyDensity η z) = 6 * ∫ θ in (-(π / 6))..(π / 6), energyRay η θ := by
  obtain ⟨he, hg⟩ := reference_polar_fubini (energyDensity_measurable η)
    (energyDensity_integrable hη)
  change (∫ z, energyDensity η z) = (∫ θ in Ioo (-π) π, energyRay η θ) at he
  change IntegrableOn (energyRay η) (Ioo (-π) π) at hg
  have hp := energyRay_periodic hη
  have hr : IntervalIntegrable (energyRay η) volume 0 (π / 3) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr <|
      hg.mono_set (fun x hx => ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩)
  have h₆ := hp.intervalIntegral_add_zsmul_eq 6 (-π) (hp.intervalIntegrable₀ (by positivity) hr)
  norm_num only [Int.reduceNeg, Int.reduceAdd, zsmul_eq_mul, Int.cast_ofNat] at h₆
  rw [show -π + (6 : ℝ) * (π / 3) = π by ring] at h₆
  have hshift := hp.intervalIntegral_add_eq (-π) (-(π / 6))
  rw [show -(π / 6) + π / 3 = π / 6 by ring] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo, ← he] at h₆
  linarith

end Paper3.SqrtUpper.H
