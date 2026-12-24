/-
Node H, part 4: the finite part of the reference sector, from Chandler's exact identities.

`width ∫ explicitL(L) + 2π ∬ bulkFirst + ∬ bulkEnergy − 2 width ∫ topReg + 4 width coreShift
  = 2 width etaConstant`,
obtained from `reference_straight_action` (with `action_reduction`), `regular_energy`,
`radial_first_moment` and `logarithmic_pole_flux` by one pointwise identity on the top edge.
-/
import SqrtUpper.H.Energy

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set

theorem top_mem {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : (u, (1 : ℝ)) ∈ rectangle :=
  ⟨hu, by constructor <;> norm_num⟩

theorem intervalIntegrable_unit {f : ℝ → ℝ} (h : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt f u) :
    IntervalIntegrable f volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact fun u hu => (h u hu).continuousWithinAt

theorem chandler_core :
    width * (∫ u in (-1 : ℝ)..1, explicitL (lengthAt u)) + 2 * π * rectangleIntegral bulkFirst +
      rectangleIntegral bulkEnergy - 2 * width * (∫ u in (-1 : ℝ)..1, topReg u) +
      4 * width * coreShift = 2 * width * etaConstant := by
  have SA := reference_straight_action
  rw [action_reduction] at SA
  have RE : rectangleIntegral bulkEnergy =
      ∫ u in (-1 : ℝ)..1, topReg u * (width * (1 - π * lengthAt u ^ 2)) := regular_energy
  have FM : rectangleIntegral bulkFirst =
      ∫ u in (-1 : ℝ)..1, lengthAt u ^ 2 / 2 * (width * (1 - π * lengthAt u ^ 2)) := by
    refine radial_first_moment.trans ?_
    simp only [radialMoment, radiusAt, one_mul]
  have PF : (∫ u in (-1 : ℝ)..1, width * (topReg u - (1 - π * lengthAt u ^ 2) *
      log (lengthAt u))) = 2 * width * coreShift := logarithmic_pole_flux
  have cl : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt lengthAt u := fun u hu => length_cont hu
  have ct : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt topReg u := fun u hu => topReg_cont hu
  have cn : ∀ u ∈ Icc (-1 : ℝ) 1, lengthAt u ≠ 0 := fun u hu => (bounds (top_mem hu)).2.2.1.ne'
  have i1 : IntervalIntegrable (fun u => width * explicitL (lengthAt u)) volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by
      have l := cl u hu; have n := cn u hu
      unfold explicitL; fun_prop (disch := assumption)
  have i2 : IntervalIntegrable (fun u => 2 * width * topReg u) volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by have t := ct u hu; fun_prop
  have i3 : IntervalIntegrable (fun u => 2 * π * (lengthAt u ^ 2 / 2 *
      (width * (1 - π * lengthAt u ^ 2)))) volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by have l := cl u hu; fun_prop
  have i4 : IntervalIntegrable (fun u => 2 * π * (width * topBase u)) volume (-1) 1 :=
    base_mass_integrable.1.const_mul _
  have i5 : IntervalIntegrable (fun u => 2 * (topReg u * (width * (1 - π * lengthAt u ^ 2))))
      volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by have l := cl u hu; have t := ct u hu; fun_prop
  have i6 : IntervalIntegrable (fun u => 2 * (width * (topReg u - (1 - π * lengthAt u ^ 2) *
      log (lengthAt u)))) volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by
      have l := cl u hu; have t := ct u hu; have n := cn u hu
      fun_prop (disch := assumption)
  have pt : ∀ u ∈ uIcc (-1 : ℝ) 1,
      width * explicitL (lengthAt u) - 2 * width * topReg u +
        2 * π * (lengthAt u ^ 2 / 2 * (width * (1 - π * lengthAt u ^ 2))) =
      2 * π * (width * topBase u) - 2 * (topReg u * (width * (1 - π * lengthAt u ^ 2))) -
        2 * (width * (topReg u - (1 - π * lengthAt u ^ 2) * log (lengthAt u))) := by
    intro u _
    simp only [explicitL, topBase, singularRadial]
    field_simp
    ring
  have e := intervalIntegral.integral_congr (μ := volume) pt
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_sub (i4.sub i5) i6, intervalIntegral.integral_sub i4 i5] at e
  simp only [intervalIntegral.integral_const_mul] at e SA PF
  rw [← FM, ← RE] at e
  have SA' : 2 * π * (width * ∫ u in (-1 : ℝ)..1, topBase u) =
      π / 3 * etaConstant + rectangleIntegral bulkEnergy := by
    rw [show (width * ∫ u in (-1 : ℝ)..1, topBase u) =
      etaConstant / 6 + rectangleIntegral bulkEnergy / (2 * π) by linarith]
    field_simp
    ring
  have hw : width = π / 6 := rfl
  linear_combination e + SA' - 2 * etaConstant * hw - 2 * PF

end Paper3.SqrtUpper.H
