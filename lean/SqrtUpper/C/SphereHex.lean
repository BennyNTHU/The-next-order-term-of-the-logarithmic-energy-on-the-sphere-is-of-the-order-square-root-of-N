/-
Node C: the reference hexagon has area `1`, and integrals over `hexAt A p = p + √A · 𝓗`
by the affine change of variables.
-/
import SqrtUpper.C.Sphere
import SqrtUpper.H.Green

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open Real MeasureTheory Filter Topology Metric Set

/-- The reference hexagon has unit area. -/
theorem volume_referenceHexagon : volume.real referenceHexagon = 1 := by
  have hmeas := referenceHexagon_closed.measurableSet
  have hm : Measurable (referenceHexagon.indicator (fun _ : ℂ => (1 : ℝ))) :=
    measurable_const.indicator hmeas
  have hi : IntegrableOn (fun _ : ℂ => (1 : ℝ)) referenceHexagon :=
    integrableOn_const (referenceHexagon_compact.measure_lt_top.ne)
  have h := H.hex_polar_sum hm hi
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  have hin : ∀ θ, (∫ r in (0 : ℝ)..sectorLength inradius θ, r * 1) =
      inradius ^ 2 / 2 * (1 / cos θ ^ 2) := by
    intro θ
    simp only [mul_one, integral_id, sectorLength]
    ring
  simp only [hin, Finset.sum_const, Finset.card_range, intervalIntegral.integral_const_mul]
  have hcos : ∀ x ∈ uIcc (-(π / 6)) (π / 6), cos x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith [pi_pos])] at hx
    exact (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩).ne'
  have htan : (∫ θ in (-(π / 6))..(π / 6), 1 / cos θ ^ 2) = 2 / √3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := tan)
      (fun x hx => Real.hasDerivAt_tan (hcos x hx))]
    · rw [tan_neg, Real.tan_pi_div_six]; ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuous_cos.pow 2).continuousOn
      intro x hx; exact pow_ne_zero _ (hcos x hx)
  rw [htan]
  have hs : spacing ^ 2 = 2 / √3 := by
    unfold spacing; rw [sq_sqrt (by positivity)]
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  simp only [nsmul_eq_mul, inradius, div_pow, hs]
  push_cast
  field_simp
  nlinarith [h33]

theorem mem_hexAt_affine {A : ℝ} (hA : 0 < A) (p u : ℂ) :
    p + (√A : ℂ) * u ∈ hexAt A p ↔ u ∈ referenceHexagon := by
  have hs : (√A : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hA).ne'
  change (p + (√A : ℂ) * u - p) / (√A : ℂ) ∈ referenceHexagon ↔ _
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

/-- Integrals over `hexAt A p` by `z = p + √A u`. -/
theorem integral_hexAt {A : ℝ} (hA : 0 < A) (p : ℂ) (f : ℂ → ℝ) :
    (∫ z in hexAt A p, f z) = A * ∫ u in referenceHexagon, f (p + (√A : ℂ) * u) := by
  have hmeasA : MeasurableSet (hexAt A p) := (hexAt_isClosed A p).measurableSet
  have hmeas := referenceHexagon_closed.measurableSet
  rw [← integral_indicator hmeasA, ← integral_indicator hmeas,
    ← integral_add_left_eq_self (μ := volume) _ p]
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
    (fun w => (hexAt A p).indicator f (p + w)) (√A)
  rw [Complex.finrank_real_complex] at hsc
  have hA2 : |((√A) ^ 2)⁻¹| = A⁻¹ := by
    rw [sq_sqrt hA.le, abs_of_pos (inv_pos.mpr hA)]
  rw [hA2, smul_eq_mul] at hsc
  have hcongr : (fun u : ℂ => (hexAt A p).indicator f (p + √A • u)) =
      referenceHexagon.indicator (fun u => f (p + (√A : ℂ) * u)) := by
    funext u
    rw [Complex.real_smul]
    by_cases hu : u ∈ referenceHexagon
    · rw [indicator_of_mem ((mem_hexAt_affine hA p u).mpr hu), indicator_of_mem hu]
    · rw [indicator_of_notMem (fun h => hu ((mem_hexAt_affine hA p u).mp h)), indicator_of_notMem hu]
  change (∫ u : ℂ, (fun w => (hexAt A p).indicator f (p + w)) (√A • u)) = _ at hsc
  simp only [hcongr] at hsc
  rw [hsc]
  field_simp

theorem volume_hexAt {A : ℝ} (hA : 0 < A) (p : ℂ) : volume.real (hexAt A p) = A := by
  have h := integral_hexAt hA p (fun _ => (1 : ℝ))
  rw [setIntegral_const, setIntegral_const, volume_referenceHexagon] at h
  simpa using h

end Paper3.SqrtUpper.C
