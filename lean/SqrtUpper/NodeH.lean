/-
Node H: the finite part of the reference hexagon.

`(1/2π) ∫_{hex ∖ B(0,η)} |∇H|² + log η → etaConstant = CBHS − log(4π)/2` as `η → 0⁺`, where
`H = thetaPotential` (Chandler's normalisation: `−ΔH = 2πδ₀ − 2π`, mean zero on the hexagon).

Proof: for `0 < η ≤ inradius`, polar coordinates and the six-fold rotation give
`∫ = 6 ∫_{-π/6}^{π/6} energyRay η` (`SqrtUpper.H.HexPolar`); on each ray the explicit part
integrates to `explicitL L − explicitL η` and the bounded part is handled in Chandler's
parameter rectangle (`SqrtUpper.H.Energy`); the resulting finite part is `etaConstant` by
Chandler's exact reference identities (`SqrtUpper.H.Core`). The error is
`|hexEnergyAt η − etaConstant| ≤ πη² + π²η⁴/4 + Mη`.
-/
import SqrtUpper.Statements
import SqrtUpper.H.Core
import EquianharmonicPeriod

noncomputable section
namespace Paper3.SqrtUpper
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set
open Paper3.SqrtUpper.H

namespace H

theorem energyRay_intervalIntegrable {η : ℝ} (hη : 0 < η) :
    IntervalIntegrable (energyRay η) volume (-(π / 6)) (π / 6) := by
  obtain ⟨-, hg⟩ := reference_polar_fubini (energyDensity_measurable η)
    (energyDensity_integrable hη)
  change IntegrableOn (energyRay η) (Ioo (-π) π) at hg
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).mpr <|
    hg.mono_set (fun x hx => ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩)

theorem inradius_le_clip : inradius ≤ clipRadius :=
  (sectorLength_spec (θ := 0) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1.trans
    (sectorLength_spec (θ := 0) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2

theorem exists_tail_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ r : ℝ, 0 ≤ r → r ≤ clipRadius →
    |tailDensity θ r| ≤ M := by
  obtain ⟨K, hK, hb⟩ := exists_slope_bound
  have hc : 0 ≤ clipRadius := by unfold clipRadius; positivity
  refine ⟨2 * (π * clipRadius ^ 2 + 1) * K + clipRadius * K ^ 2, by positivity, ?_⟩
  intro θ r hr hrc
  have hs := hb r θ (by rwa [abs_of_nonneg hr])
  have hre : |(polarSlope r θ).re| ≤ K := (Complex.abs_re_le_norm _).trans hs
  have hsq : (polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2 ≤ K ^ 2 := by
    have : ‖polarSlope r θ‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hr2 : r ^ 2 ≤ clipRadius ^ 2 := pow_le_pow_left₀ hr hrc 2
  have h1 : |2 * (π * r ^ 2 - 1) * (polarSlope r θ).re| ≤ 2 * (π * clipRadius ^ 2 + 1) * K := by
    rw [abs_mul, abs_mul]
    have : |π * r ^ 2 - 1| ≤ π * clipRadius ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [pi_pos, sq_nonneg r]
    have h2 : |(2 : ℝ)| = 2 := abs_two
    rw [h2]
    have := mul_le_mul this hre (abs_nonneg _) (by positivity)
    linarith
  have h2 : |r * ((polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2)| ≤ clipRadius * K ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hr (by positivity))]
    exact mul_le_mul hrc hsq (by positivity) hc
  unfold tailDensity
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The quantitative form of node H. -/
theorem hexEnergy_close : ∃ M : ℝ, 0 ≤ M ∧ ∀ η : ℝ, 0 < η → η ≤ inradius →
    |hexEnergyAt η - etaConstant| ≤ π * η ^ 2 + π ^ 2 * η ^ 4 / 4 + M * η := by
  obtain ⟨M, hM, hb⟩ := exists_tail_bound
  refine ⟨M, hM, fun η hη hηr => ?_⟩
  have hw : width = π / 6 := rfl
  have wpos : 0 < width := by rw [hw]; positivity
  -- the sector integral in the rectangle variable `u`
  set Y : ℝ → ℝ := fun u => width * energyRay η (angleAt u) with hY
  have hS : (∫ θ in (-(π / 6))..(π / 6), energyRay η θ) = ∫ u in (-1 : ℝ)..1, Y u := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) (energyRay η) width
    rw [mul_neg_one, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul, hw] at h
    exact h.symm
  have iY : IntervalIntegrable Y volume (-1) 1 := by
    have h := (energyRay_intervalIntegrable hη).comp_mul_left (c := width)
    rw [show -(π / 6) / width = -1 by rw [hw]; field_simp,
      show π / 6 / width = 1 by rw [hw]; field_simp] at h
    exact h.const_mul width
  set X : ℝ → ℝ := fun u => width * (explicitL (lengthAt u) - explicitL η) +
    (2 * π * (∫ s in (0 : ℝ)..1, bulkFirst (u, s)) + (∫ s in (0 : ℝ)..1, bulkEnergy (u, s)) -
      2 * width * (topReg u - coreShift)) with hX
  have cl : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt lengthAt u := fun u hu => length_cont hu
  have ct : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt topReg u := fun u hu => topReg_cont hu
  have cn : ∀ u ∈ Icc (-1 : ℝ) 1, lengthAt u ≠ 0 := fun u hu => (bounds (top_mem hu)).2.2.1.ne'
  have i1 : IntervalIntegrable (fun u => explicitL (lengthAt u)) volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => by
      have l := cl u hu; have n := cn u hu
      unfold explicitL; fun_prop (disch := assumption)
  have i2 : IntervalIntegrable topReg volume (-1) 1 :=
    intervalIntegrable_unit fun u hu => ct u hu
  have iF := inner_integrable bulks_continuous.2
  have iE := inner_integrable bulks_continuous.1
  have iX : IntervalIntegrable X volume (-1) 1 :=
    ((i1.sub intervalIntegrable_const).const_mul width).add
      (((iF.const_mul (2 * π)).add iE).sub ((i2.sub intervalIntegrable_const).const_mul _))
  -- `∫ X` by Chandler's identities
  have hIX : (∫ u in (-1 : ℝ)..1, X u) = 2 * width * etaConstant - 2 * width * explicitL η := by
    have core := chandler_core
    simp only [hX]
    rw [intervalIntegral.integral_add ((i1.sub intervalIntegrable_const).const_mul width)
        (((iF.const_mul (2 * π)).add iE).sub ((i2.sub intervalIntegrable_const).const_mul _)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 intervalIntegrable_const,
      intervalIntegral.integral_sub ((iF.const_mul (2 * π)).add iE)
        ((i2.sub intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_add (iF.const_mul (2 * π)) iE,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub i2 intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    change width * ((∫ u in (-1 : ℝ)..1, explicitL (lengthAt u)) - (1 - -1) * explicitL η) +
      (2 * π * rectangleIntegral bulkFirst + rectangleIntegral bulkEnergy -
        2 * width * ((∫ u in (-1 : ℝ)..1, topReg u) - (1 - -1) * coreShift)) = _
    linear_combination core
  -- the remainder
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1, Y u - X u =
      -(width * ∫ r in (0 : ℝ)..η, tailDensity (angleAt u) r) := by
    intro u hu
    have ht : angleAt u ∈ Icc (-(π / 6)) (π / 6) := (bounds (top_mem hu)).1
    have h1 := energyRay_split hη hηr ht
    have h2 := tail_full_ray hu
    simp only [hY, hX]
    rw [h1]
    change width * (explicitL (lengthAt u) - explicitL η +
      ((∫ r in (0 : ℝ)..lengthAt u, tailDensity (angleAt u) r) -
        ∫ r in (0 : ℝ)..η, tailDensity (angleAt u) r)) - _ = _
    rw [mul_add, mul_sub width (∫ r in (0 : ℝ)..lengthAt u, tailDensity (angleAt u) r), h2]
    ring
  have hR : |∫ u in (-1 : ℝ)..1, (Y u - X u)| ≤ width * (M * η) * 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (C := width * (M * η)) (f := fun u => Y u - X u) (fun u hu => by
        have hu' : u ∈ Icc (-1 : ℝ) 1 := by
          rw [uIoc_of_le (by norm_num)] at hu; exact ⟨hu.1.le, hu.2⟩
        rw [hpt u hu', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos wpos]
        refine mul_le_mul_of_nonneg_left ?_ wpos.le
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (C := M)
          (f := tailDensity (angleAt u)) (fun r hr => by
            rw [uIoc_of_le hη.le] at hr
            exact hb _ _ hr.1.le (hr.2.trans (hηr.trans inradius_le_clip)))
        rwa [sub_zero, abs_of_pos hη, Real.norm_eq_abs] at this)
    rw [Real.norm_eq_abs] at h
    norm_num at h
    linarith
  have hsplit : (∫ u in (-1 : ℝ)..1, Y u) =
      (∫ u in (-1 : ℝ)..1, X u) + ∫ u in (-1 : ℝ)..1, (Y u - X u) := by
    rw [intervalIntegral.integral_sub iY iX]; ring
  -- assemble
  have hE : hexEnergyAt η = (6 * ∫ u in (-1 : ℝ)..1, Y u) / (2 * π) + log η := by
    rw [hexEnergyAt, show referenceHexagon \ ball (0 : ℂ) η = excised η from rfl,
      integral_excised_eq, integral_energyDensity hη, hS]
  set R := ∫ u in (-1 : ℝ)..1, (Y u - X u)
  have hval : hexEnergyAt η - etaConstant =
      π * η ^ 2 - π ^ 2 * η ^ 4 / 4 + 3 / π * R := by
    rw [hE, hsplit, hIX, hw]
    unfold explicitL
    field_simp
    ring
  have hR' : |3 / π * R| ≤ M * η := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / π)]
    calc 3 / π * |R| ≤ 3 / π * (width * (M * η) * 2) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = M * η := by rw [hw]; field_simp; ring
  rw [hval]
  calc |π * η ^ 2 - π ^ 2 * η ^ 4 / 4 + 3 / π * R|
      ≤ |π * η ^ 2 - π ^ 2 * η ^ 4 / 4| + |3 / π * R| := abs_add_le _ _
    _ ≤ (π * η ^ 2 + π ^ 2 * η ^ 4 / 4) + M * η := by
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

theorem chandler_bhs_eq : SphericalLogEnergy.bhs = Smale7.ErrorControl.RouteA.CBHS := by
  unfold SphericalLogEnergy.bhs Smale7.ErrorControl.RouteA.CBHS; ring

end H

/-- **Node H.** -/
theorem nodeH : NodeH := by
  obtain ⟨M, hM, hb⟩ := H.hexEnergy_close
  have hlim : Smale7.ErrorControl.RouteA.CBHS - log (4 * π) / 2 = etaConstant := by
    rw [← H.chandler_bhs_eq, ← etaConstant_shift]; ring
  unfold NodeH
  rw [hlim]
  have hin : 0 < inradius := by unfold inradius spacing; positivity
  have hg : Tendsto (fun η : ℝ => π * η ^ 2 + π ^ 2 * η ^ 4 / 4 + M * η) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun η : ℝ => π * η ^ 2 + π ^ 2 * η ^ 4 / 4 + M * η) := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖hexEnergyAt η - etaConstant‖ ≤
      π * η ^ 2 + π ^ 2 * η ^ 4 / 4 + M * η := by
    filter_upwards [Ioo_mem_nhdsGT hin] with η hη
    rw [Real.norm_eq_abs]
    exact hb η hη.1 hη.2.le
  have h0 := squeeze_zero_norm' hev hg
  simpa using h0.add_const etaConstant

end Paper3.SqrtUpper
