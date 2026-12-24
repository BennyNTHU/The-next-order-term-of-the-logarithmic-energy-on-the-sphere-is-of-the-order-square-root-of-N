/-
**Green's identity on the reference hexagon** (weak Neumann form), for node C.

For `φ` of class `C¹` on an open set `U ⊇ referenceHexagon`,
`∫_{hex} ⟨∇H, ∇φ⟩ = 2π φ(0) − 2π ∫_{hex} φ`,   `H = thetaPotential`,
with `⟨∇H(z), ∇φ(z)⟩ = fderiv ℝ φ z (gradH z)` (and `gradH = ∇H` off the pole,
`hasFDerivAt_thetaPotential`). Equivalently `−ΔH = 2πδ₀ − 2π` on the hexagon with the Neumann
condition on its edges. `∇H` is integrable (`|∇H| ≤ C/|z|`).

The proof splits the hexagon into six sectors (`hex_polar_sum`, polar coordinates), rotates
each sector onto the reference one (`gradH_rotate`), and applies `sector_weak_green`.
-/
import SqrtUpper.H.GreenSector
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate

theorem polarPoint_rotate (r θ : ℝ) (k : ℕ) :
    polarPoint r (θ + k * (π / 3)) = tau ^ k * polarPoint r θ := by
  rw [tau_eq, ← Complex.exp_nat_mul, polarPoint, polarPoint, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  push_cast; ring_nf

theorem hex_rotate_pow (k : ℕ) (z : ℂ) :
    tau ^ k * z ∈ referenceHexagon ↔ z ∈ referenceHexagon := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, referenceHexagon_rotate, ih]

theorem norm_tau_pow (k : ℕ) : ‖tau ^ k‖ = 1 := by rw [norm_pow, norm_tau, one_pow]

theorem gradH_rotate_pow {z : ℂ} (hs : ‖z‖ < spacing) (k : ℕ) :
    gradH (tau ^ k * z) = tau ^ k * gradH z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : ‖tau ^ k * z‖ < spacing := by rwa [norm_mul, norm_tau_pow, one_mul]
    rw [pow_succ', mul_assoc, gradH_rotate hn, ih, mul_assoc]

theorem polarPoint_periodic (r : ℝ) : Function.Periodic (polarPoint r) (2 * π) := by
  intro θ
  rw [polarPoint, polarPoint, Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

/-- Six sectors in polar coordinates, without any symmetry of `f`. -/
theorem hex_polar_sum {f : ℂ → ℝ} (hm : Measurable (referenceHexagon.indicator f))
    (hi : IntegrableOn f referenceHexagon) :
    (∫ z in referenceHexagon, f z) = ∑ k ∈ Finset.range 6, ∫ θ in (-(π / 6))..(π / 6),
      ∫ r in (0 : ℝ)..sectorLength inradius θ, r * f (tau ^ k * polarPoint r θ) := by
  set F := referenceHexagon.indicator f
  have hmeas := referenceHexagon_closed.measurableSet
  have hF : Integrable F := (integrable_indicator_iff hmeas).mpr hi
  obtain ⟨he, hg⟩ := reference_polar_fubini hm hF
  set ray : ℝ → ℝ := fun θ => ∫ r in Ioi (0 : ℝ), r * F (polarPoint r θ) with hray
  change (∫ z, F z) = ∫ θ in Ioo (-π) π, ray θ at he
  change IntegrableOn ray (Ioo (-π) π) at hg
  have hp : Function.Periodic ray (2 * π) := by
    intro θ; simp only [hray, polarPoint_periodic _ θ]
  have hT : (2 * π) ≠ 0 := by positivity
  have hii : ∀ a b : ℝ, IntervalIntegrable ray volume a b := by
    have h0 : IntervalIntegrable ray volume (-π) (-π + 2 * π) := by
      rw [show -π + 2 * π = π by ring]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).mpr
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hg)
    exact hp.intervalIntegrable hT h0
  set a : ℕ → ℝ := fun k => -(π / 6) + k * (π / 3) with ha
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := ray) (μ := volume) (a := a)
    (n := 6) (fun k _ => hii _ _)
  have h06 : a 0 = -(π / 6) ∧ a 6 = -(π / 6) + 2 * π := by
    constructor <;> simp only [ha] <;> push_cast <;> ring
  rw [h06.1, h06.2, ← hp.intervalIntegral_add_eq (-π) (-(π / 6)),
    show -π + 2 * π = π by ring] at hsum
  rw [integral_indicator hmeas] at he
  change (∫ z in referenceHexagon, f z) = _ at he
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← hsum]
  apply Finset.sum_congr rfl
  intro k _
  have hshift := intervalIntegral.integral_comp_add_right (a := -(π / 6)) (b := π / 6) ray
    (k * (π / 3))
  rw [show -(π / 6) + k * (π / 3) = a k from rfl,
    show π / 6 + k * (π / 3) = a (k + 1) by simp only [ha]; push_cast; ring] at hshift
  rw [← hshift]
  apply intervalIntegral.integral_congr
  intro θ ht
  rw [uIcc_of_le (by linarith [pi_pos] : -(π / 6) ≤ π / 6)] at ht
  set L := sectorLength inradius θ
  have hL := sectorLength_spec ht
  have hpos : 0 ≤ L := (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hL.1
  simp only [hray]
  calc (∫ r in Ioi (0 : ℝ), r * F (polarPoint r (θ + k * (π / 3))))
      = ∫ r in Ioi (0 : ℝ), (Iic L).indicator (fun r => r * f (tau ^ k * polarPoint r θ)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 < r := hr
        change r * referenceHexagon.indicator f (polarPoint r (θ + k * (π / 3))) = _
        rw [polarPoint_rotate]
        by_cases hl : r ≤ L
        · rw [indicator_of_mem ((hex_rotate_pow k _).mpr
            ((referenceHexagon_on_sector hr'.le ht).mpr hl)), indicator_of_mem (show r ∈ Iic L from hl)]
        · rw [indicator_of_notMem ((hex_rotate_pow k _).not.mpr
            ((referenceHexagon_on_sector hr'.le ht).not.mpr hl)),
            indicator_of_notMem (show r ∉ Iic L from hl), mul_zero]
    _ = _ := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          inter_comm, Ioi_inter_Iic, intervalIntegral.integral_of_le hpos]

theorem measurable_gradH : Measurable gradH := by
  unfold gradH
  exact ((Complex.measurable_ofReal.comp (measurable_const.sub (measurable_const.div
    (measurable_norm.pow_const 2)))).mul measurable_id).add
    (Complex.continuous_conj.measurable.comp (measurable_deriv _))

/-- `|∇H| ≤ C/|z|` on the hexagon. -/
theorem exists_gradH_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ referenceHexagon, z ≠ 0 →
    ‖gradH z‖ ≤ C / ‖z‖ := by
  obtain ⟨Kh, hKh⟩ := referenceHexagon_compact.exists_bound_of_continuousOn
    (f := deriv harmonicField) (fun z hz =>
      (continuousAt_deriv_harmonicField (norm_lt_spacing_of_mem_hex hz)).continuousWithinAt)
  have hs : 0 < spacing := by unfold spacing; positivity
  refine ⟨(π * spacing + max Kh 0) * spacing + 1, by positivity, fun z hz h0 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hzs := norm_lt_spacing_of_mem_hex hz
  have h1 : ‖((π - 1 / ‖z‖ ^ 2 : ℝ) : ℂ) * z‖ ≤ π * spacing + 1 / ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |π - 1 / ‖z‖ ^ 2| * ‖z‖ ≤ (π + 1 / ‖z‖ ^ 2) * ‖z‖ := by
          gcongr
          rw [abs_le]; constructor <;> nlinarith [pi_pos, (by positivity : (0 : ℝ) < 1 / ‖z‖ ^ 2)]
      _ = π * ‖z‖ + 1 / ‖z‖ := by field_simp
      _ ≤ π * spacing + 1 / ‖z‖ := by gcongr
  have h2 : ‖conj (deriv harmonicField z)‖ ≤ max Kh 0 :=
    (Complex.norm_conj _).le.trans ((hKh z hz).trans (le_max_left _ _))
  calc ‖gradH z‖ ≤ (π * spacing + 1 / ‖z‖) + max Kh 0 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := by
        rw [le_div_iff₀ hn]
        have : (π * spacing + max Kh 0) * ‖z‖ ≤ (π * spacing + max Kh 0) * spacing := by
          gcongr
        have e : (π * spacing + 1 / ‖z‖ + max Kh 0) * ‖z‖ = (π * spacing + max Kh 0) * ‖z‖ + 1 := by
          field_simp; ring
        linarith

section TestFunction

variable {U : Set ℂ} (hU : IsOpen U) (hsub : referenceHexagon ⊆ U) {φ : ℂ → ℝ}
  (hφ : ContDiffOn ℝ 1 φ U)
include hU hsub hφ

theorem pairing_integrableOn :
    IntegrableOn (fun z => fderiv ℝ φ z (gradH z)) referenceHexagon := by
  have hmeas := referenceHexagon_closed.measurableSet
  obtain ⟨Cφ, hCφ⟩ := referenceHexagon_compact.exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  obtain ⟨C, hC, hb⟩ := exists_gradH_bound
  have hm : Measurable (fun z => fderiv ℝ φ z (gradH z)) :=
    ContinuousLinearMap.measurable_apply₂.comp ((measurable_fderiv ℝ φ).prodMk measurable_gradH)
  have hs : 0 < spacing := by unfold spacing; positivity
  have hball : IntegrableOn (referenceHexagon.indicator fun z => fderiv ℝ φ z (gradH z))
      (ball (0 : ℂ) spacing) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := max Cφ 0 * C) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · refine ae_restrict_of_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
      rw [Real.rpow_neg_one]
      by_cases hin : z ∈ referenceHexagon
      · rw [indicator_of_mem hin]
        calc ‖fderiv ℝ φ z (gradH z)‖ ≤ ‖fderiv ℝ φ z‖ * ‖gradH z‖ := (fderiv ℝ φ z).le_opNorm _
          _ ≤ max Cφ 0 * (C / ‖z‖) :=
            mul_le_mul ((hCφ z hin).trans (le_max_left _ _)) (hb z hin hz) (norm_nonneg _)
              (le_max_right _ _)
          _ = _ := by rw [div_eq_mul_inv, mul_assoc]
      · rw [indicator_of_notMem hin, norm_zero]; positivity
    · exact (hm.indicator hmeas).aestronglyMeasurable
  have h := hball.mono_set (fun z hz => mem_ball_zero_iff.mpr (norm_lt_spacing_of_mem_hex hz))
  exact h.congr_fun (fun z hz => indicator_of_mem hz _) hmeas

/-- The rotated test function. -/
theorem rotated_fderiv (k : ℕ) {z : ℂ} (hz : z ∈ referenceHexagon) (v : ℂ) :
    fderiv ℝ (fun w => φ (tau ^ k * w)) z v = fderiv ℝ φ (tau ^ k * z) (tau ^ k * v) := by
  have hd : DifferentiableAt ℝ φ (tau ^ k * z) :=
    (hφ.contDiffAt (hU.mem_nhds (hsub ((hex_rotate_pow k z).mpr hz)))).differentiableAt one_ne_zero
  have hl := (ContinuousLinearMap.mul ℝ ℂ (tau ^ k)).hasFDerivAt (x := z)
  have h := (hd.hasFDerivAt.comp z hl).fderiv
  change fderiv ℝ (φ ∘ HMul.hMul (tau ^ k)) z v = _
  rw [h]
  simp

omit hU hsub in
theorem rotated_contDiffOn (k : ℕ) :
    ContDiffOn ℝ 1 (fun w => φ (tau ^ k * w)) ((fun w => tau ^ k * w) ⁻¹' U) :=
  hφ.comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ h => h)

/-- **Green's identity on the reference hexagon** (weak form, Neumann edges). -/
theorem hex_weak_green :
    (∫ z in referenceHexagon, fderiv ℝ φ z (gradH z)) =
      2 * π * φ 0 - 2 * π * ∫ z in referenceHexagon, φ z := by
  have hmeas := referenceHexagon_closed.measurableSet
  have hm1 : Measurable (referenceHexagon.indicator fun z => fderiv ℝ φ z (gradH z)) :=
    (ContinuousLinearMap.measurable_apply₂.comp
      ((measurable_fderiv ℝ φ).prodMk measurable_gradH)).indicator hmeas
  have hm2 : Measurable (referenceHexagon.indicator φ) := by
    classical
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise ((hφ.continuousOn).mono hsub) continuousOn_const hmeas
  have hi2 : IntegrableOn φ referenceHexagon :=
    ((hφ.continuousOn).mono hsub).integrableOn_compact referenceHexagon_compact
  rw [hex_polar_sum hm1 (pairing_integrableOn hU hsub hφ), hex_polar_sum hm2 hi2, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range 6,
      (∫ θ in (-(π / 6))..(π / 6), ∫ r in (0 : ℝ)..sectorLength inradius θ,
        r * fderiv ℝ φ (tau ^ k * polarPoint r θ) (gradH (tau ^ k * polarPoint r θ))) =
      π / 3 * φ 0 - 2 * π * ∫ θ in (-(π / 6))..(π / 6), ∫ r in (0 : ℝ)..sectorLength inradius θ,
        r * φ (tau ^ k * polarPoint r θ) := by
    intro k _
    have hUk : IsOpen ((fun w => tau ^ k * w) ⁻¹' U) :=
      hU.preimage (continuous_const.mul continuous_id)
    have hsubk : referenceHexagon ⊆ (fun w => tau ^ k * w) ⁻¹' U :=
      fun z hz => hsub ((hex_rotate_pow k z).mpr hz)
    have hg := sector_weak_green hUk hsubk (rotated_contDiffOn hφ k)
    simp only [mul_zero] at hg
    rw [← hg]
    apply intervalIntegral.integral_congr
    intro θ ht
    rw [uIcc_of_le (by linarith [pi_pos] : -(π / 6) ≤ π / 6)] at ht
    have hL := sectorLength_spec ht
    have hpos : 0 ≤ sectorLength inradius θ :=
      (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hL.1
    apply intervalIntegral.integral_congr_Ioo_of_le hpos
    intro r hr
    have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr.1)
    have hz : polarPoint r θ ∈ referenceHexagon :=
      (referenceHexagon_on_sector hr.1.le ht).mpr hr.2.le
    simp only
    rw [rotated_fderiv hU hsub hφ k hz,
      gradH_rotate_pow (by rw [hn]; exact hr.2.trans_le (hL.2.trans clip_below_spacing.le)) k]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end TestFunction

end Paper3.SqrtUpper.H
