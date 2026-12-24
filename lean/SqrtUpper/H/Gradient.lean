/-
Node H, part 1: the gradient of the reference potential `thetaPotential` near the pole.

On the punctured disc `0 < ‖z‖ < spacing` (which contains the reference hexagon minus the
origin), Chandler's series `stationarity_potential_series` gives
`H z = etaConstant − log ‖z‖ + π‖z‖²/2 + Re h(z)` with `h = harmonicField`. Hence
`∇H = (π − 1/‖z‖²) z + conj h'(z)` (`gradH`), and in polar coordinates
`|∇H|² = (q(r) + Re s)² + (Im s)²` with `q = qSlope`, `s = polarSlope r θ`.
The six-fold rotation `z ↦ τ z` preserves `|∇H|`.
-/
import ReferenceHexagonAction
import ReferenceHexagonPolarMean

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate

/-- The gradient of `thetaPotential` on the punctured disc of radius `spacing`, as a vector
of `ℂ = ℝ²`. -/
def gradH (z : ℂ) : ℂ := ((π - 1 / ‖z‖ ^ 2 : ℝ) : ℂ) * z + conj (deriv harmonicField z)

theorem harmonicField_hasDerivAt {z : ℂ} (hs : ‖z‖ < spacing) :
    HasDerivAt harmonicField (deriv harmonicField z) z :=
  (stationarity_field_analytic hs).differentiableAt.hasDerivAt

theorem hasFDerivAt_thetaPotential {z : ℂ} (h0 : z ≠ 0) (hs : ‖z‖ < spacing) :
    HasFDerivAt thetaPotential (innerSL ℝ (gradH z)) z := by
  have hU : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < spacing} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have ev : (fun w => etaConstant - (1 / 2) * log (‖w‖ ^ 2) + (π / 2) * ‖w‖ ^ 2 +
      (Complex.reCLM ∘ harmonicField) w)
      =ᶠ[𝓝 z] thetaPotential := by
    filter_upwards [hU.mem_nhds ⟨h0, hs⟩] with w hw
    rw [stationarity_potential_series hw.2 hw.1, Real.log_pow]; simp only [Function.comp_apply,
      Complex.reCLM_apply]; push_cast; ring
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq
  have hpos : ‖z‖ ^ 2 ≠ 0 := by positivity
  have hl := hn.log hpos
  have hh := (Complex.reCLM.hasFDerivAt (x := harmonicField z)).comp z
    ((harmonicField_hasDerivAt hs).hasFDerivAt.restrictScalars ℝ)
  have hall := (((hasFDerivAt_const etaConstant z).sub (hl.const_mul (1 / 2))).add
    (hn.const_mul (π / 2))).add hh
  refine (hall.congr_of_eventuallyEq ev.symm).congr_fderiv ?_
  ext w
  simp only [gradH]
  simp [Complex.inner, -Complex.ofReal_pow]
  field_simp
  ring


theorem norm_fderiv_thetaPotential {z : ℂ} (h0 : z ≠ 0) (hs : ‖z‖ < spacing) :
    ‖fderiv ℝ thetaPotential z‖ = ‖gradH z‖ := by
  rw [(hasFDerivAt_thetaPotential h0 hs).fderiv, innerSL_apply_norm]

/-! ### Polar form -/

theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  unfold direction; exact Complex.norm_exp_ofReal_mul_I θ

theorem conj_direction_mul (θ : ℝ) : conj (direction θ) * direction θ = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_direction]; simp

theorem gradH_polar {r θ : ℝ} (hr : 0 < r) :
    conj (gradH (polarPoint r θ)) * direction θ = (qSlope r : ℂ) + polarSlope r θ := by
  have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr)
  have hp : polarPoint r θ = (r : ℂ) * direction θ := rfl
  have hc := conj_direction_mul θ
  rw [gradH, hn, polarSlope, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, hp, map_mul,
    Complex.conj_ofReal]
  have key : (π - 1 / r ^ 2) * r = qSlope r := by unfold qSlope; field_simp; ring
  calc _ = (((π - 1 / r ^ 2) * r : ℝ) : ℂ) * (conj (direction θ) * direction θ) +
        deriv harmonicField (↑r * direction θ) * direction θ := by push_cast; ring
    _ = _ := by rw [key, hc, mul_one]

/-- `|∇H|²` on a ray, in Chandler's polar quantities. -/
theorem normSq_gradH_polar {r θ : ℝ} (hr : 0 < r) :
    ‖gradH (polarPoint r θ)‖ ^ 2 =
      (qSlope r + (polarSlope r θ).re) ^ 2 + (polarSlope r θ).im ^ 2 := by
  have h : ‖gradH (polarPoint r θ)‖ = ‖(qSlope r : ℂ) + polarSlope r θ‖ := by
    rw [← gradH_polar hr, norm_mul, norm_direction, mul_one, Complex.norm_conj]
  rw [h, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  ring

theorem normSq_fderiv_polar {r θ : ℝ} (hr : 0 < r) (hs : r < spacing) :
    ‖fderiv ℝ thetaPotential (polarPoint r θ)‖ ^ 2 =
      (qSlope r + (polarSlope r θ).re) ^ 2 + (polarSlope r θ).im ^ 2 := by
  have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr)
  rw [norm_fderiv_thetaPotential (norm_pos_iff.mp (by rw [hn]; exact hr)) (by rw [hn]; exact hs),
    normSq_gradH_polar hr]

/-! ### Six-fold rotation -/

theorem norm_tau : ‖tau‖ = 1 := by
  rw [tau_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem conj_tau_mul : conj tau * tau = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_tau]; simp

theorem tau_pow_six : tau ^ 6 = 1 := by
  rw [tau_eq, ← Complex.exp_nat_mul,
    show ((6 : ℕ) : ℂ) * (((π / 3 : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I]

theorem harmonicField_rotate (z : ℂ) : harmonicField (tau * z) = harmonicField z := by
  unfold harmonicField
  congr 1
  funext k
  unfold complexHarmonicTerm
  rw [mul_pow, pow_mul tau 6, tau_pow_six, one_pow, one_mul]

theorem deriv_harmonicField_rotate {z : ℂ} (hs : ‖z‖ < spacing) :
    deriv harmonicField (tau * z) = conj tau * deriv harmonicField z := by
  have hn : ‖tau * z‖ < spacing := by rwa [norm_mul, norm_tau, one_mul]
  have h1 := (harmonicField_hasDerivAt hn).comp z ((hasDerivAt_id z).const_mul tau)
  have he : (harmonicField ∘ HMul.hMul tau) = harmonicField := by
    funext w; simp [harmonicField_rotate]
  rw [he] at h1
  have h2 := h1.unique (harmonicField_hasDerivAt hs)
  rw [← h2]
  linear_combination (-deriv harmonicField (tau * z)) * conj_tau_mul

theorem gradH_rotate {z : ℂ} (hs : ‖z‖ < spacing) : gradH (tau * z) = tau * gradH z := by
  rw [gradH, gradH, deriv_harmonicField_rotate hs, norm_mul, norm_tau, one_mul, map_mul,
    Complex.conj_conj]
  ring

theorem normSq_fderiv_rotate {z : ℂ} (h0 : z ≠ 0) (hs : ‖z‖ < spacing) :
    ‖fderiv ℝ thetaPotential (tau * z)‖ ^ 2 = ‖fderiv ℝ thetaPotential z‖ ^ 2 := by
  have hn : ‖tau * z‖ = ‖z‖ := by rw [norm_mul, norm_tau, one_mul]
  have h0' : tau * z ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr h0)
  rw [norm_fderiv_thetaPotential h0' (hn ▸ hs), norm_fderiv_thetaPotential h0 hs, gradH_rotate hs,
    norm_mul, norm_tau, one_mul]

/-! ### Regularity and bounds -/

theorem continuousAt_deriv_harmonicField {z : ℂ} (hs : ‖z‖ < spacing) :
    ContinuousAt (deriv harmonicField) z :=
  (stationarity_field_analytic hs).deriv.continuousAt

theorem continuousAt_gradH {z : ℂ} (h0 : z ≠ 0) (hs : ‖z‖ < spacing) : ContinuousAt gradH z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContinuousAt (fun w : ℂ => π - 1 / ‖w‖ ^ 2) z :=
    continuousAt_const.sub (continuousAt_const.div (continuous_norm.continuousAt.pow 2) hn)
  exact ((Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_id).add
    (Complex.continuous_conj.continuousAt.comp (continuousAt_deriv_harmonicField hs))

theorem continuousAt_normSq_fderiv {z : ℂ} (h0 : z ≠ 0) (hs : ‖z‖ < spacing) :
    ContinuousAt (fun w => ‖fderiv ℝ thetaPotential w‖ ^ 2) z := by
  have hU : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < spacing} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have ev : (fun w => ‖gradH w‖ ^ 2) =ᶠ[𝓝 z] (fun w => ‖fderiv ℝ thetaPotential w‖ ^ 2) := by
    filter_upwards [hU.mem_nhds ⟨h0, hs⟩] with w hw
    rw [norm_fderiv_thetaPotential hw.1 hw.2]
  exact (((continuousAt_gradH h0 hs).norm).pow 2).congr ev

theorem exists_slope_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r θ : ℝ, |r| ≤ clipRadius →
    ‖polarSlope r θ‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) clipRadius).exists_bound_of_continuousOn
    (f := deriv harmonicField) (fun z hz => (continuousAt_deriv_harmonicField
      ((mem_closedBall_zero_iff.mp hz).trans_lt clip_below_spacing)).continuousWithinAt)
  refine ⟨max C 0, le_max_right _ _, fun r θ hr => ?_⟩
  rw [polarSlope, norm_mul, norm_direction, mul_one]
  exact (hC _ (mem_closedBall_zero_iff.mpr (by rwa [polarPoint_norm]))).trans (le_max_left _ _)

theorem norm_lt_spacing_of_mem_hex {z : ℂ} (hz : z ∈ referenceHexagon) : ‖z‖ < spacing := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hs : 0 < spacing := by unfold spacing; positivity
  have h3' : (sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [abs_le] at h1 h2 h3
  have hre : z.re ^ 2 ≤ spacing ^ 2 / 4 := by nlinarith
  have him : 3 * z.im ^ 2 ≤ spacing ^ 2 := by
    have : (sqrt 3 * z.im) ^ 2 ≤ spacing ^ 2 := by nlinarith
    nlinarith
  have hsq : ‖z‖ ^ 2 < spacing ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hs.le hsq

end Paper3.SqrtUpper.H
