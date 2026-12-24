import SqrtLimit.P.Kernel

/-!
# The mollifier of Node P and its potential

A smooth `η ≥ 0` supported in the closed unit disk with `∫ η = 1`, and a smooth compactly supported vector field `k` with
`div k = η − η₂`, where `η₂(z) = η(z/2)/4`. With `m` a smooth step on `[1/2, 1]` one takes `η(z) = 2 m'(|z|²)`,
`k(z) = z (m(|z|²) − m(|z|²/4)) / |z|²`, and normalises.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped ContDiff

namespace Paper3.SqrtLimit.P

/-- The smooth step. -/
def stp (t : ℝ) : ℝ := smoothTransition (2 * t - 1)

lemma contDiff_stp : ContDiff ℝ ∞ (fun t => stp t) :=
  (smoothTransition.contDiff (n := ⊤)).comp (g := smoothTransition) (f := fun t : ℝ => 2 * t - 1) (by fun_prop)

lemma stp_zero {t : ℝ} (h : t ≤ 1 / 2) : stp t = 0 := smoothTransition.zero_of_nonpos (by linarith)

lemma stp_one {t : ℝ} (h : 1 ≤ t) : stp t = 1 := smoothTransition.one_of_one_le (by linarith)

lemma monotone_stp : Monotone stp := fun a b h => smoothTransition.monotone (by linarith)

lemma deriv_stp_zero {t : ℝ} (h : t < 1 / 2) : deriv stp t = 0 := by
  have : stp =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with u hu using stp_zero (le_of_lt hu)
  rw [this.deriv_eq]; simp

lemma deriv_stp_zero' {t : ℝ} (h : 1 < t) : deriv stp t = 0 := by
  have : stp =ᶠ[nhds t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with u hu using stp_one (le_of_lt hu)
  rw [this.deriv_eq]; simp

/-- The radial factor of the potential. -/
def rad (t : ℝ) : ℝ := (stp t - stp (t / 4)) * t⁻¹

lemma rad_zero {t : ℝ} (h : t ≤ 1 / 2) : rad t = 0 := by
  by_cases h0 : t ≤ 0
  · simp [rad, stp_zero h, stp_zero (show t / 4 ≤ 1 / 2 by linarith)]
  · simp [rad, stp_zero h, stp_zero (show t / 4 ≤ 1 / 2 by linarith)]

lemma rad_zero' {t : ℝ} (h : 4 ≤ t) : rad t = 0 := by
  simp [rad, stp_one (show 1 ≤ t by linarith), stp_one (show 1 ≤ t / 4 by linarith)]

lemma contDiff_rad : ContDiff ℝ ∞ rad := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : t < 1 / 2
  · have : rad =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using rad_zero (le_of_lt hu)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h0 : t ≠ 0 := by intro h1; rw [h1] at h; norm_num at h
    have h2 : ContDiff ℝ ∞ fun t : ℝ => stp t - stp (t / 4) :=
      contDiff_stp.sub (contDiff_stp.comp (g := stp) (f := fun t : ℝ => t / 4) (by fun_prop))
    exact h2.contDiffAt.mul (contDiffAt_inv ℝ h0)

lemma deriv_rad (t : ℝ) :
    2 * rad t + 2 * t * deriv rad t = 2 * deriv stp t - 1 / 2 * deriv stp (t / 4) := by
  by_cases h : t < 1 / 2
  · have : rad =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using rad_zero (le_of_lt hu)
    rw [this.deriv_eq, rad_zero h.le, deriv_stp_zero h, deriv_stp_zero (by linarith)]; simp
  · have h0 : t ≠ 0 := by intro h1; rw [h1] at h; norm_num at h
    have hd : ∀ u, HasDerivAt stp (deriv stp u) u := fun u =>
      ((contDiff_stp.differentiable (by simp)) u).hasDerivAt
    have h1 : HasDerivAt (fun t => stp (t / 4)) (deriv stp (t / 4) * (1 / 4)) t :=
      HasDerivAt.comp (h₂ := stp) (h := fun t : ℝ => t / 4) t (hd (t / 4)) ((hasDerivAt_id' t).div_const 4)
    have h2 := ((hd t).sub h1).mul (hasDerivAt_inv h0)
    have h3 : deriv rad t = _ := h2.deriv
    rw [h3, rad]
    simp only [Pi.sub_apply]
    field_simp
    ring

lemma contDiff_normSq' : ContDiff ℝ ∞ fun z : ℂ => z.re ^ 2 + z.im ^ 2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  exact (h1.pow 2).add (h2.pow 2)

lemma normSq_eq' (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The mollifier before normalisation. -/
def eta0 (z : ℂ) : ℝ := 2 * deriv stp (z.re ^ 2 + z.im ^ 2)

/-- The potential before normalisation. -/
def kk0 (i : Fin 2) (z : ℂ) : ℝ := (if i = 0 then z.re else z.im) * rad (z.re ^ 2 + z.im ^ 2)

lemma contDiff_eta0 : ContDiff ℝ ∞ eta0 := by
  have h : ContDiff ℝ ∞ (deriv stp) := by
    have := contDiff_stp
    exact (contDiff_infty_iff_deriv.1 this).2
  exact contDiff_const.mul (h.comp contDiff_normSq')

lemma contDiff_kk0 (i : Fin 2) : ContDiff ℝ ∞ (kk0 i) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h3 := contDiff_rad.comp contDiff_normSq'
  unfold kk0
  fin_cases i
  · simpa using h1.mul h3
  · simpa using h2.mul h3

lemma div_kk0 (z : ℂ) : ∑ i, pd i (kk0 i) z = eta0 z - 1 / 4 * eta0 ((2 : ℝ)⁻¹ • z) := by
  set t := z.re ^ 2 + z.im ^ 2 with ht
  have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hsq := (hre.pow 2).add (him.pow 2)
  have hr : HasDerivAt rad (deriv rad t) t := ((contDiff_rad.differentiable (by simp)) t).hasDerivAt
  have hrad : HasFDerivAt (rad ∘ fun z : ℂ => z.re ^ 2 + z.im ^ 2) _ z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := rad) (f := fun z : ℂ => z.re ^ 2 + z.im ^ 2) z hr hsq
  have h0 : pd 0 (kk0 0) z = rad t + 2 * z.re ^ 2 * deriv rad t := by
    have h : HasFDerivAt (kk0 0) _ z := hre.mul hrad
    simp only [pd, h.fderiv, dirV]
    simp [ht]; ring
  have h1 : pd 1 (kk0 1) z = rad t + 2 * z.im ^ 2 * deriv rad t := by
    have h : HasFDerivAt (kk0 1) _ z := him.mul hrad
    simp only [pd, h.fderiv, dirV]
    simp [ht]; ring
  have h2 := deriv_rad t
  have h3 : ((2 : ℝ)⁻¹ • z).re ^ 2 + ((2 : ℝ)⁻¹ • z).im ^ 2 = t / 4 := by
    simp [ht]; ring
  rw [Fin.sum_univ_two, h0, h1, eta0, eta0, h3, ← ht]
  linear_combination h2

lemma eta0_nonneg (z : ℂ) : 0 ≤ eta0 z := by
  have := monotone_stp.deriv_nonneg (x := z.re ^ 2 + z.im ^ 2)
  unfold eta0; linarith

lemma eta0_supp {z : ℂ} (h : eta0 z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra hz
  push Not at hz
  apply h
  rw [eta0, normSq_eq', deriv_stp_zero' (by nlinarith), mul_zero]

lemma kk0_supp {i : Fin 2} {z : ℂ} (h : kk0 i z ≠ 0) : ‖z‖ ≤ 2 := by
  by_contra hz
  push Not at hz
  apply h
  rw [kk0, normSq_eq', rad_zero' (by nlinarith), mul_zero]

lemma integral_eta0_pos : 0 < ∫ z, eta0 z := by
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope stp zero_lt_one contDiff_stp.continuous.continuousOn
    (contDiff_stp.differentiable (by simp)).differentiableOn
  rw [stp_one le_rfl, stp_zero (by norm_num)] at ht'
  refine contDiff_eta0.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_) eta0_nonneg (x := ((√t : ℝ) : ℂ)) ?_
  · by_contra h; exact hz (by simpa using eta0_supp h)
  · simp [eta0, Real.sq_sqrt ht.1.le, ht']

/-- Existence of the mollifier and of its potential. -/
theorem exists_eta : ∃ (η : ℂ → ℝ) (k : Fin 2 → ℂ → ℝ), ContDiff ℝ 2 η ∧ (∀ z, 0 ≤ η z) ∧ (∀ z, η z ≠ 0 → ‖z‖ ≤ 1) ∧
    ∫ z, η z = 1 ∧ (∀ i, ContDiff ℝ 1 (k i)) ∧ (∀ i z, k i z ≠ 0 → ‖z‖ ≤ 2) ∧
    ∀ z, ∑ i, pd i (k i) z = η z - 1 / 4 * η ((2 : ℝ)⁻¹ • z) := by
  set I := ∫ z, eta0 z with hI
  have hIp : 0 < I := integral_eta0_pos
  refine ⟨fun z => I⁻¹ * eta0 z, fun i z => I⁻¹ * kk0 i z, contDiff_const.mul (contDiff_infty.1 contDiff_eta0 2),
    fun z => mul_nonneg (by positivity) (eta0_nonneg z), fun z h => eta0_supp (right_ne_zero_of_mul h), ?_,
    fun i => contDiff_const.mul (contDiff_infty.1 (contDiff_kk0 i) 1), fun i z h => kk0_supp (right_ne_zero_of_mul h), ?_⟩
  · rw [integral_const_mul, ← hI, inv_mul_cancel₀ hIp.ne']
  · intro z
    have : ∀ i, pd i (fun z => I⁻¹ * kk0 i z) z = I⁻¹ * pd i (kk0 i) z := by
      intro i
      have h : DifferentiableAt ℝ (kk0 i) z := ((contDiff_kk0 i).differentiable (by simp)) z
      simp [pd, fderiv_const_mul h]
    simp only [this]
    rw [← Finset.mul_sum, div_kk0]; ring

/-- The mollifier: `C²`, `≥ 0`, supported in the closed unit disk, with integral `1`. -/
def eta : ℂ → ℝ := exists_eta.choose

/-- The potential: `div kk = η − η(·/2)/4`. -/
def kk : Fin 2 → ℂ → ℝ := exists_eta.choose_spec.choose

lemma contDiff_eta : ContDiff ℝ 2 eta := exists_eta.choose_spec.choose_spec.1
lemma eta_nonneg (z : ℂ) : 0 ≤ eta z := exists_eta.choose_spec.choose_spec.2.1 z
lemma eta_supp {z : ℂ} (h : eta z ≠ 0) : ‖z‖ ≤ 1 := exists_eta.choose_spec.choose_spec.2.2.1 z h
lemma integral_eta : ∫ z, eta z = 1 := exists_eta.choose_spec.choose_spec.2.2.2.1
lemma contDiff_kk (i : Fin 2) : ContDiff ℝ 1 (kk i) := exists_eta.choose_spec.choose_spec.2.2.2.2.1 i
lemma kk_supp {i : Fin 2} {z : ℂ} (h : kk i z ≠ 0) : ‖z‖ ≤ 2 := exists_eta.choose_spec.choose_spec.2.2.2.2.2.1 i z h
lemma div_kk (z : ℂ) : ∑ i, pd i (kk i) z = eta z - 1 / 4 * eta ((2 : ℝ)⁻¹ • z) :=
  exists_eta.choose_spec.choose_spec.2.2.2.2.2.2 z

end Paper3.SqrtLimit.P
