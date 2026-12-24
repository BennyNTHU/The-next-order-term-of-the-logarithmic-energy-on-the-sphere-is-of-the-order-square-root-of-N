import SqrtLimit.U.FlatSplit
import SqrtUpper.P1.Hexagon

/-!
# Node U, (B₀) and (T), part 2: the hexagon cell `q + a·𝓗`, `a ∈ ℂ ∖ {0}`

`Hx a q = q + a·𝓗` (rotated and scaled hexagon) with the field `Ef a q z = ∇H((z − q)/a)/ā`: change of variables,
bounds, the pole `−(z − q)/|z − q|²`, the weak Neumann identity (`Hx_weak`), the energy `e_hex + log |a|` (`Hx_energy`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Flat

open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Paper3.SqrtUpper (eHex hexEnergyAt hexAt)
open Paper3.SqrtUpper.H
open Paper3.SqrtUpper.C (inradius_pos spacing_pos)

/-- The hexagon `q + a·𝓗`. -/
def Hx (a q : ℂ) : Set ℂ := {z | (z - q) / a ∈ referenceHexagon}

/-- Its field. -/
def Ef (a q z : ℂ) : ℂ := gradH ((z - q) / a) / conj a

variable {a q : ℂ} (ha : a ≠ 0)

theorem Hx_closed (a q : ℂ) : IsClosed (Hx a q) := referenceHexagon_closed.preimage (by fun_prop)

theorem Hx_meas (a q : ℂ) : MeasurableSet (Hx a q) := (Hx_closed a q).measurableSet

include ha in
theorem mem_Hx_affine (u : ℂ) : q + a * u ∈ Hx a q ↔ u ∈ referenceHexagon := by
  change (q + a * u - q) / a ∈ referenceHexagon ↔ _
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha]

include ha in
theorem Hx_image : Hx a q = (fun u => q + a * u) '' referenceHexagon := by
  ext z
  constructor
  · intro h; exact ⟨(z - q) / a, h, by field_simp; ring⟩
  · rintro ⟨u, hu, rfl⟩; exact (mem_Hx_affine ha u).mpr hu

include ha in
theorem Hx_compact : IsCompact (Hx a q) := by
  rw [Hx_image ha]; exact referenceHexagon_compact.image (by fun_prop)

include ha in
theorem Hx_ball : ball q (‖a‖ * inradius) ⊆ Hx a q := by
  intro z hz
  apply Paper3.SqrtUpper.C.mem_hex_of_norm_le
  have hn := norm_pos_iff.mpr ha
  rw [norm_div, div_le_iff₀ hn, ← dist_eq_norm]
  have := mem_ball.mp hz
  linarith

include ha in
theorem Hx_norm {z : ℂ} (hz : z ∈ Hx a q) : ‖z - q‖ ≤ 4 / 5 * spacing * ‖a‖ := by
  have h := Paper3.SqrtUpper.P1.norm_le_of_mem_refHex hz
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr ha)] at h

theorem mul_hasFDerivAt (a q u : ℂ) :
    HasFDerivAt (fun u : ℂ => q + a * u) (ContinuousLinearMap.mul ℝ ℂ a) u :=
  ((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt (x := u)).const_add q

theorem det_mul (a : ℂ) : |(ContinuousLinearMap.mul ℝ ℂ a).det| = ‖a‖ ^ 2 := by
  rw [Paper3.SqrtUpper.C.clm_det_complex, Complex.sq_norm, Complex.normSq_apply]
  simp only [ContinuousLinearMap.mul_apply', Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  rw [abs_of_nonneg] <;> nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]

include ha in
theorem affine_inj : Function.Injective fun u : ℂ => q + a * u := fun _ _ h =>
  mul_left_cancel₀ ha (add_left_cancel h)

include ha in
/-- Change of variables. -/
theorem integral_affine {S : Set ℂ} (hS : MeasurableSet S) (f : ℂ → ℝ) :
    ∫ z in (fun u => q + a * u) '' S, f z = ‖a‖ ^ 2 * ∫ u in S, f (q + a * u) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun u _ => (mul_hasFDerivAt a q u).hasFDerivWithinAt) (affine_inj ha).injOn, ← integral_const_mul]
  simp only [det_mul, smul_eq_mul]

include ha in
theorem integral_Hx (f : ℂ → ℝ) : ∫ z in Hx a q, f z = ‖a‖ ^ 2 * ∫ u in referenceHexagon, f (q + a * u) := by
  rw [Hx_image ha, integral_affine ha referenceHexagon_closed.measurableSet]

theorem measurable_Ef (a q : ℂ) : Measurable (Ef a q) :=
  (measurable_gradH.comp ((measurable_id.sub_const q).div_const a)).div_const _

include ha in
theorem Ef_affine (u : ℂ) : Ef a q (q + a * u) = gradH u / conj a := by
  rw [Ef, add_sub_cancel_left, mul_div_cancel_left₀ _ ha]

/-! ### Bounds -/

include ha in
/-- `|Ef| ≤ C/|z − q|` with `C` independent of `a`, `q`. -/
theorem Ef_bound {C : ℝ} (hC : ∀ z ∈ referenceHexagon, z ≠ 0 → ‖gradH z‖ ≤ C / ‖z‖) {z : ℂ} (hz : z ∈ Hx a q)
    (hzq : z ≠ q) : ‖Ef a q z‖ ≤ C / ‖z - q‖ := by
  have hn := norm_pos_iff.mpr ha
  have hw := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
  have h := hC _ hz (div_ne_zero (sub_ne_zero.mpr hzq) ha)
  rw [Ef, norm_div, Complex.norm_conj, div_le_iff₀ hn]
  refine h.trans (le_of_eq ?_)
  rw [norm_div]; field_simp

include ha in
theorem Ef_pole_eq {z : ℂ} (hz : z ≠ q) : Ef a q z + (z - q) / ((‖z - q‖ ^ 2 : ℝ) : ℂ) =
    ((π : ℂ) * ((z - q) / a) + conj (deriv harmonicField ((z - q) / a))) / conj a := by
  have hw := sub_ne_zero.mpr hz
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have h1 : ((‖z - q‖ ^ 2 : ℝ) : ℂ) = (z - q) * conj (z - q) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((‖(z - q) / a‖ ^ 2 : ℝ) : ℂ) = (z - q) / a * conj ((z - q) / a) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcw : conj (z - q) ≠ 0 := (map_ne_zero _).mpr hw
  rw [Ef, gradH, Complex.ofReal_sub, Complex.ofReal_div, h1, h2, Complex.ofReal_one, map_div₀]
  field_simp
  ring

include ha in
/-- `Ef + (z − q)/|z − q|²` is bounded on the hexagon. -/
theorem Ef_pole (q : ℂ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Hx a q, z ≠ q →
    ‖Ef a q z + (z - q) / ((‖z - q‖ ^ 2 : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨Kh, hKh⟩ := referenceHexagon_compact.exists_bound_of_continuousOn
    (f := deriv harmonicField) (fun z hz =>
      (continuousAt_deriv_harmonicField (norm_lt_spacing_of_mem_hex hz)).continuousWithinAt)
  refine ⟨(π * spacing + max Kh 0) / ‖a‖, by have := spacing_pos; positivity, fun z hz hzq => ?_⟩
  rw [Ef_pole_eq ha hzq, norm_div, Complex.norm_conj]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_lt_spacing_of_mem_hex hz).le pi_pos.le
  · rw [Complex.norm_conj]; exact (hKh _ hz).trans (le_max_left _ _)

include ha in
theorem Hx_volume_ne_top : volume (Hx a q) ≠ ⊤ := (Hx_compact ha).measure_lt_top.ne

include ha in
theorem integrableOn_inv : IntegrableOn (fun z => ‖z - q‖⁻¹) (Hx a q) := by
  have hs : (0 : ℝ) < ‖a‖ ^ 2 := by have := norm_pos_iff.mpr ha; positivity
  obtain ⟨R, hR⟩ := (Hx_compact (q := q) ha).isBounded.subset_ball q
  have hR0 : ball q R ⊆ hexAt (((max R 1) / inradius) ^ 2) q := by
    intro z hz
    apply Paper3.SqrtUpper.C.mem_hex_of_norm_le
    have hi := inradius_pos
    have hm : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [Real.sqrt_sq (by positivity), norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity), ← dist_eq_norm]
    have h1 := mem_ball.mp hz
    have h2 := le_max_left R 1
    field_simp
    linarith
  refine (Paper3.SqrtUpper.C.integrableOn_inv_norm ?_ q).mono_set (hR.trans hR0)
  have hi := inradius_pos
  have hm : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  positivity

include ha in
theorem Ef_sq_integrable {η : ℝ} (hη : 0 < η) : IntegrableOn (fun z => ‖Ef a q z‖ ^ 2) (Hx a q \ ball q η) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  refine Measure.integrableOn_of_bounded (M := (C / η) ^ 2)
    (ne_top_of_le_ne_top (Hx_volume_ne_top ha) (measure_mono sdiff_subset))
    ((measurable_Ef a q).norm.pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' ((Hx_meas a q).diff measurableSet_ball)).mpr (Eventually.of_forall fun z hz => ?_)
  have hd : η ≤ ‖z - q‖ := by have := hz.2; rwa [mem_ball, not_lt, dist_eq_norm] at this
  have hzq : z ≠ q := fun h => by rw [h, sub_self, norm_zero] at hd; linarith
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Ef_bound ha hC hz.1 hzq).trans (div_le_div_of_nonneg_left hC0 hη hd)) 2

/-! ### Weak identity and energy -/

include ha in
theorem Ef_weak_integrable {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => fderiv ℝ φ z (Ef a q z)) (Hx a q) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  obtain ⟨M, hM⟩ := (Hx_compact (q := q) ha).exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  refine ((integrableOn_inv (q := q) ha).const_mul (max M 0 * C)).mono'
    ((ContinuousLinearMap.measurable_apply₂.comp
      ((measurable_fderiv ℝ φ).prodMk (measurable_Ef a q))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (Hx_meas a q), ae_restrict_of_ae (Measure.ae_ne volume q)] with z h1 h2
  calc _ ≤ ‖fderiv ℝ φ z‖ * ‖Ef a q z‖ := (fderiv ℝ φ z).le_opNorm _
    _ ≤ max M 0 * (C / ‖z - q‖) := mul_le_mul ((hM z h1).trans (le_max_left _ _)) (Ef_bound ha hC h1 h2)
        (norm_nonneg _) (le_max_right _ _)
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

include ha in
/-- **Weak Neumann identity.** -/
theorem Hx_weak {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ z in Hx a q, fderiv ℝ φ z (Ef a q z) = 2 * π * φ q - 2 * π / ‖a‖ ^ 2 * ∫ z in Hx a q, φ z := by
  have hn := norm_pos_iff.mpr ha
  have hψ : ContDiff ℝ 1 (fun u => φ (q + a * u)) := hφ.comp (by fun_prop)
  have hg := hex_weak_green isOpen_univ (subset_univ _) hψ.contDiffOn
  rw [integral_Hx ha, integral_Hx ha]
  have e : ∀ u, fderiv ℝ φ (q + a * u) (Ef a q (q + a * u)) =
      (‖a‖ ^ 2)⁻¹ * fderiv ℝ (fun u => φ (q + a * u)) u (gradH u) := by
    intro u
    have h1 := ((hφ.differentiable one_ne_zero (q + a * u)).hasFDerivAt.comp u (mul_hasFDerivAt a q u)).fderiv
    change fderiv ℝ (fun u => φ (q + a * u)) u = _ at h1
    rw [h1, ContinuousLinearMap.comp_apply, ← smul_eq_mul (‖a‖ ^ 2)⁻¹, ← map_smul, Ef_affine ha]
    congr 1
    rw [ContinuousLinearMap.mul_apply', Complex.real_smul]
    have h3 : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * conj a := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
    rw [Complex.ofReal_inv, h3]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, hg]
  simp only [mul_zero, add_zero]
  field_simp

include ha in
/-- **Energy** `e_hex + log |a|`. -/
theorem Hx_energy : Tendsto (fun η => (∫ z in Hx a q \ ball q η, ‖Ef a q z‖ ^ 2) / (2 * π) + log η) (𝓝[>] 0)
    (𝓝 (eHex + log ‖a‖)) := by
  have hn := norm_pos_iff.mpr ha
  have hsc : Tendsto (fun η : ℝ => η / ‖a‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.div_const ‖a‖).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη using div_pos hη hn
  refine ((Paper3.SqrtUpper.C.tendsto_hexEnergy.comp hsc).add_const (log ‖a‖)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : (0 : ℝ) < η := hη
  have e : Hx a q \ ball q η = (fun u => q + a * u) '' (referenceHexagon \ ball 0 (η / ‖a‖)) := by
    rw [Hx_image ha, image_sdiff (affine_inj ha)]
    congr 1
    ext z
    constructor
    · intro hz
      refine ⟨(z - q) / a, ?_, by field_simp; ring⟩
      rw [mem_ball_zero_iff, norm_div]
      exact div_lt_div_of_pos_right (by rwa [mem_ball, dist_eq_norm] at hz) hn
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff, lt_div_iff₀ hn] at hu
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]; linarith
  have hm : MeasurableSet (referenceHexagon \ ball (0 : ℂ) (η / ‖a‖)) :=
    referenceHexagon_closed.measurableSet.diff measurableSet_ball
  simp only [Function.comp_apply, hexEnergyAt]
  rw [e, integral_affine ha hm, ← integral_const_mul, log_div hη'.ne' hn.ne']
  have e2 : ∫ u in referenceHexagon \ ball (0 : ℂ) (η / ‖a‖), ‖fderiv ℝ thetaPotential u‖ ^ 2 =
      ∫ u in referenceHexagon \ ball (0 : ℂ) (η / ‖a‖), ‖a‖ ^ 2 * ‖Ef a q (q + a * u)‖ ^ 2 := by
    refine setIntegral_congr_fun hm fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl; exact hu.2 (mem_ball_self (div_pos hη' hn))
    rw [norm_fderiv_thetaPotential hu0 (norm_lt_spacing_of_mem_hex hu.1), Ef_affine ha, norm_div, Complex.norm_conj]
    field_simp
  rw [e2]; ring

end Paper3.SqrtLimit.U.Flat
