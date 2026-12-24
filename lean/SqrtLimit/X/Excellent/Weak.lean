import SqrtLimit.X.Identity
import SqrtLimit.X.Correction
import SqrtUpper.H.HexPolar

/-!
# X3, part 8: weak identities in the plane

* `polU_weak`: `∫ ⟨∇ log |w − p|, ∇φ⟩ = −2π φ(p)`.
* `c2_weak`: `∫ ⟨∇u, ∇φ⟩ = −c ∫ φ` if `Δu = c` near the support of `φ`.
* `weak_lip`: from `C¹` to Lipschitz test functions with compact support, for a bounded field.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate Convolution NNReal Laplacian

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy.Sector SphericalLogEnergy.Sector.Stationarity

theorem grad_mul {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    gradient (fun w => f w * g w) w = f w • gradient g w + g w • gradient f w := by
  unfold gradient
  rw [show (fun w => f w * g w) = f * g from rfl, fderiv_mul hf hg, map_add, map_smul, map_smul]

theorem grad_sub {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    gradient (fun w => f w - g w) w = gradient f w - gradient g w := by
  unfold gradient
  rw [show (fun w => f w - g w) = f - g from rfl, fderiv_sub hf hg, map_sub]

theorem grad_congr {f g : ℂ → ℝ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) : gradient f w = gradient g w := by
  unfold gradient; rw [h.fderiv_eq]

theorem grad_zero {f : ℂ → ℝ} {w : ℂ} {c : ℝ} (h : f =ᶠ[𝓝 w] fun _ => c) : gradient f w = 0 := by
  unfold gradient; rw [h.fderiv_eq]; simp

/-! ## The pole -/

theorem hasCompactSupport_grad {φ : ℂ → ℝ} (hc : HasCompactSupport φ) : HasCompactSupport (gradient φ) := by
  refine hc.mono' fun w hw => ?_
  by_contra h
  exact hw (grad_zero (notMem_tsupport_iff_eventuallyEq.1 h))

theorem polU_int (p : ℂ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable fun w => ⟪polU p w, gradient φ w⟫_ℝ := by
  have hg := continuous_gradientC hφ
  have hgc := hasCompactSupport_grad hc
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have h1 : IntegrableOn (fun w => ⟪polU p w, gradient φ w⟫_ℝ) (tsupport (gradient φ)) := by
    refine ((integrableOn_inv hgc.isCompact.isBounded p).mul_const C).mono'
      ((measurable_polU p).inner hg.measurable).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_polU p w).le (hC w) (norm_nonneg _) (by positivity))
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
  by_contra h
  exact hw (by simp only [image_eq_zero_of_notMem_tsupport h, inner_zero_right])

theorem polU_weak (p : ℂ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ w, ⟪polU p w, gradient φ w⟫_ℝ = -(2 * π * φ p) := by
  set F : ℂ → ℝ := fun w => ⟪polU p w, gradient φ w⟫_ℝ with hF
  have hg := continuous_gradientC hφ
  have hFm : Measurable F := (measurable_polU p).inner hg.measurable
  have hFi : Integrable F := polU_int p hφ hc
  rw [← integral_add_right_eq_self F p]
  rw [(reference_polar_fubini (show Measurable fun w => F (w + p) from hFm.comp (measurable_id.add_const p))
    (hFi.comp_add_right p)).1]
  have hray : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), r * F (polarPoint r θ + p) = -φ p := by
    intro θ
    set γ : ℝ → ℝ := fun r => φ (polarPoint r θ + p) with hγ
    have hpc : ContDiff ℝ 1 fun r : ℝ => polarPoint r θ + p := by
      unfold polarPoint
      exact ((Complex.ofRealCLM.contDiff).mul contDiff_const).add contDiff_const
    have hγ1 : ContDiff ℝ 1 γ := hφ.comp hpc
    have hγc : HasCompactSupport γ := by
      refine hc.comp_isClosedEmbedding (g := fun r : ℝ => polarPoint r θ + p) ?_
      refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun r r' => ?_)
      rw [dist_add_right, dist_eq_norm, Real.dist_eq]
      unfold polarPoint
      rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hγd (r : ℝ) : HasDerivAt γ (⟪polarPoint 1 θ, gradient φ (polarPoint r θ + p)⟫_ℝ) r := by
      have h1 : HasDerivAt (fun r : ℝ => polarPoint r θ + p) (polarPoint 1 θ) r := by
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const (Complex.exp (θ * Complex.I))).add_const p
        convert! h2 using 1
      have h2 := (hφ.differentiable one_ne_zero (polarPoint r θ + p)).hasFDerivAt.comp_hasDerivAt r h1
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      exact h2
    have h3 := HasCompactSupport.integral_Ioi_deriv_eq hγ1 hγc 0
    have h4 : γ 0 = φ p := by simp [hγ, polarPoint]
    rw [← h4, ← h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    simp only [hF]
    rw [(hγd r).deriv, polU, add_sub_cancel_right]
    have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr0)
    have e : polarPoint r θ / ((‖polarPoint r θ‖ ^ 2 : ℝ) : ℂ) = (1 / r : ℝ) • polarPoint 1 θ := by
      rw [hn, Complex.real_smul]; unfold polarPoint
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      push_cast; field_simp
    rw [e, real_inner_smul_left]; field_simp
  simp only [hray]
  rw [setIntegral_const]
  simp only [smul_eq_mul, measureReal_def, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring

/-! ## Smooth functions -/

/-- The Laplacian through directional derivatives. -/
theorem lap_eq {u : ℂ → ℝ} {w : ℂ} (hu : ContDiffAt ℝ 2 u w) :
    (Δ u) w = fderiv ℝ (fun w => fderiv ℝ u w 1) w 1 + fderiv ℝ (fun w => fderiv ℝ u w Complex.I) w Complex.I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) w := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ u w v) w v = fderiv ℝ (fderiv ℝ u) w v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, h, h]
  simp [iteratedFDeriv_two_apply]

/-- The integral of a derivative of a `C¹` function with compact support is `0`. -/
theorem integral_dir_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : ℂ) :
    ∫ w, fderiv ℝ f w v = 0 := by
  have h1 : Integrable fun w => fderiv ℝ f w v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure ℂ)) (f := f)
    (g := fun _ => (1 : ℝ)) (v := v) (by simpa using h1) (by simp)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc) (fun x _ => hf.differentiable one_ne_zero x)
    (fun x _ => differentiableAt_const _)
  simp at h
  linarith

theorem c2_weak {u φ : ℂ → ℝ} {B : Set ℂ} (hu : ∀ w ∈ B, ContDiffAt ℝ 2 u w) {c : ℝ}
    (hΔ : ∀ w ∈ B, (Δ u) w = c) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    ∫ w, ⟪gradient u w, gradient φ w⟫_ℝ = -(c * ∫ w, φ w) := by
  -- the products `φ ∂_v u`
  have key : ∀ v : ℂ, ContDiff ℝ 1 (fun w => φ w * fderiv ℝ u w v) ∧ HasCompactSupport (fun w => φ w * fderiv ℝ u w v) := by
    intro v
    refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hc.mul_right⟩
    by_cases hw : w ∈ tsupport φ
    · exact hφ.contDiffAt.mul (((hu w (hs hw)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    · have : (fun w => φ w * fderiv ℝ u w v) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with y hy
        rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  have i (v : ℂ) : Integrable fun w => fderiv ℝ (fun w => φ w * fderiv ℝ u w v) w v :=
    (((key v).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((key v).2.fderiv_apply (𝕜 := ℝ) v)
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have e : ∀ w, ⟪gradient u w, gradient φ w⟫_ℝ = fderiv ℝ (fun w => φ w * fderiv ℝ u w 1) w 1 +
      fderiv ℝ (fun w => φ w * fderiv ℝ u w Complex.I) w Complex.I - c * φ w := by
    intro w
    by_cases hw : w ∈ tsupport φ
    · have hd (v : ℂ) : DifferentiableAt ℝ (fun w => fderiv ℝ u w v) w :=
        (((hu w (hs hw)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
      have hφd : DifferentiableAt ℝ φ w := hφ.differentiable one_ne_zero w
      have h1 (v : ℂ) : fderiv ℝ (fun w => φ w * fderiv ℝ u w v) w v =
          φ w * fderiv ℝ (fun w => fderiv ℝ u w v) w v + fderiv ℝ u w v * fderiv ℝ φ w v := by
        rw [show (fun w => φ w * fderiv ℝ u w v) = φ * fun w => fderiv ℝ u w v from rfl, fderiv_mul hφd (hd v)]
        simp
      have h2 := lap_eq (hu w (hs hw))
      rw [hΔ w (hs hw)] at h2
      rw [h1, h1, X.inner_gradient]
      have g1 : (gradient u w).re = fderiv ℝ u w 1 := by
        have := X.inner_gradient 1 (φ := u) w
        rw [Complex.one_re, Complex.one_im] at this
        rw [show (gradient u w).re = ⟪(1 : ℂ), gradient u w⟫_ℝ by
          change _ = (gradient u w * conj (1 : ℂ)).re; simp, this]; ring
      have g2 : (gradient u w).im = fderiv ℝ u w Complex.I := by
        have := X.inner_gradient Complex.I (φ := u) w
        rw [Complex.I_re, Complex.I_im] at this
        rw [show (gradient u w).im = ⟪Complex.I, gradient u w⟫_ℝ by
          change _ = (gradient u w * conj Complex.I).re; simp, this]; ring
      rw [g1, g2, h2]; ring
    · have h0 := notMem_tsupport_iff_eventuallyEq.1 hw
      have h1 (v : ℂ) : (fun w => φ w * fderiv ℝ u w v) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [h0] with y hy
        rw [hy]; simp
      have h2 : φ w = 0 := h0.eq_of_nhds
      rw [grad_zero h0, (h1 _).fderiv_eq, (h1 _).fderiv_eq, h2]; simp
  simp only [e]
  have i12 : Integrable fun w => fderiv ℝ (fun w => φ w * fderiv ℝ u w 1) w 1 +
      fderiv ℝ (fun w => φ w * fderiv ℝ u w Complex.I) w Complex.I := (i 1).add (i Complex.I)
  rw [integral_sub i12 (iφ.const_mul c), integral_add (i 1) (i Complex.I),
    integral_dir_zero (key 1).1 (key 1).2, integral_dir_zero (key Complex.I).1 (key Complex.I).2, integral_const_mul]
  ring

/-! ## Lipschitz test functions -/

theorem weak_lip {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ} (hM : ∀ᵐ w, ‖V w‖ ≤ M) {w₀ : ℂ} {r r' : ℝ} (hr : r' < r)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball w₀ r →
      ∫ w, ⟪V w, gradient φ w⟫_ℝ = 0)
    {φ : ℂ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hs : ∀ w, r' ≤ ‖w - w₀‖ → φ w = 0) :
    ∫ w, ⟪V w, gradient φ w⟫_ℝ = 0 := by
  set d := (r - r') / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨d / 2 / ((n : ℝ) + 1), d / ((n : ℝ) + 1), by positivity, by gcongr; linarith⟩
  have hr0 : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d
    refine (this.congr fun n => ?_).trans (by simp)
    simp only [b]; ring
  have hr2 : ∀ n, (b n).rOut ≤ d := fun n => by
    change d / ((n : ℝ) + 1) ≤ d
    exact div_le_self hd0.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let ψ : ℕ → ℂ → ℝ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hψ : ∀ n, ContDiff ℝ 1 (ψ n) := fun n =>
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hφ.continuous.locallyIntegrable
  have hψ0 : ∀ n x, r' + d ≤ ‖x - w₀‖ → ψ n x = 0 := fun n x hx => by
    have : dist (ψ n x) 0 ≤ 0 := by
      refine dist_convolution_le le_rfl (R := (b n).rOut) (by rw [(b n).support_normed_eq]) (b n).nonneg_normed
        (b n).integral_normed hφ.continuous.aestronglyMeasurable fun y hy => ?_
      rw [hs y, dist_self]
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y w₀
      rw [norm_sub_rev x y] at h1
      linarith [hr2 n]
    exact dist_le_zero.1 this
  have hts : ∀ n, tsupport (ψ n) ⊆ closedBall w₀ (r' + d) := fun n => by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall, dist_eq_norm, not_le] at h
    exact hx (hψ0 n x h.le)
  have hgb : ∀ n x, ‖gradient (ψ n) x‖ ≤ K := fun n x => by
    rw [gradient, LinearIsometryEquiv.norm_map, fderiv_mollify hφ (b n) x, ← dist_zero_right]
    refine dist_convolution_le K.2 (R := (b n).rOut) (by rw [(b n).support_normed_eq]) (b n).nonneg_normed
      (b n).integral_normed (measurable_fderiv ℝ φ).aestronglyMeasurable fun y _ => ?_
    rw [dist_zero_right]; exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hli : LocallyIntegrable (fderiv ℝ φ) (volume : Measure ℂ) := by
    refine (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv ℝ φ).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg]; exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hae : ∀ᵐ x : ℂ, Tendsto (fun n => gradient (ψ n) x) atTop (𝓝 (gradient φ x)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := b) (K := 2) hr0
      (Eventually.of_forall fun n => by simp only [b]; apply le_of_eq; field_simp) hli] with x hx
    unfold gradient
    refine ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.tendsto _).comp ?_
    exact hx.congr fun n => (fderiv_mollify hφ (b n) x).symm
  have L1 : Tendsto (fun n => ∫ z, ⟪V z, gradient (ψ n) z⟫_ℝ) atTop (𝓝 (∫ z, ⟪V z, gradient φ z⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence ((closedBall w₀ (r' + d)).indicator fun _ => M * K)
      (fun n => (hV.inner (continuous_gradientC (hψ n)).measurable).aestronglyMeasurable)
      ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
      (fun n => hM.mono fun z hz => ?_) (hae.mono fun z hz => tendsto_const_nhds.inner hz)
    by_cases h : z ∈ closedBall w₀ (r' + d)
    · rw [indicator_of_mem h]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hz (hgb n z) (norm_nonneg _) ((norm_nonneg _).trans hz))
    · rw [indicator_of_notMem h, grad_zero (notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hts n h')), inner_zero_right,
        norm_zero]
  refine tendsto_nhds_unique L1 ?_
  have : ∀ n, ∫ z, ⟪V z, gradient (ψ n) z⟫_ℝ = 0 := fun n =>
    hw _ (hψ n) (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (r' + d)) ((subset_tsupport _).trans (hts n)))
      ((hts n).trans (closedBall_subset_ball (by rw [hd]; linarith)))
  simp only [this]
  exact tendsto_const_nhds

end Paper3.SqrtLimit.X.ExcAux
