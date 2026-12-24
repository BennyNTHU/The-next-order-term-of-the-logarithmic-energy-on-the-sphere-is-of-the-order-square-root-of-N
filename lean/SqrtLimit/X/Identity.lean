import SqrtLimit.X.Finish
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Node X, sub-node X6: the energy identity

`E` has divergence `2π(Σδ_p − 1)` on `S` and no flux through `∂S`; `z = logPot pts Z`. Then
`W(E; S) = τ(z) + (1/2π) ∫_S |E − ∇z|²`. Proof: the weak identity holds for Lipschitz test functions
(`weak_lipschitz`, mollification); take `φ_η = Z − Σ log max(|w − p|, η)` and `|E|² = 2⟨E,∇z⟩ − |∇z|² + |E − ∇z|²` off
the balls of radius `η`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate Convolution NNReal

namespace Paper3.SqrtLimit.X

/-! ## Lipschitz test functions -/

theorem fderiv_mollify {φ : ℂ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (b : ContDiffBump (0 : ℂ)) (x : ℂ) :
    fderiv ℝ (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ φ)) x := by
  have hb : Integrable (b.normed volume) (volume : Measure ℂ) := b.integrable_normed
  have hd : ∀ᵐ t : ℂ, DifferentiableAt ℝ φ (x - t) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hφ.ae_differentiableAt
  have hint : Integrable (fun t => b.normed volume t • φ (x - t)) (volume : Measure ℂ) := by
    refine Continuous.integrable_of_hasCompactSupport
      (b.continuous_normed.smul (hφ.continuous.comp (continuous_const.sub continuous_id))) ?_
    exact b.hasCompactSupport_normed.smul_right
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := (volume : Measure ℂ)) (s := univ)
    (F := fun y t => b.normed volume t • φ (y - t)) (F' := fun t => b.normed volume t • fderiv ℝ φ (x - t))
    (bound := fun t => b.normed volume t * K) (x₀ := x) univ_mem
    (Eventually.of_forall fun y => (b.continuous_normed.smul
      (hφ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) hint
    ((b.continuous_normed.measurable.smul ((measurable_fderiv ℝ φ).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t => by
      refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
      have h1 := hφ.dist_le_mul (y - t) (y' - t)
      rw [dist_sub_right] at h1
      have h2 : 0 ≤ b.normed volume t := b.nonneg_normed t
      rw [dist_smul₀, Real.coe_nnabs, abs_of_nonneg (mul_nonneg h2 K.coe_nonneg), Real.norm_eq_abs, abs_of_nonneg h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 h2)
    (hb.mul_const _)
    (hd.mono fun t ht => by
      have h1 : HasFDerivAt (fun y => φ (y - t)) (fderiv ℝ φ (x - t)) x := by
        have := HasFDerivAt.comp (g := φ) x ht.hasFDerivAt ((hasFDerivAt_id x).sub_const t)
        exact this.congr_fderiv (by ext; simp)
      exact h1.fun_const_smul _)
  exact h.2.fderiv

/-- The weak identity for Lipschitz test functions. -/
theorem weak_lipschitz {S : Set ℂ} {pts : Finset ℂ} {E : ℂ → ℂ} (hSb : Bornology.IsBounded S)
    (hE : IntegrableOn E S)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
      ∫ z in S, ⟪E z, gradient φ z⟫_ℝ = 2 * π * ∑ p ∈ pts, φ p - 2 * π * ∫ z in S, φ z)
    {φ : ℂ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∫ z in S, ⟪E z, gradient φ z⟫_ℝ = 2 * π * ∑ p ∈ pts, φ p - 2 * π * ∫ z in S, φ z := by
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine (this.congr fun n => ?_).trans (by simp)
    simp only [b]; ring
  have hr2 : ∀ n, (b n).rOut ≤ 2 := fun n => by
    change 2 / ((n : ℝ) + 1) ≤ 2
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let ψ : ℕ → ℂ → ℝ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hψ : ∀ n, ContDiff ℝ 1 (ψ n) := fun n =>
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hφ.continuous.locallyIntegrable
  have hclose : ∀ n x, dist (ψ n x) (φ x) ≤ K * (b n).rOut := fun n x =>
    ContDiffBump.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy =>
      (hφ.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.1 hy).le K.2)
  have hpt : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := fun x => by
    rw [tendsto_iff_dist_tendsto_zero]
    have := hr.const_mul (K : ℝ)
    rw [mul_zero] at this
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hclose n x) this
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
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := b) (K := 2) hr
      (Eventually.of_forall fun n => by simp only [b]; apply le_of_eq; ring) hli] with x hx
    unfold gradient
    refine ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.tendsto _).comp ?_
    exact hx.congr fun n => (fderiv_mollify hφ (b n) x).symm
  have hφS : IntegrableOn φ S := (hφ.continuous.locallyIntegrable.integrableOn_isCompact
    hSb.isCompact_closure).mono_set subset_closure
  have hSfin : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have L1 : Tendsto (fun n => ∫ z in S, ⟪E z, gradient (ψ n) z⟫_ℝ) atTop (𝓝 (∫ z in S, ⟪E z, gradient φ z⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖E z‖ * K)
      (fun n => hE.aestronglyMeasurable.inner (continuous_gradientC (hψ n)).aestronglyMeasurable)
      (hE.norm.mul_const _) (fun n => Eventually.of_forall fun z => ?_)
      (ae_restrict_of_ae (hae.mono fun z hz => tendsto_const_nhds.inner hz))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgb n z) (norm_nonneg _))
  have L2 : Tendsto (fun n => ∫ z in S, ψ n z) atTop (𝓝 (∫ z in S, φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖φ z‖ + K * 2)
      (fun n => (hψ n).continuous.aestronglyMeasurable) (hφS.norm.add (integrableOn_const hSfin))
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall hpt)
    have h1 := hclose n z
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (ψ n z) (φ z)
    have h3 : (K : ℝ) * (b n).rOut ≤ K * 2 := mul_le_mul_of_nonneg_left (hr2 n) K.2
    linarith
  have L3 : Tendsto (fun n => ∑ p ∈ pts, ψ n p) atTop (𝓝 (∑ p ∈ pts, φ p)) := tendsto_finsetSum _ fun p _ => hpt p
  refine tendsto_nhds_unique L1 ?_
  simp only [hw _ (hψ _)]
  exact (L3.const_mul _).sub (L2.const_mul _)

/-! ## The logarithm -/

/-- `∇ log |w − p|`. -/
def polU (p w : ℂ) : ℂ := (w - p) / ((‖w - p‖ ^ 2 : ℝ) : ℂ)

theorem norm_polU (p w : ℂ) : ‖polU p w‖ = ‖w - p‖⁻¹ := by
  rw [polU, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : ‖w - p‖ = 0
  · simp [h]
  · field_simp

theorem measurable_polU (p : ℂ) : Measurable (polU p) :=
  (measurable_id.sub_const p).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const p).norm.pow_const 2))

theorem hasGradientAt_log {p w : ℂ} (h : w ≠ p) : HasGradientAt (fun w => log ‖w - p‖) (polU p w) w := by
  have h0 : 0 < ‖w - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h1 : HasFDerivAt (fun w : ℂ => ‖w - p‖ ^ 2) (2 • (innerSL ℝ (w - p))) w := by
    have := HasFDerivAt.comp (g := fun x : ℂ => ‖x‖ ^ 2) w (hasStrictFDerivAt_norm_sq (w - p)).hasFDerivAt
      ((hasFDerivAt_id w).sub_const p)
    exact this.congr_fderiv (by ext; simp)
  have h2 := (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : (fun w : ℂ => log ‖w - p‖) = fun w => 1 / 2 * log (‖w - p‖ ^ 2) := by
    funext w; rw [Real.log_pow]; push_cast; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp only [polU, InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  rw [show (w - p) / ((‖w - p‖ ^ 2 : ℝ) : ℂ) = (‖w - p‖ ^ 2)⁻¹ • (w - p) by
    rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl, real_inner_smul_left]
  push_cast; ring

/-- `1/|w − p|` is integrable on bounded sets. -/
theorem integrableOn_inv {S : Set ℂ} (hS : Bornology.IsBounded S) (p : ℂ) :
    IntegrableOn (fun w => ‖w - p‖⁻¹) S := by
  have h0 : LocallyIntegrable (fun w : ℂ => ‖w‖⁻¹) := by
    intro x
    refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · refine Eventually.of_forall fun w => ?_
      rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]
    · exact (measurable_norm.inv).aestronglyMeasurable
  obtain ⟨r, hr⟩ := hS.subset_ball p
  have h1 : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball 0 r) :=
    (h0.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have h2 := ((measurePreserving_sub_right volume p).integrableOn_comp_preimage
    (MeasurableEquiv.subRight p).measurableEmbedding).2 h1
  refine h2.mono_set fun w hw => ?_
  simpa [dist_eq_norm] using hr hw

theorem abs_log_le {r : ℝ} (hr : 0 < r) : |log r| ≤ r + r⁻¹ := by
  rw [abs_le]
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
  rw [Real.log_inv] at h2
  have := inv_pos.2 hr
  constructor <;> linarith

theorem integrableOn_log {S : Set ℂ} (hS : Bornology.IsBounded S) (p : ℂ) :
    IntegrableOn (fun w => log ‖w - p‖) S := by
  have hc : IntegrableOn (fun w : ℂ => ‖w - p‖) S :=
    ((by fun_prop : Continuous fun w : ℂ => ‖w - p‖).locallyIntegrable.integrableOn_isCompact
      hS.isCompact_closure).mono_set subset_closure
  refine (hc.add (integrableOn_inv hS p)).mono'
    ((measurable_id.sub_const p).norm.log).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  by_cases h : ‖w - p‖ = 0
  · simp [h]
  · exact abs_log_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

/-- The logarithm cut off at `η`. -/
def cutLog (η : ℝ) (p w : ℂ) : ℝ := log (max ‖w - p‖ η)

theorem cutLog_lipschitz {η : ℝ} (hη : 0 < η) (p : ℂ) : ∃ K : ℝ≥0, LipschitzWith K (cutLog η p) := by
  refine ⟨⟨η⁻¹, (inv_pos.2 hη).le⟩, LipschitzWith.of_le_add_mul _ fun w w' => ?_⟩
  change log _ ≤ log _ + η⁻¹ * dist w w'
  have h1 : 0 < max ‖w - p‖ η := lt_max_of_lt_right hη
  have h2 : 0 < max ‖w' - p‖ η := lt_max_of_lt_right hη
  have h3 : max ‖w - p‖ η ≤ max ‖w' - p‖ η + dist w w' := by
    refine max_le ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right dist_nonneg))
    have : ‖w - p‖ ≤ ‖w' - p‖ + dist w w' := by
      rw [dist_eq_norm, show w - p = (w' - p) + (w - w') by ring]; exact norm_add_le _ _
    exact this.trans (by gcongr; exact le_max_left _ _)
  have h4 : log (max ‖w - p‖ η / max ‖w' - p‖ η) ≤ max ‖w - p‖ η / max ‖w' - p‖ η - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div h1.ne' h2.ne'] at h4
  have h5 : max ‖w - p‖ η / max ‖w' - p‖ η - 1 ≤ η⁻¹ * dist w w' := by
    rw [div_sub_one h2.ne', div_le_iff₀ h2]
    have h6 : dist w w' ≤ η⁻¹ * dist w w' * max ‖w' - p‖ η := by
      have h7 : 1 ≤ η⁻¹ * max ‖w' - p‖ η := by
        rw [inv_mul_eq_div, one_le_div hη]; exact le_max_right _ _
      nlinarith [dist_nonneg (x := w) (y := w')]
    linarith
  linarith

theorem abs_cutLog_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (p w : ℂ) (h : w ≠ p) :
    |cutLog η p w| ≤ |log ‖w - p‖| := by
  have h0 : 0 < ‖w - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  unfold cutLog
  rcases le_total η ‖w - p‖ with h1 | h1
  · rw [max_eq_left h1]
  · rw [max_eq_right h1, abs_of_nonpos (Real.log_nonpos hη.le hη1), abs_of_nonpos (Real.log_nonpos h0.le (h1.trans hη1))]
    exact neg_le_neg (Real.log_le_log h0 h1)

theorem cutLog_outside {η : ℝ} {p w : ℂ} (h : η < ‖w - p‖) : cutLog η p =ᶠ[𝓝 w] fun w => log ‖w - p‖ := by
  have : ∀ᶠ v in 𝓝 w, η < ‖v - p‖ :=
    (by fun_prop : Continuous fun v : ℂ => ‖v - p‖).continuousAt.eventually (lt_mem_nhds h)
  exact this.mono fun v hv => by unfold cutLog; rw [max_eq_left hv.le]

theorem cutLog_inside {η : ℝ} {p w : ℂ} (h : ‖w - p‖ < η) : cutLog η p =ᶠ[𝓝 w] fun _ => log η := by
  have : ∀ᶠ v in 𝓝 w, ‖v - p‖ < η :=
    (by fun_prop : Continuous fun v : ℂ => ‖v - p‖).continuousAt.eventually (gt_mem_nhds h)
  exact this.mono fun v hv => by unfold cutLog; rw [max_eq_right hv.le]

/-- Gradient of `Z − Σ_p f_p` from the gradients of the summands. -/
theorem gradient_sub_sum {Z : ℂ → ℝ} {w : ℂ} (hZ : DifferentiableAt ℝ Z w) {P : Finset ℂ} {f : ℂ → ℂ → ℝ} {u : ℂ → ℂ}
    (h : ∀ p ∈ P, HasGradientAt (f p) (u p) w) :
    gradient (fun w => Z w - ∑ p ∈ P, f p w) w = gradient Z w - ∑ p ∈ P, u p := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_sum]
  exact (hasGradientAt_iff_hasFDerivAt.1 hZ.hasGradientAt).sub
    (HasFDerivAt.fun_sum fun p hp => hasGradientAt_iff_hasFDerivAt.1 (h p hp))

/-! ## The identity -/

theorem exists_sep {α : Type*} (T : Finset α) (f : α → ℝ) (h : ∀ q ∈ T, 0 < f q) : ∃ d > 0, ∀ q ∈ T, d ≤ f q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨d, hd, hT⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    refine ⟨min d (f a), lt_min hd (h a (Finset.mem_insert_self _ _)), fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hT q hq)

theorem norm_gradient_le {Z : ℂ → ℝ} {M : ℝ≥0} (hZ : LipschitzWith M Z) (w : ℂ) : ‖gradient Z w‖ ≤ M := by
  rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hZ

theorem measurable_gradient (Z : ℂ → ℝ) : Measurable (gradient Z) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ Z)

open Classical in
/-- **X6.** -/
theorem identityStatement : IdentityStatement := by
  rintro S pts E Z M τ hSm hSb - hEm hsq ⟨r, hr, M', hpole⟩ hweak hZ hτ
  have hπ := pi_pos
  have hSfin : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
  obtain ⟨d, hd, hsep'⟩ := exists_sep pts.offDiag (fun q => ‖q.1 - q.2‖) fun q hq =>
    norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hq).2.2)
  have hsep : ∀ p ∈ pts, ∀ p' ∈ pts, p ≠ p' → d ≤ ‖p - p'‖ := fun p hp p' hp' h =>
    hsep' (p, p') (Finset.mem_offDiag.2 ⟨hp, hp', h⟩)
  set η₀ := min (min (d / 2) r) 1 with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀d : η₀ ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀r : η₀ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀1 : η₀ ≤ 1 := min_le_right _ _
  set n : ℝ := (pts.card : ℝ) with hn
  set C : ℝ := M + n * (2 / d) with hC
  have hC0 : 0 ≤ C := by positivity
  let B : ℝ → Set ℂ := fun η => ⋃ p ∈ pts, ball p η
  have hBm : ∀ η, MeasurableSet (B η) := fun η => Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball
  have hnotB : ∀ {η w}, w ∉ B η ↔ ∀ p ∈ pts, η ≤ ‖w - p‖ := by
    intro η w; simp [B, dist_eq_norm]
  have hinB : ∀ {η w}, w ∈ B η ↔ ∃ p ∈ pts, ‖w - p‖ < η := by
    intro η w; simp [B, dist_eq_norm]
  -- in a small ball the other points are far
  have hfar : ∀ p ∈ pts, ∀ w, ‖w - p‖ < d / 2 → ∀ p' ∈ pts, p' ≠ p → d / 2 ≤ ‖w - p'‖ := by
    intro p hp w hw p' hp' hne
    have h1 := hsep p hp p' hp' (Ne.symm hne)
    have h2 : ‖p - p'‖ ≤ ‖w - p'‖ + ‖w - p‖ := by
      rw [show p - p' = (w - p') - (w - p) by ring]; exact norm_sub_le _ _
    linarith
  have hfarU : ∀ p ∈ pts, ∀ w, ‖w - p‖ < d / 2 → ∀ p' ∈ pts, p' ≠ p → ‖polU p' w‖ ≤ 2 / d := by
    intro p hp w hw p' hp' hne
    rw [norm_polU, show 2 / d = (d / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (hfar p hp w hw p' hp' hne)
  -- the gradients
  set g : ℂ → ℂ := fun w => gradient Z w - ∑ p ∈ pts, polU p w with hg
  let gη : ℝ → ℂ → ℂ := fun η w => gradient Z w - ∑ p ∈ pts, if η < ‖w - p‖ then polU p w else 0
  let φη : ℝ → ℂ → ℝ := fun η w => Z w - ∑ p ∈ pts, cutLog η p w
  have hgm : Measurable g := (measurable_gradient Z).sub (Finset.measurable_sum _ fun p _ => measurable_polU p)
  have hgηm : ∀ η, Measurable (gη η) := fun η => (measurable_gradient Z).sub (Finset.measurable_sum _ fun p _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub_const p).norm) (measurable_polU p)
      measurable_const)
  have hdiff : ∀ᵐ w : ℂ, DifferentiableAt ℝ Z w := hZ.ae_differentiableAt
  have hoffp : ∀ᵐ w : ℂ, ∀ p ∈ pts, w ≠ p :=
    (Finset.eventually_all _).2 fun p _ => Measure.ae_ne volume p
  have hsph : ∀ η : ℝ, ∀ᵐ w : ℂ, ∀ p ∈ pts, ‖w - p‖ ≠ η := fun η =>
    (Finset.eventually_all _).2 fun p _ => by
      have h := Measure.addHaar_sphere (volume : Measure ℂ) p η
      rw [ae_iff]; simpa [sphere, dist_eq_norm] using h
  have hgae : ∀ᵐ w : ℂ, gradient (logPot pts Z) w = g w := by
    filter_upwards [hdiff, hoffp] with w h1 h2
    exact gradient_sub_sum h1 fun p hp => hasGradientAt_log (h2 p hp)
  have hgηae : ∀ η : ℝ, 0 < η → ∀ᵐ w : ℂ, gradient (φη η) w = gη η w := fun η hη => by
    filter_upwards [hdiff, hsph η] with w h1 h2
    refine gradient_sub_sum h1 fun p hp => ?_
    rcases lt_or_gt_of_ne (h2 p hp) with h | h
    · rw [if_neg h.not_gt]
      exact (hasGradientAt_const w (log η)).congr_of_eventuallyEq (cutLog_inside h)
    · rw [if_pos h]
      exact (hasGradientAt_log (fun e => by rw [e, sub_self, norm_zero] at h; linarith)).congr_of_eventuallyEq
        (cutLog_outside h)
  have hgbd : ∀ η, 0 < η → ∀ w, w ∉ B η → ‖g w‖ ≤ M + n * η⁻¹ := fun η hη w hw => by
    refine (norm_sub_le _ _).trans (add_le_add (norm_gradient_le hZ w) ((norm_sum_le _ _).trans ?_))
    rw [hn, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    rw [norm_polU]; exact inv_anti₀ hη (hnotB.1 hw p hp)
  have hgηbd : ∀ η, 0 < η → η ≤ η₀ → ∀ w ∈ B η, ‖gη η w‖ ≤ C := fun η hη hη' w hw => by
    obtain ⟨p, hp, hwp⟩ := hinB.1 hw
    refine (norm_sub_le _ _).trans (add_le_add (norm_gradient_le hZ w) ((norm_sum_le _ _).trans ?_))
    rw [hn, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p' hp' => ?_
    split_ifs with h
    · exact hfarU p hp w (by linarith) p' hp' fun e => by rw [e] at h; linarith
    · rw [norm_zero]; positivity
  -- `E` is integrable, `E − g` is square integrable
  have hcover : S ⊆ (S \ B η₀) ∪ ⋃ p ∈ pts, (S ∩ ball p η₀) := fun w hw => by
    by_cases h : w ∈ B η₀
    · obtain ⟨p, hp, h'⟩ := hinB.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨p, hp, hw, by rwa [mem_ball, dist_eq_norm]⟩)
    · exact Or.inl ⟨hw, h⟩
  have hEi : IntegrableOn E S := by
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ((integrableOn_finset_iUnion).2 fun p hp => ?_)) hcover
    · refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) (hSb.subset sdiff_subset).measure_lt_top.ne).add
        (hsq η₀ hη₀0)) (hEm.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        (Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖E w‖ - 1), norm_nonneg (E w)]
    · have hb := hSb.subset (inter_subset_left (s := S) (t := ball p η₀))
      refine Integrable.mono' ((integrableOn_const (C := M') hb.measure_lt_top.ne).add (integrableOn_inv hb p))
        (hEm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hSm.inter measurableSet_ball), ae_restrict_of_ae (Measure.ae_ne volume p)]
        with w hw hwp
      have h1 := hpole p hp w hw.1 hwp (by
        have := hw.2; rw [mem_ball, dist_eq_norm] at this; linarith)
      have h2 : ‖E w‖ ≤ ‖E w + polU p w‖ + ‖polU p w‖ := by
        calc ‖E w‖ = ‖(E w + polU p w) - polU p w‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      rw [norm_polU] at h2
      exact h2.trans (add_le_add h1 le_rfl)
  have hEgm : AEStronglyMeasurable (fun w => ‖E w - g w‖ ^ 2) (volume.restrict S) :=
    (hEm.sub hgm.aestronglyMeasurable).norm.pow 2
  have hGi : IntegrableOn (fun w => ‖E w - g w‖ ^ 2) S := by
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ((integrableOn_finset_iUnion).2 fun p hp => ?_)) hcover
    · refine Integrable.mono' (((hsq η₀ hη₀0).const_mul 2).add (integrableOn_const (C := 2 * (M + n * η₀⁻¹) ^ 2)
        (hSb.subset sdiff_subset).measure_lt_top.ne)) (hEgm.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hSm.diff (hBm η₀))] with w hw
      have h1 := hgbd η₀ hη₀0 w hw.2
      have h2 := norm_sub_le (E w) (g w)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖E w‖ - ‖g w‖)]
    · have hb := hSb.subset (inter_subset_left (s := S) (t := ball p η₀))
      refine Integrable.mono' (integrableOn_const (C := (M' + C) ^ 2) hb.measure_lt_top.ne)
        (hEgm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hSm.inter measurableSet_ball), ae_restrict_of_ae (Measure.ae_ne volume p)]
        with w hw hwp
      have hwb : ‖w - p‖ < η₀ := by have := hw.2; rwa [mem_ball, dist_eq_norm] at this
      have h1 := hpole p hp w hw.1 hwp (by linarith)
      have e : E w - g w = (E w + polU p w) - (gradient Z w - ∑ p' ∈ pts.erase p, polU p' w) := by
        simp only [hg]; rw [← Finset.add_sum_erase _ _ hp]; ring
      have h2 : ‖∑ p' ∈ pts.erase p, polU p' w‖ ≤ n * (2 / d) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 / d) fun p' hp' => ?_).trans ?_)
        · exact hfarU p hp w (by linarith) p' (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp')
        · rw [nsmul_eq_mul, hn]; gcongr; exact Finset.erase_subset _ _
      have h3 : ‖E w - g w‖ ≤ M' + C := by
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans ?_))
        exact add_le_add (norm_gradient_le hZ w) h2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hlogi : ∀ p ∈ pts, IntegrableOn (fun w => log ‖w - p‖) S := fun p _ => integrableOn_log hSb p
  have hZi : IntegrableOn Z S := (hZ.continuous.locallyIntegrable.integrableOn_isCompact
    hSb.isCompact_closure).mono_set subset_closure
  -- the exact formula for small `η`
  let ρ : ℝ → ℝ := fun η => ∫ w in S, (B η).indicator (fun w => ⟪E w, gη η w⟫_ℝ) w
  let T : ℝ → ℝ := fun η => 2 * (∑ p ∈ pts, regAt pts Z p) - 2 * (∫ w in S, logPot pts Z w) -
    (∫ w in S \ ⋃ p ∈ pts, ball p η, ‖gradient (logPot pts Z) w‖ ^ 2) / (2 * π) - pts.card * log η
  let Q : ℝ → ℝ := fun η => ∫ w in S, (B η)ᶜ.indicator (fun w => ‖E w - g w‖ ^ 2) w
  have key : ∀ η, 0 < η → η ≤ η₀ →
      (∫ z in S \ ⋃ p ∈ pts, ball p η, ‖E z‖ ^ 2) / (2 * π) + pts.card * log η =
        T η + 2 * ((∫ w in S, logPot pts Z w) - ∫ w in S, φη η w) - ρ η / π + Q η / (2 * π) := by
    intro η hη hη'
    change (∫ z in S \ B η, ‖E z‖ ^ 2) / (2 * π) + n * log η = _
    have hsub : IntegrableOn E (S \ B η) := hEi.mono_set sdiff_subset
    have hfin : volume (S \ B η) ≠ ⊤ := (hSb.subset sdiff_subset).measure_lt_top.ne
    -- the test function
    have hφL : ∃ K, LipschitzWith K (φη η) := by
      choose K hK using fun p => cutLog_lipschitz hη p
      have h1 : LipschitzWith (∑ p ∈ pts, K p) fun w => ∑ p ∈ pts, cutLog η p w :=
        LipschitzWith.of_dist_le_mul fun w w' => by
          rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [← Real.dist_eq]; exact (hK p).dist_le_mul w w'
      exact ⟨_, hZ.sub h1⟩
    obtain ⟨K, hK⟩ := hφL
    have hW := weak_lipschitz hSb hEi hweak hK
    have hφp : ∀ p ∈ pts, φη η p = regAt pts Z p - log η := by
      intro p hp
      have h1 : cutLog η p p = log η := by unfold cutLog; rw [sub_self, norm_zero, max_eq_right hη.le]
      have h2 : ∀ p' ∈ pts.erase p, cutLog η p' p = log ‖p - p'‖ := fun p' hp' => by
        unfold cutLog
        rw [max_eq_left]
        have := hsep p hp p' (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp').symm
        linarith
      simp only [φη, regAt]
      rw [← Finset.add_sum_erase _ _ hp, h1, Finset.sum_congr rfl h2]; ring
    rw [Finset.sum_congr rfl hφp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hW
    -- splitting the pairing
    have hpair : ∫ z in S, ⟪E z, gradient (φη η) z⟫_ℝ = (∫ z in S \ B η, ⟪E z, g z⟫_ℝ) + ρ η := by
      have e1 : ∫ z in S, ⟪E z, gradient (φη η) z⟫_ℝ =
          ∫ z in S, ((B η)ᶜ.indicator (fun z => ⟪E z, g z⟫_ℝ) z + (B η).indicator (fun z => ⟪E z, gη η z⟫_ℝ) z) := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hgηae η hη, hsph η] with z h1 h2
        simp only [h1]
        by_cases h : z ∈ B η
        · rw [indicator_of_notMem (notMem_compl_iff.2 h), indicator_of_mem h, zero_add]
        · rw [indicator_of_mem (show z ∈ (B η)ᶜ from h), indicator_of_notMem h, add_zero]
          congr 1
          simp only [gη, hg]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [if_pos (lt_of_le_of_ne (hnotB.1 h p hp) (Ne.symm (h2 p hp)))]
      have i1 : IntegrableOn ((B η)ᶜ.indicator fun z => ⟪E z, g z⟫_ℝ) S := by
        refine Integrable.mono' (hEi.norm.mul_const (M + n * η⁻¹))
          ((hEm.inner hgm.aestronglyMeasurable).indicator (hBm η).compl) (Eventually.of_forall fun z => ?_)
        by_cases h : z ∈ B η
        · rw [indicator_of_notMem (notMem_compl_iff.2 h), norm_zero]; positivity
        · rw [indicator_of_mem (show z ∈ (B η)ᶜ from h)]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgbd η hη z h) (norm_nonneg _))
      have i2 : IntegrableOn ((B η).indicator fun z => ⟪E z, gη η z⟫_ℝ) S := by
        refine Integrable.mono' (hEi.norm.mul_const C)
          ((hEm.inner (hgηm η).aestronglyMeasurable).indicator (hBm η)) (Eventually.of_forall fun z => ?_)
        by_cases h : z ∈ B η
        · rw [indicator_of_mem h]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgηbd η hη hη' z h) (norm_nonneg _))
        · rw [indicator_of_notMem h, norm_zero]; positivity
      rw [e1, integral_add i1 i2, setIntegral_indicator (hBm η).compl, ← Set.sdiff_eq]
    -- the pointwise identity off the balls
    have hsplit : ∫ z in S \ B η, ‖E z‖ ^ 2 =
        2 * (∫ z in S \ B η, ⟪E z, g z⟫_ℝ) - (∫ z in S \ B η, ‖g z‖ ^ 2) + ∫ z in S \ B η, ‖E z - g z‖ ^ 2 := by
      have j1 : IntegrableOn (fun z => ⟪E z, g z⟫_ℝ) (S \ B η) := by
        refine Integrable.mono' (hsub.norm.mul_const (M + n * η⁻¹))
          (hsub.aestronglyMeasurable.inner hgm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (hSm.diff (hBm η))] with z hz
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgbd η hη z hz.2) (norm_nonneg _))
      have j2 : IntegrableOn (fun z => ‖g z‖ ^ 2) (S \ B η) := by
        refine Integrable.mono' (integrableOn_const (C := (M + n * η⁻¹) ^ 2) hfin)
          (hgm.norm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (hSm.diff (hBm η))] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgbd η hη z hz.2) 2
      have j3 : IntegrableOn (fun z => 2 * ⟪E z, g z⟫_ℝ - ‖g z‖ ^ 2) (S \ B η) := (j1.const_mul 2).sub j2
      rw [← integral_const_mul, ← integral_sub (j1.const_mul 2) j2, ← integral_add j3 (hGi.mono_set sdiff_subset)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have := norm_sub_sq_real (E z) (g z)
      simp only; linarith
    have hTg : ∫ w in S \ ⋃ p ∈ pts, ball p η, ‖gradient (logPot pts Z) w‖ ^ 2 = ∫ z in S \ B η, ‖g z‖ ^ 2 :=
      integral_congr_ae (ae_restrict_of_ae (hgae.mono fun z hz => by simp only [hz]))
    have hQ : Q η = ∫ z in S \ B η, ‖E z - g z‖ ^ 2 := by
      change ∫ w in S, _ = _
      rw [setIntegral_indicator (hBm η).compl, ← Set.sdiff_eq]
    have e2 : ∫ z in S \ B η, ⟪E z, g z⟫_ℝ =
        2 * π * (∑ p ∈ pts, regAt pts Z p - n * log η) - 2 * π * (∫ z in S, φη η z) - ρ η := by
      linarith [hpair, hW]
    rw [hQ, hsplit, e2]
    simp only [T, hTg]
    field_simp
    ring
  -- the limits
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ η₀ := by
    filter_upwards [Ioc_mem_nhdsGT hη₀0] with η hη using ⟨hη.1, hη.2⟩
  have hsmall : ∀ w : ℂ, (∀ p ∈ pts, w ≠ p) → ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ p ∈ pts, η < ‖w - p‖ := fun w hw =>
    (Finset.eventually_all _).2 fun p hp => by
      have : 0 < ‖w - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (hw p hp))
      filter_upwards [Ioo_mem_nhdsGT this] with η hη using hη.2
  have l1 : Tendsto (fun η => ∫ w in S, φη η w) (𝓝[>] 0) (𝓝 (∫ w in S, logPot pts Z w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖Z w‖ + ∑ p ∈ pts, |log ‖w - p‖|) ?_ ?_
      (hZi.norm.add (integrable_finsetSum _ fun p hp => (hlogi p hp).norm)) ?_
    · refine Eventually.of_forall fun η => Measurable.aestronglyMeasurable ?_
      exact hZ.continuous.measurable.sub (Finset.measurable_sum _ fun p _ =>
        ((measurable_id.sub_const p).norm.max measurable_const).log)
    · filter_upwards [hev] with η hη
      filter_upwards [ae_restrict_of_ae hoffp] with w hw
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)))
      exact abs_cutLog_le hη.1 (hη.2.trans hη₀1) p w (hw p hp)
    · filter_upwards [ae_restrict_of_ae hoffp] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall w hw] with η hη
      simp only [φη, logPot]
      congr 1
      exact Finset.sum_congr rfl fun p hp => by unfold cutLog; rw [max_eq_left (hη p hp).le]
  have l2 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto ρ (𝓝[>] 0) (𝓝 (∫ _ in S, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖E w‖ * C) ?_ ?_ (hEi.norm.mul_const _) ?_
      · exact Eventually.of_forall fun η =>
          (hEm.inner (hgηm η).aestronglyMeasurable).indicator (hBm η)
      · filter_upwards [hev] with η hη
        refine Eventually.of_forall fun w => ?_
        by_cases h : w ∈ B η
        · rw [indicator_of_mem h]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgηbd η hη.1 hη.2 w h) (norm_nonneg _))
        · rw [indicator_of_notMem h, norm_zero]; positivity
      · filter_upwards [ae_restrict_of_ae hoffp] with w hw
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsmall w hw] with η hη
        rw [indicator_of_notMem (hnotB.2 fun p hp => (hη p hp).le)]
    simpa using this
  have l3 : Tendsto Q (𝓝[>] 0) (𝓝 (∫ w in S, ‖E w - g w‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖E w - g w‖ ^ 2) ?_ ?_ hGi ?_
    · exact Eventually.of_forall fun η => hEgm.indicator (hBm η).compl
    · refine Eventually.of_forall fun η => Eventually.of_forall fun w => ?_
      by_cases h : w ∈ B η
      · rw [indicator_of_notMem (notMem_compl_iff.2 h), norm_zero]; positivity
      · rw [indicator_of_mem (show w ∈ (B η)ᶜ from h), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · filter_upwards [ae_restrict_of_ae hoffp] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall w hw] with η hη
      rw [indicator_of_mem (show w ∈ (B η)ᶜ from hnotB.2 fun p hp => (hη p hp).le)]
  have hfinal : ∫ z in S, ‖E z - gradient (logPot pts Z) z‖ ^ 2 = ∫ w in S, ‖E w - g w‖ ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae (hgae.mono fun z hz => by simp only [hz]))
  rw [hfinal]
  have hT : Tendsto T (𝓝[>] 0) (𝓝 τ) := hτ
  have h := ((hT.add ((l1.const_sub (∫ w in S, logPot pts Z w)).const_mul 2)).sub (l2.div_const π)).add
    (l3.div_const (2 * π))
  rw [sub_self, mul_zero, add_zero, zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with η hη using (key η hη.1 hη.2).symm

end Paper3.SqrtLimit.X
