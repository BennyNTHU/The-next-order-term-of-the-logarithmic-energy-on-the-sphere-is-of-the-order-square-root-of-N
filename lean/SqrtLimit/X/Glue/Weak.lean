import SqrtLimit.X.Glue.Bump

/-!
# Node X7, part 2: weak identities with bounded Lipschitz test functions

`Wk e pts c ρ`: `∫ ⟨e, ∇φ⟩ = Σ_pts c φ − ∫ ρ φ` for all bounded Lipschitz `φ`. It follows from the identity for `C¹`
functions (`wk_of_C1`, mollification) and is stable under Lipschitz cut-offs (`Wk.cut`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate Convolution NNReal

namespace Paper3.SqrtLimit.X.GlueAux

/-- The weak identity. -/
def Wk (e : ℂ → ℂ) (pts : Finset ℂ) (c ρ : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, Lb φ → ∫ w, ⟪e w, gradient φ w⟫_ℝ = ∑ p ∈ pts, c p * φ p - ∫ w, ρ w * φ w

theorem Lb.norm_gradient_le {φ : ℂ → ℝ} (h : Lb φ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ w, ‖gradient φ w‖ ≤ K := by
  obtain ⟨K, h1, -⟩ := h
  exact ⟨K, K.coe_nonneg, fun w => X.norm_gradient_le h1 w⟩

theorem Lb.integrable_mul {φ ρ : ℂ → ℝ} (h : Lb φ) (hρ : Integrable ρ) : Integrable fun w => ρ w * φ w := by
  obtain ⟨K, h1, h2⟩ := h
  refine hρ.mul_bdd (c := K) h1.continuous.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]; exact h2 w

theorem Lb.integrable_inner {φ : ℂ → ℝ} {e : ℂ → ℂ} (h : Lb φ) (he : Integrable e) :
    Integrable fun w => ⟪e w, gradient φ w⟫_ℝ := by
  obtain ⟨K, hK, h1⟩ := h.norm_gradient_le
  refine (he.norm.mul_const K).mono' (he.aestronglyMeasurable.inner (measurable_gradient φ).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 w) (norm_nonneg _))

/-- From `C¹` to bounded Lipschitz test functions. -/
theorem wk_of_C1 {e : ℂ → ℂ} {pts : Finset ℂ} {c ρ : ℂ → ℝ} (he : Integrable e) (hρ : Integrable ρ)
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → ∫ w, ⟪e w, gradient φ w⟫_ℝ = ∑ p ∈ pts, c p * φ p - ∫ w, ρ w * φ w) :
    Wk e pts c ρ := by
  rintro φ ⟨K, hφ, hφb⟩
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
  have L1 : Tendsto (fun n => ∫ z, ⟪e z, gradient (ψ n) z⟫_ℝ) atTop (𝓝 (∫ z, ⟪e z, gradient φ z⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖e z‖ * K)
      (fun n => he.aestronglyMeasurable.inner (continuous_gradientC (hψ n)).aestronglyMeasurable)
      (he.norm.mul_const _) (fun n => Eventually.of_forall fun z => ?_)
      (hae.mono fun z hz => tendsto_const_nhds.inner hz)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgb n z) (norm_nonneg _))
  have L2 : Tendsto (fun n => ∫ z, ρ z * ψ n z) atTop (𝓝 (∫ z, ρ z * φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖ρ z‖ * (K + K * 2))
      (fun n => hρ.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable) (hρ.norm.mul_const _)
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => (hpt z).const_mul _)
    have h1 := hclose n z
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (ψ n z) (φ z)
    have h3 : (K : ℝ) * (b n).rOut ≤ K * 2 := mul_le_mul_of_nonneg_left (hr2 n) K.2
    have h4 : ‖φ z‖ ≤ K := hφb z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have L3 : Tendsto (fun n => ∑ p ∈ pts, c p * ψ n p) atTop (𝓝 (∑ p ∈ pts, c p * φ p)) :=
    tendsto_finsetSum _ fun p _ => (hpt p).const_mul _
  refine tendsto_nhds_unique L1 ?_
  simp only [h _ (hψ _)]
  exact L3.sub L2

/-- A cut-off of a field with a weak identity. -/
theorem Wk.cut {e : ℂ → ℂ} {pts : Finset ℂ} {c ρ : ℂ → ℝ} (h : Wk e pts c ρ) (he : Integrable e) (hρ : Integrable ρ)
    {χ : ℂ → ℝ} (hχ : Lb χ) :
    Wk (fun w => χ w • e w) pts (fun p => c p * χ p) (fun w => χ w * ρ w + ⟪e w, gradient χ w⟫_ℝ) := by
  intro φ hφ
  have h1 := h _ (hχ.mul hφ)
  have e1 : ∫ w, ⟪e w, gradient (fun w => χ w * φ w) w⟫_ℝ =
      (∫ w, ⟪χ w • e w, gradient φ w⟫_ℝ) + ∫ w, ⟪e w, gradient χ w⟫_ℝ * φ w := by
    have i1 : Integrable fun w => χ w • e w := by
      obtain ⟨K, h1, h2⟩ := hχ
      exact he.bdd_smul (C := K) h1.continuous.aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact h2 w)
    rw [← integral_add (hφ.integrable_inner i1) (hφ.integrable_mul (hχ.integrable_inner he))]
    refine integral_congr_ae ?_
    filter_upwards [hχ.ae_diff, hφ.ae_diff] with w hw1 hw2
    rw [gradient_mul' hw1 hw2, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
    ring
  rw [e1] at h1
  have e2 : ∫ w, (χ w * ρ w + ⟪e w, gradient χ w⟫_ℝ) * φ w =
      (∫ w, ρ w * (χ w * φ w)) + ∫ w, ⟪e w, gradient χ w⟫_ℝ * φ w := by
    rw [← integral_add ((hχ.mul hφ).integrable_mul hρ) (hφ.integrable_mul (hχ.integrable_inner he))]
    congr 1; funext w; ring
  have e3 : ∑ p ∈ pts, c p * χ p * φ p = ∑ p ∈ pts, c p * (χ p * φ p) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [e2, e3]; linarith

/-- The pole bump. -/
theorem epol_wk {a : ℝ} (ha : 0 < a) (q : ℂ) :
    Wk (epol a q) {q} (fun _ => 2 * π) ((ball q a).indicator fun _ => 2 / a ^ 2) := by
  have h0 : Integrable (epol a q) := by
    have h1 : IntegrableOn (epol a q) (ball q a) :=
      (integrableOn_inv isBounded_ball q).mono' (measurable_epol a q).aestronglyMeasurable
        (Eventually.of_forall fun w => norm_epol_le ha q w)
    refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
    by_contra h
    rw [mem_ball, dist_eq_norm, not_lt] at h
    exact hw (epol_of_le h)
  refine wk_of_C1 h0 ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)) ?_
  intro φ hφ
  rw [epol_weak_C1 ha q hφ, Finset.sum_singleton, ← integral_indicator measurableSet_ball]
  congr 2; funext w
  by_cases hw : w ∈ ball q a <;> simp [hw]

theorem epol_integrable {a : ℝ} (ha : 0 < a) (q : ℂ) : Integrable (epol a q) := by
  have h1 : IntegrableOn (epol a q) (ball q a) :=
    (integrableOn_inv isBounded_ball q).mono' (measurable_epol a q).aestronglyMeasurable
      (Eventually.of_forall fun w => norm_epol_le ha q w)
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
  by_contra h
  rw [mem_ball, dist_eq_norm, not_lt] at h
  exact hw (epol_of_le h)

/-! ## The field of a piece -/

theorem integrable_off {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {B : Set ℂ} (h : ∀ w, w ∉ B → f w = 0)
    (hi : IntegrableOn f B) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset fun w hw => by by_contra h'; exact hw (h w h')).1 hi

variable {C₀ δ A L : ℝ}

theorem polU_integrableOn {S : Set ℂ} (hS : Bornology.IsBounded S) (p : ℂ) : IntegrableOn (polU p) S :=
  (integrableOn_inv hS p).mono' (measurable_polU p).aestronglyMeasurable
    (Eventually.of_forall fun w => (norm_polU p w).le)

/-- The field of a piece is integrable on its rectangle. -/
theorem piece_integrableOn (D : Piece C₀ δ A L) : IntegrableOn D.E (recC (-A) A 0 L) := by
  obtain ⟨M, hM⟩ := D.field_bound
  have hb := isBounded_recC (-A) A 0 L
  have hs : IntegrableOn (fun w => ∑ p ∈ D.P, polU p w) (recC (-A) A 0 L) :=
    integrable_finsetSum _ fun p _ => polU_integrableOn hb p
  have hr : IntegrableOn (fun w => D.E w + ∑ p ∈ D.P, polU p w) (recC (-A) A 0 L) := by
    refine Measure.integrableOn_of_bounded (M := M) hb.measure_lt_top.ne
      (D.measurable_E.add (Finset.measurable_sum _ fun p _ => measurable_polU p)).aestronglyMeasurable ?_
    have h0 : ∀ᵐ w : ℂ, w ∉ (D.P : Set ℂ) := by
      exact D.P.finite_toSet.countable.ae_notMem _
    filter_upwards [ae_restrict_mem (measurableSet_recC _ _ _ _), ae_restrict_of_ae h0] with w h1 h2
    exact hM w h1 h2
  refine (hr.sub hs).congr (Eventually.of_forall fun w => ?_)
  simp

/-- A smooth step in each of the four directions: `1` on the rectangle without a margin of width `1/2`. -/
def stepBox (A L : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition (4 * (w.re + A) - 1) * Real.smoothTransition (4 * (A - w.re) - 1) *
    (Real.smoothTransition (4 * w.im - 1) * Real.smoothTransition (4 * (L - w.im) - 1))

theorem stepBox_contDiff (A L : ℝ) : ContDiff ℝ 1 (stepBox A L) := by
  have h (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun w => Real.smoothTransition (f w) :=
    (Real.smoothTransition.contDiff (n := 1)).comp hf
  have hre : ContDiff ℝ 1 fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 fun w : ℂ => w.im := Complex.imCLM.contDiff
  unfold stepBox
  exact ((h _ (by fun_prop)).mul (h _ (by fun_prop))).mul ((h _ (by fun_prop)).mul (h _ (by fun_prop)))

theorem stepBox_eq_one {A L : ℝ} {w : ℂ} (h : w ∈ boxC (-A + 1 / 2) (A - 1 / 2) (1 / 2) (L - 1 / 2)) :
    stepBox A L w = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold stepBox
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem stepBox_tsupport (A L : ℝ) : tsupport (stepBox A L) ⊆ recC (-A + 1 / 4) (A - 1 / 4) (1 / 4) (L - 1 / 4) := by
  have hc : IsClosed (recC (-A + 1 / 4) (A - 1 / 4) (1 / 4) (L - 1 / 4)) :=
    (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter <|
    (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)
  refine closure_minimal (fun w hw => ?_) hc
  have h : stepBox A L w ≠ 0 := hw
  unfold stepBox at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h' <;> push Not at h' <;> apply h
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 * (w.re + A) - 1 ≤ 0 by linarith)]; ring
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 * (A - w.re) - 1 ≤ 0 by linarith)]; ring
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 * w.im - 1 ≤ 0 by linarith)]; ring
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 * (L - w.im) - 1 ≤ 0 by linarith)]; ring

/-- **The field of a piece with a cut-off.** -/
theorem piece_wk (D : Piece C₀ δ A L) {χ : ℂ → ℝ} (hχ : Lb χ)
    (hs : ∀ w, χ w ≠ 0 → w ∈ recC (-A + 1) (A - 1) 1 (L - 1)) :
    Integrable (fun w => χ w • D.E w) ∧ Integrable (fun w => ⟪D.E w, gradient χ w⟫_ℝ) ∧
    Wk (fun w => χ w • D.E w) D.P (fun p => 2 * π * χ p) (fun w => 2 * π * χ w + ⟪D.E w, gradient χ w⟫_ℝ) := by
  obtain ⟨μ, hμ1, hμs, hone⟩ : ∃ μ : ℂ → ℝ, ContDiff ℝ 1 μ ∧ tsupport μ ⊆ boxC (-A) A 0 L ∧
      ∀ w, w ∈ recC (-A + 1) (A - 1) 1 (L - 1) → μ =ᶠ[𝓝 w] fun _ => 1 := by
    refine ⟨stepBox A L, stepBox_contDiff A L, (stepBox_tsupport A L).trans fun w ⟨h1, h2, h3, h4⟩ =>
      ⟨by linarith, by linarith, by linarith, by linarith⟩, fun w hw => ?_⟩
    filter_upwards [(isOpen_boxC (-A + 1 / 2) (A - 1 / 2) (1 / 2) (L - 1 / 2)).mem_nhds
      ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩] with v hv
    exact stepBox_eq_one hv
  obtain ⟨B, hB⟩ : ∃ B, B = recC (-A) A 0 L := ⟨_, rfl⟩
  have hBb : Bornology.IsBounded B := by rw [hB]; exact isBounded_recC _ _ _ _
  have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_recC _ _ _ _
  have hbB : boxC (-A) A 0 L ⊆ B := by rw [hB]; exact boxC_subset_recC _ _ _ _
  have hμoff : ∀ w, w ∉ B → μ w = 0 := fun w hw => by
    by_contra h
    exact hw (hbB (hμs (subset_tsupport _ h)))
  have hμoff' : ∀ w, w ∉ B → gradient μ w = 0 := fun w hw => by
    have : w ∉ tsupport μ := fun h => hw (hbB (hμs h))
    exact gradient_eq_zero_of (notMem_tsupport_iff_eventuallyEq.1 this)
  have iE : IntegrableOn D.E B := by rw [hB]; exact piece_integrableOn D
  have hcl : IsCompact (closure B) := hBb.isCompact_closure
  obtain ⟨M1, hM1⟩ := hcl.exists_bound_of_continuousOn hμ1.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := hcl.exists_bound_of_continuousOn (continuous_gradientC hμ1).continuousOn
  have on (f : ℂ → ℝ) (h : ∀ w, w ∉ B → f w = 0) (hi : IntegrableOn f B) : Integrable f := integrable_off h hi
  have iμE : Integrable fun w => μ w • D.E w := by
    have : IntegrableOn (fun w => μ w • D.E w) B := by
      refine (iE.norm.const_mul M1).mono' (hμ1.continuous.aestronglyMeasurable.smul
        D.measurable_E.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hBm] with w hw
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM1 w (subset_closure hw)) (norm_nonneg _)
    exact integrable_off (fun w hw => by simp only [hμoff w hw, zero_smul]) this
  have iρ : Integrable fun w => 2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ := by
    refine Integrable.add ?_ ?_
    · exact ((on μ hμoff (hμ1.continuous.continuousOn.integrableOn_compact hcl |>.mono_set subset_closure))).const_mul _
    · refine on _ (fun w hw => by rw [hμoff' w hw, inner_zero_right]) ?_
      refine (iE.norm.mul_const M2).mono' (D.measurable_E.inner (measurable_gradient μ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBm] with w hw
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM2 w (subset_closure hw)) (norm_nonneg _))
  have hW : Wk (fun w => μ w • D.E w) D.P (fun p => 2 * π * μ p) (fun w => 2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ) := by
    refine wk_of_C1 iμE iρ fun φ hφ => ?_
    have h1 := D.weak (fun w => μ w * φ w) (hμ1.mul hφ) (((tsupport_mul_subset_left (f := μ) (g := φ))).trans hμs)
    have hdφ (w : ℂ) : DifferentiableAt ℝ φ w := hφ.differentiable one_ne_zero w
    have hdμ (w : ℂ) : DifferentiableAt ℝ μ w := hμ1.differentiable one_ne_zero w
    obtain ⟨M3, hM3⟩ := hcl.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨M4, hM4⟩ := hcl.exists_bound_of_continuousOn (continuous_gradientC hφ).continuousOn
    have j1 : Integrable fun w => ⟪μ w • D.E w, gradient φ w⟫_ℝ := by
      refine on _ (fun w hw => by rw [hμoff w hw, zero_smul, inner_zero_left]) ?_
      refine (iμE.integrableOn.norm.mul_const M4).mono'
        (iμE.integrableOn.aestronglyMeasurable.inner (measurable_gradient φ).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hBm] with w hw
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM4 w (subset_closure hw)) (norm_nonneg _))
    have j2 : Integrable fun w => (2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ) * φ w := by
      refine on _ (fun w hw => by rw [hμoff w hw, hμoff' w hw, inner_zero_right]; ring) ?_
      refine (iρ.integrableOn.norm.mul_const M3).mono'
        (iρ.integrableOn.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hBm] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM3 w (subset_closure hw)) (norm_nonneg _)
    have j3 : Integrable fun w => μ w * φ w :=
      on _ (fun w hw => by rw [hμoff w hw, zero_mul])
        ((hμ1.continuous.mul hφ.continuous).continuousOn.integrableOn_compact hcl |>.mono_set subset_closure)
    have e1 : ∀ w, ⟪D.E w, gradient (fun w => μ w * φ w) w⟫_ℝ =
        ⟪μ w • D.E w, gradient φ w⟫_ℝ + ((2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ) * φ w - 2 * π * (μ w * φ w)) := by
      intro w
      rw [gradient_mul' (hdμ w) (hdφ w), inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left]
      ring
    simp only [e1] at h1
    have j4 : Integrable fun w => 2 * π * (μ w * φ w) := j3.const_mul _
    have j5 : Integrable fun w => (2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ) * φ w - 2 * π * (μ w * φ w) := j2.sub j4
    rw [integral_add j1 j5, integral_sub j2 j4, integral_const_mul] at h1
    have e3 : ∑ p ∈ D.P, 2 * π * μ p * φ p = 2 * π * ∑ p ∈ D.P, μ p * φ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [e3]; linarith
  have hcR : IsClosed (recC (-A + 1) (A - 1) 1 (L - 1)) :=
    (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter <|
    (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)
  have hgr : ∀ w, w ∉ recC (-A + 1) (A - 1) 1 (L - 1) → gradient χ w = 0 := fun w hw => by
    refine gradient_eq_zero_of (c := 0) ?_
    filter_upwards [hcR.isOpen_compl.mem_nhds hw] with v hv
    by_contra h; exact hv (hs v h)
  have hC := hW.cut iμE iρ hχ
  have e1 : (fun w => χ w • μ w • D.E w) = fun w => χ w • D.E w := by
    funext w
    by_cases h : χ w = 0
    · simp [h]
    · rw [(hone w (hs w h)).eq_of_nhds, one_smul]
  have e2 : ∀ w, ⟪μ w • D.E w, gradient χ w⟫_ℝ = ⟪D.E w, gradient χ w⟫_ℝ := fun w => by
    by_cases h : w ∈ recC (-A + 1) (A - 1) 1 (L - 1)
    · rw [(hone w h).eq_of_nhds, one_smul]
    · rw [hgr w h, inner_zero_right, inner_zero_right]
  have e3 : (fun w => χ w * (2 * π * μ w + ⟪D.E w, gradient μ w⟫_ℝ) + ⟪μ w • D.E w, gradient χ w⟫_ℝ) =
      fun w => 2 * π * χ w + ⟪D.E w, gradient χ w⟫_ℝ := by
    funext w
    rw [e2]
    by_cases h : χ w = 0
    · simp [h]
    · rw [(hone w (hs w h)).eq_of_nhds, gradient_eq_zero_of (hone w (hs w h)), inner_zero_right]; ring
  have e4 : ∀ p, 2 * π * μ p * χ p = 2 * π * χ p := fun p => by
    by_cases h : χ p = 0
    · simp [h]
    · rw [(hone p (hs p h)).eq_of_nhds, mul_one]
  have i1 : Integrable fun w => χ w • μ w • D.E w := by
    obtain ⟨K, h1, h2⟩ := hχ
    exact iμE.bdd_smul (C := K) h1.continuous.aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact h2 w)
  have i2 := hχ.integrable_inner iμE
  rw [e1] at i1 hC
  rw [e3] at hC
  simp only [e2] at i2
  simp only [e4] at hC
  exact ⟨i1, i2, hC⟩

end Paper3.SqrtLimit.X.GlueAux
