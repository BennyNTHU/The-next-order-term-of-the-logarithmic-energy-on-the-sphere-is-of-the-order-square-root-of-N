import SqrtLimit.StatementsPlane

/-!
# The kernel estimate for the orientation field

The axioms `weak1`, `weakτ` of `OField` concern test functions supported in one
disk of radius `1` (or `τ`). Here they are extended to arbitrary `C¹` test functions with compact support, by a
*continuous* partition of unity at scale `τ`. For Nodes P and G the statements to use are

* `kernel_one`, `kernel_one_vec` : scale `1`, everywhere;
* `H_term_le` : the term with `H`, by Cauchy–Schwarz and `sq_H`;
* `kernel_scale` : the abstract form behind all of them;
* `integral_ballMass_le` : `∫_S e(B_r(x)) dx ≤ π r² e(T)`.

The bounds are uniform: `|V| ≤ M₀`, `‖∇V‖ ≤ M₁`, and `T` is any set that contains `ball y (5τ)` for all `y` with
`V y ≠ 0`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.P

/-! ## Elementary facts -/

lemma norm_dirV (i : Fin 2) : ‖dirV i‖ = 1 := by
  unfold dirV; split <;> simp

lemma norm_pd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 2) (f : ℂ → E) (z : ℂ) :
    ‖pd i f z‖ ≤ ‖fderiv ℝ f z‖ := by
  simpa [pd, norm_dirV] using (fderiv ℝ f z).le_opNorm (dirV i)

lemma continuous_pd {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma pd_eq_zero {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) (i : Fin 2) : pd i f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  simp [pd, this]

/-- The coefficients of the defect. -/
def ww (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (i j : Fin 2) (z : ℂ) : ℂ :=
  (if j = i then W z else 0) - H i j z

lemma defect_eq (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (i : Fin 2) (φ : ℂ → ℝ) :
    defect W H i φ = ∫ z, ∑ j, ((pd j φ z : ℝ) : ℂ) * ww W H i j z := by
  unfold defect ww
  congr 1; ext z
  fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

lemma measurable_ww {W : ℂ → ℂ} {H : Fin 2 → Fin 2 → ℂ → ℂ} (hW : Measurable W) (hH : ∀ i j, Measurable (H i j))
    (i j : Fin 2) : Measurable (ww W H i j) := by
  unfold ww
  split
  · exact hW.sub (hH i j)
  · exact measurable_const.sub (hH i j)

lemma norm_ww_le {W : ℂ → ℂ} {H : Fin 2 → Fin 2 → ℂ → ℂ} {Λ : ℝ} (hW : ∀ z, ‖W z‖ ≤ Λ) (hH : ∀ i j z, ‖H i j z‖ ≤ Λ)
    (i j : Fin 2) (z : ℂ) : ‖ww W H i j z‖ ≤ 2 * Λ := by
  have h0 : 0 ≤ Λ := (norm_nonneg _).trans (hW z)
  unfold ww
  refine (norm_sub_le _ _).trans ?_
  have : ‖(if j = i then W z else 0)‖ ≤ Λ := by split <;> simp [hW, h0]
  linarith [hH i j z]

/-! ## The mass of disks -/

lemma measurable_ballMass (e : Measure ℂ) [IsFiniteMeasure e] (r : ℝ) : Measurable fun x => e (ball x r) := by
  have hs : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  exact measurable_measure_prodMk_left hs

lemma measurable_ballMass_real (e : Measure ℂ) [IsFiniteMeasure e] (r : ℝ) :
    Measurable fun x => e.real (ball x r) := (measurable_ballMass e r).ennreal_toReal

lemma lintegral_ballMass_le (e : Measure ℂ) [IsFiniteMeasure e] {r : ℝ} (hr : 0 ≤ r) {S T : Set ℂ}
    (hST : ∀ x ∈ S, ball x r ⊆ T) :
    ∫⁻ x in S, e (ball x r) ≤ ENNReal.ofReal (π * r ^ 2) * e T := by
  have hs : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h1 : ∫⁻ x in S, e (ball x r) = ((volume.restrict S).prod e) {p : ℂ × ℂ | dist p.2 p.1 < r} := by
    rw [Measure.prod_apply hs]; rfl
  rw [h1, Measure.prod_apply_symm hs]
  set U : Set ℂ := thickening r S
  have hUT : U ⊆ T := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
    exact hST x hx hxy
  calc ∫⁻ y, (volume.restrict S) ((fun x => (x, y)) ⁻¹' {p : ℂ × ℂ | dist p.2 p.1 < r}) ∂e
      ≤ ∫⁻ y, U.indicator (fun _ => ENNReal.ofReal (π * r ^ 2)) y ∂e := by
        refine lintegral_mono fun y => ?_
        have hpre : (fun x => (x, y)) ⁻¹' {p : ℂ × ℂ | dist p.2 p.1 < r} = ball y r := by
          ext x; simp [dist_comm]
        rw [hpre, Measure.restrict_apply measurableSet_ball]
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy]
          refine (measure_mono inter_subset_left).trans ?_
          rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul pi_nonneg, ENNReal.ofReal_pow hr]
          gcongr
          rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
        · rw [indicator_of_notMem hy]
          have : ball y r ∩ S = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            rintro x ⟨hx, hxS⟩
            exact hy (mem_thickening_iff.2 ⟨x, hxS, by rwa [dist_comm]⟩)
          simp [this]
    _ = ENNReal.ofReal (π * r ^ 2) * e U := by
        rw [lintegral_indicator isOpen_thickening.measurableSet, setLIntegral_const]
    _ ≤ _ := by gcongr

/-- The disk masses are integrable on every set of finite area. -/
lemma integrableOn_ballMass (e : Measure ℂ) [IsFiniteMeasure e] (r : ℝ) {S : Set ℂ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun x => e.real (ball x r)) S := by
  refine Measure.integrableOn_of_bounded (M := e.real univ) hS (measurable_ballMass_real e r).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- **Tonelli for disk masses:** `∫_S e(B_r(x)) dx ≤ π r² e(T)` if `T ⊇ B_r(x)` for all `x ∈ S`. -/
theorem integral_ballMass_le (e : Measure ℂ) [IsFiniteMeasure e] {r : ℝ} (hr : 0 ≤ r) {S T : Set ℂ}
    (hST : ∀ x ∈ S, ball x r ⊆ T) :
    ∫ x in S, e.real (ball x r) ≤ π * r ^ 2 * e.real T := by
  unfold Measure.real
  rw [integral_toReal (measurable_ballMass e r).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _),
    ← ENNReal.toReal_ofReal (show 0 ≤ π * r ^ 2 by positivity), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (lintegral_ballMass_le e hr hST)

/-! ## The partition of unity -/

/-- A `C¹` function with compact support is bounded together with its gradient. -/
lemma exists_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |f z| ≤ M) ∧ ∀ z, ‖fderiv ℝ f z‖ ≤ M := by
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨b, hb⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact ⟨max a b, (norm_nonneg _).trans ((ha 0).trans (le_max_left _ _)), fun z => (ha z).trans (le_max_left _ _),
    fun z => (hb z).trans (le_max_right _ _)⟩

/-- The derivatives of a compactly supported `C¹` function have integral `0`. -/
lemma integral_pd_eq_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 2) :
    ∫ z, pd i f z = 0 := by
  have h1 : Integrable (fun z => pd i f z) :=
    (continuous_pd hf i).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun z hz => pd_eq_zero hz i)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ : ℂ => (1 : ℝ)) (g := f)
    (v := dirV i) (by simp) (by simpa [pd] using h1)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc) (fun _ _ => differentiableAt_const _)
    (fun z _ => (hf.differentiable one_ne_zero) z)
  simpa [pd] using this

lemma exists_zeta : ∃ ζ : ℂ → ℝ, ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ (∀ z, ζ z ≠ 0 → ‖z‖ < 1 / 2) ∧
    ∫ z, ζ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, fun z hz => ?_, b.integral_normed⟩
  have : z ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq, mem_ball, dist_zero_right] at this
  exact this

lemma fderiv_comp_scale {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) (x y : ℂ) :
    HasFDerivAt (fun y => f (a • (y - x))) (a • fderiv ℝ f (a • (y - x))) y := by
  have h1 : HasFDerivAt (fun y : ℂ => a • (y - x)) (a • ContinuousLinearMap.id ℝ ℂ) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul a
  have h2 := ((hf.differentiable one_ne_zero) (a • (y - x))).hasFDerivAt.comp y h1
  have h3 : (fderiv ℝ f (a • (y - x))).comp (a • ContinuousLinearMap.id ℝ ℂ) = a • fderiv ℝ f (a • (y - x)) := by
    ext v; simp
  rw [h3] at h2
  exact h2

lemma integral_comp_scale (f : ℂ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℂ) :
    ∫ x, f (τ⁻¹ • (y - x)) = τ ^ 2 * ∫ x, f x := by
  rw [integral_sub_left_eq_self (fun x => f (τ⁻¹ • x)) volume y, Measure.integral_comp_inv_smul]
  simp [abs_of_pos hτ]

/-- **The kernel estimate, abstract form.** Let the defect of `(W, H)`, tested with a `C¹` function supported in a disk
`ball x τ` that meets `{V ≠ 0}`, be at most `A · Lip · e(ball x 4τ)`. Then the defect tested with the compactly
supported `C¹` function `V` itself is at most `C A (M₀/τ + M₁) e(T)`, where `|V| ≤ M₀`, `‖∇V‖ ≤ M₁` and `T` contains
the disks of radius `5τ` about the points with `V ≠ 0`. -/
theorem kernel_scale : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : ℝ) (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (e : Measure ℂ)
    [IsFiniteMeasure e], Measurable W → (∀ i j, Measurable (H i j)) → (∀ z, ‖W z‖ ≤ Λ) → (∀ i j z, ‖H i j z‖ ≤ Λ) →
    ∀ (i : Fin 2) (A τ : ℝ), 0 ≤ A → 0 < τ → ∀ V : ℂ → ℝ, ContDiff ℝ 1 V → HasCompactSupport V →
    ∀ (M₀ M₁ : ℝ), (∀ z, |V z| ≤ M₀) → (∀ z, ‖fderiv ℝ V z‖ ≤ M₁) →
    ∀ T : Set ℂ, (∀ y, V y ≠ 0 → ball y (5 * τ) ⊆ T) →
    (∀ x, (∃ y ∈ ball x τ, V y ≠ 0) → ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball x τ →
      ∀ ℓ : ℝ, (∀ z, ‖fderiv ℝ φ z‖ ≤ ℓ) → ‖defect W H i φ‖ ≤ A * ℓ * e.real (ball x (4 * τ))) →
    ‖defect W H i V‖ ≤ C * A * (M₀ / τ + M₁) * e.real T := by
  obtain ⟨ζ, hζ, hζc, hζs, hζ1⟩ := exists_zeta
  obtain ⟨Z, hZ, hZ0, hZ1⟩ := exists_bound hζ hζc
  refine ⟨max 1 (Z * (π * 4 ^ 2)), le_max_left _ _, ?_⟩
  intro Λ W H e _ hWm hHm hWb hHb i A τ hA hτ V hV hVc M₀ M₁ hM₀ hM₁ T hT hw
  have hM₀' : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁' : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hWb 0)
  -- the pieces of `V`
  set φ : ℂ → ℂ → ℝ := fun x y => ζ (τ⁻¹ • (y - x)) * V y with hφ
  have hφd : ∀ x y, HasFDerivAt (φ x)
      (ζ (τ⁻¹ • (y - x)) • fderiv ℝ V y + V y • (τ⁻¹ • fderiv ℝ ζ (τ⁻¹ • (y - x)))) y := fun x y =>
    (fderiv_comp_scale hζ τ⁻¹ x y).mul ((hV.differentiable one_ne_zero) y).hasFDerivAt
  have hφpd : ∀ x y j, pd j (φ x) y =
      ζ (τ⁻¹ • (y - x)) * pd j V y + V y * (τ⁻¹ * pd j ζ (τ⁻¹ • (y - x))) := by
    intro x y j; simp [pd, (hφd x y).fderiv]
  have hφC : ∀ x, ContDiff ℝ 1 (φ x) := fun x =>
    ContDiff.mul (hζ.comp (g := ζ) (f := fun y : ℂ => τ⁻¹ • (y - x)) (by fun_prop)) hV
  have hnear : ∀ x y, ζ (τ⁻¹ • (y - x)) ≠ 0 → dist y x < τ / 2 := by
    intro x y h
    have := hζs _ h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_lt_iff₀ hτ] at this
    rw [dist_eq_norm]; linarith
  have hφs : ∀ x, tsupport (φ x) ⊆ closedBall x (τ / 2) := by
    intro x
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have : ζ (τ⁻¹ • (y - x)) ≠ 0 := left_ne_zero_of_mul hy
    exact (hnear x y this).le
  have hφL : ∀ x y, ‖fderiv ℝ (φ x) y‖ ≤ Z * (M₀ / τ + M₁) := by
    intro x y
    rw [(hφd x y).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |ζ (τ⁻¹ • (y - x))| * ‖fderiv ℝ V y‖ ≤ Z * M₁ :=
      mul_le_mul (hZ0 _) (hM₁ _) (norm_nonneg _) hZ
    have h2 : |V y| * (τ⁻¹ * ‖fderiv ℝ ζ (τ⁻¹ • (y - x))‖) ≤ M₀ * (τ⁻¹ * Z) := by
      gcongr
      · exact hM₀ y
      · exact hZ1 _
    calc _ ≤ Z * M₁ + M₀ * (τ⁻¹ * Z) := add_le_add h1 h2
      _ = _ := by ring
  set N : Set ℂ := thickening τ (Function.support V) with hN
  -- pointwise bound of the pieces
  have hpiece : ∀ x, ‖defect W H i (φ x)‖ ≤
      N.indicator (fun x => A * (Z * (M₀ / τ + M₁)) * e.real (ball x (4 * τ))) x := by
    intro x
    by_cases hx : x ∈ N
    · rw [indicator_of_mem hx]
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
      exact hw x ⟨y, by rwa [mem_ball, dist_comm], hy⟩ (φ x) (hφC x)
        ((hφs x).trans (closedBall_subset_ball (by linarith))) _ (hφL x)
    · rw [indicator_of_notMem hx]
      have h0 : φ x = 0 := by
        ext y
        by_contra h
        exact hx (mem_thickening_iff.2 ⟨y, right_ne_zero_of_mul h, by
          rw [dist_comm]; linarith [hnear x y (left_ne_zero_of_mul h)]⟩)
      simp [h0, defect_eq, pd]
  -- Fubini
  set F : ℂ → ℂ → ℂ := fun x y => ∑ j, ((pd j (φ x) y : ℝ) : ℂ) * ww W H i j y with hF
  obtain ⟨ϱ, hϱ⟩ := hVc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hK : MeasurableSet (closedBall (0 : ℂ) (ϱ + τ) ×ˢ closedBall (0 : ℂ) ϱ) :=
      measurableSet_closedBall.prod measurableSet_closedBall
    refine Integrable.mono' (g := (closedBall (0 : ℂ) (ϱ + τ) ×ˢ closedBall (0 : ℂ) ϱ).indicator
      fun _ => ∑ _j : Fin 2, Z * (M₀ / τ + M₁) * (2 * Λ)) ?_ ?_ (ae_of_all _ ?_)
    · refine (integrable_indicator_iff hK).2 (integrableOn_const ?_)
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def, hφpd]
      refine Finset.measurable_sum _ fun j _ => ?_
      refine Measurable.mul ?_ ((measurable_ww hWm hHm i j).comp measurable_snd)
      refine Complex.measurable_ofReal.comp (Continuous.measurable ?_)
      have := hζ.continuous
      have := continuous_pd hζ j
      have := continuous_pd hV j
      have := hV.continuous
      fun_prop
    · rintro ⟨x, y⟩
      by_cases h : (x, y) ∈ closedBall (0 : ℂ) (ϱ + τ) ×ˢ closedBall (0 : ℂ) ϱ
      · rw [indicator_of_mem h]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((norm_pd_le j _ _).trans (hφL x y)) (norm_ww_le hWb hHb i j y) (norm_nonneg _)
          (by positivity)
      · rw [indicator_of_notMem h]
        have h0 : ∀ j, pd j (φ x) y = 0 := by
          intro j
          by_contra hne
          have hy : y ∈ tsupport V := by
            by_contra hy
            exact hne (by rw [hφpd, pd_eq_zero hy, image_eq_zero_of_notMem_tsupport hy]; ring)
          have hxy : y ∈ closedBall x (τ / 2) := by
            by_contra hxy
            exact hne (pd_eq_zero (fun h => hxy (hφs x h)) j)
          have h2 := hϱ hy
          refine h ⟨?_, h2⟩
          simp only [mem_closedBall, dist_zero_right] at h2 hxy ⊢
          calc ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
                have := norm_sub_le y (y - x); simpa using this
            _ ≤ ϱ + τ := by rw [← dist_eq_norm]; linarith
        simp [hF, h0]
  have hfub : ∫ x, defect W H i (φ x) = ((τ ^ 2 : ℝ) : ℂ) * defect W H i V := by
    simp only [defect_eq]
    rw [integral_integral_swap hFint, ← integral_const_mul]
    congr 1; ext y
    have hcz : Continuous fun x => τ⁻¹ • (y - x) := by fun_prop
    have hcs : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g →
        Integrable fun x => g (τ⁻¹ • (y - x)) := by
      intro g hg hgc
      have h1 : Integrable fun x => g (τ⁻¹ • x) := (hg.integrable_of_hasCompactSupport hgc).comp_smul (by positivity)
      exact h1.comp_sub_left y
    have hI1 := hcs ζ hζ.continuous hζc
    have hI2 : ∀ j, Integrable fun x => pd j ζ (τ⁻¹ • (y - x)) := fun j =>
      hcs _ (continuous_pd hζ j) (HasCompactSupport.intro hζc fun z hz => pd_eq_zero hz j)
    have hsum : ∀ j, ∫ x, pd j (φ x) y = τ ^ 2 * pd j V y := by
      intro j
      simp only [hφpd]
      rw [integral_add (hI1.mul_const _) (((hI2 j).const_mul _).const_mul _), integral_mul_const,
        integral_const_mul, integral_const_mul, integral_comp_scale ζ hτ, integral_comp_scale (pd j ζ) hτ, hζ1,
        integral_pd_eq_zero hζ hζc]
      ring
    have hI3 : ∀ j, Integrable fun x => pd j (φ x) y := by
      intro j
      simp only [hφpd]
      exact (hI1.mul_const _).add (((hI2 j).const_mul _).const_mul _)
    rw [integral_finsetSum _ fun j _ => ((hI3 j).ofReal.mul_const _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_complex_ofReal, hsum]
    push_cast; ring
  -- conclusion
  have hNo : MeasurableSet N := isOpen_thickening.measurableSet
  have hNfin : volume N ≠ ⊤ :=
    ((hVc.isCompact.isBounded.subset subset_closure).thickening (δ := τ)).measure_lt_top.ne
  have hNT : ∀ x ∈ N, ball x (4 * τ) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    exact (ball_subset_ball' (by linarith)).trans (hT y hy)
  have hmain : τ ^ 2 * ‖defect W H i V‖ ≤ A * (Z * (M₀ / τ + M₁)) * (π * (4 * τ) ^ 2 * e.real T) := by
    calc τ ^ 2 * ‖defect W H i V‖ = ‖∫ x, defect W H i (φ x)‖ := by
          rw [hfub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ x, N.indicator (fun x => A * (Z * (M₀ / τ + M₁)) * e.real (ball x (4 * τ))) x := by
          refine norm_integral_le_of_norm_le ?_ (ae_of_all _ hpiece)
          exact (integrable_indicator_iff hNo).2 ((integrableOn_ballMass e _ hNfin).const_mul _)
      _ = A * (Z * (M₀ / τ + M₁)) * ∫ x in N, e.real (ball x (4 * τ)) := by
          rw [integral_indicator hNo, integral_const_mul]
      _ ≤ _ := by
          gcongr
          exact integral_ballMass_le e (by positivity) hNT
  have h3 : ‖defect W H i V‖ ≤ (Z * (π * 4 ^ 2)) * A * (M₀ / τ + M₁) * e.real T := by
    have : 0 < τ ^ 2 := by positivity
    refine le_of_mul_le_mul_left (hmain.trans (le_of_eq ?_)) this
    ring
  refine h3.trans ?_
  gcongr
  exact le_max_right _ _

/-! ## The estimate for an `OField` -/

/-- The absolute constant of the kernel estimates. -/
def Cker : ℝ := kernel_scale.choose

lemma one_le_Cker : 1 ≤ Cker := kernel_scale.choose_spec.1

lemma Cker_nonneg : 0 ≤ Cker := zero_le_one.trans one_le_Cker

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {R : ℝ}

/-- **The kernel estimate at scale `1`** (P1): for a compactly supported `C¹` function `V` with `|V| ≤ M₀`,
`‖∇V‖ ≤ M₁`, `|∫ (W ∂_i V − Σ_j H_ij ∂_j V)| ≤ C Λ (M₀ + M₁) e(T)`, if `T ⊆ ball 0 R` contains `ball y 5` for all `y`
with `V y ≠ 0`. -/
theorem kernel_one (O : OField Λ κ₀ R) (hΛ : 0 ≤ Λ) (i : Fin 2) {V : ℂ → ℝ} (hV : ContDiff ℝ 1 V)
    (hVc : HasCompactSupport V) {M₀ M₁ : ℝ} (hM₀ : ∀ z, |V z| ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁) {T : Set ℂ}
    (hT : ∀ y, V y ≠ 0 → ball y 5 ⊆ T) (hTR : T ⊆ ball 0 R) :
    ‖defect O.W O.H i V‖ ≤ Cker * Λ * (M₀ + M₁) * O.e.real T := by
  haveI := O.finite_e
  have := kernel_scale.choose_spec.2 Λ O.W O.H O.e O.measurable_W O.measurable_H O.norm_W O.norm_H i Λ 1 hΛ one_pos
    V hV hVc M₀ M₁ hM₀ hM₁ T (by simpa using hT) ?_
  · rw [div_one] at this
    exact this
  · rintro x ⟨y, hy, hVy⟩ φ hφ hφs ℓ hℓ
    rw [mem_ball] at hy
    have hs : ball x 4 ⊆ ball 0 R :=
      ((ball_subset_ball' (by rw [dist_comm]; linarith)).trans (hT y hVy)).trans hTR
    simpa using O.weak1 x hs φ hφ hφs ℓ hℓ i

/-! ## Vector form -/

lemma integrable_pd_mul {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {g : ℂ → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M) (j : Fin 2) : Integrable fun z => ((pd j f z : ℝ) : ℂ) * g z := by
  have h1 : Integrable (fun z => pd j f z) :=
    (continuous_pd hf j).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun z hz => pd_eq_zero hz j)
  exact h1.ofReal.mul_bdd (c := M) hg.aestronglyMeasurable (ae_of_all _ hM)

/-- For a vector field `V = (V 0, V 1)`: `∫ W div V − ∫ Σ_ij H_ij ∂_j V_i = Σ_i defect_i(V_i)`. -/
theorem integral_div_sub_eq (O : OField Λ κ₀ R) {V : Fin 2 → ℂ → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hVc : ∀ i, HasCompactSupport (V i)) :
    (∫ z, ((∑ i, pd i (V i) z : ℝ) : ℂ) * O.W z) - ∫ z, ∑ i, ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z
      = ∑ i, defect O.W O.H i (V i) := by
  have h1 := fun i j => integrable_pd_mul (hV i) (hVc i) O.measurable_W O.norm_W j
  have h2 := fun i k l j => integrable_pd_mul (hV i) (hVc i) (O.measurable_H k l) (O.norm_H k l) j
  unfold defect
  have h3 := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin 2))
    (f := fun i z => ((pd i (V i) z : ℝ) : ℂ) * O.W z - ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z)
    fun i _ => (h1 i i).sub (integrable_finsetSum _ fun j _ => h2 i i j j)
  rw [← h3, ← integral_sub]
  · congr 1; ext z
    rw [Finset.sum_sub_distrib]; push_cast; rw [Finset.sum_mul]
  · refine (integrable_finsetSum Finset.univ fun i _ => h1 i i).congr (ae_of_all _ fun z => ?_)
    push_cast; rw [Finset.sum_mul]
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i i j j

/-- `kernel_one` for a vector test function. -/
theorem kernel_one_vec (O : OField Λ κ₀ R) (hΛ : 0 ≤ Λ) {V : Fin 2 → ℂ → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hVc : ∀ i, HasCompactSupport (V i)) {M₀ M₁ : ℝ} (hM₀ : ∀ i z, |V i z| ≤ M₀)
    (hM₁ : ∀ i z, ‖fderiv ℝ (V i) z‖ ≤ M₁) {T : Set ℂ} (hT : ∀ i y, V i y ≠ 0 → ball y 5 ⊆ T) (hTR : T ⊆ ball 0 R) :
    ‖(∫ z, ((∑ i, pd i (V i) z : ℝ) : ℂ) * O.W z) - ∫ z, ∑ i, ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z‖
      ≤ 2 * Cker * Λ * (M₀ + M₁) * O.e.real T := by
  rw [integral_div_sub_eq O hV hVc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    kernel_one O hΛ i (hV i) (hVc i) (hM₀ i) (hM₁ i) (hT i) hTR).trans (le_of_eq ?_))
  simp; ring

/-- Cauchy–Schwarz for real integrals. -/
lemma integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two (ae_of_all _ hf0)
    (ae_of_all _ hg0) (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow] using this

/-- **The term with `H`**: `|∫ Σ_ij H_ij ∂_j V_i| ≤ 2 (∫ Σ_i ‖∇V_i‖²)^{1/2} (Λ e(T))^{1/2}`, if `T ⊆ ball 0 R` is
measurable and contains the supports of the gradients `∇V_i`. -/
theorem H_term_le (O : OField Λ κ₀ R) {V : Fin 2 → ℂ → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hVc : ∀ i, HasCompactSupport (V i)) {T : Set ℂ} (hTm : MeasurableSet T)
    (hT : ∀ i y, fderiv ℝ (V i) y ≠ 0 → y ∈ T) (hTR : T ⊆ ball 0 R) :
    ‖∫ z, ∑ i, ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z‖
      ≤ 2 * √(∫ z, ∑ i, ‖fderiv ℝ (V i) z‖ ^ 2) * √(Λ * O.e.real T) := by
  have hTfin : volume T ≠ ⊤ := ((measure_mono hTR).trans_lt measure_ball_lt_top).ne
  set g : ℂ → ℝ := fun z => √(∑ i, ‖fderiv ℝ (V i) z‖ ^ 2) with hg
  set h : ℂ → ℝ := T.indicator fun z => √(∑ i, ∑ j, ‖O.H i j z‖ ^ 2) with hh
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (O.norm_W 0)
  have hg0 : ∀ z, 0 ≤ g z := fun z => Real.sqrt_nonneg _
  have hh0 : ∀ z, 0 ≤ h z := fun z => indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) z
  have hgc : Continuous g := by
    have := fun i => (hV i).continuous_fderiv one_ne_zero
    fun_prop
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro ((hVc 0).isCompact.union (hVc 1).isCompact) fun z hz => ?_
    rw [mem_union, not_or] at hz
    have h0 : fderiv ℝ (V 0) z = 0 := by
      by_contra h; exact hz.1 (support_fderiv_subset ℝ h)
    have h1 : fderiv ℝ (V 1) z = 0 := by
      by_contra h; exact hz.2 (support_fderiv_subset ℝ h)
    simp [hg, Fin.sum_univ_two, h0, h1]
  have hg2 : MemLp g 2 volume := hgc.memLp_of_hasCompactSupport hgs
  have hHm : Measurable fun z => √(∑ i, ∑ j, ‖O.H i j z‖ ^ 2) := by
    have := O.measurable_H
    fun_prop
  have hh2 : MemLp h 2 volume := by
    rw [hh, memLp_indicator_iff_restrict hTm]
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin.lt_top⟩
    refine MemLp.of_bound hHm.aestronglyMeasurable (√(∑ _i : Fin 2, ∑ _j : Fin 2, Λ ^ 2)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr with i _ j _
    exact O.norm_H i j z
  have hpt : ∀ z, ‖∑ i, ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z‖ ≤ 2 * (g z * h z) := by
    intro z
    by_cases hz : z ∈ T
    · have h1 : ‖∑ i, ∑ j, ((pd j (V i) z : ℝ) : ℂ) * O.H i j z‖
          ≤ ∑ i, ∑ j, ‖fderiv ℝ (V i) z‖ * ‖O.H i j z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_mul, Complex.norm_real]
        gcongr
        exact norm_pd_le _ _ _
      refine h1.trans ?_
      rw [hh, indicator_of_mem hz, hg]
      simp only [Fin.sum_univ_two]
      rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]
      refine Real.le_sqrt_of_sq_le ?_
      generalize ‖fderiv ℝ (V 0) z‖ = a
      generalize ‖fderiv ℝ (V 1) z‖ = b
      generalize ‖O.H 0 0 z‖ = p
      generalize ‖O.H 0 1 z‖ = q
      generalize ‖O.H 1 0 z‖ = r
      generalize ‖O.H 1 1 z‖ = s
      nlinarith [sq_nonneg (a * p - a * q), sq_nonneg (a * p - b * r), sq_nonneg (a * p - b * s),
        sq_nonneg (a * q - b * r), sq_nonneg (a * q - b * s), sq_nonneg (b * r - b * s), sq_nonneg (a * r),
        sq_nonneg (a * s), sq_nonneg (b * p), sq_nonneg (b * q)]
    · have h0 : ∀ i, fderiv ℝ (V i) z = 0 := fun i => by
        by_contra hne; exact hz (hT i z hne)
      have : ∀ i j, pd j (V i) z = 0 := fun i j => by simp [pd, h0]
      simp only [this]
      simpa using mul_nonneg (hg0 z) (hh0 z)
  calc _ ≤ ∫ z, 2 * (g z * h z) :=
        norm_integral_le_of_norm_le ((hg2.integrable_mul hh2).const_mul 2) (ae_of_all _ hpt)
    _ = 2 * ∫ z, g z * h z := integral_const_mul _ _
    _ ≤ 2 * (√(∫ z, g z ^ 2) * √(∫ z, h z ^ 2)) := by
        gcongr; exact integral_mul_le_sqrt hg0 hh0 hg2 hh2
    _ ≤ _ := by
        rw [← mul_assoc]
        have e1 : ∀ z, g z ^ 2 = ∑ i, ‖fderiv ℝ (V i) z‖ ^ 2 := fun z => Real.sq_sqrt (by positivity)
        have e2 : ∀ z, h z ^ 2 = T.indicator (fun z => ∑ i, ∑ j, ‖O.H i j z‖ ^ 2) z := fun z => by
          by_cases hz : z ∈ T
          · simp only [hh, indicator_of_mem hz]; exact Real.sq_sqrt (by positivity)
          · simp [hh, indicator_of_notMem hz]
        simp only [e1, e2]
        rw [integral_indicator hTm]
        gcongr
        exact O.sq_H T hTR hTm

end Paper3.SqrtLimit.P
