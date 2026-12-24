import SqrtLimit.StatementsPlane

/-!
# Node G, part 1: test functions, rescaling, and the identity `∂_i f = div V`

* `resc p ρ f z = f ((z - p) / ρ)`: derivative, support, integral.
* `TW W i ψ = ∫ ∂_iψ W`, the weak derivative of `W`.
* `blk a b f w = w_a ∂_b f(w)`; pointwise `∂₀f = ∂₁(w₁∂₀f) - ∂₀(w₁∂₁f)` and `∂₁f = ∂₀(w₀∂₁f) - ∂₁(w₀∂₀f)`
  (Step 1: the right side lives on the support of `∇f`).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

/-- Rescaling: `f ((z - p) / ρ)`. -/
def resc (p : ℂ) (ρ : ℝ) (f : ℂ → ℝ) : ℂ → ℝ := fun z => f (ρ⁻¹ • (z - p))

/-- The weak derivative of `W` (up to the sign) tested with `ψ`. -/
def TW (W : ℂ → ℂ) (i : Fin 2) (ψ : ℂ → ℝ) : ℂ := ∫ z, ((pd i ψ z : ℝ) : ℂ) * W z

/-- The two real coordinates. -/
def crd (a : Fin 2) : ℂ →L[ℝ] ℝ := if a = 0 then Complex.reCLM else Complex.imCLM

/-- `w_a ∂_b f(w)`. -/
def blk (a b : Fin 2) (f : ℂ → ℝ) : ℂ → ℝ := fun w => crd a w * pd b f w

lemma norm_dirV (i : Fin 2) : ‖dirV i‖ = 1 := by
  unfold dirV; split_ifs <;> simp

lemma abs_crd (a : Fin 2) (w : ℂ) : |crd a w| ≤ ‖w‖ := by
  unfold crd; split_ifs
  · simpa using Complex.abs_re_le_norm w
  · simpa using Complex.abs_im_le_norm w

lemma abs_pd_le (i : Fin 2) (f : ℂ → ℝ) (z : ℂ) : |pd i f z| ≤ ‖fderiv ℝ f z‖ := by
  have := (fderiv ℝ f z).le_opNorm (dirV i)
  rwa [norm_dirV, mul_one] at this

lemma contDiff_resc {n : WithTop ℕ∞} {p : ℂ} {ρ : ℝ} {f : ℂ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (resc p ρ f) :=
  hf.comp (g := f) (f := fun z : ℂ => ρ⁻¹ • (z - p)) (by fun_prop)

lemma fderiv_resc {p : ℂ} {ρ : ℝ} {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    fderiv ℝ (resc p ρ f) z = ρ⁻¹ • fderiv ℝ f (ρ⁻¹ • (z - p)) := by
  have h1 : HasFDerivAt (fun z : ℂ => ρ⁻¹ • (z - p)) (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).sub_const p).const_smul ρ⁻¹
  have h2 := ((hf (ρ⁻¹ • (z - p))).hasFDerivAt.comp z h1).fderiv
  have h3 : fderiv ℝ (resc p ρ f) z = _ := h2
  rw [h3]; ext v; simp

lemma pd_resc {p : ℂ} {ρ : ℝ} {f : ℂ → ℝ} (hf : Differentiable ℝ f) (i : Fin 2) (z : ℂ) :
    pd i (resc p ρ f) z = ρ⁻¹ * pd i f (ρ⁻¹ • (z - p)) := by
  unfold pd; rw [fderiv_resc hf]; simp

lemma norm_fderiv_resc {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    ‖fderiv ℝ (resc p ρ f) z‖ = ρ⁻¹ * ‖fderiv ℝ f (ρ⁻¹ • (z - p))‖ := by
  rw [fderiv_resc hf, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]

lemma tsupport_resc (p : ℂ) (ρ : ℝ) (f : ℂ → ℝ) :
    tsupport (resc p ρ f) ⊆ (fun z => ρ⁻¹ • (z - p)) ⁻¹' tsupport f :=
  tsupport_comp_subset_preimage f (by fun_prop)

lemma norm_resc_arg {p z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : ‖ρ⁻¹ • (z - p)‖ = dist z p / ρ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), dist_eq_norm]; ring

lemma tsupport_resc_ball {p : ℂ} {ρ r : ℝ} (hρ : 0 < ρ) {f : ℂ → ℝ} (hf : tsupport f ⊆ ball 0 r) :
    tsupport (resc p ρ f) ⊆ ball p (ρ * r) := fun z hz => by
  have := hf (tsupport_resc p ρ f hz)
  rw [mem_ball_zero_iff, norm_resc_arg hρ, div_lt_iff₀ hρ] at this
  rw [mem_ball]; linarith

lemma integral_resc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (g : ℂ → E) : ∫ z, g (ρ⁻¹ • (z - p)) = ρ ^ 2 • ∫ z, g z := by
  rw [integral_sub_right_eq_self (fun z : ℂ => g (ρ⁻¹ • z)) p, Measure.integral_comp_smul]
  congr 1
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (by positivity)]

lemma compactSupport_of_ball {E : Type*} [Zero E] {f : ℂ → E} {p : ℂ} {r : ℝ} (hf : tsupport f ⊆ ball p r) :
    HasCompactSupport f :=
  (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport f) (hf.trans ball_subset_closedBall)

lemma tsupport_mono' {E F : Type*} [Zero E] [Zero F] {f : ℂ → E} {g : ℂ → F} (h : ∀ z, f z = 0 → g z = 0) :
    tsupport g ⊆ tsupport f :=
  closure_mono fun z hz hf => hz (h z hf)

lemma fderiv_eq_zero_off {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)

lemma continuous_pd {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma compactSupport_pd {f : ℂ → ℝ} (hf : HasCompactSupport f) (i : Fin 2) : HasCompactSupport (pd i f) :=
  hf.fderiv_apply ℝ (dirV i)

/-! ## Integrals -/

lemma integrable_mul_field {W : ℂ → ℂ} {Λ : ℝ} (hW : Measurable W) (hΛ : ∀ z, ‖W z‖ ≤ Λ) {g : ℂ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) : Integrable (fun z => ((g z : ℝ) : ℂ) * W z) := by
  refine Integrable.mul_bdd (c := Λ) ?_ hW.aestronglyMeasurable (Filter.Eventually.of_forall hΛ)
  exact (hg.integrable_of_hasCompactSupport hgc).ofReal

lemma volume_real_ball (p : ℂ) {r : ℝ} (hr : 0 ≤ r) : (volume : Measure ℂ).real (ball p r) = π * r ^ 2 := by
  simp [Measure.real, Complex.volume_ball, hr]; ring

lemma norm_integral_le_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {p : ℂ} {r B : ℝ}
    (hr : 0 ≤ r) (h0 : ∀ z, z ∉ ball p r → f z = 0) (hB : ∀ z, ‖f z‖ ≤ B) : ‖∫ z, f z‖ ≤ B * (π * r ^ 2) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball p r) (fun z hz => h0 z hz),
    ← volume_real_ball p hr]
  exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z _ => hB z

lemma TW_add {W : ℂ → ℂ} {Λ : ℝ} (hW : Measurable W) (hΛ : ∀ z, ‖W z‖ ≤ Λ) (i : Fin 2) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    TW W i (fun z => f z + g z) = TW W i f + TW W i g := by
  unfold TW
  rw [← integral_add (integrable_mul_field hW hΛ (continuous_pd hf i) (compactSupport_pd hfc i))
    (integrable_mul_field hW hΛ (continuous_pd hg i) (compactSupport_pd hgc i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have : pd i (fun z => f z + g z) z = pd i f z + pd i g z := by
    unfold pd
    rw [fderiv_fun_add (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]; rfl
  simp only [this]; push_cast; ring

lemma TW_finset_sum {W : ℂ → ℂ} {Λ : ℝ} (hW : Measurable W) (hΛ : ∀ z, ‖W z‖ ≤ Λ) (i : Fin 2)
    (P : Finset ℂ) (f : ℂ → ℂ → ℝ) (hf : ∀ p ∈ P, ContDiff ℝ 1 (f p)) (hfc : ∀ p ∈ P, HasCompactSupport (f p)) :
    TW W i (fun z => ∑ p ∈ P, f p z) = ∑ p ∈ P, TW W i (f p) := by
  unfold TW
  rw [← integral_finsetSum _ fun p hp =>
    integrable_mul_field hW hΛ (continuous_pd (hf p hp) i) (compactSupport_pd (hfc p hp) i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have : pd i (fun z => ∑ p ∈ P, f p z) z = ∑ p ∈ P, pd i (f p) z := by
    unfold pd
    rw [fderiv_fun_sum fun p hp => (hf p hp).differentiable one_ne_zero z]; simp
  simp only [this]; push_cast; rw [Finset.sum_mul]

/-! ## The identity of Step 1 -/

lemma fderiv_pd {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (b : Fin 2) (w v : ℂ) :
    fderiv ℝ (pd b f) w v = fderiv ℝ (fderiv ℝ f) w v (dirV b) := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
  have : HasFDerivAt (pd b f) _ w := h.hasFDerivAt.clm_apply (hasFDerivAt_const (dirV b) w)
  rw [this.fderiv]; simp

lemma contDiff_pd {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (b : Fin 2) : ContDiff ℝ 1 (pd b f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma contDiff_blk {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin 2) : ContDiff ℝ 1 (blk a b f) :=
  (crd a).contDiff.mul (contDiff_pd hf b)

lemma fderiv_blk {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin 2) (w v : ℂ) :
    fderiv ℝ (blk a b f) w v = crd a w * fderiv ℝ (fderiv ℝ f) w v (dirV b) + pd b f w * crd a v := by
  have h1 := (contDiff_pd hf b).differentiable one_ne_zero w
  have := (((crd a).hasFDerivAt (x := w)).mul h1.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (blk a b f) w = _ := this
  rw [h2]; simp [fderiv_pd hf]

lemma norm_D2 (f : ℂ → ℝ) (w : ℂ) : ‖fderiv ℝ (fderiv ℝ f) w‖ = ‖iteratedFDeriv ℝ 2 f w‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

lemma norm_fderiv_blk {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin 2) (w : ℂ) :
    ‖fderiv ℝ (blk a b f) w‖ ≤ ‖w‖ * ‖iteratedFDeriv ℝ 2 f w‖ + ‖fderiv ℝ f w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_blk hf, ← norm_D2, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul (abs_crd a w) ?_ (norm_nonneg _) (norm_nonneg _)
    have h := (fderiv ℝ (fderiv ℝ f) w).le_opNorm₂ v (dirV b)
    rwa [norm_dirV, mul_one] at h
  · rw [norm_mul]
    exact mul_le_mul (abs_pd_le b f w) (abs_crd a v) (norm_nonneg _) (norm_nonneg _)

lemma abs_blk_le (f : ℂ → ℝ) (a b : Fin 2) (w : ℂ) : |blk a b f w| ≤ ‖w‖ * ‖fderiv ℝ f w‖ := by
  unfold blk; rw [abs_mul]
  exact mul_le_mul (abs_crd a w) (abs_pd_le b f w) (abs_nonneg _) (norm_nonneg _)

lemma tsupport_blk (f : ℂ → ℝ) (a b : Fin 2) : tsupport (blk a b f) ⊆ tsupport (fderiv ℝ f) :=
  tsupport_mono' fun z hz => by simp [blk, pd, hz]

lemma pd_identity {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (w : ℂ) :
    pd 0 f w = pd 1 (blk 1 0 f) w - pd 0 (blk 1 1 f) w ∧
    pd 1 f w = pd 0 (blk 0 1 f) w - pd 1 (blk 0 0 f) w := by
  have hs : fderiv ℝ (fderiv ℝ f) w (dirV 0) (dirV 1) = fderiv ℝ (fderiv ℝ f) w (dirV 1) (dirV 0) :=
    (hf.contDiffAt (x := w)).isSymmSndFDerivAt (by simp) (dirV 0) (dirV 1)
  have e : ∀ i a b, pd i (blk a b f) w =
      crd a w * fderiv ℝ (fderiv ℝ f) w (dirV i) (dirV b) + pd b f w * crd a (dirV i) :=
    fun i a b => fderiv_blk hf a b w (dirV i)
  simp only [e, hs]
  simp [crd, dirV]

/-- Step 1: the weak derivative tested with a rescaled `f` is controlled by the blocks `w_a ∂_b f`. -/
lemma TW_identity {W : ℂ → ℂ} {Λ : ℝ} (hW : Measurable W) (hΛ : ∀ z, ‖W z‖ ≤ Λ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ a b j, ‖TW W j (resc p ρ (blk a b f))‖ ≤ B) (i : Fin 2) : ‖TW W i (resc p ρ f)‖ ≤ 2 * B := by
  have hd := hf.differentiable two_ne_zero
  have hb : ∀ a b, ContDiff ℝ 1 (blk a b f) := contDiff_blk hf
  have hbc : ∀ a b, HasCompactSupport (resc p ρ (blk a b f)) := fun a b => by
    obtain ⟨r, hr⟩ := (hfc.isCompact.isBounded).subset_ball (0 : ℂ)
    exact compactSupport_of_ball (tsupport_resc_ball hρ
      (((tsupport_blk f a b).trans (tsupport_fderiv_subset ℝ)).trans hr))
  have hint : ∀ a b j, Integrable fun z => ((pd j (resc p ρ (blk a b f)) z : ℝ) : ℂ) * W z := fun a b j =>
    integrable_mul_field hW hΛ (continuous_pd (contDiff_resc (hb a b)) j) (compactSupport_pd (hbc a b) j)
  have key : ∀ a b c d j k, (∀ w, pd i f w = pd j (blk a b f) w - pd k (blk c d f) w) →
      ‖TW W i (resc p ρ f)‖ ≤ 2 * B := by
    intro a b c d j k h
    have : TW W i (resc p ρ f) = TW W j (resc p ρ (blk a b f)) - TW W k (resc p ρ (blk c d f)) := by
      unfold TW
      rw [← integral_sub (hint _ _ _) (hint _ _ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [pd_resc hd, pd_resc ((hb _ _).differentiable one_ne_zero), h]
      push_cast; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith [hB a b j, hB c d k])
  fin_cases i
  · exact key _ _ _ _ _ _ fun w => (pd_identity hf w).1
  · exact key _ _ _ _ _ _ fun w => (pd_identity hf w).2

end Paper3.SqrtLimit.G
