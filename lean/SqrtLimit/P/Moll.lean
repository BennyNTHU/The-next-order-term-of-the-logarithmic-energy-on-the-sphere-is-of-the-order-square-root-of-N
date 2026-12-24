import SqrtLimit.P.Bump

/-!
# The mollifications `W_s` of the orientation field: pointwise estimates

`moll W s x = ∫ η_s(x − y) W(y) dy`, `η_s = s⁻² η(·/s)`. With `μ = e(ball x (r + 5))`:

* `div_test_le` : `|∫ W div V| ≤ C (M₀ + (1 + r) M₁) (√μ + μ)` for `V` supported in `closedBall x r` (kernel estimate + `sq_H`);
* `moll_sub_le` : `|W_s(x) − W_{2s}(x)| ≤ C (√μ + μ) / s`, `r = 2s`, `s ≥ 1/4` (step (2) of `P/Tele`);
* `pd_moll` : `∂_i W_s(x) = − ∫ ∂_i(η_s(x − ·)) W`;
* `pd_moll_le` : `|∂_i W_s(x)| ≤ C (√μ + μ) / s²`, `r = s`, `s ≥ 1/4` (step (4));
* `moll_sub_center_le` : from a bound of the gradient to a bound of `W_s(x) − W_s(z)`;
* `etaT_*` : the test function `etaT s x = η_s(x − ·)`: it is `C²`, supported in `closedBall x s`, with
  `|D^m etaT| ≤ C s^{−2−m}` for `m = 0, 1, 2`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.P

/-! ## Scaled test functions -/

/-- `y ↦ c f(a (y − x))`. -/
def scl (f : ℂ → ℝ) (c a : ℝ) (x y : ℂ) : ℝ := c * f (a • (y - x))

section scl
variable {f : ℂ → ℝ} {c a : ℝ} {x : ℂ}

lemma contDiff_scl {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) : ContDiff ℝ n (scl f c a x) := by
  unfold scl
  exact contDiff_const.mul (hf.comp (g := f) (f := fun y : ℂ => a • (y - x)) (by fun_prop))

lemma hasFDerivAt_scl (hf : ContDiff ℝ 1 f) (y : ℂ) :
    HasFDerivAt (scl f c a x) (c • a • fderiv ℝ f (a • (y - x))) y :=
  (fderiv_comp_scale hf a x y).const_mul c

lemma pd_scl (hf : ContDiff ℝ 1 f) (i : Fin 2) (y : ℂ) :
    pd i (scl f c a x) y = c * a * pd i f (a • (y - x)) := by
  simp [pd, (hasFDerivAt_scl hf y).fderiv, mul_assoc]

lemma scl_supp {ϱ : ℝ} (ha : a ≠ 0) (hf : ∀ z, f z ≠ 0 → ‖z‖ ≤ ϱ) {y : ℂ} (h : scl f c a x y ≠ 0) :
    y ∈ closedBall x (ϱ / |a|) := by
  have := hf _ (right_ne_zero_of_mul h)
  rw [norm_smul, Real.norm_eq_abs] at this
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (abs_pos.2 ha)]
  linarith

lemma hasCompactSupport_scl {ϱ : ℝ} (ha : a ≠ 0) (hf : ∀ z, f z ≠ 0 → ‖z‖ ≤ ϱ) :
    HasCompactSupport (scl f c a x) :=
  HasCompactSupport.intro (isCompact_closedBall x (ϱ / |a|)) fun y hy => by
    by_contra h; exact hy (scl_supp ha hf h)

lemma abs_scl_le {M : ℝ} (hM : ∀ z, |f z| ≤ M) (y : ℂ) : |scl f c a x y| ≤ |c| * M := by
  unfold scl; rw [abs_mul]; gcongr; exact hM _

lemma norm_fderiv_scl_le {M : ℝ} (hf : ContDiff ℝ 1 f) (hM : ∀ z, ‖fderiv ℝ f z‖ ≤ M) (y : ℂ) :
    ‖fderiv ℝ (scl f c a x) y‖ ≤ |c| * |a| * M := by
  rw [(hasFDerivAt_scl hf y).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  gcongr; exact hM _

lemma norm_iteratedFDeriv_scl_le {M : ℝ} (hf : ContDiff ℝ 2 f) (hM : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) (y : ℂ) :
    ‖iteratedFDeriv ℝ 2 (scl f c a x) y‖ ≤ |c| * |a| ^ 2 * M := by
  have h1 : scl f c a x = c • fun y => (fun z => f (a • z)) (y - x) := by ext y; simp [scl]
  have h2 : ContDiff ℝ 2 fun z => f (a • z) := hf.comp (g := f) (by fun_prop)
  have h3 : ContDiff ℝ 2 fun y => (fun z => f (a • z)) (y - x) :=
    h2.comp (g := fun z => f (a • z)) (f := fun y => y - x) (by fun_prop)
  have hf' : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have h4 : iteratedFDeriv ℝ 2 (fun z => f (a • z)) (y - x) = a ^ 2 • iteratedFDeriv ℝ 2 f (a • (y - x)) :=
    congrFun (iteratedFDeriv_comp_const_smul (i := 2) a hf') (y - x)
  rw [h1, iteratedFDeriv_const_smul_apply h3.contDiffAt, iteratedFDeriv_comp_sub (f := fun z => f (a • z)), h4,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_assoc]
  gcongr; exact hM _

end scl

lemma compact_eta : HasCompactSupport eta :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
    by_contra h; exact hz (by simpa using eta_supp h)

lemma compact_kk (i : Fin 2) : HasCompactSupport (kk i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    by_contra h; exact hz (by simpa using kk_supp h)

/-- A common bound for `η`, `Dη`, `D²η`, `k`, `Dk`. -/
lemma exists_Meta : ∃ M : ℝ, 1 ≤ M ∧ (∀ z, |eta z| ≤ M) ∧ (∀ z, ‖fderiv ℝ eta z‖ ≤ M) ∧
    (∀ z, ‖iteratedFDeriv ℝ 2 eta z‖ ≤ M) ∧ (∀ i z, |kk i z| ≤ M) ∧ ∀ i z, ‖fderiv ℝ (kk i) z‖ ≤ M := by
  obtain ⟨a, ha, ha0, ha1⟩ := exists_bound (contDiff_eta.of_le one_le_two) compact_eta
  obtain ⟨b, hb, hb0, hb1⟩ := exists_bound (contDiff_kk 0) (compact_kk 0)
  obtain ⟨c, hc, hc0, hc1⟩ := exists_bound (contDiff_kk 1) (compact_kk 1)
  obtain ⟨d, hd⟩ := (compact_eta.iteratedFDeriv (𝕜 := ℝ) 2).exists_bound_of_continuous
    (contDiff_eta.continuous_iteratedFDeriv le_rfl)
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
  refine ⟨1 + a + b + c + d, by linarith, fun z => (ha0 z).trans (by linarith), fun z => (ha1 z).trans (by linarith),
    fun z => (hd z).trans (by linarith), fun i z => ?_, fun i z => ?_⟩
  · fin_cases i
    · exact (hb0 z).trans (by linarith)
    · exact (hc0 z).trans (by linarith)
  · fin_cases i
    · exact (hb1 z).trans (by linarith)
    · exact (hc1 z).trans (by linarith)

/-- The common bound for `η`, `Dη`, `D²η`, `k`, `Dk`. -/
def Meta : ℝ := exists_Meta.choose

lemma one_le_Meta : 1 ≤ Meta := exists_Meta.choose_spec.1
lemma Meta_nonneg : 0 ≤ Meta := zero_le_one.trans one_le_Meta
lemma eta_le (z : ℂ) : |eta z| ≤ Meta := exists_Meta.choose_spec.2.1 z
lemma fderiv_eta_le (z : ℂ) : ‖fderiv ℝ eta z‖ ≤ Meta := exists_Meta.choose_spec.2.2.1 z
lemma iteratedFDeriv_eta_le (z : ℂ) : ‖iteratedFDeriv ℝ 2 eta z‖ ≤ Meta := exists_Meta.choose_spec.2.2.2.1 z
lemma kk_le (i : Fin 2) (z : ℂ) : |kk i z| ≤ Meta := exists_Meta.choose_spec.2.2.2.2.1 i z
lemma fderiv_kk_le (i : Fin 2) (z : ℂ) : ‖fderiv ℝ (kk i) z‖ ≤ Meta := exists_Meta.choose_spec.2.2.2.2.2 i z

/-- The test function `η_s(x − ·)`. -/
def etaT (s : ℝ) (x : ℂ) : ℂ → ℝ := scl eta (s ^ 2)⁻¹ (-s⁻¹) x

section etaT
variable {s : ℝ} {x : ℂ}

lemma etaT_eq (s : ℝ) (x y : ℂ) : etaT s x y = (s ^ 2)⁻¹ * eta (s⁻¹ • (x - y)) := by
  unfold etaT scl; congr 2; rw [neg_smul, ← smul_neg, neg_sub]

lemma etaT_contDiff : ContDiff ℝ 2 (etaT s x) := contDiff_scl contDiff_eta

lemma etaT_nonneg (y : ℂ) : 0 ≤ etaT s x y := mul_nonneg (by positivity) (eta_nonneg _)

lemma etaT_supp (hs : 0 < s) {y : ℂ} (h : etaT s x y ≠ 0) : y ∈ closedBall x s := by
  have := scl_supp (by simpa using hs.ne') (fun z => eta_supp) h
  simpa [abs_of_pos hs] using this

lemma etaT_compact (hs : 0 < s) : HasCompactSupport (etaT s x) :=
  hasCompactSupport_scl (by simpa using hs.ne') (fun z => eta_supp)

lemma etaT_le (hs : 0 < s) (y : ℂ) : |etaT s x y| ≤ Meta / s ^ 2 := by
  refine (abs_scl_le eta_le y).trans (le_of_eq ?_)
  rw [abs_of_pos (by positivity)]; field_simp

lemma etaT_fderiv_le (hs : 0 < s) (y : ℂ) : ‖fderiv ℝ (etaT s x) y‖ ≤ Meta / s ^ 3 := by
  refine (norm_fderiv_scl_le (contDiff_eta.of_le one_le_two) fderiv_eta_le y).trans (le_of_eq ?_)
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp

lemma etaT_iteratedFDeriv_le (hs : 0 < s) (y : ℂ) : ‖iteratedFDeriv ℝ 2 (etaT s x) y‖ ≤ Meta / s ^ 4 := by
  refine (norm_iteratedFDeriv_scl_le contDiff_eta iteratedFDeriv_eta_le y).trans (le_of_eq ?_)
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp

lemma etaT_integral (hs : 0 < s) : ∫ y, etaT s x y = 1 := by
  simp only [etaT_eq]
  rw [integral_const_mul, integral_comp_scale eta hs, integral_eta]
  field_simp

lemma etaT_integrable (hs : 0 < s) : Integrable (etaT s x) :=
  etaT_contDiff.continuous.integrable_of_hasCompactSupport (etaT_compact hs)

end etaT

/-- The mollification `W_s(x) = ∫ η_s(x − y) W(y) dy`. -/
def moll (W : ℂ → ℂ) (s : ℝ) (x : ℂ) : ℂ := ∫ y, ((etaT s x y : ℝ) : ℂ) * W y

section moll
variable {W : ℂ → ℂ} {Λ s : ℝ}

lemma integrable_etaT_mul (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) (x : ℂ) :
    Integrable fun y => ((etaT s x y : ℝ) : ℂ) * W y :=
  (etaT_integrable hs).ofReal.mul_bdd (c := Λ) hW.aestronglyMeasurable (ae_of_all _ hWb)

lemma norm_moll_le (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) (x : ℂ) : ‖moll W s x‖ ≤ Λ := by
  calc ‖moll W s x‖ ≤ ∫ y, etaT s x y * Λ := by
        refine norm_integral_le_of_norm_le ((etaT_integrable hs).mul_const _) (ae_of_all _ fun y => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (etaT_nonneg y)]
        exact mul_le_mul_of_nonneg_left (hWb y) (etaT_nonneg y)
    _ = Λ := by rw [integral_mul_const, etaT_integral hs, one_mul]

lemma hasFDerivAt_moll (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) (x : ℂ) :
    DifferentiableAt ℝ (moll W s) x ∧
      ∀ i, pd i (moll W s) x = -∫ y, ((pd i (etaT s x) y : ℝ) : ℂ) * W y := by
  set g : ℂ → ℝ := fun z => (s ^ 2)⁻¹ * eta (s⁻¹ • z) with hg
  have hgC : ContDiff ℝ 1 g :=
    contDiff_const.mul ((contDiff_eta.of_le one_le_two).comp (g := eta) (f := fun z : ℂ => s⁻¹ • z) (by fun_prop))
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) s) fun z hz => by
      by_contra h
      have := eta_supp (right_ne_zero_of_mul h)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one] at this
      exact hz (by simpa using this)
  have hloc : LocallyIntegrable W volume := by
    refine (locallyIntegrable_const (μ := (volume : Measure ℂ)) Λ).mono hW.aestronglyMeasurable
      (ae_of_all _ fun z => (hWb z).trans (le_abs_self Λ))
  have h := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip hloc hgC x
  have hm : moll W s = (convolution W g (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip volume) := by
    ext x
    simp [moll, etaT_eq, hg, convolution_def]
  rw [← hm] at h
  refine ⟨h.differentiableAt, fun i => ?_⟩
  have hcd : HasCompactSupport (fderiv ℝ g) := hgc.fderiv (𝕜 := ℝ)
  have h2 : pd i (moll W s) x = ∫ y, ((pd i g (x - y) : ℝ) : ℂ) * W y := by
    rw [pd, h.fderiv]
    rw [convolution_precompR_apply _ hloc hcd (hgC.continuous_fderiv one_ne_zero), convolution_def]
    simp [pd]
  rw [h2, ← integral_neg]
  congr 1; ext y
  have h3 : pd i (etaT s x) y = -pd i g (x - y) := by
    have h4 : etaT s x = fun y => g (x - y) := by ext y; rw [etaT_eq]
    have h5 : HasFDerivAt (fun y => g (x - y)) _ y :=
      ((hgC.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    rw [pd, h4, h5.fderiv]; simp [pd]
  rw [h3]; push_cast; ring

/-- **The derivative of `W_s` is a test of `W`**: `∂_i W_s(x) = − ∫ ∂_i(η_s(x − ·)) W`. -/
theorem pd_moll (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) (x : ℂ) (i : Fin 2) :
    pd i (moll W s) x = -∫ y, ((pd i (etaT s x) y : ℝ) : ℂ) * W y := (hasFDerivAt_moll hW hWb hs x).2 i

lemma differentiable_moll (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) : Differentiable ℝ (moll W s) :=
  fun x => (hasFDerivAt_moll hW hWb hs x).1

lemma measurable_moll (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) : Measurable (moll W s) :=
  (differentiable_moll hW hWb hs).continuous.measurable

lemma norm_fderiv_le_pd (f : ℂ → ℂ) (z : ℂ) : ‖fderiv ℝ f z‖ ≤ ‖pd 0 f z‖ + ‖pd 1 f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.re • dirV 0 + v.im • dirV 1 := by apply Complex.ext <;> simp [dirV]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm _ ‖v‖, mul_comm _ ‖v‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (norm_nonneg _))

/-- **From the gradient to the oscillation** of `W_s` on a disk. -/
theorem moll_sub_center_le (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) {z : ℂ} {L B : ℝ}
    (hB : ∀ x ∈ ball z L, ∀ i, ‖pd i (moll W s) x‖ ≤ B) {x : ℂ} (hx : x ∈ ball z L) :
    ‖moll W s x - moll W s z‖ ≤ 2 * B * L := by
  have hL : 0 < L := pos_of_mem_ball hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx 0)
  have h := (convex_ball z L).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := moll W s) (C := 2 * B)
    (fun x _ => differentiable_moll hW hWb hs x)
    (fun x hx => (norm_fderiv_le_pd _ x).trans (by linarith [hB x hx 0, hB x hx 1])) (mem_ball_self hL) hx
  refine h.trans ?_
  gcongr
  rw [mem_ball, dist_eq_norm] at hx
  exact hx.le

end moll

/-! ## Tests with a divergence -/

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {R : ℝ}

/-- `√μ + μ` for `μ = e(ball x r)`. -/
def mm (e : Measure ℂ) (r : ℝ) (x : ℂ) : ℝ := √(e.real (ball x r)) + e.real (ball x r)

lemma mm_nonneg (e : Measure ℂ) (r : ℝ) (x : ℂ) : 0 ≤ mm e r x := add_nonneg (Real.sqrt_nonneg _) measureReal_nonneg

/-- **Test of `W` with a divergence**: if `V` is supported in `closedBall x r` and `|V| ≤ M₀`, `‖∇V‖ ≤ M₁`, then
`|∫ W div V| ≤ 12 C Λ (M₀ + (1 + r) M₁) (√μ + μ)`, `μ = e(ball x (r+5))`. -/
theorem div_test_le (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {V : Fin 2 → ℂ → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i)) {x : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hVs : ∀ i y, V i y ≠ 0 → y ∈ closedBall x r) {M₀ M₁ : ℝ} (hM₀ : ∀ i z, |V i z| ≤ M₀)
    (hM₁ : ∀ i z, ‖fderiv ℝ (V i) z‖ ≤ M₁) (hR : ball x (r + 5) ⊆ ball 0 R) :
    ‖∫ z, ((∑ i, pd i (V i) z : ℝ) : ℂ) * O.W z‖ ≤ 12 * Cker * Λ * (M₀ + (1 + r) * M₁) * mm O.e (r + 5) x := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0 0)
  have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 0)
  have hVc : ∀ i, HasCompactSupport (V i) := fun i =>
    HasCompactSupport.intro (isCompact_closedBall x r) fun y hy => by
      by_contra h; exact hy (hVs i y h)
  have hfs : ∀ i y, fderiv ℝ (V i) y ≠ 0 → y ∈ closedBall x r := fun i y hy =>
    closure_minimal (fun y hy => hVs i y hy) isClosed_closedBall (support_fderiv_subset ℝ hy)
  have h1 := kernel_one_vec O hΛ0 hV hVc hM₀ hM₁ (T := ball x (r + 5))
    (fun i y hy => ball_subset_ball' (by have := mem_closedBall.1 (hVs i y hy); linarith)) hR
  have h2 := H_term_le O hV hVc (T := ball x (r + 5)) measurableSet_ball
    (fun i y hy => closedBall_subset_ball (by linarith) (hfs i y hy)) hR
  have h3 : √(∫ z, ∑ i, ‖fderiv ℝ (V i) z‖ ^ 2) ≤ 3 * (r * M₁) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc ∫ z, ∑ i, ‖fderiv ℝ (V i) z‖ ^ 2
        ≤ ∫ z, (closedBall x r).indicator (fun _ => 2 * M₁ ^ 2) z := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
            ((integrable_indicator_iff measurableSet_closedBall).2
              (integrableOn_const measure_closedBall_lt_top.ne)) (ae_of_all _ fun z => ?_)
          by_cases hz : z ∈ closedBall x r
          · simp only [indicator_of_mem hz, Fin.sum_univ_two, two_mul]
            gcongr <;> exact hM₁ _ _
          · have : ∀ i, fderiv ℝ (V i) z = 0 := fun i => by
              by_contra h; exact hz (hfs i z h)
            simp [indicator_of_notMem hz, this]
      _ = π * r ^ 2 * (2 * M₁ ^ 2) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real,
            Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
          simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
      _ ≤ (3 * (r * M₁)) ^ 2 := by
          have : 0 ≤ (r * M₁) ^ 2 := by positivity
          nlinarith [Real.pi_lt_d2]
  set μ := O.e.real (ball x (r + 5)) with hμ
  have hμ0 : 0 ≤ μ := measureReal_nonneg
  have h4 : √(Λ * μ) ≤ Λ * √μ := by
    rw [Real.sqrt_mul hΛ0]
    gcongr
    rw [Real.sqrt_le_left hΛ0]; nlinarith
  have h5 := one_le_Cker
  have h6 : 2 * √(∫ z, ∑ i, ‖fderiv ℝ (V i) z‖ ^ 2) * √(Λ * μ) ≤ 6 * (r * M₁) * (Λ * √μ) := by
    calc _ ≤ 2 * (3 * (r * M₁)) * (Λ * √μ) := by gcongr
      _ = _ := by ring
  have h7 : ‖∫ z, ((∑ i, pd i (V i) z : ℝ) : ℂ) * O.W z‖
      ≤ 2 * Cker * Λ * (M₀ + M₁) * μ + 6 * (r * M₁) * (Λ * √μ) := by
    refine (norm_le_norm_sub_add _ _).trans (add_le_add h1 (h2.trans h6))
  refine h7.trans ?_
  have hs0 := Real.sqrt_nonneg μ
  have hC0 := Cker_nonneg
  have e1 : 2 * Cker * Λ * (M₀ + M₁) * μ ≤ 12 * Cker * Λ * (M₀ + (1 + r) * M₁) * μ := by
    have : 0 ≤ r * M₁ := by positivity
    gcongr <;> nlinarith
  have e2 : 6 * (r * M₁) * (Λ * √μ) ≤ 12 * Cker * Λ * (M₀ + (1 + r) * M₁) * √μ := by
    calc 6 * (r * M₁) * (Λ * √μ) = 6 * 1 * Λ * (r * M₁) * √μ := by ring
      _ ≤ _ := by
        have : 0 ≤ r * M₁ := by positivity
        gcongr <;> nlinarith
  rw [mm, ← hμ, mul_add]
  linarith

/-- The constant of the pointwise estimates of `W_s`. -/
def Cmoll (Λ : ℝ) : ℝ := 84 * Cker * Λ * Meta

lemma Cmoll_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ Cmoll Λ := by
  have := Cker_nonneg; have := Meta_nonneg; unfold Cmoll; positivity

/-- **Two scales** (step (2)): `|W_s(x) − W_{2s}(x)| ≤ C (√μ + μ)/s`, `μ = e(ball x (2s+5))`. -/
theorem moll_sub_le (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 1 / 4 ≤ s) {x : ℂ}
    (hR : ball x (2 * s + 5) ⊆ ball 0 R) :
    ‖moll O.W s x - moll O.W (2 * s) x‖ ≤ Cmoll Λ / s * mm O.e (2 * s + 5) x := by
  have hs0 : 0 < s := by linarith
  have ha : -s⁻¹ ≠ 0 := by simpa using hs0.ne'
  set V : Fin 2 → ℂ → ℝ := fun i => scl (kk i) (-s⁻¹) (-s⁻¹) x with hV
  have hdiv : ∀ y, ∑ i, pd i (V i) y = etaT s x y - etaT (2 * s) x y := by
    intro y
    simp only [hV, pd_scl (contDiff_kk _)]
    rw [← Finset.mul_sum, div_kk, etaT, etaT, scl, scl, smul_smul]
    have : (2 : ℝ)⁻¹ * -s⁻¹ = -(2 * s)⁻¹ := by rw [mul_inv]; ring
    rw [this]; field_simp; ring
  have h := div_test_le O hΛ (V := V) (x := x) (r := 2 * s) (M₀ := Meta / s) (M₁ := Meta / s ^ 2)
    (fun i => contDiff_scl (contDiff_kk i)) (by positivity)
    (fun i y hy => by
      have := scl_supp ha (fun z => kk_supp) hy
      simpa [abs_of_pos hs0] using this)
    (fun i z => (abs_scl_le (kk_le i) z).trans (le_of_eq (by
      rw [abs_neg, abs_of_pos (by positivity)]; field_simp)))
    (fun i z => (norm_fderiv_scl_le (contDiff_kk i) (fderiv_kk_le i) z).trans (le_of_eq (by
      rw [abs_neg, abs_of_pos (by positivity)]; field_simp))) hR
  have e1 : moll O.W s x - moll O.W (2 * s) x = ∫ z, ((∑ i, pd i (V i) z : ℝ) : ℂ) * O.W z := by
    rw [moll, moll, ← integral_sub (integrable_etaT_mul O.measurable_W O.norm_W hs0 x)
      (integrable_etaT_mul O.measurable_W O.norm_W (by positivity) x)]
    congr 1; ext y; rw [hdiv]; push_cast; ring
  rw [e1]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mm_nonneg _ _ _))
  have hM := Meta_nonneg
  have hC := Cker_nonneg
  have hM₁ : (1 + 2 * s) * (Meta / s ^ 2) ≤ 6 * (Meta / s) := by
    have : (1 + 2 * s) * (Meta / s ^ 2) = (1 + 2 * s) / s * (Meta / s) := by field_simp
    rw [this]
    gcongr
    rw [div_le_iff₀ hs0]; linarith
  calc 12 * Cker * Λ * (Meta / s + (1 + 2 * s) * (Meta / s ^ 2))
      ≤ 12 * Cker * Λ * (Meta / s + 6 * (Meta / s)) := by gcongr
    _ ≤ _ := by rw [Cmoll]; apply le_of_eq; ring

/-- **The gradient of `W_s`** (step (4)): `|∂_i W_s(x)| ≤ C (√μ + μ)/s²`, `μ = e(ball x (s+5))`. -/
theorem pd_moll_le (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 1 / 4 ≤ s) {x : ℂ}
    (hR : ball x (s + 5) ⊆ ball 0 R) (i : Fin 2) :
    ‖pd i (moll O.W s) x‖ ≤ Cmoll Λ / s ^ 2 * mm O.e (s + 5) x := by
  have hs0 : 0 < s := by linarith
  set V : Fin 2 → ℂ → ℝ := fun l => if l = i then etaT s x else fun _ => 0 with hV
  have hM := Meta_nonneg
  have hdiv : ∀ y, ∑ l, pd l (V l) y = pd i (etaT s x) y := by
    intro y
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hV, hl, pd]) (by simp)]
    simp [hV]
  have h := div_test_le O hΛ (V := V) (x := x) (r := s) (M₀ := Meta / s ^ 2) (M₁ := Meta / s ^ 3)
    (fun l => by
      by_cases hl : l = i
      · simpa [hV, hl] using etaT_contDiff.of_le one_le_two
      · simpa [hV, hl] using contDiff_const) hs0.le
    (fun l y hy => by
      by_cases hl : l = i
      · simp only [hV, hl, if_true] at hy; exact etaT_supp hs0 hy
      · simp [hV, hl] at hy)
    (fun l z => by
      by_cases hl : l = i
      · simpa [hV, hl] using etaT_le hs0 z
      · simp only [hV, hl, if_false, abs_zero]; positivity)
    (fun l z => by
      by_cases hl : l = i
      · simpa [hV, hl] using etaT_fderiv_le hs0 z
      · simp only [hV, hl, if_false, fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity) hR
  rw [pd_moll O.measurable_W O.norm_W hs0, norm_neg]
  simp only [hdiv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mm_nonneg _ _ _))
  have hC := Cker_nonneg
  have hM₁ : (1 + s) * (Meta / s ^ 3) ≤ 5 * (Meta / s ^ 2) := by
    have : (1 + s) * (Meta / s ^ 3) = (1 + s) / s * (Meta / s ^ 2) := by field_simp
    rw [this]
    gcongr
    rw [div_le_iff₀ hs0]; linarith
  calc 12 * Cker * Λ * (Meta / s ^ 2 + (1 + s) * (Meta / s ^ 3))
      ≤ 12 * Cker * Λ * (Meta / s ^ 2 + 5 * (Meta / s ^ 2)) := by gcongr
    _ = 72 * Cker * Λ * Meta / s ^ 2 := by ring
    _ ≤ _ := by rw [Cmoll]; gcongr; norm_num

end Paper3.SqrtLimit.P
