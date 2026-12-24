import Mathlib

/-!
# Node W: calculus helpers

* `det_clm_complex`: the determinant of a real-linear map of `ℂ` in the basis `1, i`;
* `norm_fderiv_fderiv_comp_le`: the pointwise second-order chain-rule bound
  `‖D²(g ∘ f)‖ ≤ ‖D²g‖ ‖Df‖² + ‖Dg‖ ‖D²f‖` for `C²` maps on open sets.
-/

noncomputable section

open Filter Topology

namespace Paper3.SqrtUpper.W

/-- Determinant of a real-linear map of `ℂ` in the basis `1, i`. -/
theorem det_clm_complex (A : ℂ →L[ℝ] ℂ) :
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- Second-order chain rule bound (pointwise). -/
theorem norm_fderiv_fderiv_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {s : Set E} {t : Set F} {x : E} (hs : IsOpen s) (ht : IsOpen t)
    (hx : x ∈ s) (hst : Set.MapsTo f s t) (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g t) :
    ‖fderiv ℝ (fderiv ℝ (g ∘ f)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 +
        ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hs.mem_nhds hx)
  have hgx : ContDiffAt ℝ 2 g (f x) := hg.contDiffAt (ht.mem_nhds (hst hx))
  have heq : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have h1 : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ g (f y) :=
      (hg.contDiffAt (ht.mem_nhds (hst hy))).differentiableAt (by norm_num)
    exact fderiv_comp y h2 h1
  have hc : HasFDerivAt (fun y => fderiv ℝ g (f y))
      ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)) x := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ g) (f x) :=
      (hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.hasFDerivAt.comp x (hfx.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [heq.fderiv_eq, (hc.clm_comp hd).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  set D2g := fderiv ℝ (fderiv ℝ g) (f x)
  set D2f := fderiv ℝ (fderiv ℝ f) x
  set Dg := fderiv ℝ g (f x)
  set Df := fderiv ℝ f x
  calc ‖Dg.comp (D2f v) + (D2g (Df v)).comp Df‖
      ≤ ‖Dg.comp (D2f v)‖ + ‖(D2g (Df v)).comp Df‖ := norm_add_le _ _
    _ ≤ ‖Dg‖ * (‖D2f‖ * ‖v‖) + (‖D2g‖ * (‖Df‖ * ‖v‖)) * ‖Df‖ := by
        gcongr
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
              (norm_nonneg _))
    _ = (‖D2g‖ * ‖Df‖ ^ 2 + ‖Dg‖ * ‖D2f‖) * ‖v‖ := by ring

end Paper3.SqrtUpper.W
