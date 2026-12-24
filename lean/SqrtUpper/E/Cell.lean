import SqrtUpper.E.Smooth
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Node E: consequences of the definition of a regular cell

For a regular cell `(D, x, E)` of area `A`:
* `RegularCell.integrableOn_E`: `E` is integrable on `D` (`L²` away from `x`, pole bound near `x`);
* `RegularCell.tangent`: `E` is tangent to `S²` almost everywhere on `D` (weak identity with the
  test functions `g · (|v|² − 1)/2` and the fundamental lemma of the calculus of variations);
* `RegularCell.pair_sG`: the weak identity tested with the smoothed kernel,
  `∫_D ⟨E, sG δ y⟩ = 2π sK δ y x − (2π/A) ∫_D sK δ y`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

theorem inner_gradient (f : Space → ℝ) (z v : Space) :
    ⟪v, gradient f z⟫_ℝ = fderiv ℝ f z v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

variable {A : ℝ}

theorem _root_.Paper3.SqrtUpper.RegularCell.integrableOn_E (c : RegularCell A) : IntegrableOn c.E c.D σ := by
  obtain ⟨r, hr, M, hM⟩ := c.pole_bound
  let g : Point → ℝ := fun y => 1 + |M| + (dist y c.x)⁻¹ +
    (c.D \ ball c.x r).indicator (fun y => ‖c.E y‖ ^ 2) y
  have hg : Integrable g (σ.restrict c.D) := by
    refine ((integrable_const _).add ((spherical_reciprocal_integrable pole c.x).restrict)).add ?_
    exact ((c.sq_integrable r hr).integrable_indicator
      (c.measurableSet_D.diff measurableSet_ball)).restrict
  refine hg.mono' c.aestronglyMeasurable_E ?_
  filter_upwards [ae_restrict_mem c.measurableSet_D, ae_restrict_of_ae (ae_ne c.x)] with y hyD hyx
  have h0 : 0 ≤ (c.D \ ball c.x r).indicator (fun y => ‖c.E y‖ ^ 2) y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
  have h1 : 0 ≤ (dist y c.x)⁻¹ := inv_nonneg.mpr dist_nonneg
  by_cases hb : dist y c.x < r
  · have := hM y hyD hyx hb
    have h2 := norm_sub_norm_le (c.E y) (poleGradient c.x y)
    have h3 := poleGradient_norm_le c.x y
    simp only [g]
    linarith [le_abs_self M]
  · have hin : y ∈ c.D \ ball c.x r := ⟨hyD, by simpa [mem_ball] using hb⟩
    simp only [g, Set.indicator_of_mem hin]
    nlinarith [sq_nonneg (‖c.E y‖ - 1), norm_nonneg (c.E y), abs_nonneg M]

/-- `E` is tangent to the sphere almost everywhere on `D`. -/
theorem _root_.Paper3.SqrtUpper.RegularCell.tangent (c : RegularCell A) :
    ∀ᵐ z : Point ∂σ.restrict c.D, ⟪(z : Space), c.E z⟫_ℝ = 0 := by
  -- the weak identity with `φ = g · (|v|² − 1)/2`
  have hw : ∀ g : Space → ℝ, ContDiff ℝ 1 g →
      ∫ z : Point in c.D, g (z : Space) * ⟪(z : Space), c.E z⟫_ℝ ∂σ = 0 := by
    intro g hg
    let q : Space → ℝ := fun v => (‖v‖ ^ 2 - 1) * (1 / 2)
    have hq : ContDiff ℝ 1 q := ((contDiff_id.norm_sq ℝ).sub contDiff_const).mul contDiff_const
    have h := c.weak_div (fun v => g v * q v) (hg.mul hq)
    have hq0 : ∀ z : Point, q z = 0 := by
      intro z; simp [q, norm_eq_of_mem_sphere z]
    have hval : ∀ z : Point, ⟪c.E z, gradient (fun v => g v * q v) (z : Space)⟫_ℝ =
        g z * ⟪(z : Space), c.E z⟫_ℝ := by
      intro z
      rw [inner_gradient]
      have hd1 : HasFDerivAt g (fderiv ℝ g z) (z : Space) :=
        (hg.differentiable (by norm_num) _).hasFDerivAt
      have hd2 : HasFDerivAt q ((1 / 2 : ℝ) • (2 • (innerSL ℝ (z : Space)).comp
          (ContinuousLinearMap.id ℝ Space))) (z : Space) :=
        (((hasFDerivAt_id (z : Space)).norm_sq).sub_const 1).mul_const (1 / 2 : ℝ)
      rw [(hd1.fun_mul hd2).fderiv]
      simp [hq0 z]
    simp only [hval, hq0, mul_zero, integral_zero] at h
    simpa using h
  -- the fundamental lemma on `R³`, for the image of `σ|_D`
  have hemb : MeasurableEmbedding (Subtype.val : Point → Space) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  let f : Space → ℝ := fun v =>
    if h : ‖v‖ = 1 then ⟪v, c.E ⟨v, by simpa using h⟩⟫_ℝ else 0
  have hf : f ∘ Subtype.val = fun z : Point => ⟪(z : Space), c.E z⟫_ℝ := by
    funext z; simp [f, norm_eq_of_mem_sphere z]
  let μ' : Measure Space := Measure.map Subtype.val (σ.restrict c.D)
  have hint : Integrable f μ' := by
    rw [hemb.integrable_map_iff, hf]
    refine c.integrableOn_E.norm.mono'
      (continuous_subtype_val.aestronglyMeasurable.inner c.aestronglyMeasurable_E)
      (ae_of_all _ fun z => ?_)
    have := abs_real_inner_le_norm (z : Space) (c.E z)
    rw [norm_eq_of_mem_sphere z, one_mul] at this
    simpa [Real.norm_eq_abs] using this
  have h0 : ∀ᵐ v ∂μ', f v = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
    intro g hg _
    rw [hemb.integral_map]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hw g (hg.of_le (by norm_cast)))
    change g x • f x = _
    rw [smul_eq_mul, ← congrFun hf x]; rfl
  have h1 := (hemb.ae_map_iff (p := fun v => f v = 0)).mp h0
  filter_upwards [h1] with z hz
  have := congrFun hf z
  simp only [Function.comp] at this
  rw [← this]; exact hz

/-- The weak identity tested with the smoothed kernel. -/
theorem _root_.Paper3.SqrtUpper.RegularCell.pair_sG (c : RegularCell A) {δ : ℝ} (hδ : 0 < δ) (y : Point) :
    ∫ z in c.D, ⟪c.E z, sG δ y z⟫_ℝ ∂σ =
      2 * π * sK δ y c.x - 2 * π / A * ∫ z in c.D, sK δ y z ∂σ := by
  let φ : Space → ℝ := fun v => log (δ ^ 2 + ‖v - (y : Space)‖ ^ 2) * (-1 / 2)
  have hpos : ∀ v : Space, δ ^ 2 + ‖v - (y : Space)‖ ^ 2 ≠ 0 := fun v => by positivity
  have hφ : ContDiff ℝ 1 φ :=
    ((contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).log hpos).mul contDiff_const
  have h := c.weak_div φ hφ
  have hφz : ∀ z : Point, φ z = sK δ y z := by
    intro z; simp [φ, sK, dist_eq_norm, Subtype.dist_eq]; ring
  have hval : ∀ z : Point, ⟪(z : Space), c.E z⟫_ℝ = 0 →
      ⟪c.E z, gradient φ (z : Space)⟫_ℝ = ⟪c.E z, sG δ y z⟫_ℝ := by
    intro z hz
    rw [inner_gradient]
    have hd : HasFDerivAt (fun v : Space => ‖v - (y : Space)‖ ^ 2)
        (2 • (innerSL ℝ ((z : Space) - y)).comp (ContinuousLinearMap.id ℝ Space)) (z : Space) :=
      ((hasFDerivAt_id (z : Space)).sub_const (y : Space)).norm_sq
    have hd2 := ((hd.const_add (δ ^ 2)).log (hpos z)).mul_const (-1 / 2 : ℝ)
    rw [hd2.fderiv]
    simp only [sG]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm (z : Space) (c.E z), hz, Subtype.dist_eq, dist_eq_norm]
    have hz' : ⟪c.E z, (z : Space)⟫_ℝ = 0 := by rw [real_inner_comm]; exact hz
    simp
    rw [hz, real_inner_comm (c.E z) (y : Space)]
    ring
  rw [hφz, setIntegral_congr_fun c.measurableSet_D (fun z _ => hφz z)] at h
  rw [← h]
  refine setIntegral_congr_ae c.measurableSet_D ?_
  have ht := c.tangent
  rw [ae_restrict_iff' c.measurableSet_D] at ht
  filter_upwards [ht] with z hz hzD
  exact (hval z (hz hzD)).symm

end Paper3.SqrtUpper.E
