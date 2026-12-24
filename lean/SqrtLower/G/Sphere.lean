import SphericalAreaIntrinsic
import SqrtLower.G.Planar

/-!
# Node G, part 2: lunes, hemispheres, great circles and the antipodal map on `S²`

All for Chandler's area `sphereArea` (independent of the pole, `sphereArea_eq`). With the pole `p`
the chart is `chartPoint p z = p + (2/(1+|z|²))(T z − p)` (`T = tangentPlane p`), so for `a ⊥ p`,
`⟪a, chartPoint p z⟫ = (2/(1+|z|²)) ⟪T⁻¹a, z⟫` and lunes with edge through `±p` are wedges of the
plane (`Planar.lean`). The antipodal map is `z ↦ −(z̄)⁻¹` in the chart.
-/

noncomputable section

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (chartAreaDensity chartPoint tangentPlane chartPoint_eq_inversion
  sphereArea integral_sphereArea sphereArea_eq sphereArea_total inversion_area_integral
  chartPoint_lipschitz)

/-- The chart in closed form. -/
lemma chartPoint_formula (p : Point) (z : ℂ) :
    (chartPoint p z : Space) =
      (p : Space) + (2 / (1 + ‖z‖ ^ 2)) • ((tangentPlane p z : Space) - p) := by
  rw [chartPoint_eq_inversion, EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, add_comm]
  congr 2
  have ho : ⟪(p : Space), (tangentPlane p z : Space)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (tangentPlane p z).property
  have hp : ‖(p : Space)‖ = 1 := norm_eq_of_mem_sphere p
  have hT : ‖(tangentPlane p z : Space)‖ = ‖z‖ := by
    rw [← Submodule.coe_norm, LinearIsometryEquiv.norm_map]
  have hd : dist (tangentPlane p z : Space) (p : Space) ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT, hp,
      real_inner_comm, ho]
    ring
  rw [div_pow, Real.sq_sqrt (by norm_num), hd]

/-- The plane vector of `a ⊥ p`. -/
def pv (p : Point) (a : Space) (ha : ⟪(p : Space), a⟫ = 0) : ℂ :=
  (tangentPlane p).symm ⟨a, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ha⟩

lemma inner_pv (p : Point) {a : Space} (ha : ⟪(p : Space), a⟫ = 0) (z : ℂ) :
    ⟪pv p a ha, z⟫ = ⟪a, (tangentPlane p z : Space)⟫ := by
  rw [← LinearIsometryEquiv.inner_map_map (tangentPlane p), pv, LinearIsometryEquiv.apply_symm_apply,
    Submodule.coe_inner]

lemma inner_chartPoint (p : Point) {a : Space} (ha : ⟪(p : Space), a⟫ = 0) (z : ℂ) :
    ⟪a, (chartPoint p z : Space)⟫ = (2 / (1 + ‖z‖ ^ 2)) * ⟪pv p a ha, z⟫ := by
  rw [chartPoint_formula, inner_add_right, inner_smul_right, inner_sub_right,
    real_inner_comm (p : Space) a, ha, inner_pv]
  ring

lemma pv_ne_zero (p : Point) {a : Space} (ha : ⟪(p : Space), a⟫ = 0) (h : a ≠ 0) : pv p a ha ≠ 0 := by
  intro h0
  apply h
  have := congrArg (fun w => ((tangentPlane p w : _) : Space)) h0
  simpa [pv] using this

lemma angle_pv (p : Point) {a b : Space} (ha : ⟪(p : Space), a⟫ = 0) (hb : ⟪(p : Space), b⟫ = 0) :
    InnerProductGeometry.angle (pv p a ha) (pv p b hb) = InnerProductGeometry.angle a b := by
  unfold InnerProductGeometry.angle
  have hn : ∀ (c : Space) (hc : ⟪(p : Space), c⟫ = 0), ‖pv p c hc‖ = ‖c‖ := by
    intro c hc
    rw [pv, LinearIsometryEquiv.norm_map, Submodule.coe_norm]
  rw [hn, hn]
  congr 2
  rw [pv, pv, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]

/-- **Lunes.** For `a, b ≠ 0` orthogonal to a unit vector `p`,
`σ{y : 0 < ⟪a, y⟫, 0 < ⟪b, y⟫} = 2(π − ∠(a, b))`. -/
theorem lune_area (q p : Point) {a b : Space} (ha : ⟪(p : Space), a⟫ = 0)
    (hb : ⟪(p : Space), b⟫ = 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (sphereArea q).real {y : Point | 0 < ⟪a, (y : Space)⟫ ∧ 0 < ⟪b, (y : Space)⟫} =
      2 * (π - InnerProductGeometry.angle a b) := by
  have hS : MeasurableSet {y : Point | 0 < ⟪a, (y : Space)⟫ ∧ 0 < ⟪b, (y : Space)⟫} := by
    have h1 : IsOpen {y : Point | 0 < ⟪a, (y : Space)⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    have h2 : IsOpen {y : Point | 0 < ⟪b, (y : Space)⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    exact (h1.inter h2).measurableSet
  rw [sphereArea_eq q p, ← integral_indicator_one hS,
    integral_sphereArea p (measurable_one.indicator hS)]
  rw [← angle_pv p ha hb, ← wedge_integral (pv_ne_zero p ha ha0) (pv_ne_zero p hb hb0)]
  congr 1; ext z
  congr 1
  have hc : 0 < 2 / (1 + ‖z‖ ^ 2) := by positivity
  simp only [indicator, mem_setOf_eq, wedge, inner_chartPoint p ha, inner_chartPoint p hb,
    mul_pos_iff_of_pos_left hc, Pi.one_apply]

/-- **Hemispheres.** For `a ≠ 0` orthogonal to some unit vector `p`, `σ{0 < ⟪a, y⟫} = 2π`. -/
theorem hemi_area (q p : Point) {a : Space} (ha : ⟪(p : Space), a⟫ = 0) (ha0 : a ≠ 0) :
    (sphereArea q).real {y : Point | 0 < ⟪a, (y : Space)⟫} = 2 * π := by
  have h := lune_area q p ha ha ha0 ha0
  simp only [and_self, InnerProductGeometry.angle_self ha0, sub_zero] at h
  exact h

/-- **Great circles are null.** -/
theorem great_circle_null (q p : Point) {a : Space} (ha : ⟪(p : Space), a⟫ = 0) (ha0 : a ≠ 0) :
    sphereArea q {y : Point | ⟪a, (y : Space)⟫ = 0} = 0 := by
  have hpos := hemi_area q p ha ha0
  have hneg := hemi_area q p (a := -a) (by rw [inner_neg_right, ha, neg_zero]) (neg_ne_zero.mpr ha0)
  have hc : Continuous fun y : Point => ⟪a, (y : Space)⟫ := continuous_const.inner continuous_subtype_val
  have m1 : MeasurableSet {y : Point | 0 < ⟪a, (y : Space)⟫} := (isOpen_lt continuous_const hc).measurableSet
  have m2 : MeasurableSet {y : Point | ⟪a, (y : Space)⟫ < 0} := (isOpen_lt hc continuous_const).measurableSet
  have m3 : MeasurableSet {y : Point | ⟪a, (y : Space)⟫ = 0} := (isClosed_eq hc continuous_const).measurableSet
  have e2 : {y : Point | 0 < ⟪-a, (y : Space)⟫} = {y : Point | ⟪a, (y : Space)⟫ < 0} := by
    ext y; simp [inner_neg_left]
  rw [e2] at hneg
  have hu : (univ : Set Point) = ({y : Point | 0 < ⟪a, (y : Space)⟫} ∪
      {y : Point | ⟪a, (y : Space)⟫ < 0}) ∪ {y : Point | ⟪a, (y : Space)⟫ = 0} := by
    ext y; simp only [mem_univ, mem_union, mem_setOf_eq, true_iff]
    rcases lt_trichotomy 0 ⟪a, (y : Space)⟫ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have d1 : Disjoint {y : Point | 0 < ⟪a, (y : Space)⟫} {y : Point | ⟪a, (y : Space)⟫ < 0} :=
    Set.disjoint_left.mpr fun y h1 h2 => by simp only [mem_setOf_eq] at h1 h2; linarith
  have d2 : Disjoint ({y : Point | 0 < ⟪a, (y : Space)⟫} ∪ {y : Point | ⟪a, (y : Space)⟫ < 0})
      {y : Point | ⟪a, (y : Space)⟫ = 0} := by
    refine Set.disjoint_left.mpr fun y h1 h2 => ?_
    simp only [mem_union, mem_setOf_eq] at h1 h2
    rcases h1 with h | h <;> linarith
  have htot := sphereArea_total q
  rw [hu, measureReal_union d2 m3, measureReal_union d1 m2, hpos, hneg] at htot
  have : (sphereArea q).real {y : Point | ⟪a, (y : Space)⟫ = 0} = 0 := by linarith
  rwa [measureReal_eq_zero_iff] at this

/-- The antipode in the chart: `−chartPoint p z = chartPoint p (−(z̄)⁻¹)` for `z ≠ 0`. -/
lemma neg_chartPoint (p : Point) {z : ℂ} (hz : z ≠ 0) :
    -(chartPoint p z : Space) = chartPoint p (-(starRingEnd ℂ z)⁻¹) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r : ℝ := -(‖z‖ ^ 2)⁻¹ with hr
  have hw : -(starRingEnd ℂ z)⁻¹ = (r : ℂ) * z := by
    rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hr]
    push_cast; ring
  have hwn : ‖(r : ℂ) * z‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hr, abs_neg, abs_inv, abs_pow, abs_norm,
      mul_pow, inv_pow]
    field_simp
  have hT : (tangentPlane p ((r : ℂ) * z) : Space) = r • (tangentPlane p z : Space) := by
    rw [← Complex.real_smul, LinearIsometryEquiv.map_smul, Submodule.coe_smul]
  rw [hw, chartPoint_formula, chartPoint_formula, hwn, hT]
  set v := (tangentPlane p z : Space)
  have hs : 0 < ‖z‖ ^ 2 := by positivity
  rw [hr]
  match_scalars <;> field_simp <;> ring

/-- **Antipodal invariance** of the area. -/
theorem area_neg (q : Point) {S : Set Space} (hS : MeasurableSet S) :
    (sphereArea q).real {y : Point | -(y : Space) ∈ S} =
      (sphereArea q).real {y : Point | (y : Space) ∈ S} := by
  have m1 : MeasurableSet {y : Point | -(y : Space) ∈ S} :=
    hS.preimage (continuous_subtype_val.neg).measurable
  have m2 : MeasurableSet {y : Point | (y : Space) ∈ S} :=
    hS.preimage continuous_subtype_val.measurable
  rw [← integral_indicator_one m1, ← integral_indicator_one m2,
    integral_sphereArea q (measurable_one.indicator m1), integral_sphereArea q (measurable_one.indicator m2)]
  set g : ℂ → ℝ := fun z => S.indicator 1 (chartPoint q z : Space) with hg
  have hcp : Continuous fun z : ℂ => (chartPoint q z : Space) :=
    continuous_subtype_val.comp (chartPoint_lipschitz q).continuous
  have e2 : (fun z => chartAreaDensity z * {y : Point | (y : Space) ∈ S}.indicator 1 (chartPoint q z)) =
      fun z => chartAreaDensity z * g z := by
    funext z
    by_cases h : (chartPoint q z : Space) ∈ S <;> simp [hg, indicator, h]
  have e1 : (fun z => chartAreaDensity z * {y : Point | -(y : Space) ∈ S}.indicator 1 (chartPoint q z))
      =ᵐ[volume] fun z => chartAreaDensity z * (fun w => g (-(starRingEnd ℂ w))) z⁻¹ := by
    filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    have h1 := neg_chartPoint q hz
    simp only [map_inv₀]
    by_cases h : -(chartPoint q z : Space) ∈ S
    · have h' := h; rw [h1] at h'; simp [hg, indicator, h, h']
    · have h' := h; rw [h1] at h'; simp [hg, indicator, h, h']
  rw [integral_congr_ae e1]
  refine ((inversion_area_integral (fun w => g (-(starRingEnd ℂ w)))).symm).trans ?_
  rw [e2]
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ) with hL
  have hLz : ∀ z, L z = -(starRingEnd ℂ z) := fun z => rfl
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => chartAreaDensity z * g z)]
  congr 1; ext z
  simp only [hLz]
  congr 1
  rw [chartAreaDensity_eq, chartAreaDensity_eq, norm_neg, Complex.norm_conj]

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
