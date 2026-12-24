/-
Node C, sphere side: the area formula for a `CellChart`.

`Measure.map (toPoint c) (volume.restrict (hexAt A c.p)) = σ.restrict c.image` (`map_eq`), from
the stereographic description of `σ` (`integral_sphereArea`), the chart `Φ = coordinateExtension q ∘ Ψ`,
`|det DΦ| · chartAreaDensity ∘ Φ = 1` (conformality of the chart and `gram_det`), and Mathlib's
change of variables. Consequences: `integral_image`, `integrableOn_image_iff`, `area`,
`pushField`.
-/
import SqrtUpper.C.SphereHex

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace

variable {A : ℝ}

theorem clm_det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

theorem inner_eq_one_iff (q v : Point) : ⟪(q : Space), (v : Space)⟫_ℝ = 1 ↔ v = q := by
  constructor
  · intro h
    apply Subtype.ext
    have := spherical_chord_sq q v
    rw [real_inner_comm] at h
    have hd : dist v q ^ 2 = 0 := by rw [this, h]; ring
    exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

/-- The planar chart `Φ = coordinateExtension q ∘ Ψ`. -/
def planar (c : CellChart A) (q : Point) (z : ℂ) : ℂ := coordinateExtension q (c.Ψ z)

section Chart

variable (c : CellChart A) (q : Point) {z : ℂ} (hz : z ∈ c.U) (hq : toPoint c z ≠ q)
include hz hq

theorem planar_contDiffAt : ContDiffAt ℝ 2 (planar c q) z := by
  have hv : ⟪(q : Space), c.Ψ z⟫_ℝ ≠ 1 := by
    rw [← coe_toPoint c hz]; intro h; exact hq ((inner_eq_one_iff _ _).mp h)
  exact (coordinateExtension_smooth q hv).comp z (c.contDiffOn.contDiffAt (c.isOpen_U.mem_nhds hz))

theorem planar_eventually : c.Ψ =ᶠ[𝓝 z] sphereEmbedding q ∘ planar c q := by
  have hcont : ContinuousAt (toPoint c) z :=
    (continuousOn_toPoint c).continuousAt (c.isOpen_U.mem_nhds hz)
  filter_upwards [c.isOpen_U.mem_nhds hz, hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hq)] with w hw hne
  simp only [Function.comp_apply, sphereEmbedding, planar]
  rw [← coe_toPoint c hw, chartPoint_coordinateExtension q _ hne]

theorem planar_fderiv :
    fderiv ℝ c.Ψ z = (chartDifferential q (planar c q z)).comp (fderiv ℝ (planar c q) z) := by
  have h1 := ((planar_contDiffAt c q hz hq).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((sphereEmbedding_smooth q).differentiable (by norm_num) (planar c q z)).hasFDerivAt
  exact ((h2.comp z h1).congr_of_eventuallyEq (planar_eventually c q hz hq)).fderiv

theorem planar_det : |(fderiv ℝ (planar c q) z).det| * chartAreaDensity (planar c q z) = 1 := by
  have hg := gram_det c hz
  rw [planar_fderiv c q hz hq] at hg
  simp only [ContinuousLinearMap.comp_apply] at hg
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, chartDifferential_inner,
    chartDifferential_inner, chartDifferential_inner] at hg
  set L := fderiv ℝ (planar c q) z
  set f := chartFactor (planar c q z)
  have hd : chartAreaDensity (planar c q z) = f ^ 2 := rfl
  rw [clm_det_complex, hd]
  simp only [Complex.inner] at hg
  set a := L 1
  set b := L Complex.I
  have key : ((a.re * b.im - a.im * b.re) * f ^ 2) ^ 2 = 1 := by
    rw [← hg]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hpos : 0 ≤ |a.re * b.im - a.im * b.re| * f ^ 2 := by positivity
  have : (|a.re * b.im - a.im * b.re| * f ^ 2) ^ 2 = 1 := by
    rw [← key, mul_pow, mul_pow, sq_abs]
  nlinarith [this, hpos]

end Chart

open Classical in
/-- A globally measurable version of `toPoint` on the hexagon. -/
def toPointM (c : CellChart A) : ℂ → Point :=
  (hexAt A c.p).piecewise (toPoint c) (fun _ => pole)

open Classical in
theorem measurable_toPointM (c : CellChart A) : Measurable (toPointM c) := by
  classical
  exact ContinuousOn.measurable_piecewise ((continuousOn_toPoint c).mono c.hex_subset)
    continuousOn_const (hexAt_isClosed A c.p).measurableSet

open Classical in
theorem preimage_eq (c : CellChart A) (B : Set Point) :
    hexAt A c.p ∩ toPoint c ⁻¹' B = hexAt A c.p ∩ toPointM c ⁻¹' B := by
  ext z
  simp only [mem_inter_iff, mem_preimage, toPointM]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [piecewise_eq_of_mem _ _ _ h1]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [piecewise_eq_of_mem _ _ _ h1] at h2⟩

theorem measurableSet_preimage (c : CellChart A) {B : Set Point} (hB : MeasurableSet B) :
    MeasurableSet (hexAt A c.p ∩ toPoint c ⁻¹' B) := by
  rw [preimage_eq]
  exact (hexAt_isClosed A c.p).measurableSet.inter (measurable_toPointM c hB)

theorem aemeasurable_toPoint (c : CellChart A) :
    AEMeasurable (toPoint c) (volume.restrict (hexAt A c.p)) :=
  ((continuousOn_toPoint c).mono c.hex_subset).aemeasurable (hexAt_isClosed A c.p).measurableSet

/-- `σ(D ∩ B) = |hexAt ∩ Ψ⁻¹B|`. -/
theorem measureReal_image_inter (hA : 0 < A) (c : CellChart A) {B : Set Point} (hB : MeasurableSet B) :
    σ.real (c.image ∩ B) = volume.real (hexAt A c.p ∩ toPoint c ⁻¹' B) := by
  set q : Point := pole
  set T := hexAt A c.p ∩ toPoint c ⁻¹' (B \ {q}) with hT
  have hTm : MeasurableSet T := measurableSet_preimage c (hB.diff (measurableSet_singleton q))
  have hS : MeasurableSet (c.image ∩ B) := (measurableSet_image hA c).inter hB
  have hpre : chartPoint q ⁻¹' (c.image ∩ B) = planar c q '' T := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨hw, hwB⟩
      rw [image_eq] at hw
      obtain ⟨z, hz, hzw⟩ := hw
      refine ⟨z, ⟨hz, ?_⟩, ?_⟩
      · rw [mem_preimage, hzw]; exact ⟨hwB, chartPoint_ne_pole q w⟩
      · simp only [planar]; rw [← coe_toPoint c (c.hex_subset hz), hzw, coordinateExtension_chartPoint]
    · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
      have hzU := c.hex_subset hz
      have he : chartPoint q (planar c q z) = toPoint c z := by
        simp only [planar]; rw [← coe_toPoint c hzU, chartPoint_coordinateExtension q _ hzB.2]
      rw [he]; exact ⟨toPoint_mem_image c hz, hzB.1⟩
  have hinj : InjOn (planar c q) T := by
    intro z hz w hw h
    have e : ∀ u ∈ T, chartPoint q (planar c q u) = toPoint c u := by
      intro u hu
      simp only [planar]; rw [← coe_toPoint c (c.hex_subset hu.1), chartPoint_coordinateExtension q _ hu.2.2]
    apply toPoint_injOn c (c.hex_subset hz.1) (c.hex_subset hw.1)
    rw [← e z hz, ← e w hw, h]
  have hder : ∀ z ∈ T, HasFDerivWithinAt (planar c q) (fderiv ℝ (planar c q) z) T z := fun z hz =>
    ((planar_contDiffAt c q (c.hex_subset hz.1) hz.2.2).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hσ : σ = sphereArea q := rfl
  have hmS : Measurable ((c.image ∩ B).indicator (1 : Point → ℝ)) := measurable_const.indicator hS
  rw [← integral_indicator_one hS, hσ, integral_sphereArea q hmS]
  have h1 : (fun w => chartAreaDensity w * (c.image ∩ B).indicator (1 : Point → ℝ) (chartPoint q w)) =
      (chartPoint q ⁻¹' (c.image ∩ B)).indicator chartAreaDensity := by
    funext w
    by_cases hw : chartPoint q w ∈ c.image ∩ B
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ chartPoint q ⁻¹' (c.image ∩ B) from hw),
        Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ chartPoint q ⁻¹' (c.image ∩ B) from hw),
        mul_zero]
  rw [h1, integral_indicator (hS.preimage (chartPoint_lipschitz q).continuous.measurable), hpre,
    integral_image_eq_integral_abs_det_fderiv_smul volume hTm hder hinj]
  rw [setIntegral_congr_fun hTm (g := fun _ => (1 : ℝ)) (fun z hz => by
      simp only [smul_eq_mul]; exact planar_det c q (c.hex_subset hz.1) hz.2.2)]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  -- remove the at most one point with `Ψ z = q`
  have hsub : (hexAt A c.p ∩ toPoint c ⁻¹' {q}).Subsingleton := by
    intro z hz w hw
    exact toPoint_injOn c (c.hex_subset hz.1) (c.hex_subset hw.1) (hz.2.trans hw.2.symm)
  have hnull := hsub.measure_zero (volume : Measure ℂ)
  have hU : hexAt A c.p ∩ toPoint c ⁻¹' B = T ∪ (hexAt A c.p ∩ toPoint c ⁻¹' B ∩ toPoint c ⁻¹' {q}) := by
    ext z; simp only [hT, mem_union, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_singleton_iff]; tauto
  have hle : volume (hexAt A c.p ∩ toPoint c ⁻¹' B ∩ toPoint c ⁻¹' {q}) = 0 :=
    measure_mono_null (fun z (hz : z ∈ hexAt A c.p ∩ toPoint c ⁻¹' B ∩ toPoint c ⁻¹' {q}) =>
      (⟨hz.1.1, hz.2⟩ : z ∈ hexAt A c.p ∩ toPoint c ⁻¹' {q})) hnull
  have hEq : volume (hexAt A c.p ∩ toPoint c ⁻¹' B) = volume T := by
    apply le_antisymm
    · rw [hU]
      exact (measure_union_le _ _).trans (by rw [hle, add_zero])
    · exact measure_mono (fun z (hz : z ∈ T) => (⟨hz.1, hz.2.1⟩ : z ∈ hexAt A c.p ∩ toPoint c ⁻¹' B))
  rw [measureReal_def, measureReal_def, hEq]

/-! ### The area formula as an equality of measures -/

/-- **Area formula.** `Ψ` pushes Lebesgue measure on `hexAt A p` to `σ` on the cell. -/
theorem map_eq (hA : 0 < A) (c : CellChart A) :
    Measure.map (toPoint c) (volume.restrict (hexAt A c.p)) = σ.restrict c.image := by
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_toPoint c) hB,
    Measure.restrict_apply' (hexAt_isClosed A c.p).measurableSet, Measure.restrict_apply hB,
    inter_comm B, inter_comm (toPoint c ⁻¹' B)]
  have h := measureReal_image_inter hA c hB
  rw [measureReal_def, measureReal_def] at h
  have h1 : σ (c.image ∩ B) ≠ ⊤ := measure_ne_top _ _
  have h2 : volume (hexAt A c.p ∩ toPoint c ⁻¹' B) ≠ ⊤ :=
    ne_top_of_le_ne_top (hexAt_compact hA c.p).measure_lt_top.ne (measure_mono inter_subset_left)
  exact ((ENNReal.toReal_eq_toReal_iff' h1 h2).mp h).symm

theorem integral_image (hA : 0 < A) (c : CellChart A) (g : Point → ℝ)
    (hg : AEStronglyMeasurable g (σ.restrict c.image)) :
    (∫ y in c.image, g y ∂σ) = ∫ z in hexAt A c.p, g (toPoint c z) := by
  rw [← map_eq hA c] at hg ⊢
  exact integral_map (aemeasurable_toPoint c) hg

theorem integrableOn_image_iff (hA : 0 < A) (c : CellChart A) {g : Point → ℝ}
    (hg : AEStronglyMeasurable g (σ.restrict c.image)) :
    IntegrableOn g c.image σ ↔ IntegrableOn (fun z => g (toPoint c z)) (hexAt A c.p) := by
  unfold IntegrableOn
  rw [← map_eq hA c] at hg ⊢
  exact integrable_map_measure hg (aemeasurable_toPoint c)

open Classical in
theorem indicator_toPoint (c : CellChart A) {S : Set Point} (g : Point → ℝ) :
    ∀ z ∈ hexAt A c.p, S.indicator g (toPoint c z) =
      (toPointM c ⁻¹' S).indicator (fun z => g (toPoint c z)) z := by
  intro z hz
  have e : toPointM c z = toPoint c z := by simp [toPointM, piecewise_eq_of_mem _ _ _ hz]
  by_cases h : toPoint c z ∈ S
  · rw [indicator_of_mem h, indicator_of_mem (show z ∈ toPointM c ⁻¹' S by rw [mem_preimage, e]; exact h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ toPointM c ⁻¹' S by rw [mem_preimage, e]; exact h)]

theorem integral_image_inter (hA : 0 < A) (c : CellChart A) {S : Set Point} (hS : MeasurableSet S)
    (g : Point → ℝ) (hg : AEStronglyMeasurable g (σ.restrict c.image)) :
    (∫ y in c.image ∩ S, g y ∂σ) = ∫ z in hexAt A c.p ∩ toPoint c ⁻¹' S, g (toPoint c z) := by
  have hH := (hexAt_isClosed A c.p).measurableSet
  rw [← setIntegral_indicator hS, integral_image hA c _ (hg.indicator hS),
    setIntegral_congr_fun hH (indicator_toPoint c g), setIntegral_indicator (measurable_toPointM c hS),
    preimage_eq]

theorem integrableOn_image_inter_iff (hA : 0 < A) (c : CellChart A) {S : Set Point} (hS : MeasurableSet S)
    {g : Point → ℝ} (hg : AEStronglyMeasurable g (σ.restrict c.image)) :
    IntegrableOn g (c.image ∩ S) σ ↔
      IntegrableOn (fun z => g (toPoint c z)) (hexAt A c.p ∩ toPoint c ⁻¹' S) := by
  have hH := (hexAt_isClosed A c.p).measurableSet
  have e1 : IntegrableOn g (c.image ∩ S) σ ↔ IntegrableOn (S.indicator g) c.image σ := by
    rw [IntegrableOn, IntegrableOn, integrable_indicator_iff hS, IntegrableOn,
      Measure.restrict_restrict hS, inter_comm]
  rw [e1, integrableOn_image_iff hA c (hg.indicator hS), preimage_eq]
  rw [integrableOn_congr_fun (indicator_toPoint c g) hH, IntegrableOn,
    integrable_indicator_iff (measurable_toPointM c hS), IntegrableOn, Measure.restrict_restrict
      (measurable_toPointM c hS), inter_comm]
  rfl

theorem area (hA : 0 < A) (c : CellChart A) : σ.real c.image = A := by
  have h := measureReal_image_inter hA c MeasurableSet.univ
  rw [inter_univ, preimage_univ, inter_univ, volume_hexAt hA] at h
  exact h

/-! ### The pushed-forward field -/

/-- `E(Ψ z) = DΨ(z) F(z)` on the cell, `0` elsewhere. -/
def pushField (c : CellChart A) (F : ℂ → ℂ) : Point → Space :=
  Function.extend (fun z : ↥(hexAt A c.p) => toPoint c z) (fun z => fderiv ℝ c.Ψ z (F z)) 0

theorem toPoint_sub_injective (c : CellChart A) :
    Function.Injective (fun z : ↥(hexAt A c.p) => toPoint c z) := fun a b h =>
  Subtype.ext (toPoint_injOn c (c.hex_subset a.2) (c.hex_subset b.2) h)

theorem pushField_apply (c : CellChart A) (F : ℂ → ℂ) {z : ℂ} (hz : z ∈ hexAt A c.p) :
    pushField c F (toPoint c z) = fderiv ℝ c.Ψ z (F z) :=
  (toPoint_sub_injective c).extend_apply _ _ ⟨z, hz⟩

theorem measurableEmbedding_toPoint (hA : 0 < A) (c : CellChart A) :
    MeasurableEmbedding (fun z : ↥(hexAt A c.p) => toPoint c z) := by
  haveI : CompactSpace ↥(hexAt A c.p) := isCompact_iff_compactSpace.mp (hexAt_compact hA c.p)
  have hc : Continuous (fun z : ↥(hexAt A c.p) => toPoint c z) :=
    ((continuousOn_toPoint c).mono c.hex_subset).restrict
  exact (hc.isClosedEmbedding (toPoint_sub_injective c)).measurableEmbedding

theorem measurable_pushField (hA : 0 < A) (c : CellChart A) {F : ℂ → ℂ} (hF : Measurable F) :
    Measurable (pushField c F) := by
  have hg : Measurable (fun z : ℂ => fderiv ℝ c.Ψ z (F z)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp ((measurable_fderiv ℝ c.Ψ).prodMk hF)
  exact (measurableEmbedding_toPoint hA c).measurable_extend (hg.comp measurable_subtype_coe)
    measurable_const

/-! ### `x_D` is an interior point -/

theorem mem_interior (_hA : 0 < A) (c : CellChart A) :
    ∃ r > 0, ∀ y : Point, dist y (toPoint c c.p) < r → y ∈ c.image := by
  set x := toPoint c c.p
  set q : Point := -x
  have hpU : c.p ∈ c.U := c.hex_subset (center_mem_hexAt c.p)
  have hxq : x ≠ q := by
    have h := chartPoint_ne_pole x 0
    rw [chartPoint_zero] at h
    exact fun e => h e.symm
  have hd := planar_contDiffAt c q hpU hxq
  set L := fderiv ℝ (planar c q) c.p
  have hdet : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    intro h0
    have := planar_det c q hpU hxq
    rw [show L.det = LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) from rfl, h0, abs_zero, zero_mul] at this
    exact zero_ne_one this
  set e := (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) hdet).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = L := by ext v; rfl
  have hstrict : HasStrictFDerivAt (planar c q) (e : ℂ →L[ℝ] ℂ) c.p := by
    rw [he]; exact hd.hasStrictFDerivAt (by norm_num)
  have hmap := hstrict.map_nhds_eq_of_equiv
  have hcp : ContinuousAt (toPoint c) c.p := (continuousOn_toPoint c).continuousAt (c.isOpen_U.mem_nhds hpU)
  set H := hexAt A c.p ∩ {z | toPoint c z ≠ q}
  have hH : H ∈ 𝓝 c.p := inter_mem (hexAt_mem_nhds c.p) (hcp.preimage_mem_nhds (isOpen_ne.mem_nhds hxq))
  have himg : planar c q '' H ∈ 𝓝 (planar c q c.p) := by rw [← hmap]; exact image_mem_map hH
  have hinner : ⟪(q : Space), (x : Space)⟫_ℝ ≠ 1 := fun h => hxq ((inner_eq_one_iff q x).mp h)
  have hce : ContinuousAt (fun y : Point => coordinateExtension q (y : Space)) x :=
    ((coordinateExtension_smooth q hinner).continuousAt).comp continuous_subtype_val.continuousAt
  have hval : coordinateExtension q (x : Space) = planar c q c.p := by
    simp only [planar, x]; rw [coe_toPoint c hpU]
  have hV : {y : Point | coordinateExtension q (y : Space) ∈ planar c q '' H} ∩ {y | y ≠ q} ∈ 𝓝 x := by
    refine inter_mem (hce.preimage_mem_nhds ?_) (isOpen_ne.mem_nhds hxq)
    rw [hval]; exact himg
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨⟨z, hzH, hz⟩, hyq⟩ := hball (mem_ball.mpr hy)
  have hzU := c.hex_subset hzH.1
  have : y = toPoint c z := by
    rw [← chartPoint_coordinateExtension q y hyq, ← hz]
    simp only [planar]; rw [← coe_toPoint c hzU, chartPoint_coordinateExtension q _ hzH.2]
  rw [this]; exact toPoint_mem_image c hzH.1

end Paper3.SqrtUpper.C
