import SqrtLimit.U.Defs
import SqrtUpper.C.Sphere

/-!
# `GlueProp`, part 1: rotations

`Rot`: a linear isometry of `R³` that preserves `tripleProduct`; `rotTo E F` maps the frame `E` to the frame `F`.
Rotations act on frames, points, cell charts, packings; `σ` is invariant (`σ_rot`: the characteristic function of `σ`
depends only on the norm), and so is `Spread`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoN rhoOf cellArea hexAt CellChart CellPacking CoveredBy tripleProduct pole)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (transport IsLat)
open Paper3.SqrtUpper.A3 (wallChart)

/-- A rotation of `R³`. -/
structure Rot where
  L : Space ≃ₗᵢ[ℝ] Space
  det : ∀ a b c, tripleProduct (L a) (L b) (L c) = tripleProduct a b c

/-- The coordinates of `x` in `E`, used in `F`. -/
def comb (E F : Frame) (x : Space) : Space := ⟪x, E.u⟫_ℝ • F.u + ⟪x, E.v⟫_ℝ • F.v + ⟪x, E.w⟫_ℝ • F.w

theorem comb_comb (E F : Frame) (x : Space) : comb F E (comb E F x) = x := by
  unfold comb
  rw [F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]
  exact (E.expand x).symm

theorem comb_norm (E F : Frame) (x : Space) : ‖comb E F x‖ = ‖x‖ := by
  have h1 := F.norm_comb ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ
  have h2 := E.norm_comb ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ
  rw [← E.expand x] at h2
  have : ‖comb E F x‖ ^ 2 = ‖x‖ ^ 2 := by rw [comb, h1, h2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- The rotation that maps `E` to `F`. -/
def rotTo (E F : Frame) : Rot where
  L := LinearIsometryEquiv.mk
    { toFun := comb E F
      map_add' := fun x y => by simp only [comb, inner_add_left, add_smul]; abel
      map_smul' := fun c x => by
        simp only [comb, inner_smul_left, RCLike.conj_to_real, mul_smul, smul_add, RingHom.id_apply]
      invFun := comb F E
      left_inv := comb_comb E F
      right_inv := comb_comb F E } (comb_norm E F)
  det := fun a b c => by
    show tripleProduct (comb E F a) (comb E F b) (comb E F c) = _
    conv_rhs => rw [E.expand a, E.expand b, E.expand c]
    rw [E.triple_comb, comb, comb, comb, F.triple_comb]

theorem rotTo_apply (E F : Frame) (x : Space) : (rotTo E F).L x = comb E F x := rfl

namespace Rot

variable (g : Rot)

theorem inner_L (x y : Space) : ⟪g.L x, g.L y⟫_ℝ = ⟪x, y⟫_ℝ := g.L.inner_map_map x y

theorem inner_symm (x y : Space) : ⟪x, g.L y⟫_ℝ = ⟪g.L.symm x, y⟫_ℝ := by
  rw [← g.inner_L (g.L.symm x) y, g.L.apply_symm_apply]

/-- The rotated frame. -/
def frame (F : Frame) : Frame :=
  Paper3.SqrtUpper.A.Frame.ofOrtho (g.L F.u) (g.L F.v) (g.L F.w)
    (by rw [g.inner_L, F.uu]) (by rw [g.inner_L, F.vv]) (by rw [g.inner_L, F.ww])
    (by rw [g.inner_L, F.uv]) (by rw [g.inner_L, F.uw]) (by rw [g.inner_L, F.vw])
    (by rw [g.det, F.det])

@[simp] theorem frame_u (F : Frame) : (g.frame F).u = g.L F.u := rfl
@[simp] theorem frame_v (F : Frame) : (g.frame F).v = g.L F.v := rfl
@[simp] theorem frame_w (F : Frame) : (g.frame F).w = g.L F.w := rfl

/-- The inverse rotation. -/
def inv : Rot where
  L := g.L.symm
  det := fun a b c => by
    conv_rhs => rw [← g.L.apply_symm_apply a, ← g.L.apply_symm_apply b, ← g.L.apply_symm_apply c]
    rw [g.det]

theorem frame_Ψ (F : Frame) (z : ℂ) : (g.frame F).Ψ z = g.L (F.Ψ z) := by
  simp only [Paper3.SqrtUpper.P1.Frame.Ψ, frame_u, frame_v, frame_w, map_add, map_smul]

theorem frame_arc (F : Frame) (t : ℝ) : arc (g.frame F) t = g.L (arc F t) := g.frame_Ψ F _

/-- The action on `S²`. -/
def pt : Point ≃ᵢ Point where
  toFun y := ⟨g.L y, by simp⟩
  invFun y := ⟨g.L.symm y, by simp⟩
  left_inv y := Subtype.ext (g.L.symm_apply_apply _)
  right_inv y := Subtype.ext (g.L.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq]; exact g.L.dist_map _ _

@[simp] theorem coe_pt (y : Point) : (g.pt y : Space) = g.L y := rfl
@[simp] theorem coe_pt_symm (y : Point) : (g.pt.symm y : Space) = g.L.symm y := rfl

/-! ### Invariance of the area -/

theorem distLaw (x x' : Point) : Measure.map (fun y => dist y x) σ = Measure.map (fun y => dist y x') σ := by
  apply Measure.ext
  intro s hs
  have hf : Measurable (s.indicator (fun _ : ℝ => (1 : ℝ))) := measurable_const.indicator hs
  have h := (radial_kernel_area pole x _ hf).trans (radial_kernel_area pole x' _ hf).symm
  have k (a : Point) : (∫ y, s.indicator (fun _ : ℝ => (1 : ℝ)) (dist y a) ∂sphereArea pole) =
      (σ.map (fun y => dist y a)).real s := by
    rw [← integral_map (φ := fun y : Point => dist y a) (μ := sphereArea pole)
      (f := s.indicator (fun _ : ℝ => (1 : ℝ)))
      (continuous_id.dist continuous_const).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_indicator hs]
    simp [Measure.real, σ]
  rw [k, k] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem charFun_σ (v : Space) (x : Point) (hx : ‖v‖ • (x : Space) = v) :
    charFun (σ.map (Subtype.val : Point → Space)) v =
      ∫ t, Complex.exp (((‖v‖ * (1 - t ^ 2 / 2) : ℝ) : ℂ) * Complex.I) ∂(Measure.map (fun y => dist y x) σ) := by
  have h (y : Point) : ⟪(y : Space), v⟫_ℝ = ‖v‖ * (1 - dist y x ^ 2 / 2) := by
    have he := spherical_chord_sq x y
    calc _ = ⟪(y : Space), ‖v‖ • (x : Space)⟫_ℝ := by rw [hx]
      _ = _ := by rw [real_inner_smul_right]; congr 1; linarith
  have hF : Continuous fun t : ℝ => Complex.exp (((‖v‖ * (1 - t ^ 2 / 2) : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply, integral_map measurable_subtype_coe.aemeasurable (by fun_prop),
    integral_map (φ := fun y : Point => dist y x) (continuous_id.dist continuous_const).measurable.aemeasurable
      hF.aestronglyMeasurable]
  simp only [h]

theorem map_σ : σ.map g.pt = σ := by
  have hm : Measurable g.pt := g.pt.continuous.measurable
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : Space)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext v
  obtain ⟨x, hx⟩ : ∃ x : Point, ‖v‖ • (x : Space) = v := by
    by_cases hv : v = 0
    · exact ⟨pole, by simp [hv]⟩
    · exact ⟨⟨NormedSpace.normalize v, by
        rw [mem_sphere_zero_iff_norm]; exact NormedSpace.norm_normalize hv⟩,
        NormedSpace.norm_smul_normalize v⟩
  have hx' : ‖g.L.symm v‖ • (g.pt.symm x : Space) = g.L.symm v := by
    rw [g.L.symm.norm_map, coe_pt_symm, ← map_smul, hx]
  have e : charFun ((σ.map g.pt).map (Subtype.val : Point → Space)) v =
      charFun (σ.map (Subtype.val : Point → Space)) (g.L.symm v) := by
    rw [Measure.map_map measurable_subtype_coe hm, charFun_apply, charFun_apply,
      integral_map (measurable_subtype_coe.comp hm).aemeasurable (by fun_prop),
      integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, coe_pt]
    rw [real_inner_comm, g.inner_symm, real_inner_comm]
  rw [e, charFun_σ _ _ hx', charFun_σ _ _ hx, g.L.symm.norm_map, distLaw (g.pt.symm x) x]

theorem σ_image (S : Set Point) : σ (g.pt '' S) = σ S := by
  have h : g.pt '' S = g.pt.symm ⁻¹' S := g.pt.toEquiv.image_eq_preimage_symm S
  have h2 : σ (g.pt ⁻¹' (g.pt '' S)) = σ (g.pt '' S) := by
    have := g.pt.toHomeomorph.toMeasurableEquiv.map_apply (μ := σ) (g.pt '' S)
    have h3 := g.map_σ
    change (Measure.map g.pt σ) (g.pt '' S) = σ (g.pt ⁻¹' (g.pt '' S)) at this
    rw [← this, h3]
  rw [← h2, preimage_image_eq _ g.pt.injective]

/-! ### Cells and packings -/

/-- The rotated chart. -/
def chart {A : ℝ} (c : CellChart A) : CellChart A where
  p := c.p
  Ψ := fun z => g.L (c.Ψ z)
  U := c.U
  s := c.s
  o := c.o
  s_nonneg := c.s_nonneg
  o_nonneg := c.o_nonneg
  isOpen_U := c.isOpen_U
  hex_subset := c.hex_subset
  contDiffOn := g.L.contDiff.comp_contDiffOn c.contDiffOn
  injOn := fun z hz w hw h => c.injOn hz hw (g.L.injective h)
  norm_eq_one := fun z hz => by rw [g.L.norm_map, c.norm_eq_one z hz]
  area_preserving := fun z hz => by
    have h : fderiv ℝ (fun z => g.L (c.Ψ z)) z = (g.L : Space →L[ℝ] Space).comp (fderiv ℝ c.Ψ z) :=
      g.L.comp_fderiv
    rw [h]
    exact (g.det _ _ _).trans (c.area_preserving z hz)
  strain := fun z hz v => by
    have h : fderiv ℝ (fun z => g.L (c.Ψ z)) z = (g.L : Space →L[ℝ] Space).comp (fderiv ℝ c.Ψ z) :=
      g.L.comp_fderiv
    have h2 : ‖fderiv ℝ (fun z => g.L (c.Ψ z)) z v‖ = ‖fderiv ℝ c.Ψ z v‖ := by rw [h]; exact g.L.norm_map _
    rw [h2]; exact c.strain z hz v
  strain_lip := fun z hz z' hz' v => by
    have h (z : ℂ) : fderiv ℝ (fun z => g.L (c.Ψ z)) z = (g.L : Space →L[ℝ] Space).comp (fderiv ℝ c.Ψ z) :=
      g.L.comp_fderiv
    have h2 (z : ℂ) : ‖fderiv ℝ (fun z => g.L (c.Ψ z)) z v‖ = ‖fderiv ℝ c.Ψ z v‖ := by
      rw [h]; exact g.L.norm_map _
    rw [h2, h2]; exact c.strain_lip z hz z' hz' v

theorem chart_image {A : ℝ} (c : CellChart A) : (g.chart c).image = g.pt '' c.image := by
  ext y
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨g.pt.symm y, ⟨z, hz, ?_⟩, g.pt.apply_symm_apply y⟩
    rw [coe_pt_symm, ← h]; exact (g.L.symm_apply_apply _).symm
  · rintro ⟨x, ⟨z, hz, h⟩, rfl⟩
    exact ⟨z, hz, by rw [coe_pt, ← h]; rfl⟩

theorem latCell_image (A : ℝ) (G : Frame) (p : ℂ) : latCell A (g.frame G) p = g.pt '' latCell A G p := by
  ext y
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨g.pt.symm y, ⟨z, hz, ?_⟩, g.pt.apply_symm_apply y⟩
    rw [coe_pt_symm, ← h, frame_Ψ]; exact (g.L.symm_apply_apply _).symm
  · rintro ⟨x, ⟨z, hz, h⟩, rfl⟩
    exact ⟨z, hz, by rw [coe_pt, ← h, frame_Ψ]⟩

/-- The rotated packing. -/
def packing {A : ℝ} (pk : CellPacking A) : CellPacking A where
  m := pk.m
  chart := fun j => g.chart (pk.chart j)
  null_inter := fun i j hij => by
    rw [chart_image, chart_image, ← image_inter g.pt.injective, g.σ_image]; exact pk.null_inter i j hij

theorem packing_rest {A : ℝ} (pk : CellPacking A) : (g.packing pk).rest = g.pt '' pk.rest := by
  unfold CellPacking.rest
  rw [image_compl_eq g.pt.bijective, image_iUnion]
  congr 1
  exact iUnion_congr fun j => g.chart_image _

theorem spread {c₀ ρ : ℝ} {P : Set Point} {B : ℝ} (h : Spread c₀ ρ P B) : Spread c₀ ρ (g.pt '' P) B := by
  obtain ⟨n, h0, h1, h2⟩ := h
  refine ⟨n, h0, fun i hi => ?_, h2⟩
  obtain ⟨k, S, hS, hd, hk⟩ := h1 i hi
  refine ⟨k, fun j => g.pt '' S j, ?_, fun j => ?_, hk⟩
  · rw [← image_iUnion]; exact image_mono hS
  · rw [g.pt.isometry.diam_image]; exact hd j

end Rot

end Paper3.SqrtLimit.U.GlueAux
