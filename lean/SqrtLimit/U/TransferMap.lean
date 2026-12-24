import SqrtLimit.U.Defs
import SqrtLimit.U.FlatHex

/-!
# Node U, (T), part 1: the wall chart as a `CellChart`, and the area formula on subsets

* `mkChart F t p η`: the hexagon `hexAt a p` in the chart `ζ ↦ wallChart F (ζ + i t)` (`|re ζ| ≤ η`), strain `2η²`.
* `integral_img`, `integrableOn_img`, `aesm_img`: transfer between a measurable subset of the hexagon of a chart and its
  image, for arbitrary functions.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Transfer

open SphericalLogEnergy SphericalLogEnergy.Triangular
open Paper3.SqrtUpper
open Paper3.SqrtUpper.P1 (Frame rhoOf_pos)
open Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.C (toPoint pushField hexAt_isClosed measurableEmbedding_toPoint)

/-! ### The chart -/

/-- The wall chart shifted along the arc. -/
def Psi (F : Frame) (t : ℝ) (ζ : ℂ) : Space := wallChart F (ζ + (t : ℂ) * Complex.I)

variable (F : Frame) (t : ℝ)

theorem shift_re (ζ : ℂ) : (ζ + (t : ℂ) * Complex.I).re = ζ.re := by simp

theorem shift_im (ζ : ℂ) : (ζ + (t : ℂ) * Complex.I).im = ζ.im + t := by simp

theorem fderiv_Psi {ζ : ℂ} (h : |ζ.re| < 1) : fderiv ℝ (Psi F t) ζ = dWall F (ζ + (t : ℂ) * Complex.I) := by
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := wallChart F) (x := ζ) ((t : ℂ) * Complex.I)
  change fderiv ℝ (fun ζ => wallChart F (ζ + (t : ℂ) * Complex.I)) ζ = _
  rw [this, fderiv_wall F (by rwa [shift_re])]

theorem contDiffAt_Psi {ζ : ℂ} (h : |ζ.re| < 1) : ContDiffAt ℝ 2 (Psi F t) ζ :=
  (contDiffAt_wall F (z := ζ + (t : ℂ) * Complex.I) (by rwa [shift_re])).comp ζ
    (contDiffAt_id.add contDiffAt_const)

/-- The domain of the charts. -/
def domU : Set ℂ := {ζ | |ζ.re| < 1 / 2 ∧ |ζ.im| < 1}

theorem isOpen_domU : IsOpen domU :=
  (isOpen_lt (f := fun z : ℂ => |z.re|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const)

/-- The chart of the hexagon `hexAt a p`. -/
def mkChart {a : ℝ} (ha : 0 < a) (p : ℂ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4)
    (hη : ∀ ζ ∈ hexAt a p, |ζ.re| ≤ η ∧ |ζ.im| < 1) : CellChart a where
  p := p
  Ψ := Psi F t
  U := domU
  s := 2 * η ^ 2
  o := 4 * η * rhoOf a
  s_nonneg := by positivity
  o_nonneg := by have := rhoOf_pos ha; positivity
  isOpen_U := isOpen_domU
  hex_subset := fun ζ hζ => ⟨by linarith [(hη ζ hζ).1], (hη ζ hζ).2⟩
  contDiffOn := fun ζ hζ => (contDiffAt_Psi F t (by linarith [hζ.1])).contDiffWithinAt
  injOn := fun ζ hζ ζ' hζ' h => by
    have := wall_injective F (z := ζ + (t : ℂ) * Complex.I) (z' := ζ' + (t : ℂ) * Complex.I)
      (by rw [shift_re]; linarith [hζ.1]) (by
        rw [shift_im, shift_im, add_sub_add_right_eq_sub]
        have := abs_sub ζ.im ζ'.im
        have := pi_gt_three
        linarith [hζ.2, hζ'.2]) h
    exact add_right_cancel this
  norm_eq_one := fun ζ hζ => norm_wall F (by rw [shift_re]; linarith [hζ.1])
  area_preserving := fun ζ hζ => by
    rw [fderiv_Psi F t (by linarith [hζ.1])]
    exact triple_wall F (by rw [shift_re]; linarith [hζ.1])
  strain := by
    intro ζ hζ v
    have h1 := (hη ζ hζ).1
    have h2 : ζ.re ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [fderiv_Psi F t (by linarith)]
    have h := strain_wall F (z := ζ + (t : ℂ) * Complex.I) (by rw [shift_re]; nlinarith) v
    rw [shift_re] at h
    refine h.trans ?_
    have := sq_nonneg ‖v‖
    nlinarith
  strain_lip := by
    intro ζ hζ ζ' hζ' v
    have h1 := (hη ζ hζ).1
    have h1' := (hη ζ' hζ').1
    have h2 : ζ.re ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' : ζ'.re ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have hρ := rhoOf_pos ha
    rw [fderiv_Psi F t (by linarith), fderiv_Psi F t (by linarith)]
    have h := strain_lip_wall F (z := ζ + (t : ℂ) * Complex.I) (z' := ζ' + (t : ℂ) * Complex.I)
      (by rw [shift_re]; nlinarith) (by rw [shift_re]; nlinarith) v
    rw [shift_re, shift_re] at h
    refine h.trans ?_
    have e1 : |ζ.re - ζ'.re| ≤ ‖ζ - ζ'‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have e2 : |ζ.re + ζ'.re| ≤ 2 * η := (abs_add_le _ _).trans (by linarith)
    rw [show 4 * η * rhoOf a / rhoOf a = 4 * η by field_simp]
    calc 2 * |ζ.re - ζ'.re| * |ζ.re + ζ'.re| * ‖v‖ ^ 2 ≤ 2 * ‖ζ - ζ'‖ * (2 * η) * ‖v‖ ^ 2 := by gcongr
      _ = 4 * η * ‖ζ - ζ'‖ * ‖v‖ ^ 2 := by ring

/-- The point of `S²` with coordinate `ζ`. -/
def Pt (ζ : ℂ) : Point := if h : ‖Psi F t ζ‖ = 1 then ⟨Psi F t ζ, by simpa using h⟩ else pole

theorem coe_Pt {ζ : ℂ} (h : |ζ.re| < 1) : (Pt F t ζ : Space) = Psi F t ζ := by
  have : ‖Psi F t ζ‖ = 1 := norm_wall F (by rwa [shift_re])
  simp [Pt, this]

/-! ### The area formula on subsets of the hexagon -/

section Area

variable {a : ℝ} (ha : 0 < a) (c : CellChart a) {T : Set ℂ} (hT : MeasurableSet T) (hs : T ⊆ hexAt a c.p)

/-- The common source measure. -/
def src (c : CellChart a) (T : Set ℂ) : Measure ↥(hexAt a c.p) :=
  (Measure.comap Subtype.val volume).restrict (Subtype.val ⁻¹' T)

include hs hT in
theorem map_val : Measure.map Subtype.val (src c T) = volume.restrict T := by
  have he : MeasurableEmbedding (Subtype.val : ↥(hexAt a c.p) → ℂ) :=
    MeasurableEmbedding.subtype_coe (hexAt_isClosed a c.p).measurableSet
  rw [src, ← he.restrict_map, map_comap_subtype_coe (hexAt_isClosed a c.p).measurableSet,
    Measure.restrict_restrict hT, inter_eq_left.mpr hs]

include ha hs hT in
theorem map_pt : Measure.map (fun ζ : ↥(hexAt a c.p) => toPoint c ζ) (src c T) = σ.restrict (toPoint c '' T) := by
  have he := measurableEmbedding_toPoint ha c
  have hv : MeasurableEmbedding (Subtype.val : ↥(hexAt a c.p) → ℂ) :=
    MeasurableEmbedding.subtype_coe (hexAt_isClosed a c.p).measurableSet
  have h1 : Measure.map (fun ζ : ↥(hexAt a c.p) => toPoint c ζ) (Measure.comap Subtype.val volume) =
      σ.restrict c.image := by
    rw [← C.map_eq ha c, ← map_comap_subtype_coe (hexAt_isClosed a c.p).measurableSet volume,
      AEMeasurable.map_map_of_aemeasurable _ hv.measurable.aemeasurable]
    · rfl
    · rw [map_comap_subtype_coe (hexAt_isClosed a c.p).measurableSet]; exact C.aemeasurable_toPoint c
  have h2 : (Subtype.val ⁻¹' T : Set ↥(hexAt a c.p)) = (fun ζ : ↥(hexAt a c.p) => toPoint c ζ) ⁻¹' (toPoint c '' T) := by
    ext ζ
    constructor
    · intro h; exact mem_image_of_mem _ h
    · rintro ⟨ζ', h', h⟩
      have := C.toPoint_injOn c (c.hex_subset (hs h')) (c.hex_subset ζ.2) h
      rw [mem_preimage, ← this]; exact h'
  have h3 : toPoint c '' T = (fun ζ : ↥(hexAt a c.p) => toPoint c ζ) '' (Subtype.val ⁻¹' T) := by
    ext y
    constructor
    · rintro ⟨ζ, h, rfl⟩; exact ⟨⟨ζ, hs h⟩, h, rfl⟩
    · rintro ⟨ζ, h, rfl⟩; exact ⟨ζ, h, rfl⟩
  have hm : MeasurableSet (toPoint c '' T) := by
    rw [h3]; exact he.measurableSet_image.mpr (hv.measurable hT)
  rw [src, h2, ← he.restrict_map, h1, Measure.restrict_restrict hm, inter_eq_left.mpr]
  rw [C.image_eq]; exact image_mono hs

include ha hs hT in
theorem measurableSet_img : MeasurableSet (toPoint c '' T) := by
  have h3 : toPoint c '' T = (fun ζ : ↥(hexAt a c.p) => toPoint c ζ) '' (Subtype.val ⁻¹' T) := by
    ext y
    constructor
    · rintro ⟨ζ, h, rfl⟩; exact ⟨⟨ζ, hs h⟩, h, rfl⟩
    · rintro ⟨ζ, h, rfl⟩; exact ⟨ζ, h, rfl⟩
  rw [h3]; exact (measurableEmbedding_toPoint ha c).measurableSet_image.mpr (measurable_subtype_coe hT)

include ha hs hT in
theorem integral_img (g : Point → ℝ) : ∫ y in toPoint c '' T, g y ∂σ = ∫ ζ in T, g (toPoint c ζ) := by
  have hv : MeasurableEmbedding (Subtype.val : ↥(hexAt a c.p) → ℂ) :=
    MeasurableEmbedding.subtype_coe (hexAt_isClosed a c.p).measurableSet
  rw [← map_pt ha c hT hs, (measurableEmbedding_toPoint ha c).integral_map, ← map_val c hT hs, hv.integral_map]

include ha hs hT in
theorem integrableOn_img (g : Point → ℝ) :
    IntegrableOn g (toPoint c '' T) σ ↔ IntegrableOn (fun ζ => g (toPoint c ζ)) T := by
  have hv : MeasurableEmbedding (Subtype.val : ↥(hexAt a c.p) → ℂ) :=
    MeasurableEmbedding.subtype_coe (hexAt_isClosed a c.p).measurableSet
  rw [IntegrableOn, ← map_pt ha c hT hs, (measurableEmbedding_toPoint ha c).integrable_map_iff, IntegrableOn,
    ← map_val c hT hs, hv.integrable_map_iff]
  rfl

include ha hs hT in
theorem aesm_img {β : Type*} [TopologicalSpace β] (g : Point → β) :
    AEStronglyMeasurable g (σ.restrict (toPoint c '' T)) ↔
      AEStronglyMeasurable (fun ζ => g (toPoint c ζ)) (volume.restrict T) := by
  have hv : MeasurableEmbedding (Subtype.val : ↥(hexAt a c.p) → ℂ) :=
    MeasurableEmbedding.subtype_coe (hexAt_isClosed a c.p).measurableSet
  rw [← map_pt ha c hT hs, (measurableEmbedding_toPoint ha c).aestronglyMeasurable_map_iff,
    ← map_val c hT hs, hv.aestronglyMeasurable_map_iff]
  rfl

end Area

end Paper3.SqrtLimit.U.Transfer
