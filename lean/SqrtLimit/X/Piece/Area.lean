import SqrtLimit.X.Piece.Box
import SqrtUpper.P1.Chart

/-!
# X1, part 10: the area formula of the box

`sphPt` multiplies areas in the box by `tN²` (`area_image`, from `SqrtUpper/C/SphereArea` for one fixed chart);
`integral_sph`, `ae_sph`: the transfer of integrals and null sets. `exM`: the excess measure in the plane.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace Pointwise

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (σ CellChart hexAt)
open Paper3.SqrtUpper.P1 (Frame chartV)

/-- The size of the fixed hexagon in the chart. -/
def A0 : ℝ := 1 / 25

theorem hexA0_sub : hexAt A0 0 ⊆ chartV := by
  intro z hz
  have h5 : √A0 = 1 / 5 := by rw [A0, show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : z / (√A0 : ℂ) ∈ Triangular.referenceHexagon := by
    have : (z - 0) / (√A0 : ℂ) ∈ Triangular.referenceHexagon := hz
    rwa [sub_zero] at this
  have h2 := Paper3.SqrtUpper.P1.norm_le_of_mem_refHex h1
  rw [h5, norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h2
  have h3 : Triangular.spacing < 11 / 10 := by
    have := inr_gt.2; unfold Sector.inradius at this; linarith
  have h4 : ‖z‖ < 1 / 4 := by
    rw [div_le_iff₀ (by norm_num)] at h2; linarith
  exact ⟨(Complex.abs_re_le_norm z).trans_lt h4, (Complex.abs_im_le_norm z).trans_lt h4⟩

/-- The fixed chart. -/
def ch (F : Frame) : CellChart A0 :=
  F.chart (by unfold A0; norm_num) 0 hexA0_sub (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl fun z hz => (hexA0_sub hz).2.le

theorem ball_sub_hexA0 {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) : z ∈ hexAt A0 0 := by
  have h5 : √A0 = 1 / 5 := by rw [A0, show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine Paper3.SqrtUpper.C.mem_hex_of_norm_le (u := (z - 0) / (√A0 : ℂ)) ?_
  rw [sub_zero, h5, norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num), div_le_iff₀ (by norm_num)]
  linarith [inr_gt.1]

variable {N : ℕ} {X : Configuration N} {F : Frame} {L : ℝ}

/-- The box as a set. -/
def Bx (L : ℝ) : Set ℂ := {w | InB (L + 3) w}

theorem Bx_closed (L : ℝ) : IsClosed (Bx L) := Cx.inB_closed _
theorem Bx_meas (L : ℝ) : MeasurableSet (Bx L) := (Bx_closed L).measurableSet

theorem Bx_bounded (L : ℝ) : Bornology.IsBounded (Bx L) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * (L + 3))).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith [hw.1, hw.2])

namespace Cx

variable (H : Cx X L)
include H

theorem scaled_mem {w : ℂ} (hw : w ∈ Bx L) : (tN N : ℂ) * w ∈ hexAt A0 0 := by
  obtain ⟨a, b⟩ := H.inB hw
  refine ball_sub_hexA0 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  linarith [H.hl]

theorem ch_sph {w : ℂ} (hw : w ∈ Bx L) : Paper3.SqrtUpper.C.toPoint (ch F) ((tN N : ℂ) * w) = sphPt F N w := by
  apply Subtype.ext
  rw [H.coe hw, Paper3.SqrtUpper.C.coe_toPoint (ch F) ((ch F).hex_subset (H.scaled_mem hw))]
  rfl

theorem sph_injOn : InjOn (sphPt F N) (Bx L) := fun _ hw _ hw' h => H.inj hw hw' h

theorem image_meas {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ Bx L) : MeasurableSet (sphPt F N '' Ω) :=
  hΩ.image_of_continuousOn_injOn ((H.sphPt_continuousOn (F := F)).mono hs) (H.sph_injOn.mono hs)

/-- **Area formula.** -/
theorem area_image {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ Bx L) :
    σ (sphPt F N '' Ω) = ENNReal.ofReal (tN N ^ 2) * volume Ω := by
  have hA : 0 < A0 := by unfold A0; norm_num
  have hm := H.image_meas (F := F) hΩ hs
  have h1 := congrArg (fun μ : Measure Point => μ (sphPt F N '' Ω)) (Paper3.SqrtUpper.C.map_eq hA (ch F))
  rw [Measure.map_apply_of_aemeasurable (Paper3.SqrtUpper.C.aemeasurable_toPoint (ch F)) hm, Measure.restrict_apply hm,
    Measure.restrict_apply' (Paper3.SqrtUpper.C.hexAt_isClosed A0 (ch F).p).measurableSet] at h1
  have hsub : sphPt F N '' Ω ⊆ (ch F).image := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← H.ch_sph (F := F) (hs hw)]
    exact Paper3.SqrtUpper.C.toPoint_mem_image (ch F) (H.scaled_mem (hs hw))
  rw [inter_eq_left.mpr hsub] at h1
  rw [← h1]
  have e : Paper3.SqrtUpper.C.toPoint (ch F) ⁻¹' (sphPt F N '' Ω) ∩ hexAt A0 (ch F).p = tN N • Ω := by
    ext u
    rw [mem_smul_set]
    constructor
    · rintro ⟨⟨w, hw, he⟩, hu⟩
      refine ⟨w, hw, ?_⟩
      rw [← H.ch_sph (F := F) (hs hw)] at he
      rw [Complex.real_smul]
      exact Paper3.SqrtUpper.C.toPoint_injOn (ch F) ((ch F).hex_subset (H.scaled_mem (hs hw))) ((ch F).hex_subset hu) he
    · rintro ⟨w, hw, rfl⟩
      rw [Complex.real_smul]
      exact ⟨⟨w, hw, (H.ch_sph (hs hw)).symm⟩, H.scaled_mem (hs hw)⟩
  rw [e, Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_pos (pow_pos H.t0 2)]

/-- `sphPt` pushes Lebesgue measure on the box to `t⁻² σ`. -/
theorem map_sph : Measure.map (sphPt F N) (volume.restrict (Bx L)) =
    ENNReal.ofReal ((tN N ^ 2)⁻¹) • σ.restrict (sphPt F N '' Bx L) := by
  have ht := pow_pos H.t0 2
  have ham : AEMeasurable (sphPt F N) (volume.restrict (Bx L)) := (H.sphPt_continuousOn (F := F)).aemeasurable (Bx_meas L)
  ext B hB
  rw [Measure.map_apply_of_aemeasurable ham hB, Measure.restrict_apply' (Bx_meas L), Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  have hc := H.sphPt_continuousOn (F := F)
  have hm : MeasurableSet (sphPt F N ⁻¹' B ∩ Bx L) := by
    have h1 : MeasurableSet ((Bx L).restrict (sphPt F N) ⁻¹' B) := (continuousOn_iff_continuous_restrict.mp hc).measurable hB
    have h2 := MeasurableSet.subtype_image (Bx_meas L) h1
    have e : (Subtype.val '' ((Bx L).restrict (sphPt F N) ⁻¹' B) : Set ℂ) = sphPt F N ⁻¹' B ∩ Bx L := by
      ext w; simp
    rwa [e] at h2
  have e : B ∩ sphPt F N '' Bx L = sphPt F N '' (sphPt F N ⁻¹' B ∩ Bx L) := by
    ext y; constructor
    · rintro ⟨hy, w, hw, rfl⟩; exact ⟨w, ⟨hy, hw⟩, rfl⟩
    · rintro ⟨w, ⟨hy, hw⟩, rfl⟩; exact ⟨hy, w, hw, rfl⟩
  rw [e, H.area_image hm inter_subset_right, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht.ne',
    ENNReal.ofReal_one, one_mul]

/-- Null sets of the sphere are null in the plane. -/
theorem ae_sph {P : Point → Prop} (h : ∀ᵐ y ∂σ, P y) : ∀ᵐ w ∂volume.restrict (Bx L), P (sphPt F N w) := by
  have h1 : ∀ᵐ y ∂Measure.map (sphPt F N) (volume.restrict (Bx L)), P y := by
    rw [H.map_sph]
    exact Measure.ae_smul_measure (ae_restrict_of_ae h) _
  exact ae_of_ae_map ((H.sphPt_continuousOn (F := F)).aemeasurable (Bx_meas L)) h1

/-- **Change of variables.** -/
theorem integral_sph {g : Point → ℝ} (hg : AEStronglyMeasurable g σ) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ Bx L) :
    ∫ y in sphPt F N '' Ω, g y ∂σ = tN N ^ 2 * ∫ w in Ω, g (sphPt F N w) := by
  have ht := pow_pos H.t0 2
  have ham : AEMeasurable (sphPt F N) (volume.restrict (Bx L)) := (H.sphPt_continuousOn (F := F)).aemeasurable (Bx_meas L)
  have hm := H.image_meas (F := F) hΩ hs
  have hg1 : AEStronglyMeasurable ((sphPt F N '' Ω).indicator g) (Measure.map (sphPt F N) (volume.restrict (Bx L))) := by
    rw [H.map_sph]
    exact ((hg.indicator hm).restrict).smul_measure _
  have h1 := integral_map ham hg1
  rw [H.map_sph, integral_smul_measure, setIntegral_indicator hm, inter_eq_right.mpr (image_mono hs)] at h1
  have h2 : ∫ w in Bx L, (sphPt F N '' Ω).indicator g (sphPt F N w) = ∫ w in Ω, g (sphPt F N w) := by
    have e : ∫ w in Ω, g (sphPt F N w) = ∫ w in Bx L ∩ Ω, g (sphPt F N w) := by rw [inter_eq_right.mpr hs]
    rw [e, ← setIntegral_indicator hΩ]
    refine setIntegral_congr_fun (Bx_meas L) fun w hw => ?_
    by_cases h : w ∈ Ω
    · rw [indicator_of_mem h, indicator_of_mem (mem_image_of_mem _ h)]
    · rw [indicator_of_notMem h, indicator_of_notMem]
      rintro ⟨w', hw', he⟩
      exact h (H.inj (hs hw') hw he ▸ hw')
  rw [h2, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

end Cx

/-- The excess measure in the plane, on a closed set `R`. -/
def exM (X : Configuration N) (F : Frame) (R : Set ℂ) : Measure ℂ :=
  Measure.map (Subtype.val : R → ℂ) (Measure.comap (fun w : R => sphPt F N w) (Excess.excessMeasure X))

namespace Cx

variable (H : Cx X L)
include H

theorem exM_apply {R : Set ℂ} (hR : MeasurableSet R) (hRs : R ⊆ Bx L) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ R) :
    exM X F R Ω = Excess.excessMeasure X (sphPt F N '' Ω) := by
  unfold exM
  rw [Measure.map_apply measurable_subtype_coe hΩ, Measure.comap_apply]
  · congr 1; ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hs hw⟩, hw, rfl⟩
  · intro a b h
    exact Subtype.ext (H.inj (hRs a.2) (hRs b.2) h)
  · intro s hs'
    have h2 := MeasurableSet.subtype_image hR hs'
    have h3 := H.image_meas (F := F) h2 ((Subtype.coe_image_subset R s).trans hRs)
    convert h3 using 1
    ext y; simp
  · exact measurable_subtype_coe hΩ

theorem exM_finite {R : Set ℂ} (hR : MeasurableSet R) (hRs : R ⊆ Bx L) : IsFiniteMeasure (exM X F R) := by
  haveI := Excess.excessMeasure_isFinite H.hN H.hs
  refine ⟨?_⟩
  have h1 : exM X F R univ = exM X F R R := by
    unfold exM
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Measure.map_apply measurable_subtype_coe hR]
    congr 1; ext w; simp
  rw [h1, H.exM_apply hR hRs hR subset_rfl]
  exact measure_lt_top _ _

theorem exM_real {R : Set ℂ} (hR : MeasurableSet R) (hRs : R ⊆ Bx L) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ R) :
    (exM X F R).real Ω = (Excess.excessMeasure X).real (sphPt F N '' Ω) := by
  rw [measureReal_def, measureReal_def, H.exM_apply hR hRs hΩ hs]

end Cx

end Paper3.SqrtLimit.X.PieceAux
