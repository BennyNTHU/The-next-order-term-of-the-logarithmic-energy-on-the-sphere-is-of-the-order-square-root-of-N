import SqrtLimit.X.Piece.NearIso

/-!
# X1, part 7: the action of a cell in the plane

`tendsto_action`: the excised action converges, with the limit written by the weight `om`.
`cell_action`: under a nearly isometric change of variables `φ` from `K` to the clipped planar cell, the action of the
corrected pull-back differs from the action on the planar cell by at most `Cε`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper.C (cut cut_nonneg cut_le_one)

/-- `∫_{|w| ≤ 1} 1/|w|`. -/
def Jinv : ℝ := ∫ w in closedBall (0 : ℂ) 1, ‖w‖⁻¹

theorem Jinv_nonneg : 0 ≤ Jinv := integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)

theorem integral_inv_le {K : Set ℂ} (p : ℂ) (hKs : K ⊆ closedBall p 1) : ∫ w in K, ‖w - p‖⁻¹ ≤ Jinv := by
  have h1 : IntegrableOn (fun w => ‖w - p‖⁻¹) (closedBall p 1) := integrableOn_inv isBounded_closedBall p
  refine (setIntegral_mono_set h1 (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _)) (Eventually.of_forall hKs)).trans
    (le_of_eq ?_)
  have h := (measurePreserving_sub_right volume p).setIntegral_preimage_emb (MeasurableEquiv.subRight p).measurableEmbedding
    (fun w : ℂ => ‖w‖⁻¹) (closedBall 0 1)
  unfold Jinv
  rw [← h]
  congr 2
  ext w; simp [dist_eq_norm]

theorem om_sq_integrable (p : ℂ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun w : ℂ => (ball p η)ᶜ.indicator (fun w => om ‖w - p‖ / ‖w - p‖ ^ 2) w) := by
  have hm : Measurable fun w : ℂ => om ‖w - p‖ / ‖w - p‖ ^ 2 :=
    (om_continuous.measurable.comp (measurable_id.sub_const p).norm).div ((measurable_id.sub_const p).norm.pow_const 2)
  have h1 : IntegrableOn ((ball p η)ᶜ.indicator fun w => om ‖w - p‖ / ‖w - p‖ ^ 2) (closedBall p 1) := by
    refine Measure.integrableOn_of_bounded (M := (η ^ 2)⁻¹) (measure_closedBall_lt_top).ne
      (hm.indicator measurableSet_ball.compl).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ (ball p η)ᶜ
    · rw [indicator_of_mem hw]
      have h2 : η ≤ ‖w - p‖ := by simpa [dist_eq_norm] using hw
      have h3 : 0 < ‖w - p‖ := hη.trans_le h2
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (om_nonneg _) (sq_nonneg _)), div_eq_mul_inv]
      calc _ ≤ 1 * (η ^ 2)⁻¹ := mul_le_mul (om_le_one h3.le) (inv_anti₀ (by positivity) (pow_le_pow_left₀ hη.le h2 2))
            (by positivity) zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hw, norm_zero]; positivity
  refine h1.integrable_of_forall_notMem_eq_zero fun w hw => ?_
  have h2 : 1 < ‖w - p‖ := by simpa [dist_eq_norm] using hw
  by_cases hw' : w ∈ (ball p η)ᶜ
  · rw [indicator_of_mem hw', om_of_ge (by linarith), zero_div]
  · rw [indicator_of_notMem hw']

/-- `∫_{|w − p| ≥ η} om/|w − p|² = 2π(log ⅕ − log η − 1 + 5η)`. -/
theorem integral_om_sq (p : ℂ) {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ∫ w : ℂ, (ball p η)ᶜ.indicator (fun w => om ‖w - p‖ / ‖w - p‖ ^ 2) w = 2 * π * (log (1 / 5) - log η - 1 + 5 * η) := by
  have h0 := om_sq_integrable 0 hη
  have e : ∫ w : ℂ, (ball p η)ᶜ.indicator (fun w => om ‖w - p‖ / ‖w - p‖ ^ 2) w =
      ∫ w : ℂ, (ball (0 : ℂ) η)ᶜ.indicator (fun w => om ‖w - 0‖ / ‖w - 0‖ ^ 2) w := by
    rw [← integral_sub_right_eq_self (fun w : ℂ => (ball (0 : ℂ) η)ᶜ.indicator (fun w => om ‖w - 0‖ / ‖w - 0‖ ^ 2) w) p]
    congr 1; funext w
    simp only [sub_zero]
    by_cases hw : w ∈ (ball p η)ᶜ
    · have hw' : w - p ∈ (ball (0 : ℂ) η)ᶜ := by simpa [dist_eq_norm] using hw
      rw [indicator_of_mem hw, indicator_of_mem hw']
    · have hw' : w - p ∉ (ball (0 : ℂ) η)ᶜ := by simpa [dist_eq_norm] using hw
      rw [indicator_of_notMem hw, indicator_of_notMem hw']
  rw [e, (polar_fubini h0).1]
  have hray : ∀ θ : ℝ, (∫ r in Ioi (0 : ℝ), r * (ball (0 : ℂ) η)ᶜ.indicator (fun w => om ‖w - 0‖ / ‖w - 0‖ ^ 2) (r • meridianUnit θ)) =
      log (1 / 5) - log η - 1 + 5 * η := by
    intro θ
    rw [← (integral_om hη hη5 (le_refl (1 / 5))).2, intervalIntegral.integral_of_le hη5, integral_Ioc_eq_integral_Ioo]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume η] with r hrη
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have hr0 : 0 < r := hr
      have hn : ‖r • meridianUnit θ - 0‖ = r := by rw [sub_zero]; exact (flatDirection_ray (norm_meridianUnit θ) hr0).2
      rw [indicator_of_mem hr]
      by_cases h1 : η ≤ r
      · rw [indicator_of_mem (show r • meridianUnit θ ∈ (ball (0 : ℂ) η)ᶜ by
          rw [mem_compl_iff, mem_ball, dist_eq_norm, hn]; exact not_lt.mpr h1), hn]
        by_cases h2 : r < 1 / 5
        · rw [indicator_of_mem (show r ∈ Ioo η (1 / 5) from ⟨lt_of_le_of_ne h1 (Ne.symm hrη), h2⟩)]; field_simp
        · rw [indicator_of_notMem (fun h : r ∈ Ioo η (1 / 5) => h2 h.2), om_of_ge (not_lt.mp h2)]; ring
      · rw [indicator_of_notMem (show r • meridianUnit θ ∉ (ball (0 : ℂ) η)ᶜ by
          rw [mem_compl_iff, not_not, mem_ball, dist_eq_norm, hn]; exact not_le.mp h1),
          indicator_of_notMem (fun h : r ∈ Ioo η (1 / 5) => h1 h.1.le), mul_zero]
    · rw [indicator_of_notMem hr, indicator_of_notMem (fun h : r ∈ Ioo η (1 / 5) => hr (hη.trans h.1))]
  simp only [hray]
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos]), smul_eq_mul]
  ring

/-- **The excised action converges.** -/
theorem tendsto_action {K : Set ℂ} {p : ℂ} {z : ℂ → ℝ} (hb : ball p (1 / 5) ⊆ K)
    (hD : IntegrableOn (fun w => ‖gradient z w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) K) (c : ℝ) :
    Tendsto (fun η => c - (∫ w in K \ ball p η, ‖gradient z w‖ ^ 2) / (2 * π) - log η) (𝓝[>] 0)
      (𝓝 (c - (∫ w in K, (‖gradient z w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2)) / (2 * π) - log (1 / 5) + 1)) := by
  have hπ := pi_pos
  set g := fun w => ‖gradient z w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2 with hg
  have h1 : Tendsto (fun η => ∫ w in K, (ball p η)ᶜ.indicator g w) (𝓝[>] 0) (𝓝 (∫ w in K, g w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖g w‖)
      (Eventually.of_forall fun η => hD.aestronglyMeasurable.indicator measurableSet_ball.compl)
      (Eventually.of_forall fun η => Eventually.of_forall fun w => norm_indicator_le_norm_self _ _) hD.norm ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume p)] with w hw
    have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with η hη
    rw [indicator_of_mem]
    rw [mem_compl_iff, mem_ball, dist_eq_norm]; exact not_lt.mpr (show η < _ from hη).le
  have h5 : Tendsto (fun η : ℝ => 5 * η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => 5 * η) (𝓝 0) (𝓝 (5 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (((h1.div_const (2 * π)).const_sub c).sub h5).sub_const (log (1 / 5)) |>.add_const 1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 5 by norm_num))] with η hη hη5
  have hη0 : 0 < η := hη
  have hη5' : η ≤ 1 / 5 := (show η < 1 / 5 from hη5).le
  have hS : K \ ball p η = K ∩ (ball p η)ᶜ := rfl
  have i1 : IntegrableOn g (K \ ball p η) := hD.mono_set sdiff_subset
  have i2 : IntegrableOn (fun w => om ‖w - p‖ / ‖w - p‖ ^ 2) (K \ ball p η) := by
    have := (integrable_indicator_iff measurableSet_ball.compl).mp (om_sq_integrable p hη0)
    exact this.mono_set fun w hw => hw.2
  have e1 : ∫ w in K \ ball p η, ‖gradient z w‖ ^ 2 = (∫ w in K \ ball p η, g w) + ∫ w in K \ ball p η, om ‖w - p‖ / ‖w - p‖ ^ 2 := by
    rw [← integral_add i1 i2]; congr 1; funext w; simp only [hg]; ring
  have e2 : ∫ w in K \ ball p η, om ‖w - p‖ / ‖w - p‖ ^ 2 = 2 * π * (log (1 / 5) - log η - 1 + 5 * η) := by
    rw [← integral_om_sq p hη0 hη5', integral_indicator measurableSet_ball.compl]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball.compl (fun w hw => hw.2) fun w hw => ?_).symm
    have hwK : w ∉ K := fun h => hw.2 ⟨h, hw.1⟩
    have : 1 / 5 ≤ ‖w - p‖ := by
      by_contra hc
      exact hwK (hb (by rw [mem_ball, dist_eq_norm]; exact not_le.mp hc))
    rw [om_of_ge this, zero_div]
  have e3 : ∫ w in K, (ball p η)ᶜ.indicator g w = ∫ w in K \ ball p η, g w := by
    rw [setIntegral_indicator measurableSet_ball.compl, hS]
  rw [e1, e2, e3]
  field_simp
  ring

/-! ## The change of variables -/

/-- A cell `K` mapped to `Q` by a nearly isometric `φ`, and a potential `F` on `Q` with one logarithmic pole. -/
structure CD (φ : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (p : ℂ) (ε : ℝ) (K Q : Set ℂ) (F : ℂ → ℝ) (T : ℂ → ℂ) (B : ℝ) : Prop where
  ni : NI φ D p ε
  hK : MeasurableSet K
  hKs : K ⊆ closedBall p 1
  hinj : InjOn φ K
  himg : φ '' K = Q
  hQ : MeasurableSet Q
  hF : Measurable F
  hB : 1 ≤ B
  hT : ∀ᵐ g ∂volume.restrict Q, HasGradientAt F (T g) g ∧ ‖T g + (‖g‖ ^ 2)⁻¹ • g‖ ≤ B ∧ |F g + log ‖g‖| ≤ B

/-- The integrand of the action of a potential. -/
def Ug (F : ℂ → ℝ) (p w : ℂ) : ℝ := -2 * F w - (‖gradient F w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) / (2 * π)

namespace CD

variable {φ : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} {p : ℂ} {ε : ℝ} {K Q : Set ℂ} {F : ℂ → ℝ} {T : ℂ → ℂ} {B : ℝ}
  (H : CD φ D p ε K Q F T B)
include H

theorem le_one {w : ℂ} (hw : w ∈ K) : ‖w - p‖ ≤ 1 := by simpa [dist_eq_norm] using H.hKs hw

theorem der {w : ℂ} (hw : w ∈ K) : HasFDerivWithinAt φ (D w) K w := (H.ni.der w (H.le_one hw)).hasFDerivWithinAt

theorem cont : ContinuousOn φ K := fun _ hw => (H.der hw).continuousWithinAt

theorem det_ge {w : ℂ} (hw : w ∈ K) : 1 / 2 ≤ |(D w).det| ∧ |(D w).det| ≤ 2 := by
  have h := abs_le.mp (det_close H.ni.e0 H.ni.e1 (H.ni.iso w (H.le_one hw)))
  have := H.ni.e1
  constructor <;> linarith [h.1, h.2]

/-- Null sets are pulled back to null sets. -/
theorem pull {P : ℂ → Prop} (h : ∀ᵐ g ∂volume.restrict Q, P g) : ∀ᵐ w ∂volume.restrict K, P (φ w) := by
  rw [ae_restrict_iff' H.hQ] at h
  rw [ae_restrict_iff' H.hK]
  set N := toMeasurable volume {g | ¬ (g ∈ Q → P g)} with hN
  have hN0 : volume N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set A := K ∩ φ ⁻¹' N with hA
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet (K.restrict φ ⁻¹' N) := (continuousOn_iff_continuous_restrict.mp H.cont).measurable hNm
    have h2 := MeasurableSet.subtype_image H.hK h1
    have e : (Subtype.val '' (K.restrict φ ⁻¹' N) : Set ℂ) = A := by
      ext w; simp [hA, and_comm]
    rwa [e] at h2
  have h3 : (∫⁻ w in A, ENNReal.ofReal |(D w).det|) = volume (φ '' A) :=
    lintegral_abs_det_fderiv_eq_addHaar_image volume hAm (fun w hw => (H.der hw.1).mono inter_subset_left)
      (H.hinj.mono inter_subset_left)
  have h4 : volume (φ '' A) = 0 := measure_mono_null (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) hN0
  have h5 : ENNReal.ofReal (1 / 2) * volume A ≤ 0 := by
    rw [← h4, ← h3, ← setLIntegral_const]
    exact setLIntegral_mono' hAm fun w hw => ENNReal.ofReal_le_ofReal (H.det_ge hw.1).1
  have h6 : volume A = 0 := by
    rcases mul_eq_zero.mp (le_antisymm h5 zero_le) with h | h
    · rw [ENNReal.ofReal_eq_zero] at h; norm_num at h
    · exact h
  refine measure_mono_null (fun w hw => ?_) h6
  simp only [mem_compl_iff, mem_setOf_eq, Classical.not_imp] at hw
  exact ⟨hw.1, subset_toMeasurable _ _ (by
    simp only [mem_setOf_eq, Classical.not_imp]; exact ⟨H.himg ▸ mem_image_of_mem φ hw.1, hw.2⟩)⟩

/-- The gradient of the corrected pull-back, almost everywhere on the cell. -/
theorem grad_ae : ∀ᵐ w ∂volume.restrict K, w ≠ p ∧ ‖w - p‖ ≤ 1 ∧
    HasGradientAt (zt φ p F) (ContinuousLinearMap.adjoint (D w) (T (φ w) + (‖φ w‖ ^ 2)⁻¹ • φ w) + mrem φ D p w -
      (‖w - p‖ ^ 2)⁻¹ • (w - p)) w ∧ HasGradientAt F (T (φ w)) (φ w) ∧
    ‖T (φ w) + (‖φ w‖ ^ 2)⁻¹ • φ w‖ ≤ B ∧ |F (φ w) + log ‖φ w‖| ≤ B := by
  filter_upwards [H.pull H.hT, ae_restrict_mem H.hK, ae_restrict_of_ae (Measure.ae_ne volume p)] with w ⟨h1, h2, h3⟩ hw h0
  exact ⟨h0, H.le_one hw, H.ni.zt_grad h0 (H.le_one hw) h1, h1, h2, h3⟩

theorem close_ae : ∀ᵐ w ∂volume.restrict K,
    |Ug (zt φ p F) p w - |(D w).det| * Ug F 0 (φ w)| ≤ CI B * ε * ‖w - p‖⁻¹ ∧ |Ug (zt φ p F) p w| ≤ 2 * CI B * ‖w - p‖⁻¹ := by
  filter_upwards [H.grad_ae] with w ⟨h0, h1, hG, hT, hR, hV⟩
  have := H.ni.integrand_close h0 h1 H.hB hV hR
  simp only at this
  unfold Ug
  rw [hG.gradient, hT.gradient, sub_zero]
  exact this

theorem aesm_zt : AEStronglyMeasurable (zt φ p F) (volume.restrict K) := by
  have h1 : AEMeasurable φ (volume.restrict K) := H.cont.aemeasurable H.hK
  have h2 : Measurable fun w : ℂ => ‖w - p‖ := (measurable_id.sub_const p).norm
  unfold zt kap
  exact ((H.hF.comp_aemeasurable h1).add ((Paper3.SqrtUpper.C.continuous_cut.measurable.comp h2).aemeasurable.mul
    (h1.norm.log.sub (h2.log).aemeasurable))).aestronglyMeasurable

theorem aesm_Ug : AEStronglyMeasurable (Ug (zt φ p F) p) (volume.restrict K) := by
  have h2 : Measurable fun w : ℂ => ‖w - p‖ := (measurable_id.sub_const p).norm
  unfold Ug
  exact (H.aesm_zt.const_mul (-2)).sub ((((measurable_gradient _).norm.pow_const 2).sub
    ((om_continuous.measurable.comp h2).div (h2.pow_const 2))).div_const _).aestronglyMeasurable

theorem fin : volume K ≠ ⊤ := ((measure_mono H.hKs).trans_lt measure_closedBall_lt_top).ne

theorem inv_int : IntegrableOn (fun w => ‖w - p‖⁻¹) K := (integrableOn_inv isBounded_closedBall p).mono_set H.hKs

theorem int_Ug : IntegrableOn (Ug (zt φ p F) p) K := by
  refine (H.inv_int.const_mul (2 * CI B)).mono' H.aesm_Ug (H.close_ae.mono fun w hw => ?_)
  exact hw.2

theorem zt_le_ae : ∀ᵐ w ∂volume.restrict K, |zt φ p F w| ≤ (B + 4) * ‖w - p‖⁻¹ := by
  filter_upwards [H.grad_ae] with w ⟨h0, h1, hG, hT, hR, hV⟩
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hn : 0 < ‖φ w‖ := norm_pos_iff.mpr (H.ni.φ_ne h0 h1)
  have hk := H.ni.kap_le h0 h1
  have hb := H.ni.norm_bounds h1
  have hr1 : 1 ≤ ‖w - p‖⁻¹ := (one_le_inv₀ hp).mpr h1
  have hrn : ‖φ w‖⁻¹ ≤ 103 / 100 * ‖w - p‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hn]
    have : ‖w - p‖⁻¹ * ‖w - p‖ = 1 := inv_mul_cancel₀ hp.ne'
    nlinarith [mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hp.le)]
  have k1 := abs_log_le hn
  have k2 : |F (φ w)| ≤ |F (φ w) + log ‖φ w‖| + |log ‖φ w‖| := by
    have := abs_sub (F (φ w) + log ‖φ w‖) (log ‖φ w‖)
    rwa [add_sub_cancel_right] at this
  have k3 : |cut ‖w - p‖ * kap φ p w| ≤ 4 * ε := by
    rw [abs_mul, abs_of_nonneg (cut_nonneg _)]
    calc _ ≤ 1 * (4 * ε) := mul_le_mul (cut_le_one _) hk (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have k4 := abs_add_le (F (φ w)) (cut ‖w - p‖ * kap φ p w)
  have := H.ni.e1
  have hB := H.hB
  have k5 : B ≤ B * ‖w - p‖⁻¹ := le_mul_of_one_le_right (by linarith) hr1
  unfold zt
  linarith

theorem int_zt : IntegrableOn (zt φ p F) K :=
  (H.inv_int.const_mul (B + 4)).mono' H.aesm_zt (H.zt_le_ae.mono fun _ h => h)

theorem int_Ug_flat : IntegrableOn (Ug F 0) Q := by
  have hcv := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume H.hK (fun w hw => H.der hw) H.hinj (Ug F 0)
  rw [H.himg] at hcv
  -- first on the image: bounded by `c/|g|`
  have hm : Measurable (Ug F 0) := by
    have h2 : Measurable fun w : ℂ => ‖w - 0‖ := (measurable_id.sub_const 0).norm
    unfold Ug
    exact (H.hF.const_mul (-2)).sub ((((measurable_gradient _).norm.pow_const 2).sub
      ((om_continuous.measurable.comp h2).div (h2.pow_const 2))).div_const _)
  rw [hcv]
  have hd : AEStronglyMeasurable (fun w => |(D w).det| • Ug F 0 (φ w)) (volume.restrict K) := by
    have h1 : AEMeasurable (fun w => |(D w).det|) (volume.restrict K) :=
      continuous_abs.measurable.comp_aemeasurable (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
        (aemeasurable_fderivWithin volume H.hK fun w hw => H.der hw))
    exact (h1.mul (hm.comp_aemeasurable (H.cont.aemeasurable H.hK))).aestronglyMeasurable
  refine ((H.inv_int.const_mul (3 * CI B))).mono' hd ?_
  filter_upwards [H.close_ae, H.grad_ae] with w ⟨h1, h2⟩ ⟨h0, h3, _⟩
  have hC : 0 ≤ CI B := by linarith [CI_ge (by linarith [H.hB] : 0 ≤ B)]
  have h4 : CI B * ε * ‖w - p‖⁻¹ ≤ CI B * 1 * ‖w - p‖⁻¹ := by
    have := H.ni.e1; gcongr; linarith
  have h5 := abs_sub (Ug (zt φ p F) p w) (Ug (zt φ p F) p w - |(D w).det| * Ug F 0 (φ w))
  rw [sub_sub_cancel] at h5
  rw [smul_eq_mul, Real.norm_eq_abs]
  linarith

/-- **The two actions differ by `O(ε)`.** -/
theorem action_close : |(∫ w in K, Ug (zt φ p F) p w) - ∫ g in Q, Ug F 0 g| ≤ CI B * ε * Jinv := by
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume H.hK (fun w hw => H.der hw) H.hinj (Ug F 0)
  rw [H.himg] at hcv
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume H.hK (fun w hw => H.der hw) H.hinj (Ug F 0)).mp
    (by rw [H.himg]; exact H.int_Ug_flat)
  rw [hcv, ← integral_sub H.int_Ug hi]
  have hC : 0 ≤ CI B := by linarith [CI_ge (by linarith [H.hB] : 0 ≤ B)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae (H.int_Ug.sub hi).abs (H.inv_int.const_mul (CI B * ε)) (H.close_ae.mono fun w hw => hw.1)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_inv_le p H.hKs) (mul_nonneg hC H.ni.e0)

theorem area_close : |volume.real K - volume.real Q| ≤ 12 * ε := by
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume H.hK (fun w hw => H.der hw) H.hinj (fun _ => (1 : ℝ))
  rw [H.himg, setIntegral_const, smul_eq_mul, mul_one] at hcv
  simp only [smul_eq_mul, mul_one] at hcv
  have hd : AEStronglyMeasurable (fun w => |(D w).det|) (volume.restrict K) :=
    (continuous_abs.measurable.comp_aemeasurable (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
        (aemeasurable_fderivWithin volume H.hK fun w hw => H.der hw))).aestronglyMeasurable
  have hi : IntegrableOn (fun w => |(D w).det|) K := by
    refine (integrableOn_const (C := (2 : ℝ)) H.fin).mono' hd ((ae_restrict_iff' H.hK).mpr (Eventually.of_forall fun w hw => ?_))
    rw [Real.norm_eq_abs, abs_abs]; exact (H.det_ge hw).2
  have h1 : volume.real K = ∫ w in K, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h1' : IntegrableOn (fun _ : ℂ => (1 : ℝ)) K := integrableOn_const H.fin
  rw [h1, hcv, ← integral_sub h1' hi]
  have h2 := norm_setIntegral_le_of_norm_le_const (C := 3 * ε) H.fin.lt_top (f := fun w => (1 : ℝ) - |(D w).det|) fun w hw => by
    rw [Real.norm_eq_abs, abs_sub_comm]; exact det_close H.ni.e0 H.ni.e1 (H.ni.iso w (H.le_one hw))
  refine h2.trans ?_
  have h3 : volume.real K ≤ 4 := by
    refine (measureReal_mono H.hKs measure_closedBall_lt_top.ne).trans ?_
    rw [measureReal_def, Complex.volume_closedBall]
    simp
    linarith [pi_le_four]
  have := H.ni.e0
  nlinarith

end CD

end Paper3.SqrtLimit.X.PieceAux
