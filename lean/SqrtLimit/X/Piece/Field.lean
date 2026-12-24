import SqrtLimit.X.Piece.Test

/-!
# X1, part 14: the field of the piece

`Ef = rawE − Σ cr` on the rectangle, `0` outside. It is measurable, has the exact poles `−(w − p)/|w − p|²` (`Ef_bound`) and
divergence `2π(Σδ_p − 1)` in the interior (`Ef_weak`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (σ pole tripleProduct)
open Paper3.SqrtUpper.P1 (Frame rad rad')
open Paper3.SqrtUpper.C (rIn rOut corr corr_of_ge measurable_corr corr_weak)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ}

/-- The field of the piece. -/
def Ef (X : Configuration N) (F : Frame) (A L : ℝ) (P : Finset ℂ) : ℂ → ℂ :=
  (Rc A L).indicator fun w => rawE X F w - ∑ p ∈ P, cr F N p w

theorem measurable_cr (F : Frame) (N : ℕ) (p : ℂ) : Measurable (cr F N p) :=
  (measurable_corr _ _).comp (measurable_id.sub_const p)

theorem measurable_rad : Measurable rad := by
  unfold rad; exact (measurable_const.sub (measurable_id.pow_const 2)).sqrt

theorem measurable_rad' : Measurable rad' := by unfold rad'; exact measurable_id.neg.div measurable_rad

theorem measurable_Ψ (F : Frame) : Measurable F.Ψ := by
  unfold Frame.Ψ
  have h1 : Measurable fun z : ℂ => rad z.im := measurable_rad.comp Complex.measurable_im
  have h2 : Measurable fun z : ℂ => cos z.re := Real.measurable_cos.comp Complex.measurable_re
  have h3 : Measurable fun z : ℂ => sin z.re := Real.measurable_sin.comp Complex.measurable_re
  exact (((h1.mul h2).smul_const _).add ((h1.mul h3).smul_const _)).add (Complex.measurable_im.smul_const _)

theorem measurable_dΨ (F : Frame) (v : ℂ) : Measurable fun z => F.dΨ z v := by
  have h1 : Measurable fun z : ℂ => rad z.im := measurable_rad.comp Complex.measurable_im
  have h1' : Measurable fun z : ℂ => rad' z.im := measurable_rad'.comp Complex.measurable_im
  have h2 : Measurable fun z : ℂ => cos z.re := Real.measurable_cos.comp Complex.measurable_re
  have h3 : Measurable fun z : ℂ => sin z.re := Real.measurable_sin.comp Complex.measurable_re
  simp only [Frame.dΨ_apply]
  exact ((((h1.mul h3).neg.mul_const _).add ((h1'.mul h2).mul_const _)).smul_const _ |>.add
    ((((h1.mul h2).mul_const _).add ((h1'.mul h3).mul_const _)).smul_const _)).add measurable_const

theorem measurable_poleField (X : Configuration N) : Measurable (Excess.poleField X) :=
  Finset.measurable_sum _ fun _ _ => poleGradient_measurable _

namespace Pk

variable (H : Pk X F A L P)
include H

/-- `sphPt` is measurable on the box. -/
theorem measurable_sphPt_ind {β : Type*} [MeasurableSpace β] [Zero β] {g : ℂ → Point → β} (hg : Measurable (Function.uncurry g)) :
    Measurable ((Rc A L).indicator fun w => g w (sphPt F N w)) := by
  classical
  have h1 : Measurable ((Rc A L).piecewise (sphPt F N) fun _ => pole) :=
    ((H.cx.sphPt_continuousOn (F := F)).mono H.Rc_sub).measurable_piecewise continuousOn_const (Rc_meas A L)
  have h2 : Measurable ((Rc A L).indicator fun w => g w ((Rc A L).piecewise (sphPt F N) (fun _ => pole) w)) :=
    (hg.comp (measurable_id.prodMk h1)).indicator (Rc_meas A L)
  convert h2 using 1
  funext w
  by_cases hw : w ∈ Rc A L
  · rw [indicator_of_mem hw, indicator_of_mem hw, piecewise_eq_of_mem _ _ _ hw]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

theorem Ef_measurable : Measurable (Ef X F A L P) := by
  have h1 : Measurable (Function.uncurry fun (w : ℂ) (y : Point) => (tN N : ℂ) * psh F ((tN N : ℂ) * w) (Excess.poleField X y) -
      ∑ p ∈ P, cr F N p w) := by
    refine Measurable.sub ?_ (Finset.measurable_sum _ fun p _ => (measurable_cr F N p).comp measurable_fst)
    refine measurable_const.mul ?_
    have k := (measurable_poleField X)
    -- `psh` as a function of two variables
    have k0 : Measurable fun q : ℂ × Point => F.Ψ ((tN N : ℂ) * q.1) := (measurable_Ψ F).comp (measurable_const.mul measurable_fst)
    have k1 : Measurable fun q : ℂ × Point => F.dΨ ((tN N : ℂ) * q.1) 1 := (measurable_dΨ F 1).comp (measurable_const.mul measurable_fst)
    have k2 : Measurable fun q : ℂ × Point => F.dΨ ((tN N : ℂ) * q.1) Complex.I :=
      (measurable_dΨ F Complex.I).comp (measurable_const.mul measurable_fst)
    have hv : Measurable fun q : ℂ × Point => Excess.poleField X q.2 := k.comp measurable_snd
    have hc : ∀ {f : ℂ × Point → Space} (_ : Measurable f) (i : Fin 3), Measurable fun w => f w i := fun hf _ =>
      (by fun_prop : Continuous fun v : Space => v _).measurable.comp hf
    have ht : ∀ {f g h : ℂ × Point → Space}, Measurable f → Measurable g → Measurable h →
        Measurable fun w => tripleProduct (f w) (g w) (h w) := by
      intro f g h hf hg hh
      unfold tripleProduct
      exact (((hc hf 0).mul (((hc hg 1).mul (hc hh 2)).sub ((hc hg 2).mul (hc hh 1)))).sub
        ((hc hf 1).mul (((hc hg 0).mul (hc hh 2)).sub ((hc hg 2).mul (hc hh 0))))).add
        ((hc hf 2).mul (((hc hg 0).mul (hc hh 1)).sub ((hc hg 1).mul (hc hh 0))))
    have e : (fun q : ℂ × Point => psh F ((tN N : ℂ) * q.1) (Excess.poleField X q.2)) =
        fun q => ((tripleProduct (F.Ψ ((tN N : ℂ) * q.1)) (Excess.poleField X q.2) (F.dΨ ((tN N : ℂ) * q.1) Complex.I) : ℝ) : ℂ) +
          ((tripleProduct (F.Ψ ((tN N : ℂ) * q.1)) (F.dΨ ((tN N : ℂ) * q.1) 1) (Excess.poleField X q.2) : ℝ) : ℂ) * Complex.I := by
      funext w; apply Complex.ext <;> simp [psh]
    change Measurable fun q : ℂ × Point => psh F ((tN N : ℂ) * q.1) (Excess.poleField X q.2)
    rw [e]
    exact (Complex.measurable_ofReal.comp (ht k0 hv k2)).add ((Complex.measurable_ofReal.comp (ht k0 k1 hv)).mul_const _)
  exact H.measurable_sphPt_ind h1

/-- The strain parameters at a point. -/
theorem admP {p : ℂ} (hp : p ∈ P) : SqrtUpper.C.Adm (al F ((tN N : ℂ) * p)) (be F ((tN N : ℂ) * p)) ∧
    ‖be F ((tN N : ℂ) * p)‖ ≤ 3 * ep N L := by
  obtain ⟨a, b⟩ := H.cx.inB (H.inB3 (H.P_rec hp))
  have hl := H.cx.hl
  obtain ⟨h1, h2⟩ := adm F (a.trans hl) (b.trans hl)
  refine ⟨h1, h2.trans ?_⟩
  have h3 : ((tN N : ℂ) * p).im ^ 2 ≤ lb N L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  have := H.cx.t0
  unfold ep; linarith

theorem cr_far {p w : ℂ} (hp : p ∈ P) (hr : 1 / 10 ≤ ‖w - p‖) : ‖cr F N p w‖ ≤ (75 + 6 * Kc) * ep N L := by
  obtain ⟨h1, h2⟩ := H.admP hp
  refine (corr_small h1 hr).trans ?_
  have := Kc_nonneg
  calc _ ≤ (25 + 2 * Kc) * (3 * ep N L) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

omit H in
theorem cr_near {p w : ℂ} (h0 : w ≠ p) (hr : ‖w - p‖ < rIn) :
    cr F N p w = polU p w - (‖F.dΨ ((tN N : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • (w - p) := by
  rw [cr, corr_near (sub_ne_zero.mpr h0) hr, Qf_dΨ, polU_eq]

/-- The flux field of one logarithm. -/
theorem push_le {w : ℂ} (hw : w ∈ Rc A L) (y : Point) :
    ‖(tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient y (sphPt F N w))‖ ≤ 101 / 100 * tN N * (dist (sphPt F N w) y)⁻¹ := by
  have hw3 := H.Rc_sub hw
  have ht := H.cx.t0
  have h1 : ⟪poleGradient y (sphPt F N w), F.Ψ ((tN N : ℂ) * w)⟫_ℝ = 0 := by
    rw [← H.cx.coe hw3]; exact poleGradient_tangent _ _
  rw [norm_tmul ht.le]
  have h2 := (psh_norm F ((H.cx.inB hw3).2.trans H.cx.hl) h1).trans (mul_le_mul_of_nonneg_left (poleGradient_norm_le _ _) (by norm_num))
  calc _ ≤ tN N * (101 / 100 * (dist (sphPt F N w) y)⁻¹) := mul_le_mul_of_nonneg_left h2 ht.le
    _ = _ := by ring

omit H in
theorem Ef_split {R : Finset Point} (hR : ∀ f : Point → Space, ∑ i, f (X i) = ∑ p ∈ P, f (sphPt F N p) + ∑ y ∈ R, f y)
    {w : ℂ} (hw : w ∈ Rc A L) : Ef X F A L P w + ∑ p ∈ P, polU p w =
      ∑ p ∈ P, ((tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient (sphPt F N p) (sphPt F N w)) - cr F N p w + polU p w) +
      ∑ y ∈ R, (tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient y (sphPt F N w)) := by
  have e : Excess.poleField X (sphPt F N w) = ∑ p ∈ P, poleGradient (sphPt F N p) (sphPt F N w) +
      ∑ y ∈ R, poleGradient y (sphPt F N w) := hR fun x => poleGradient x (sphPt F N w)
  rw [Ef, indicator_of_mem hw, Pk.rawE_eq, e, psh_add, psh_sum, psh_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

open Classical in
theorem sum_splitS : ∃ R : Finset Point, (∀ y ∈ R, ∀ w ∈ recC (-A) A 0 L, sphPt F N w ≠ y) ∧
    ∀ f : Point → Space, ∑ i, f (X i) = ∑ p ∈ P, f (sphPt F N p) + ∑ y ∈ R, f y := by
  have hinj := Excess.injective_of_separated H.cx.hN H.cx.hs
  have hsub : P.image (sphPt F N) ⊆ Finset.univ.image X := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi⟩ := H.idx hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  refine ⟨Finset.univ.image X \ P.image (sphPt F N), fun y hy w hw he => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h1
    exact h2 (Finset.mem_image.mpr ⟨w, (H.mem w).mpr ⟨hw, i, by rw [he, hi]⟩, he⟩)
  · have e1 : ∑ i, f (X i) = ∑ y ∈ Finset.univ.image X, f y := (Finset.sum_image fun a _ b _ h => hinj h).symm
    have e2 : ∑ p ∈ P, f (sphPt F N p) = ∑ y ∈ P.image (sphPt F N), f y :=
      (Finset.sum_image fun a ha b hb h => H.cx.inj (H.inB3 (H.P_rec ha)) (H.inB3 (H.P_rec hb)) h).symm
    rw [e1, e2, add_comm, Finset.sum_sdiff hsub]

/-- The field of one point after the repair. -/
theorem one_bound {p w : ℂ} (hp : p ∈ P) (hw : w ∈ Rc A L) (h0 : w ≠ p) :
    ‖(tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient (sphPt F N p) (sphPt F N w)) - cr F N p w + polU p w‖ ≤ 40 + 6 * Kc := by
  obtain ⟨i, hi⟩ := H.idx hp
  have ht := H.cx.t0
  have ht1 := H.cx.t1
  have hK := Kc_nonneg
  have hp3 := H.inB3 (H.P_rec hp)
  have hw3 := H.Rc_sub hw
  have hr : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  by_cases h1 : ‖w - p‖ < rIn
  · have h2 := (H.cx.nr hp3 hw3 hi (by linarith [Paper3.SqrtUpper.C.rIn_lt_rOut, rOut_lt])).pole_push h0
      ((H.cx.inB hw3).2.trans H.cx.hl) ((H.cx.inB hp3).2.trans H.cx.hl) (by linarith) (H.cx.coe hw3)
    rw [Pk.cr_near h0 h1, hi]
    refine le_trans (le_of_eq ?_) (h2.trans (by linarith))
    congr 1; abel
  · have h2 : 1 / 10 ≤ ‖w - p‖ := by linarith [rIn_gt, not_lt.mp h1]
    have h3 := H.push_le hw (sphPt F N p)
    have h4 := H.cr_far hp h2
    have h5 := (H.cx.dist_bounds (F := F) hw3 hp3).1
    have h6 : tN N * (dist (sphPt F N w) (sphPt F N p))⁻¹ ≤ 11 := by
      have h7 : tN N * (999 / 10000) ≤ dist (sphPt F N w) (sphPt F N p) := by nlinarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by nlinarith)]
      linarith
    have h7 : ‖polU p w‖ ≤ 10 := by
      rw [norm_polU]; exact (inv_le_comm₀ hr (by norm_num)).mpr (by linarith)
    have h8 := H.cx.he
    have h9 : (75 + 6 * Kc) * ep N L ≤ (75 + 6 * Kc) * (1 / 1000) := mul_le_mul_of_nonneg_left h8 (by positivity)
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le ((tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient (sphPt F N p) (sphPt F N w))) (cr F N p w)
    linarith

/-- **The poles of the field are exact.** -/
theorem Ef_bound : ∃ M : ℝ, ∀ w ∈ Rc A L, w ∉ P → ‖Ef X F A L P w + ∑ p ∈ P, polU p w‖ ≤ M := by
  obtain ⟨R, hR1, hR2⟩ := H.sum_splitS
  have ht := H.cx.t0
  have hcomp : IsCompact (Rc A L) :=
    Metric.isCompact_of_isClosed_isBounded (recC_closed _ _ _ _) ((Bx_bounded L).subset H.Rc_sub)
  have h1 : ∀ y ∈ R, ∃ M : ℝ, ∀ w ∈ Rc A L, ‖(tN N : ℂ) * psh F ((tN N : ℂ) * w) (poleGradient y (sphPt F N w))‖ ≤ M := by
    intro y hy
    have hc : ContinuousOn (fun w => (dist (sphPt F N w) y)⁻¹) (Rc A L) :=
      ContinuousOn.inv₀ (continuous_dist.comp_continuousOn (((H.cx.sphPt_continuousOn (F := F)).mono H.Rc_sub).prodMk continuousOn_const))
        fun w hw => (dist_pos.mpr (hR1 y hy w hw)).ne'
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc
    refine ⟨101 / 100 * tN N * M, fun w hw => (H.push_le hw y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    exact (le_abs_self _).trans (hM w hw)
  choose! M hM using h1
  refine ⟨P.card * (40 + 6 * Kc) + ∑ y ∈ R, M y, fun w hw hwP => ?_⟩
  rw [Pk.Ef_split hR2 hw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => hM y hy w hw)))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp => H.one_bound hp hw fun e => hwP (e ▸ hp)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

theorem Ef_integrable : IntegrableOn (Ef X F A L P) (Rc A L) := by
  obtain ⟨M, hM⟩ := H.Ef_bound
  have hb : Bornology.IsBounded (Rc A L) := (Bx_bounded L).subset H.Rc_sub
  have h1 : IntegrableOn (fun w => |M| + ∑ p ∈ P, ‖w - p‖⁻¹) (Rc A L) := by
    refine (integrableOn_const hb.measure_lt_top.ne).add (integrable_finsetSum _ fun p _ => integrableOn_inv hb p)
  refine h1.mono' H.Ef_measurable.aestronglyMeasurable ?_
  have hP : ∀ᵐ w : ℂ, w ∉ (P : Set ℂ) := compl_mem_ae_iff.mpr (P.finite_toSet.measure_zero _)
  filter_upwards [ae_restrict_mem (Rc_meas A L), ae_restrict_of_ae hP] with w hw hwP
  have h2 := hM w hw hwP
  have h3 := norm_sub_le (Ef X F A L P w + ∑ p ∈ P, polU p w) (∑ p ∈ P, polU p w)
  rw [add_sub_cancel_right] at h3
  have h4 : ‖∑ p ∈ P, polU p w‖ ≤ ∑ p ∈ P, ‖w - p‖⁻¹ := (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_polU]))
  linarith [le_abs_self M]

theorem cr_integrable {p : ℂ} (hp : p ∈ P) : Integrable (cr F N p) := by
  obtain ⟨C, hC, hb⟩ := Paper3.SqrtUpper.C.exists_corr_bound
  have h1 : IntegrableOn (cr F N p) (closedBall p 1) := by
    refine ((integrableOn_inv isBounded_closedBall p).const_mul C).mono' (measurable_cr F N p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume p)] with w hw
    have hp0 : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    by_cases h : ‖w - p‖ < rOut
    · have := hb _ _ (H.admP hp).1 (w - p) (sub_ne_zero.mpr hw)
        (h.trans (Paper3.SqrtUpper.C.rOut_lt_inradius.trans Paper3.SqrtUpper.C.inradius_lt_spacing))
      rwa [div_eq_mul_inv] at this
    · rw [cr, corr_of_ge (not_lt.mp h), norm_zero]; positivity
  refine h1.integrable_of_forall_notMem_eq_zero fun w hw => ?_
  have h2 : 1 < ‖w - p‖ := by simpa [dist_eq_norm] using hw
  rw [cr, corr_of_ge (by linarith [rOut_lt])]

theorem cr_weak {p : ℂ} (hp : p ∈ P) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) : ∫ w, ⟪cr F N p w, gradient φ w⟫_ℝ = 0 := by
  have h1 := corr_weak (U := univ) isOpen_univ (subset_univ _) (ψ := fun u => φ (u + p))
    ((hφ.comp (contDiff_id.add contDiff_const)).contDiffOn) (H.admP hp).1
  rw [← h1, ← integral_sub_right_eq_self _ (-p)]
  symm
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
  · have := Paper3.SqrtUpper.C.norm_gt_of_not_mem_hex hu
    rw [corr_of_ge (Paper3.SqrtUpper.C.rOut_lt_inradius.le.trans this.le), map_zero]
  · simp only [sub_neg_eq_add, cr, add_sub_cancel_right]
    have h2 : fderiv ℝ (fun u => φ (u + p)) u = fderiv ℝ φ (u + p) := fderiv_comp_add_right p
    rw [h2, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- **The divergence of the field.** -/
theorem Ef_weak {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ boxC (-A) A 0 L) :
    ∫ w, ⟪Ef X F A L P w, gradient φ w⟫_ℝ = 2 * π * ∑ p ∈ P, φ p - 2 * π * ∫ w, φ w := by
  have hRm := Rc_meas A L
  have hcs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Rc A L)
      (Metric.isCompact_of_isClosed_isBounded (recC_closed _ _ _ _) ((Bx_bounded L).subset H.Rc_sub)) fun w hw => ?_
    have := hsupp (subset_tsupport φ hw)
    exact ⟨this.1.le, this.2.1.le, this.2.2.1.le, this.2.2.2.le⟩
  have hgc : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hg0 : ∀ w, w ∉ Rc A L → gradient φ w = 0 := by
    intro w hw
    have h1 : w ∉ tsupport φ := fun h => hw ⟨(hsupp h).1.le, (hsupp h).2.1.le, (hsupp h).2.2.1.le, (hsupp h).2.2.2.le⟩
    have h2 : φ =ᶠ[𝓝 w] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h1
    rw [gradient, h2.fderiv_eq]; simp
  obtain ⟨B, hB⟩ : ∃ B, ∀ w, ‖gradient φ w‖ ≤ B := by
    have h1 : HasCompactSupport (gradient φ) := by
      refine HasCompactSupport.of_support_subset_isCompact (K := Rc A L)
        (Metric.isCompact_of_isClosed_isBounded (recC_closed _ _ _ _) ((Bx_bounded L).subset H.Rc_sub)) fun w hw => ?_
      by_contra h; exact hw (hg0 w h)
    exact h1.exists_bound_of_continuous hgc
  have hpair : ∀ {E : ℂ → ℂ}, IntegrableOn E (Rc A L) → IntegrableOn (fun w => ⟪E w, gradient φ w⟫_ℝ) (Rc A L) := fun hE => by
    refine (hE.norm.mul_const B).mono' (hE.aestronglyMeasurable.inner hgc.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _))
  have h1 : ∫ w, ⟪Ef X F A L P w, gradient φ w⟫_ℝ = ∫ w in Rc A L, ⟪Ef X F A L P w, gradient φ w⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hg0 w hw, inner_zero_right]).symm
  have h2 : ∀ p ∈ P, ∫ w in Rc A L, ⟪cr F N p w, gradient φ w⟫_ℝ = 0 := fun p hp => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hg0 w hw, inner_zero_right]]
    exact H.cr_weak hp hφ
  have h3 : ∫ w in Rc A L, ⟪rawE X F w, gradient φ w⟫_ℝ = (∫ w in Rc A L, ⟪Ef X F A L P w, gradient φ w⟫_ℝ) +
      ∑ p ∈ P, ∫ w in Rc A L, ⟪cr F N p w, gradient φ w⟫_ℝ := by
    rw [← integral_finsetSum _ fun p hp => hpair (H.cr_integrable hp).integrableOn,
      ← integral_add (hpair H.Ef_integrable) (integrable_finsetSum _ fun p hp => hpair (H.cr_integrable hp).integrableOn)]
    refine setIntegral_congr_fun hRm fun w hw => ?_
    simp only [Ef, indicator_of_mem hw]
    rw [← sum_inner, ← inner_add_left, sub_add_cancel]
  rw [Finset.sum_eq_zero h2, add_zero] at h3
  rw [h1, ← h3, H.raw_weak hφ hsupp]

end Pk

end Paper3.SqrtLimit.X.PieceAux
