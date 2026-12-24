import SqrtLimit.X.Piece.Ineq
import SqrtUpper.NodeH
import SqrtUpper.Assembly

/-!
# X1, part 17: the fields of the piece that concern single cells

Energy of a cell (`cell_trial`), bounds of the potential, null overlaps, the degree.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.KeptMargin
open Paper3.SqrtUpper (σ pole eHex)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.C (cut cut_eq_one cut_eq_zero cut_nonneg cut_le_one rIn rOut corr corr_of_ge)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ} {Z : ℂ → ℝ}

theorem eHex_eta : eHex = Triangular.etaConstant := by
  rw [Paper3.SqrtUpper.eHex_eq Paper3.SqrtUpper.nodeH, ← Paper3.SqrtUpper.H.chandler_bhs_eq, ← Triangular.etaConstant_shift]; ring

/-- The constant of the energy of a cell. -/
def Cc : ℝ := CI (2 * BT) * Jinv + 12

theorem Cc_nonneg : 0 ≤ Cc := by
  have h1 := CI_ge (show (0 : ℝ) ≤ 2 * BT by unfold BT; norm_num)
  have h2 := Jinv_nonneg
  unfold Cc
  have : 0 ≤ CI (2 * BT) * Jinv := mul_nonneg (by linarith) h2
  linarith

namespace Pk

variable (H : Pk X F A L P)
include H

theorem cell_mid {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) {w : ℂ} (hw : w ∈ rawK X F p) : w ∈ mid A L := by
  obtain ⟨i, hi⟩ := H.idx hp
  exact Pk.inner_near hpi ((H.cx.rawK_norm (H.inB2 (H.P_rec hp)) hi hw).trans (by norm_num))

theorem not_P {p w : ℂ} (hp : p ∈ P) (hw : w ∈ rawK X F p) (hne : w ≠ p) : w ∉ P := by
  intro hwP
  obtain ⟨i, hi⟩ := H.idx hp
  obtain ⟨j, hj⟩ := H.idx hwP
  have := H.cx.far (H.inB2 (H.P_rec hp)) (H.inB3 (H.P_rec hwP)) hi hj hne hw
  rw [sub_self, norm_zero] at this; norm_num at this

theorem mid_nhds_cell {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) {w : ℂ} (hw : w ∈ rawK X F p) : mid A L ∈ 𝓝 w := by
  obtain ⟨i, hi⟩ := H.idx hp
  have h1 := H.cx.rawK_norm (H.inB2 (H.P_rec hp)) hi hw
  refine Filter.mem_of_superset (closedBall_mem_nhds w (show (0 : ℝ) < 1 / 10 by norm_num)) fun z hz => Pk.inner_near hpi ?_
  have h2 : ‖z - w‖ ≤ 1 / 10 := by simpa [dist_eq_norm] using hz
  calc ‖z - p‖ = ‖(z - w) + (w - p)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The gradient of the potential of the piece on a cell. -/
theorem grad_cell (hZ : ZP X F A L P Z) {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) {i : Fin N} {w : ℂ} (hc : CPt X F P p i w) :
    gradient (logPot P Z) w = gradient (zP X F P) w := by
  have h : logPot P Z =ᶠ[𝓝 w] zP X F P := by
    filter_upwards [H.mid_nhds_cell hp hpi (interior_subset hc.int), mem_interior_iff_mem_nhds.mp hc.int,
      isOpen_ne.mem_nhds hc.ne] with z hz hzK hzne using hZ.eq z hz (H.not_P hp hzK hzne)
  rw [gradient, h.fderiv_eq]; rfl

/-- **The energy of a cell.** -/
theorem cell_trial (hZ : ZP X F A L P Z) {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) : ∃ τ, HasTrial (rawK X F p) {p} P Z τ ∧
    τ ≤ eHex + aP X F L Cc p + gam * qP X F p + alp * (1 - volume.real (rawK X F p)) := by
  obtain ⟨i, hi⟩ := H.idx hp
  have hp2 := H.inB2 (H.P_rec hp)
  have hcd := H.cx.cd hp2 hi
  have hpt := H.cpt_ae hp hi
  set K := rawK X F p with hK
  set z0 := zt (gm F (tN N) (X i)) p (Fp X i) with hz0
  have hval : ∀ᵐ w ∂volume.restrict K, logPot P Z w = z0 w := by
    filter_upwards [hpt, ae_restrict_mem hcd.hK] with w hc hw
    rw [hZ.eq w (H.cell_mid hp hpi hw) (H.not_P hp hw hc.ne), H.zP_cell hp hi hw]
  have hgr : ∀ᵐ w ∂volume.restrict K, gradient (logPot P Z) w = gradient z0 w := by
    filter_upwards [hpt] with w hc
    rw [H.grad_cell hZ hp hpi hc]
    have h : zP X F P =ᶠ[𝓝 w] z0 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hc.int] with z hz using H.zP_cell hp hi hz
    rw [gradient, h.fderiv_eq]; rfl
  have hiU := hcd.int_Ug
  have hiz := hcd.int_zt
  have hiD : IntegrableOn (fun w => ‖gradient z0 w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) K := by
    have h := ((hiz.const_mul (-2)).sub hiU).const_mul (2 * π)
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, Ug]
    field_simp
    ring
  have hiD' : IntegrableOn (fun w => ‖gradient (logPot P Z) w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) K :=
    hiD.congr (hgr.mono fun w hw => by simp only [hw])
  have hball : ball p (1 / 5) ⊆ K := (ball_subset_ball (by norm_num)).trans (H.cx.ball_sub hp2 hi)
  have hT := tendsto_action hball hiD' (2 * coreShift - 2 * ∫ w in K, logPot P Z w)
  have hτ : HasTrial K {p} P Z ((2 * coreShift - 2 * ∫ w in K, logPot P Z w) -
      (∫ w in K, (‖gradient (logPot P Z) w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2)) / (2 * π) - log (1 / 5) + 1) := by
    unfold HasTrial
    simp only [Finset.sum_singleton, Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.card_singleton, Nat.cast_one, one_mul,
      hZ.reg p hp (Pk.inner_mid hpi)]
    exact hT
  refine ⟨_, hτ, ?_⟩
  · have e1 : ∫ w in K, logPot P Z w = ∫ w in K, z0 w := integral_congr_ae hval
    have e2 : ∫ w in K, (‖gradient (logPot P Z) w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) =
        ∫ w in K, (‖gradient z0 w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) :=
      integral_congr_ae (hgr.mono fun w hw => by simp only [hw])
    have e3 : ∫ w in K, Ug z0 p w = -2 * (∫ w in K, z0 w) -
        (∫ w in K, (‖gradient z0 w‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2)) / (2 * π) := by
      unfold Ug
      rw [integral_sub (hiz.const_mul _) (hiD.div_const _), integral_const_mul, integral_div]
    have h1 := H.cx.cell_action hp2 hi
    rw [← hK, ← hz0, e3] at h1
    have h2 := cell_sector_identity H.cx.hN H.cx.hs i
    have h3 := hcd.area_close
    rw [flat_area H.cx.hN H.cx.hs i] at h3
    have h4 := reference_calibration
    have hco := coefficient_bounds
    rw [e1, e2, H.aP_eq hi, H.qP_eq hi, eHex_eta, ← h4]
    unfold Excess.pointExcess Excess.lostAt gam alp Cc
    have h5 := (abs_le.mp h3)
    have he := H.cx.ep0
    set V := volume.real K
    set fl := flatCellArea (siteSet X i (densityScale N))
    have h6 : -edgePressure * (V - fl) ≤ 12 * ep N L := by
      have : -edgePressure * (V - fl) ≤ -edgePressure * (12 * ep N L) := mul_le_mul_of_nonneg_left h5.2 (by linarith [hco.2.1])
      have h7 : -edgePressure * (12 * ep N L) ≤ 1 * (12 * ep N L) := mul_le_mul_of_nonneg_right (by linarith [hco.1]) (by positivity)
      linarith
    linarith

/-- The value of the potential on a cell. -/
theorem val_cell {p w : ℂ} (hp : p ∈ P) (hw : w ∈ rawK X F p) (hne : w ≠ p) :
    ∃ g : ℂ, 98 / 100 * ‖w - p‖ ≤ ‖g‖ ∧ ‖g‖ ≤ 102 / 100 * ‖w - p‖ ∧
      |zP X F P w - cut ‖w - p‖ * (log ‖g‖ - log ‖w - p‖) + log ‖g‖| ≤ BT ∧ |log ‖g‖ - log ‖w - p‖| ≤ 1 := by
  obtain ⟨i, hi⟩ := H.idx hp
  have hp2 := H.inB2 (H.P_rec hp)
  have hcd := H.cx.cd hp2 hi
  have hni := H.cx.ni hp2 hi
  have hr := H.cx.rawK_norm hp2 hi hw
  have hr1 : ‖w - p‖ ≤ 1 := by linarith
  set g := gm F (tN N) (X i) w with hg
  have hgQ : g ∈ Qc X i := hcd.himg ▸ mem_image_of_mem _ hw
  have hg0 : g ≠ 0 := hni.φ_ne hne hr1
  refine ⟨g, (hni.norm_bounds hr1).1, (hni.norm_bounds hr1).2, ?_, ?_⟩
  · rw [H.zP_cell hp hi hw, zt, kap, add_sub_cancel_right, ← hg, Fp_eq H.cx.hN H.cx.hs i hgQ, Tfl]
    have hu := flatDirection_unit hg0
    refine ray_value H.cx.hN H.cx.hs i hu (norm_pos_iff.mpr hg0) ?_
    have hn : ∀ b ∈ siteSet X i (densityScale N), b ≠ 0 := fun _ h => siteSet_nonzero H.cx.hN H.cx.hs i h
    refine (clipped_cell_on_ray _ hn clip_pos hu (norm_nonneg g)).mp ?_
    rw [flatDirection_recovers]; exact hgQ
  · have := hni.kap_le hne hr1
    have he := hni.e1
    exact this.trans (by linarith)

theorem z_bound (hZ : ZP X F A L P Z) {w : ℂ} (hw : w ∈ inner A L) (hfar : ∀ p ∈ P, 1 / 10 ≤ ‖w - p‖) : |logPot P Z w| ≤ BT + 20 := by
  by_cases h : ∀ p ∈ P, w ∉ rawK X F p
  · rw [(H.off_zero hZ hw h).1, abs_zero]; unfold BT; norm_num
  push Not at h
  obtain ⟨p, hp, hwK⟩ := h
  have hr := hfar p hp
  have hne : w ≠ p := fun e => by rw [e, sub_self, norm_zero] at hr; norm_num at hr
  obtain ⟨i, hi⟩ := H.idx hp
  have hr2 := H.cx.rawK_norm (H.inB2 (H.P_rec hp)) hi hwK
  obtain ⟨g, h1, h2, h3, h4⟩ := H.val_cell hp hwK hne
  rw [hZ.eq w (Pk.inner_mid hw) (H.not_P hp hwK hne)]
  have hg0 : 0 < ‖g‖ := by linarith
  have h5 := abs_log_le hg0
  have h6 : ‖g‖⁻¹ ≤ 11 := by rw [inv_le_comm₀ hg0 (by norm_num)]; norm_num; linarith
  have h7 : |cut ‖w - p‖ * (log ‖g‖ - log ‖w - p‖)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (cut_nonneg _)]
    calc _ ≤ 1 * 1 := mul_le_mul (cut_le_one _) h4 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  rw [abs_le] at *
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2, h7.1, h7.2]

theorem z_pole (hZ : ZP X F A L P Z) {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) {w : ℂ} (hne : w ≠ p) (hr : ‖w - p‖ ≤ 1 / 10) :
    |logPot P Z w + log ‖w - p‖| ≤ BT := by
  obtain ⟨i, hi⟩ := H.idx hp
  have hwK : w ∈ rawK X F p := H.cx.ball_sub (H.inB2 (H.P_rec hp)) hi (by rw [mem_ball, dist_eq_norm]; linarith)
  obtain ⟨g, -, -, h3, -⟩ := H.val_cell hp hwK hne
  rw [hZ.eq w (H.cell_mid hp hpi hwK) (H.not_P hp hwK hne)]
  rw [cut_eq_one (by linarith [rIn_gt])] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1; ring

/-- The gradient on a cell away from its point. -/
theorem dir_bound (hZ : ZP X F A L P Z) {p : ℂ} (hp : p ∈ P) (hpi : p ∈ inner A L) :
    ∫ w in rawK X F p \ ball p (1 / 10), ‖gradient (logPot P Z) w‖ ^ 2 ≤ (3 * BT + Mm + 10) ^ 2 * 4 := by
  obtain ⟨i, hi⟩ := H.idx hp
  have hp2 := H.inB2 (H.P_rec hp)
  have hcd := H.cx.cd hp2 hi
  have hM := Mm_ge
  have hBT : (0 : ℝ) < BT := by unfold BT; norm_num
  have hmK : MeasurableSet (rawK X F p \ ball p (1 / 10)) := hcd.hK.diff measurableSet_ball
  have hae : ∀ᵐ w ∂volume.restrict (rawK X F p \ ball p (1 / 10)), ‖gradient (logPot P Z) w‖ ^ 2 ≤ (3 * BT + Mm + 10) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset (H.cpt_ae hp hi), ae_restrict_mem hmK] with w hc hw
    have hr : 1 / 10 ≤ ‖w - p‖ := by simpa [dist_eq_norm] using hw.2
    have hr2 := H.cx.rawK_norm hp2 hi hw.1
    have hni := H.cx.ni hp2 hi
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [H.grad_cell hZ hp hpi hc, hc.grad.gradient]
    have h1 := (adj_close hni.e0 hni.e1 (hni.iso w (by linarith)) (gradient (Fp X i) (gm F (tN N) (X i) w) +
      (‖gm F (tN N) (X i) w‖ ^ 2)⁻¹ • gm F (tN N) (X i) w)).1.trans
      (mul_le_mul (show 1 + ep N L ≤ 101 / 100 by linarith [hni.e1]) hc.bd (norm_nonneg _) (by norm_num))
    have h2 := hni.mrem_le hc.ne (by linarith)
    have h3 : ‖(‖w - p‖ ^ 2)⁻¹ • (w - p)‖ ≤ 10 := by
      rw [← polU_eq, norm_polU, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h4 : Mm * ep N L ≤ Mm * 1 := mul_le_mul_of_nonneg_left (by linarith [H.cx.he]) (by linarith)
    refine (norm_sub_le _ _).trans ?_
    have h5 := norm_add_le (ContinuousLinearMap.adjoint (gmD F (tN N) (X i) w) (gradient (Fp X i) (gm F (tN N) (X i) w) +
      (‖gm F (tN N) (X i) w‖ ^ 2)⁻¹ • gm F (tN N) (X i) w)) (mrem (gm F (tN N) (X i)) (gmD F (tN N) (X i)) p w)
    linarith
  have hfin : volume (rawK X F p \ ball p (1 / 10)) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hcd.fin.lt_top).ne
  have hconst : IntegrableOn (fun _ : ℂ => (3 * BT + Mm + 10) ^ 2) (rawK X F p \ ball p (1 / 10)) := integrableOn_const hfin
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hconst hae).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (measureReal_mono (sdiff_subset.trans hcd.hKs) measure_closedBall_lt_top.ne).trans ?_
  rw [measureReal_def, Complex.volume_closedBall]
  simp
  linarith [pi_le_four]

/-- Two cells overlap in a null set. -/
theorem null_cells {p p' : ℂ} (hp : p ∈ P) (hp' : p' ∈ P) (hne : p ≠ p') : volume (rawK X F p ∩ rawK X F p') = 0 := by
  obtain ⟨i, hi⟩ := H.idx hp
  obtain ⟨j, hj⟩ := H.idx hp'
  have hp2 := H.inB2 (H.P_rec hp)
  have hp3 := H.inB3 (H.P_rec hp)
  have hcd := H.cx.cd hp2 hi
  have hij : i ≠ j := fun h => hne (H.cx.inj hp3 (H.inB3 (H.P_rec hp')) (by rw [hi, hj, h]))
  have hQ : ∀ᵐ g ∂volume.restrict (Qc X i), g ∈ interior (Qc X i) := by
    rw [ae_restrict_iff' (Qc_measurable X i)]
    have h1 : ∀ᵐ g : ℂ, g ∉ frontier (Qc X i) := compl_mem_ae_iff.mpr (clippedPlanarCell_null_boundary _ _)
    filter_upwards [h1] with g hg hgQ
    by_contra h
    have hcl : IsClosed (Qc X i) := (clippedPlanarCell_compact _ _).isClosed
    exact hg (by rw [hcl.frontier_eq]; exact ⟨hgQ, h⟩)
  have h2 := hcd.pull hQ
  rw [ae_restrict_iff' hcd.hK] at h2
  refine measure_mono_null (fun w hw => ?_) h2
  simp only [mem_compl_iff, mem_setOf_eq, Classical.not_imp]
  refine ⟨hw.1, fun hint => ?_⟩
  obtain ⟨a1, a2, a3⟩ := (H.cx.mem_rawK hp3 hi).mp hw.1
  obtain ⟨-, b2, -⟩ := (H.cx.mem_rawK (H.inB3 (H.P_rec hp')) hj).mp hw.2
  have hρ := Excess.densityScale_pos H.cx.hN
  obtain ⟨a, haS, ha⟩ := common_cell_active_facet X hij hρ a3 a2 b2
  have hw3 : InB (L + 3) w := (hp2.near a1).mono (by linarith)
  rw [← (H.cx.phi_eq hp3 hw3 hi a1).2] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := effectiveSites_separated_from_origin H.cx.hN H.cx.hs i 0 haS
    rw [norm_zero] at this; exact (not_le.mpr (by positivity)) this
  -- move outwards along `a`
  set g := gm F (tN N) (X i) w
  have hc : Tendsto (fun s : ℝ => g + s • a) (𝓝 0) (𝓝 g) := by
    have : Continuous fun s : ℝ => g + s • a := by fun_prop
    have h := this.tendsto 0; simpa using h
  obtain ⟨s, hs1, hs2⟩ := (((hc.eventually (mem_interior_iff_mem_nhds.mp hint)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs0 : 0 < s := hs2
  have h3 : g + s • a ∈ clippedPlanarCell (effectiveSites X i (densityScale N)) clipRadius := by rw [← Qc_eq]; exact hs1
  have h4 := (clippedPlanarCell_mem.mp h3).2 a haS
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h4
  have h5 : 0 < s * ‖a‖ ^ 2 := mul_pos hs0 (pow_pos (norm_pos_iff.mpr ha0) 2)
  linarith

end Pk

/-- The number of physical facets is bounded (packing of the effective sites). -/
theorem facets_le (hN : 0 < N) (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) : ((physicalFacets X i).card : ℝ) ≤ 33 := by
  classical
  set T := physicalFacets X i with hT
  have hmem : ∀ a ∈ T, a ∈ effectiveSites X i (densityScale N) ∧ ‖a‖ ≤ 2 * clipRadius := by
    intro a ha
    rw [hT, Excess.physicalFacets_eq_near] at ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    exact ⟨(effectiveSites_finite ..).mem_toFinset.mp h1, h2⟩
  have hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 564 / 1000 ≤ ‖a - b‖ := by
    intro a ha b hb hab
    have h1 := effectiveSites_pairwise_separated hN hs i (hmem a ha).1 (hmem b hb).1 hab
    rw [dist_eq_norm] at h1
    linarith [separation_radius_lower]
  have hdisj : (T : Set ℂ).PairwiseDisjoint fun a => ball a (282 / 1000) := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [hsep a ha b hb hab]
  have h1 : ∑ a ∈ T, volume.real (ball a (282 / 1000)) ≤ volume.real (ball (0 : ℂ) (16 / 10)) := by
    rw [← measureReal_biUnion_finset hdisj fun _ _ => measurableSet_ball]
    refine measureReal_mono ?_ measure_ball_lt_top.ne
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨a, ha, hza⟩ := hz
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hza
    have h2 := (hmem a ha).2
    calc ‖z‖ = ‖(z - a) + a‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < 16 / 10 := by linarith [clip_lt]
  have hv : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → volume.real (ball c r) = r ^ 2 * π := fun c r hr => by
    rw [measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hr]
  simp only [hv _ _ (show (0 : ℝ) ≤ 282 / 1000 by norm_num), hv _ _ (show (0 : ℝ) ≤ 16 / 10 by norm_num), Finset.sum_const, nsmul_eq_mul] at h1
  have hπ := pi_pos
  have h2 : ((T.card : ℝ) * (282 / 1000) ^ 2) * π ≤ (16 / 10) ^ 2 * π := by linarith
  have h3 := le_of_mul_le_mul_right h2 hπ
  linarith

theorem deg_le (hN : 0 < N) (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    (Strain.deg (fun k => (X k : Space)) i : ℝ) - 6 ≤ 1000 * (1 + 2 * Excess.pointExcess X i) := by
  have h1 := facets_le hN hs i
  have h2 := Excess.cellMargin_nonneg hN hs i
  have h3 := Excess.lostAt_nonneg hN hs i
  have h4 := coefficient_bounds.2.2
  have h5 : (11 / 10000 : ℝ) * Excess.lostAt X i ≤ -facetCoefficient * Excess.lostAt X i := mul_le_mul_of_nonneg_right h4 h3
  have h6 : Excess.lostAt X i = (Strain.deg (fun k => (X k : Space)) i : ℝ) - (physicalFacets X i).card := rfl
  unfold Excess.pointExcess
  linarith

namespace Pk

variable (H : Pk X F A L P)
include H

/-- At most one repair is active. -/
theorem single (w : ℂ) : (∃ p ∈ P, ∀ p' ∈ P, p' ≠ p → rOut ≤ ‖w - p'‖) ∨ ∀ p ∈ P, rOut ≤ ‖w - p‖ := by
  by_cases h : ∀ p ∈ P, rOut ≤ ‖w - p‖
  · exact Or.inr h
  push Not at h
  obtain ⟨p, hp, hr⟩ := h
  refine Or.inl ⟨p, hp, fun p' hp' hne => ?_⟩
  have h1 := H.sepP hp' hp hne
  have h2 : ‖p' - p‖ ≤ ‖w - p'‖ + ‖w - p‖ := by
    calc ‖p' - p‖ = ‖(w - p) - (w - p')‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  linarith [rOut_lt]

theorem pot_close (hZ : ZP X F A L P Z) {w : ℂ} (hw : w ∈ inner A L) (hfar : ∀ p ∈ P, 1 / 10 ≤ ‖w - p‖) :
    |logPot P Z w - rawZ X F w| ≤ 4 * ep N L := by
  have hwP : w ∉ P := fun h => by have := hfar w h; rw [sub_self, norm_zero] at this; norm_num at this
  have he := H.cx.ep0
  rw [hZ.eq w (Pk.inner_mid hw) hwP, zP, add_sub_cancel_left]
  have hz : ∀ p, rOut ≤ ‖w - p‖ → cut ‖w - p‖ * kap (gk F N p) p w = 0 := fun p h => by rw [cut_eq_zero h, zero_mul]
  rcases H.single w with ⟨p, hp, h⟩ | h
  · rw [Finset.sum_eq_single p (fun p' hp' hne => hz p' (h p' hp' hne)) fun h => absurd hp h]
    by_cases h1 : rOut ≤ ‖w - p‖
    · rw [hz p h1, abs_zero]; positivity
    obtain ⟨i, hi⟩ := H.idx hp
    have hne : w ≠ p := fun e => hwP (e ▸ hp)
    have h2 := (H.cx.ni (H.inB2 (H.P_rec hp)) hi).kap_le hne (by linarith [rOut_lt, not_le.mp h1])
    rw [abs_mul, abs_of_nonneg (cut_nonneg _), gk, hi]
    calc _ ≤ 1 * (4 * ep N L) := mul_le_mul (cut_le_one _) h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [Finset.sum_eq_zero fun p hp => hz p (h p hp), abs_zero]; positivity

theorem field_close {w : ℂ} (hw : w ∈ inner A L) (hfar : ∀ p ∈ P, 1 / 10 ≤ ‖w - p‖) :
    ‖Ef X F A L P w - rawE X F w‖ ≤ (75 + 6 * Kc) * ep N L := by
  have he := H.cx.ep0
  have hK := Kc_nonneg
  have hwR : w ∈ Rc A L := Pk.mid_rec (Pk.inner_mid hw)
  rw [Ef, indicator_of_mem hwR, sub_sub_cancel_left, norm_neg]
  have hz : ∀ p, rOut ≤ ‖w - p‖ → cr F N p w = 0 := fun p h => corr_of_ge h
  rcases H.single w with ⟨p, hp, h⟩ | h
  · rw [Finset.sum_eq_single p (fun p' hp' hne => hz p' (h p' hp' hne)) fun h => absurd hp h]
    exact H.cr_far hp (hfar p hp)
  · rw [Finset.sum_eq_zero fun p hp => hz p (h p hp), norm_zero]; positivity

theorem field_int {δ : ℝ} (hδ : 16 * ((75 + 6 * Kc) * (ep N L * L)) ^ 2 ≤ δ) :
    ∫ w in inner A L \ ⋃ p ∈ P, ball p (1 / 10), ‖Ef X F A L P w - rawE X F w‖ ^ 2 ≤ δ := by
  set S := inner A L \ ⋃ p ∈ P, ball p (1 / 10) with hS
  have hL := H.cx.L1
  have hsub : S ⊆ closedBall (0 : ℂ) (2 * L) := fun w hw => by
    have h := H.rec_inB (Pk.mid_rec (Pk.inner_mid hw.1))
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith [h.1, h.2])
  have hfin : volume S < ⊤ := (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hSm : MeasurableSet S := (inner_meas A L).diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  have h1 := norm_setIntegral_le_of_norm_le_const (C := ((75 + 6 * Kc) * ep N L) ^ 2) hfin
    (f := fun w => ‖Ef X F A L P w - rawE X F w‖ ^ 2) fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) (H.field_close hw.1 fun p hp => ?_) 2
      by_contra hc
      exact hw.2 (mem_iUnion₂.mpr ⟨p, hp, by rw [mem_ball, dist_eq_norm]; exact not_le.mp hc⟩)
  have h2 : volume.real S ≤ 16 * L ^ 2 := by
    refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans ?_
    rw [measureReal_def, Complex.volume_closedBall]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L), ENNReal.coe_toReal, NNReal.coe_real_pi]
    nlinarith [pi_le_four, sq_nonneg L]
  refine (le_abs_self _).trans (h1.trans (le_trans ?_ hδ))
  calc _ ≤ ((75 + 6 * Kc) * ep N L) ^ 2 * (16 * L ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

end Pk

end Paper3.SqrtLimit.X.PieceAux
