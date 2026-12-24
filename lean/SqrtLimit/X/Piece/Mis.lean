import SqrtLimit.X.Piece.Field

/-!
# X1, part 15: the field mismatch in the plane, pointwise

`mis_ae`: almost everywhere in the rectangle `E − ∇(potential)` is the mismatch `∇h − ∇z` of the sphere in the chart, up to
an error `≤ CE · ep`. The leading singular parts `ep/|w − p|` of the repair of the field and of the repair of the potential
cancel (`Nr.core`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (σ pole)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.C (rIn rOut corr corr_of_ge)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ}

/-- What holds at almost every point `w` of the cell of `p`. -/
structure CPt (X : Configuration N) (F : Frame) (P : Finset ℂ) (p : ℂ) (i : Fin N) (w : ℂ) : Prop where
  int : w ∈ interior (rawK X F p)
  ne : w ≠ p
  grad : HasGradientAt (zP X F P) (ContinuousLinearMap.adjoint (gmD F (tN N) (X i) w)
    (gradient (Fp X i) (gm F (tN N) (X i) w) + (‖gm F (tN N) (X i) w‖ ^ 2)⁻¹ • gm F (tN N) (X i) w) +
      mrem (gm F (tN N) (X i)) (gmD F (tN N) (X i)) p w - (‖w - p‖ ^ 2)⁻¹ • (w - p)) w
  gradF : HasGradientAt (Fp X i) (gradient (Fp X i) (gm F (tN N) (X i) w)) (gm F (tN N) (X i) w)
  bd : ‖gradient (Fp X i) (gm F (tN N) (X i) w) + (‖gm F (tN N) (X i) w‖ ^ 2)⁻¹ • gm F (tN N) (X i) w‖ ≤ 2 * BT

/-- The constant of the flattening error. -/
def CE : ℝ := 200 + 6 * Kc + Mm + 5 * BT

theorem CE_pos : 0 < CE := by unfold CE BT; linarith [Kc_nonneg, Mm_ge]

namespace Pk

variable (H : Pk X F A L P)
include H

theorem cpt_ae {p : ℂ} (hp : p ∈ P) {i : Fin N} (hi : sphPt F N p = X i) : ∀ᵐ w ∂volume.restrict (rawK X F p), CPt X F P p i w := by
  have hp2 := H.inB2 (H.P_rec hp)
  have hp3 := H.inB3 (H.P_rec hp)
  have hcd := H.cx.cd hp2 hi
  have hQ : ∀ᵐ g ∂volume.restrict (Qc X i), g ∈ interior (Qc X i) := by
    rw [ae_restrict_iff' (Qc_measurable X i)]
    have h1 : ∀ᵐ g : ℂ, g ∉ frontier (Qc X i) := compl_mem_ae_iff.mpr (clippedPlanarCell_null_boundary _ _)
    filter_upwards [h1] with g hg hgQ
    by_contra h
    have hcl : IsClosed (Qc X i) := (clippedPlanarCell_compact _ _).isClosed
    exact hg (by rw [hcl.frontier_eq]; exact ⟨hgQ, h⟩)
  filter_upwards [hcd.grad_ae, hcd.pull hQ, ae_restrict_mem hcd.hK] with w ⟨h0, h1, h2, h3, h4, _⟩ h5 hw
  have hint : w ∈ interior (rawK X F p) := by
    rw [mem_interior_iff_mem_nhds]
    have hc := ((H.cx.ni hp2 hi).der w h1).continuousAt
    have hr := H.cx.rawK_norm hp2 hi hw
    have hb : ball p 1 ∈ 𝓝 w := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
    filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds h5), hb] with z hz hzb
    have hz1 : ‖z - p‖ ≤ 1 := by rw [mem_ball, dist_eq_norm] at hzb; exact hzb.le
    obtain ⟨a1, a2⟩ := H.cx.phi_eq hp3 ((hp2.near hz1).mono (by linarith)) hi hz1
    refine (H.cx.mem_rawK hp3 hi).mpr ⟨hz1, (mem_cell_iff H.cx.hN X i a1).mpr ?_⟩
    rw [← a2]; exact interior_subset hz
  refine ⟨hint, h0, ?_, h3, h4⟩
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hint] with z hz using H.zP_cell hp hi hz

/-- The repair of the other points vanishes on the cell. -/
theorem Ef_cell {p w : ℂ} (hp : p ∈ P) {i : Fin N} (hi : sphPt F N p = X i) (hw : w ∈ rawK X F p) (hwR : w ∈ Rc A L) :
    Ef X F A L P w = rawE X F w - cr F N p w := by
  rw [Ef, indicator_of_mem hwR]
  congr 1
  refine Finset.sum_eq_single p (fun p' hp' hne => ?_) fun h => absurd hp h
  obtain ⟨j, hj⟩ := H.idx hp'
  have := H.cx.far (H.inB2 (H.P_rec hp)) (H.inB3 (H.P_rec hp')) hi hj hne hw
  rw [cr, corr_of_ge (by linarith [rOut_lt])]

/-- The potential gradient of the sphere in the plane. -/
theorem trial_pair {p w : ℂ} (hp : p ∈ P) {i : Fin N} (hi : sphPt F N p = X i) (hwR : w ∈ Rc A L) (hr : ‖w - p‖ ≤ 63 / 100)
    {T : ℂ} (hT : HasGradientAt (Fp X i) T (gm F (tN N) (X i) w))
    (hS : Excess.IsSurfaceGradient (Excess.trialPot X) (Excess.trialField X (sphPt F N w)) (sphPt F N w)) (h : ℂ) :
    tN N * ⟪F.dΨ ((tN N : ℂ) * w) h, Excess.trialField X (sphPt F N w)⟫_ℝ = ⟪T, gmD F (tN N) (X i) w h⟫_ℝ := by
  have hp2 := H.inB2 (H.P_rec hp)
  have hp3 := H.inB3 (H.P_rec hp)
  have hw2 := H.inB2 hwR
  have k1 := H.curve_plane hw2 (G := fun _ => Excess.trialField X (sphPt F N w)) hS.2 h
  have hl : HasDerivAt (fun s : ℝ => w + s • h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  have hd : HasFDerivAt (Fp X i ∘ gm F (tN N) (X i)) (((InnerProductSpace.toDual ℝ ℂ) T).comp (gmD F (tN N) (X i) w)) (w + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact (hasGradientAt_iff_hasFDerivAt.mp hT).comp w ((H.cx.ni hp2 hi).der w (by linarith))
  have k2 := hd.comp_hasDerivAt 0 hl
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at k2
  refine (k1.unique (k2.congr_of_eventuallyEq ?_))
  have hc : ContinuousAt (fun s : ℝ => w + s • h) 0 := hl.continuousAt
  have hb : ball p 1 ∈ 𝓝 (w + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
  filter_upwards [hc.preimage_mem_nhds hb] with s hs
  have hs1 : ‖w + s • h - p‖ ≤ 1 := by
    have : w + s • h ∈ ball p 1 := hs
    rw [mem_ball, dist_eq_norm] at this; exact this.le
  exact H.cx.rawZ_eq hp3 ((hp2.near hs1).mono (by linarith)) hi hs1

theorem gram_close {w : ℂ} (hwR : w ∈ Rc A L) (a b : ℂ) :
    |⟪F.dΨ ((tN N : ℂ) * w) a, F.dΨ ((tN N : ℂ) * w) b⟫_ℝ - ⟪a, b⟫_ℝ| ≤ ep N L * ‖a‖ * ‖b‖ := by
  refine bil_close (fun h => (F.strain_Ψ ?_ h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) a b
  all_goals
    have h1 : ((tN N : ℂ) * w).im ^ 2 ≤ lb N L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.cx.inB (H.Rc_sub hwR)).2 2
  · have := H.cx.hl
    have h0 : 0 ≤ lb N L := (abs_nonneg _).trans (H.cx.inB (H.Rc_sub hwR)).2
    nlinarith
  · have := H.cx.t0; unfold ep; linarith

/-- The comparison of the two gradients at a point of a cell. -/
theorem cell_err {p w : ℂ} (hp : p ∈ P) {i : Fin N} (hi : sphPt F N p = X i) (hwR : w ∈ Rc A L) (hc : CPt X F P p i w)
    (hS : Excess.IsSurfaceGradient (Excess.trialPot X) (Excess.trialField X (sphPt F N w)) (sphPt F N w)) :
    ‖(tN N : ℂ) * psh F ((tN N : ℂ) * w) (Excess.trialField X (sphPt F N w)) - cr F N p w - gradient (zP X F P) w‖ ≤ CE * ep N L := by
  have hp2 := H.inB2 (H.P_rec hp)
  have hp3 := H.inB3 (H.P_rec hp)
  have hw3 := H.Rc_sub hwR
  have hr := H.cx.rawK_norm hp2 hi (interior_subset hc.int)
  have hr1 : ‖w - p‖ ≤ 1 := by linarith
  have hni := H.cx.ni hp2 hi
  have hnr := H.cx.nr hp3 hw3 hi hr1
  have ht := H.cx.t0
  have he := H.cx.ep0
  have he1 := H.cx.he
  have hK := Kc_nonneg
  have hM := Mm_ge
  have hbox : |((tN N : ℂ) * w).im| ≤ 1 / 100 := (H.cx.inB hw3).2.trans H.cx.hl
  have hboxp : |((tN N : ℂ) * p).im| ≤ 1 / 100 := (H.cx.inB hp3).2.trans H.cx.hl
  have hpos : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc.ne)
  have hpair := H.trial_pair hp hi hwR hr hc.gradF hS
  have htan : ⟪Excess.trialField X (sphPt F N w), F.Ψ ((tN N : ℂ) * w)⟫_ℝ = 0 := by rw [← H.cx.coe hw3]; exact hS.1
  have hmr := hni.mrem_le hc.ne hr1
  have hBT : (0 : ℝ) < BT := by unfold BT; norm_num
  rw [hc.grad.gradient]
  set u := (tN N : ℂ) * w
  set tf := Excess.trialField X (sphPt F N w)
  set φ := gm F (tN N) (X i)
  set D := gmD F (tN N) (X i)
  set T := gradient (Fp X i) (φ w)
  set R := T + (‖φ w‖ ^ 2)⁻¹ • φ w with hR
  set a := (tN N : ℂ) * psh F u tf with ha
  have hda : F.dΨ u a = tN N • tf := by rw [ha, map_tmul, dΨ_psh F (by linarith) htan]
  have hdah : ∀ h, ⟪F.dΨ u a, F.dΨ u h⟫_ℝ = ⟪T, D w h⟫_ℝ := fun h => by
    rw [hda, real_inner_smul_left, real_inner_comm, hpair h]
  by_cases h1 : ‖w - p‖ < rIn
  · -- near the point
    set b := a + (‖F.dΨ ((tN N : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • (w - p) - ContinuousLinearMap.adjoint (D w) R with hb
    have e : a - cr F N p w - (ContinuousLinearMap.adjoint (D w) R + mrem φ D p w - (‖w - p‖ ^ 2)⁻¹ • (w - p)) = b - mrem φ D p w := by
      rw [Pk.cr_near hc.ne h1, polU_eq, hb]; abel
    have hR0 : ‖ContinuousLinearMap.adjoint (D w) R‖ ≤ 101 / 100 * (2 * BT) := by
      refine (adj_close hni.e0 hni.e1 (hni.iso w hr1) R).1.trans (mul_le_mul (by linarith) hc.bd (norm_nonneg _) (by norm_num))
    have key : ⟪F.dΨ u b, F.dΨ u b⟫_ℝ ≤ (2 * ep N L + ep N L * (101 / 100 * (2 * BT))) * ‖b‖ := by
      have hcore := hnr.core hc.ne hbox hboxp (by linarith [H.cx.t1]) b
      have hg := H.gram_close hwR (ContinuousLinearMap.adjoint (D w) R) b
      have e1 : ⟪F.dΨ u b, F.dΨ u b⟫_ℝ = (⟪F.dΨ u (w - p), F.dΨ u b⟫_ℝ / ‖F.dΨ ((tN N : ℂ) * p) (w - p)‖ ^ 2 -
          ⟪φ w, D w b⟫_ℝ / ‖φ w‖ ^ 2) - (⟪F.dΨ u (ContinuousLinearMap.adjoint (D w) R), F.dΨ u b⟫_ℝ -
            ⟪ContinuousLinearMap.adjoint (D w) R, b⟫_ℝ) := by
        have e2 : F.dΨ u b = F.dΨ u a + (‖F.dΨ ((tN N : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • F.dΨ u (w - p) -
            F.dΨ u (ContinuousLinearMap.adjoint (D w) R) := by rw [hb, map_sub, map_add, map_smul]
        have e3 : T = R - (‖φ w‖ ^ 2)⁻¹ • φ w := by rw [hR]; abel
        have e4 : ∀ h, ⟪F.dΨ u b, F.dΨ u h⟫_ℝ = ⟪T, D w h⟫_ℝ +
            (‖F.dΨ ((tN N : ℂ) * p) (w - p)‖ ^ 2)⁻¹ * ⟪F.dΨ u (w - p), F.dΨ u h⟫_ℝ -
              ⟪F.dΨ u (ContinuousLinearMap.adjoint (D w) R), F.dΨ u h⟫_ℝ := fun h => by
          rw [e2, inner_sub_left, inner_add_left, hdah, real_inner_smul_left]
        have e5 : ⟪T, D w b⟫_ℝ = ⟪R, D w b⟫_ℝ - (‖φ w‖ ^ 2)⁻¹ * ⟪φ w, D w b⟫_ℝ := by
          conv_lhs => rw [e3]
          rw [inner_sub_left, real_inner_smul_left]
        rw [e4 b, e5, adj_inner]
        ring
      rw [e1]
      have h2 : 200 * tN N * ‖b‖ ≤ 2 * ep N L * ‖b‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        unfold ep; linarith [sq_nonneg (lb N L)]
      have h3 : ep N L * ‖ContinuousLinearMap.adjoint (D w) R‖ * ‖b‖ ≤ ep N L * (101 / 100 * (2 * BT)) * ‖b‖ := by gcongr
      have h4 := (abs_le.mp hcore).2
      have h5 := (abs_le.mp hg).1
      linarith
    have hbn := small_of_gram F hbox (by positivity) key
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    unfold CE
    have : 0 ≤ Kc * ep N L := by positivity
    have : 0 ≤ BT * ep N L := by positivity
    linarith
  · -- away from the point
    have hr13 : 13 / 100 ≤ ‖w - p‖ := by linarith [rIn_gt, not_lt.mp h1]
    have hinv : ‖w - p‖⁻¹ ≤ 100 / 13 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; norm_num; linarith
    have hkg := hni.kg_le hc.ne hr1
    have hkg' : ‖NI.kg φ D p w‖ ≤ 70 * ep N L := by
      refine hkg.trans ?_
      have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 9 * ep N L by positivity)
      linarith
    have hcr := H.cr_far hp (show 1 / 10 ≤ ‖w - p‖ by linarith)
    set b := a - ContinuousLinearMap.adjoint (D w) T with hb
    have e : a - cr F N p w - (ContinuousLinearMap.adjoint (D w) R + mrem φ D p w - (‖w - p‖ ^ 2)⁻¹ • (w - p)) =
        b - cr F N p w - NI.kg φ D p w - mrem φ D p w := by
      rw [hR, map_add, map_smul, hb, NI.kg]; abel
    have hTn : ‖T‖ ≤ 2 * BT + 11 := by
      have e3 : T = R - (‖φ w‖ ^ 2)⁻¹ • φ w := by rw [hR]; abel
      have hn := (hni.norm_bounds hr1).1
      have hn0 : 0 < ‖φ w‖ := by linarith
      have h2 : ‖(‖φ w‖ ^ 2)⁻¹ • φ w‖ ≤ 11 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (‖φ w‖ ^ 2)⁻¹)]
        have : (‖φ w‖ ^ 2)⁻¹ * ‖φ w‖ = ‖φ w‖⁻¹ := by field_simp
        rw [this, inv_le_comm₀ hn0 (by norm_num)]; norm_num; linarith
      rw [e3]; exact (norm_sub_le _ _).trans (add_le_add hc.bd h2)
    have hR0 : ‖ContinuousLinearMap.adjoint (D w) T‖ ≤ 101 / 100 * (2 * BT + 11) := by
      refine (adj_close hni.e0 hni.e1 (hni.iso w hr1) T).1.trans (mul_le_mul (by linarith) hTn (norm_nonneg _) (by norm_num))
    have key : ⟪F.dΨ u b, F.dΨ u b⟫_ℝ ≤ (ep N L * (101 / 100 * (2 * BT + 11))) * ‖b‖ := by
      have hg := H.gram_close hwR (ContinuousLinearMap.adjoint (D w) T) b
      have e1 : ⟪F.dΨ u b, F.dΨ u b⟫_ℝ = -(⟪F.dΨ u (ContinuousLinearMap.adjoint (D w) T), F.dΨ u b⟫_ℝ -
            ⟪ContinuousLinearMap.adjoint (D w) T, b⟫_ℝ) := by
        have e2 : F.dΨ u b = F.dΨ u a - F.dΨ u (ContinuousLinearMap.adjoint (D w) T) := by rw [hb, map_sub]
        have e4 : ∀ h, ⟪F.dΨ u b, F.dΨ u h⟫_ℝ = ⟪T, D w h⟫_ℝ -
              ⟪F.dΨ u (ContinuousLinearMap.adjoint (D w) T), F.dΨ u h⟫_ℝ := fun h => by
          rw [e2, inner_sub_left, hdah]
        rw [e4 b, adj_inner]; ring
      rw [e1]
      have h3 : ep N L * ‖ContinuousLinearMap.adjoint (D w) T‖ * ‖b‖ ≤ ep N L * (101 / 100 * (2 * BT + 11)) * ‖b‖ := by gcongr
      have h5 := (abs_le.mp hg).1
      linarith
    have hbn := small_of_gram F hbox (by positivity) key
    rw [e]
    have n1 := norm_sub_le (b - cr F N p w - NI.kg φ D p w) (mrem φ D p w)
    have n2 := norm_sub_le (b - cr F N p w) (NI.kg φ D p w)
    have n3 := norm_sub_le b (cr F N p w)
    unfold CE
    have : 0 ≤ Kc * ep N L := by positivity
    have : 0 ≤ BT * ep N L := by positivity
    linarith

end Pk

end Paper3.SqrtLimit.X.PieceAux
