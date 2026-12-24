import SqrtLimit.X.Piece.TrialAE

/-!
# X1, part 9: the box of the configuration in the plane

`Cx X F L` collects the standing hypotheses: `X` separated, the box `|re|, |im| ≤ L + 3` is small on the sphere
(`lb = tN (L + 3) ≤ 1/100`), and the distortion `ep = 2 lb² + 100 tN` is `≤ 1/1000`. Results: distances (`dist_bounds`),
points and cells (`cd`: the cell of a point is a nearly isometric image of Chandler's clipped planar cell).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper.P1 (Frame)

/-- The size of the box on the sphere. -/
def lb (N : ℕ) (L : ℝ) : ℝ := tN N * (L + 3)

/-- The distortion of the charts in the box. -/
def ep (N : ℕ) (L : ℝ) : ℝ := 2 * lb N L ^ 2 + 100 * tN N

structure Cx {N : ℕ} (X : Configuration N) (L : ℝ) : Prop where
  hN : 0 < N
  hs : Separated X (2 / √(N : ℝ))
  L1 : 1 ≤ L
  hl : lb N L ≤ 1 / 100
  he : ep N L ≤ 1 / 1000

/-- The box. -/
def InB (L : ℝ) (w : ℂ) : Prop := |w.re| ≤ L ∧ |w.im| ≤ L

theorem InB.near {L r : ℝ} {w w' : ℂ} (h : InB L w) (hr : ‖w' - w‖ ≤ r) : InB (L + r) w' := by
  have h1 := (Complex.abs_re_le_norm (w' - w)).trans hr
  have h2 := (Complex.abs_im_le_norm (w' - w)).trans hr
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  obtain ⟨a, b⟩ := h
  rw [abs_le] at *
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, a.1, a.2, b.1, b.2]

theorem InB.mono {L L' : ℝ} {w : ℂ} (h : InB L w) (hL : L ≤ L') : InB L' w := ⟨h.1.trans hL, h.2.trans hL⟩

variable {N : ℕ} {X : Configuration N} {F : Frame} {L : ℝ}

namespace Cx

variable (H : Cx X L)
include H

theorem t0 : 0 < tN N := tN_pos H.hN

theorem t1 : tN N ≤ 1 / 100000 := by
  have := H.he; unfold ep at this; nlinarith [sq_nonneg (lb N L)]

theorem ep0 : 0 < ep N L := by unfold ep; have := H.t0; positivity

theorem inB {w : ℂ} (hw : InB (L + 3) w) : |((tN N : ℂ) * w).re| ≤ lb N L ∧ |((tN N : ℂ) * w).im| ≤ lb N L := by
  have ht := H.t0
  unfold lb
  constructor
  · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hw.1 ht.le
  · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hw.2 ht.le

theorem coe {w : ℂ} (hw : InB (L + 3) w) : (sphPt F N w : Space) = F.Ψ ((tN N : ℂ) * w) := by
  have h := (H.inB hw).2
  have h1 : ‖sph F N w‖ = 1 := F.norm_Ψ (by linarith [H.hl])
  unfold sphPt; rw [dif_pos h1]; rfl

theorem sph_iff {w : ℂ} (hw : InB (L + 3) w) (y : Point) : sph F N w = y ↔ sphPt F N w = y := by
  rw [← Subtype.coe_inj, H.coe hw]; rfl

theorem dist_bounds {w w' : ℂ} (hw : InB (L + 3) w) (hw' : InB (L + 3) w') :
    999 / 1000 * (tN N * ‖w - w'‖) ≤ dist (sphPt F N w) (sphPt F N w') ∧
      dist (sphPt F N w) (sphPt F N w') ≤ 1001 / 1000 * (tN N * ‖w - w'‖) := by
  have ht := H.t0
  have hl := H.hl
  obtain ⟨a1, a2⟩ := H.inB hw
  obtain ⟨b1, b2⟩ := H.inB hw'
  have h := chord_bounds F (show lb N L ≤ 1 / 10 by linarith) a1 a2 b1 b2
  have e : dist (sphPt F N w) (sphPt F N w') = ‖F.Ψ ((tN N : ℂ) * w) - F.Ψ ((tN N : ℂ) * w')‖ := by
    rw [← H.coe hw, ← H.coe hw', ← dist_eq_norm]; rfl
  rw [← mul_sub, norm_tmul ht.le, ← e] at h
  have hl2 : lb N L ^ 2 ≤ 1 / 10000 := by
    have h0 : 0 ≤ lb N L := (abs_nonneg _).trans a1
    nlinarith
  have hx := sq_nonneg (tN N * ‖w - w'‖)
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).mp (le_trans ?_ h.1)
    nlinarith
  · refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp (h.2.trans ?_)
    nlinarith

theorem inj {w w' : ℂ} (hw : InB (L + 3) w) (hw' : InB (L + 3) w') (h : sphPt F N w = sphPt F N w') : w = w' := by
  have h1 := (H.dist_bounds (F := F) hw hw').1
  rw [h, dist_self] at h1
  have h2 : ‖w - w'‖ ≤ 0 := by
    have ht := H.t0
    by_contra hc
    push Not at hc
    have : 0 < tN N * ‖w - w'‖ := by positivity
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

theorem exists_w {w : ℂ} (hw : InB (L + 2) w) {y : Point} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 9 / 10)
    (hy : dist y (sphPt F N w) ≤ s * tN N) : ∃ w', sphPt F N w' = y ∧ ‖w' - w‖ ≤ 11 / 10 * s ∧ InB (L + 3) w' := by
  have ht := H.t0
  have hw3 := hw.mono (show L + 2 ≤ L + 3 by linarith)
  obtain ⟨a1, a2⟩ := H.inB hw3
  have hsl : s * tN N ≤ lb N L := by
    unfold lb; have := H.L1; nlinarith
  have hy' : ‖(y : Space) - F.Ψ ((tN N : ℂ) * w)‖ ≤ s * tN N := by
    rw [← H.coe hw3, ← dist_eq_norm]; exact hy
  obtain ⟨u, hu, -, -, h3⟩ := exists_near F H.hl (by positivity) hsl a1 a2 hy'
  have htc : (tN N : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (tN N : ℂ) * (u / (tN N : ℂ)) = u := mul_div_cancel₀ _ htc
  have h4 : ‖u / (tN N : ℂ) - w‖ ≤ 11 / 10 * s := by
    have h5 : tN N * ‖u / (tN N : ℂ) - w‖ ≤ tN N * (11 / 10 * s) := by
      rw [← norm_tmul ht.le, mul_sub, e]; linarith
    exact le_of_mul_le_mul_left h5 ht
  have h6 : InB (L + 3) (u / (tN N : ℂ)) := (hw.near h4).mono (by linarith)
  refine ⟨_, ?_, h4, h6⟩
  apply Subtype.ext
  rw [H.coe h6, e, hu]

/-! ## Points -/

theorem nr {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hw : InB (L + 3) w) (hi : sphPt F N p = X i) (hr : ‖w - p‖ ≤ 1) :
    Nr F (tN N) (X i) p w where
  t0 := H.t0
  t1 := by linarith [H.t1]
  hx := by rw [← H.coe hp, hi]
  hp := by linarith [(H.inB hp).2, H.hl]
  hw := by linarith [(H.inB hw).2, H.hl]
  hr := hr

theorem phi_eq {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hw : InB (L + 3) w) (hi : sphPt F N p = X i) (hr : ‖w - p‖ ≤ 1) :
    0 < ⟪(sphPt F N w : Space), (X i : Space)⟫_ℝ ∧
      gm F (tN N) (X i) w = flatCoordinate (densityScale N) (X i) (sphPt F N w) := by
  have h := (H.nr hp hw hi hr).cs_pos
  have h' : 0 < ⟪(sphPt F N w : Space), (X i : Space)⟫_ℝ := by rw [H.coe hw]; exact h
  refine ⟨h', ?_⟩
  rw [flat_eq h', densityScale_eq H.hN, gm, cs, H.coe hw]

/-- The gnomonic coordinate at a point of the box is a nearly isometric map. -/
theorem ni {p : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) :
    NI (gm F (tN N) (X i)) (gmD F (tN N) (X i)) p (ep N L) := by
  have hp3 := hp.mono (show L + 2 ≤ L + 3 by linarith)
  have hw : ∀ w, ‖w - p‖ ≤ 1 → InB (L + 3) w := fun w h => (hp.near h).mono (by linarith)
  have ht := H.t0
  have ht1 := H.t1
  refine ⟨H.ep0.le, by linarith [H.he], fun w h => (H.nr hp3 (hw w h) hi h).hasFDerivAt, fun w h v => ?_, fun w h => ?_⟩
  · refine ((H.nr hp3 (hw w h) hi h).gmD_iso v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h1 : ((tN N : ℂ) * w).im ^ 2 ≤ lb N L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.inB (hw w h)).2 2
    have h2 : tN N ^ 2 ≤ tN N := by nlinarith
    unfold ep; linarith
  · refine (H.nr hp3 (hw w h) hi h).taylor.trans ?_
    have h1 : 15 * tN N ≤ ep N L := by unfold ep; linarith [sq_nonneg (lb N L)]
    have h2 : ‖w - p‖ ^ 2 ≤ ‖w - p‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) h
    exact mul_le_mul h1 h2 (sq_nonneg _) H.ep0.le

theorem sepN : 564 / 1000 * tN N ≤ 2 / √(N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast H.hN
  have h1 : tN N = √(4 * π) / √(N : ℝ) := by rw [tN, Real.sqrt_div (by positivity)]
  have h2 : √(4 * π) ≤ 3.5458 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
  rw [h1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem idx_inj {i j : Fin N} (h : X i = X j) : i = j := Excess.injective_of_separated H.hN H.hs h

theorem sep {p p' : ℂ} {i j : Fin N} (hp : InB (L + 3) p) (hp' : InB (L + 3) p') (hi : sphPt F N p = X i) (hj : sphPt F N p' = X j)
    (hne : p ≠ p') : 563 / 1000 ≤ ‖p - p'‖ := by
  have hij : i ≠ j := fun h => hne (H.inj hp hp' (by rw [hi, hj, h]))
  have h1 := H.hs i j hij
  have h2 := (H.dist_bounds (F := F) hp hp').2
  rw [hi, hj] at h2
  have h3 := H.sepN
  have ht := H.t0
  have h4 : tN N * (564 / 1000) ≤ tN N * (1001 / 1000 * ‖p - p'‖) := by linarith
  have := le_of_mul_le_mul_left h4 ht
  linarith

/-! ## Cells -/

theorem mem_rawK {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hi : sphPt F N p = X i) :
    w ∈ rawK X F p ↔ ‖w - p‖ ≤ 1 ∧ sphPt F N w ∈ voronoiCell X i ∧
      sphPt F N w ∈ sphericalClip (X i) (densityScale N) clipRadius := by
  unfold rawK
  constructor
  · rintro ⟨h1, j, hj, h2, h3⟩
    have : j = i := H.idx_inj (by rw [← hi]; exact ((H.sph_iff hp _).mp hj).symm)
    subst this; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, i, (H.sph_iff hp _).mpr hi, h2, h3⟩

theorem clip_dist {i : Fin N} {y : Point} (hy : y ∈ sphericalClip (X i) (densityScale N) clipRadius) :
    dist y (X i) ≤ 621 / 1000 * tN N := by
  have ht := H.t0
  have h := Excess.dist_le_of_clip (Excess.densityScale_pos H.hN) clip_pos hy
  rw [densityScale_eq H.hN, div_inv_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
  linarith [radius_enclosure.2]

theorem rawK_norm {p w : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) (hw : w ∈ rawK X F p) :
    ‖w - p‖ ≤ 63 / 100 := by
  obtain ⟨h1, -, h3⟩ := (H.mem_rawK (hp.mono (by linarith)) hi).mp hw
  have h4 := H.clip_dist h3
  rw [← hi] at h4
  have h5 := (H.dist_bounds (F := F) ((hp.near h1).mono (by linarith)) (hp.mono (show L + 2 ≤ L + 3 by linarith))).1
  have ht := H.t0
  have h6 : tN N * (999 / 1000 * ‖w - p‖) ≤ tN N * (621 / 1000) := by linarith
  have := le_of_mul_le_mul_left h6 ht
  linarith

theorem ball_sub {p : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) : ball p (27 / 100) ⊆ rawK X F p := by
  intro w hw
  have hr : ‖w - p‖ < 27 / 100 := by simpa [dist_eq_norm] using hw
  have hr1 : ‖w - p‖ ≤ 1 := by linarith
  have hp3 := hp.mono (show L + 2 ≤ L + 3 by linarith)
  have hw3 : InB (L + 3) w := (hp.near hr1).mono (by linarith)
  obtain ⟨h1, h2⟩ := H.phi_eq hp3 hw3 hi hr1
  refine (H.mem_rawK hp3 hi).mpr ⟨hr1, (mem_cell_iff H.hN X i h1).mpr ?_⟩
  rw [← h2, Qc_eq]
  have h3 := ((H.ni hp hi).norm_bounds hr1).2
  refine clippedPlanarCell_inner_ball (σ := 1 / √π) ?_ (effectiveSites_separated_from_origin H.hN H.hs i) ?_
  · have h4 : (1.7 : ℝ) ≤ √π := by rw [Real.le_sqrt (by norm_num) pi_pos.le]; linarith [pi_gt_three]
    have h5 : 1 / √π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [clip_gt]
  · rw [mem_closedBall_zero_iff]
    linarith [separation_radius_lower]

/-- A point of a cell is far from the other points of the box. -/
theorem far {p p' w : ℂ} {i j : Fin N} (hp : InB (L + 2) p) (hp' : InB (L + 3) p') (hi : sphPt F N p = X i)
    (hj : sphPt F N p' = X j) (hne : p' ≠ p) (hw : w ∈ rawK X F p) : 28 / 100 ≤ ‖w - p'‖ := by
  have hp3 := hp.mono (show L + 2 ≤ L + 3 by linarith)
  obtain ⟨h1, h2, -⟩ := (H.mem_rawK hp3 hi).mp hw
  have hw3 : InB (L + 3) w := (hp.near h1).mono (by linarith)
  have hij : i ≠ j := fun h => hne (H.inj hp' hp3 (by rw [hi, hj, h]))
  have h3 := H.hs i j hij
  have h4 := h2 j
  have h5 : dist (X i) (X j) ≤ 2 * dist (sphPt F N w) (X j) := by
    have := dist_triangle (X i) (sphPt F N w) (X j)
    rw [dist_comm (X i) (sphPt F N w)] at this; linarith
  rw [← hj] at h5
  have h6 := (H.dist_bounds (F := F) hw3 hp').2
  have h7 := H.sepN
  have ht := H.t0
  rw [hj] at h5 h6
  have h8 : tN N * (564 / 1000) ≤ tN N * (2002 / 1000 * ‖w - p'‖) := by linarith
  have := le_of_mul_le_mul_left h8 ht
  linarith

theorem sphPt_continuousOn : ContinuousOn (sphPt F N) {w | InB (L + 3) w} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun w => F.Ψ ((tN N : ℂ) * w)) ?_ fun w hw => H.coe hw
  intro w hw
  have h1 : ContinuousAt F.Ψ ((tN N : ℂ) * w) := (F.contDiffAt_Ψ (by linarith [(H.inB hw).2, H.hl])).continuousAt
  exact (h1.comp (f := fun w : ℂ => (tN N : ℂ) * w) (by fun_prop)).continuousWithinAt

omit H in
theorem inB_closed (L : ℝ) : IsClosed {w | InB L w} :=
  (isClosed_le (f := fun w : ℂ => |w.re|) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun w : ℂ => |w.im|) (by fun_prop) continuous_const)

omit H in
theorem voronoi_closed (i : Fin N) : IsClosed (voronoiCell X i) := by
  have : voronoiCell X i = ⋂ j, {y | dist y (X i) ≤ dist y (X j)} := by ext; simp [voronoiCell]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)

theorem rawK_closed {p : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) : IsClosed (rawK X F p) := by
  have e : rawK X F p = ({w | InB (L + 3) w} ∩ sphPt F N ⁻¹'
      (voronoiCell X i ∩ sphericalClip (X i) (densityScale N) clipRadius)) ∩ closedBall p 1 := by
    ext w
    rw [H.mem_rawK (hp.mono (by linarith)) hi]
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨(hp.near h1).mono (by linarith), h2, h3⟩, h1⟩
    · rintro ⟨⟨-, h2, h3⟩, h1⟩; exact ⟨h1, h2, h3⟩
  rw [e]
  exact ((H.sphPt_continuousOn (F := F)).preimage_isClosed_of_isClosed (inB_closed _)
    ((voronoi_closed i).inter (sphericalClip_closed _ _ _))).inter isClosed_closedBall

/-- **The cell of a point is a nearly isometric image of the clipped planar cell.** -/
theorem cd {p : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) :
    CD (gm F (tN N) (X i)) (gmD F (tN N) (X i)) p (ep N L) (rawK X F p) (Qc X i) (Fp X i) (gradient (Fp X i)) (2 * BT) := by
  have hp3 := hp.mono (show L + 2 ≤ L + 3 by linarith)
  have hsub : ∀ {w}, w ∈ rawK X F p → ‖w - p‖ ≤ 1 := fun {w} hw => ((H.mem_rawK hp3 hi).mp hw).1
  have hin : ∀ {w}, ‖w - p‖ ≤ 1 → InB (L + 3) w := fun {w} h => (hp.near h).mono (by linarith)
  refine ⟨H.ni hp hi, (H.rawK_closed hp hi).measurableSet, fun w hw => by simpa [dist_eq_norm] using hsub hw, ?_, ?_,
    Qc_measurable X i, Fp_measurable H.hN H.hs i, by unfold BT; norm_num, ?_⟩
  · intro w hw w' hw' h
    obtain ⟨a1, a2⟩ := H.phi_eq hp3 (hin (hsub hw)) hi (hsub hw)
    obtain ⟨b1, b2⟩ := H.phi_eq hp3 (hin (hsub hw')) hi (hsub hw')
    rw [a2, b2, densityScale_eq H.hN] at h
    have := congrArg (gn (tN N) (X i)) h
    rw [gn_flat H.t0 a1, gn_flat H.t0 b1] at this
    exact H.inj (hin (hsub hw)) (hin (hsub hw')) this
  · ext g
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a1, a2⟩ := H.phi_eq hp3 (hin (hsub hw)) hi (hsub hw)
      rw [a2]; exact (mem_cell_iff H.hN X i a1).mp ((H.mem_rawK hp3 hi).mp hw).2
    · intro hg
      have h1 := gn_inner_pos (tN N) (X i) g
      have h2 := flat_gn H.t0 (X i) g
      rw [← densityScale_eq H.hN] at h2
      have h3 := (mem_cell_iff H.hN X i h1).mpr (by rw [h2]; exact hg)
      have h4 : dist (gn (tN N) (X i) g) (sphPt F N p) ≤ 621 / 1000 * tN N := by rw [hi]; exact H.clip_dist h3.2
      obtain ⟨w, hw1, hw2, hw3⟩ := H.exists_w hp (by norm_num) (by norm_num) h4
      have hw4 : ‖w - p‖ ≤ 1 := by linarith
      refine ⟨w, (H.mem_rawK hp3 hi).mpr ⟨hw4, by rw [hw1]; exact h3⟩, ?_⟩
      rw [(H.phi_eq hp3 hw3 hi hw4).2, hw1, h2]
  · filter_upwards [trial_ae H.hN H.hs i] with g hg using ⟨hg.1, hg.2.1, hg.2.2.1⟩

/-- The raw trial potential near a point. -/
theorem rawZ_eq {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hw : InB (L + 3) w) (hi : sphPt F N p = X i) (hr : ‖w - p‖ ≤ 1) :
    rawZ X F w = Fp X i (gm F (tN N) (X i) w) := by
  obtain ⟨a1, a2⟩ := H.phi_eq hp hw hi hr
  rw [rawZ, Fp, a2, densityScale_eq H.hN, gn_flat H.t0 a1]

/-- Every point of the box that is covered lies in the cell of a point nearby. -/
theorem covered {w : ℂ} (hw : InB (L + 2) w) (hc : sphPt F N w ∉ Excess.uncovered X) :
    ∃ p i, sphPt F N p = X i ∧ ‖p - w‖ ≤ 7 / 10 ∧ InB (L + 3) p ∧ w ∈ rawK X F p := by
  obtain ⟨i, hi⟩ := voronoi_covers H.hN X (sphPt F N w)
  have h1 : sphPt F N w ∈ sphericalClip (X i) (densityScale N) clipRadius := by
    by_contra h; exact hc ((Excess.uncovered_iff hi).mpr h)
  have h2 := H.clip_dist h1
  rw [dist_comm] at h2
  obtain ⟨p, hp1, hp2, hp3⟩ := H.exists_w hw (by norm_num) (by norm_num) h2
  refine ⟨p, i, hp1, by linarith, hp3, (H.mem_rawK hp3 hp1).mpr ⟨by rw [norm_sub_rev]; linarith, hi, h1⟩⟩

theorem uncov_of {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hi : sphPt F N p = X i) (hw : w ∈ rawK X F p) :
    sphPt F N w ∉ Excess.uncovered X := fun h => h i ((H.mem_rawK hp hi).mp hw).2.2

/-! ## The energy of a cell -/

/-- **The energy of a cell against Chandler's sector action.** -/
theorem cell_action {p : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hi : sphPt F N p = X i) :
    2 * coreShift + (∫ w in rawK X F p, Ug (zt (gm F (tN N) (X i)) p (Fp X i)) p w) - log (1 / 5) + 1 ≤
      cellSectorAction (siteSet X i (densityScale N)) + CI (2 * BT) * Jinv * ep N L := by
  have hcd := H.cd hp hi
  have h1 := (abs_le.mp hcd.action_close).2
  have hae : ∀ᵐ g ∂volume.restrict (Qc X i), Ug (Fp X i) 0 g = Ufl (siteSet X i (densityScale N)) g := by
    filter_upwards [trial_ae H.hN H.hs i] with g hg
    unfold Ug Ufl
    rw [hg.2.2.2.1, hg.2.2.2.2, sub_zero]
  have hn : ∀ b ∈ siteSet X i (densityScale N), b ≠ 0 := fun _ h => siteSet_nonzero H.hN H.hs i h
  have h5 : ∀ u : ℂ, ‖u‖ = 1 → 1 / 5 ≤ cellExit (siteSet X i (densityScale N)) clipRadius u := fun u hu =>
    le_trans (by linarith [separation_radius_lower]) (angularExit_ge H.hN H.hs i hu)
  have h2 := flat_action hn h5 ((integrable_congr hae).mp hcd.int_Ug_flat)
  have h3 := integral_congr_ae hae
  change (∫ g in Qc X i, Ufl _ g) + _ = _ at h2
  rw [h3] at h1
  linarith

end Cx

end Paper3.SqrtLimit.X.PieceAux
