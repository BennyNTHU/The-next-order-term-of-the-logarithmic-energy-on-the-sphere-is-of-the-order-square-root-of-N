import SqrtLimit.X.Piece.Area

/-!
# X1, part 11: the trial potential of the piece

`Pk` : `P` is the finite set of the points of the configuration in the rectangle. `zP` is the raw trial potential, corrected near
the points so that its singular part is exactly `−log|w − p|`. `exists_Z`: there is a Lipschitz `Z` with `logPot P Z = zP` on
the rectangle without a margin of width `1`, and the regular part at the points is `coreShift`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.C (cut rIn rOut cut_eq_one cut_eq_zero cut_nonneg cut_le_one cut_contDiff)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ}

/-- The hypotheses on the rectangle and its points. -/
structure Pk (X : Configuration N) (F : Frame) (A L : ℝ) (P : Finset ℂ) : Prop where
  cx : Cx X L
  A0 : 0 < A
  AL : A ≤ L
  mem : ∀ w, w ∈ P ↔ w ∈ recC (-A) A 0 L ∧ ∃ i, sphPt F N w = X i

/-- The rectangle without a margin of width `1`. -/
def mid (A L : ℝ) : Set ℂ := recC (-A + 1) (A - 1) 1 (L - 1)

theorem recC_closed (a b c d : ℝ) : IsClosed (recC a b c d) := by
  have : recC a b c d = {z : ℂ | a ≤ z.re} ∩ ({z : ℂ | z.re ≤ b} ∩ ({z : ℂ | c ≤ z.im} ∩ {z : ℂ | z.im ≤ d})) := by ext; rfl
  rw [this]
  exact (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

theorem recC_near {a b c d r : ℝ} {w w' : ℂ} (h : w ∈ recC a b c d) (hr : ‖w' - w‖ ≤ r) : w' ∈ recC (a - r) (b + r) (c - r) (d + r) := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm (w' - w)).trans hr)
  have h2 := abs_le.mp ((Complex.abs_im_le_norm (w' - w)).trans hr)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem recC_mono {a b c d a' b' c' d' : ℝ} (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : c' ≤ c) (h4 : d ≤ d') : recC a b c d ⊆ recC a' b' c' d' :=
  fun _ ⟨h, i, j, k⟩ => ⟨h1.trans h, i.trans h2, h3.trans j, k.trans h4⟩

theorem finite_pts (H : Cx X L) (hAL : A ≤ L) : {w | w ∈ recC (-A) A 0 L ∧ ∃ i, sphPt F N w = X i}.Finite := by
  have hL := H.L1
  refine Set.Finite.of_finite_image (f := sphPt F N) ((Set.finite_range X).subset ?_) (H.sph_injOn.mono ?_)
  · rintro _ ⟨w, ⟨-, i, hi⟩, rfl⟩; exact ⟨i, hi.symm⟩
  · rintro w ⟨⟨a, b, c, d⟩, -⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

namespace Pk

variable (H : Pk X F A L P)
include H

theorem rec_inB {w : ℂ} (hw : w ∈ recC (-A) A 0 L) : InB L w := by
  obtain ⟨a, b, c, d⟩ := hw
  have := H.AL; have := H.cx.L1
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

omit H in
theorem mid_rec {w : ℂ} (hw : w ∈ mid A L) : w ∈ recC (-A) A 0 L :=
  recC_mono (by linarith) (by linarith) (by linarith) (by linarith) hw

omit H in
theorem inner_mid {w : ℂ} (hw : w ∈ inner A L) : w ∈ mid A L :=
  recC_mono (by linarith) (by linarith) (by linarith) (by linarith) hw

omit H in
theorem inner_near {w w' : ℂ} (hw : w ∈ inner A L) (h : ‖w' - w‖ ≤ 1) : w' ∈ mid A L :=
  recC_mono (by linarith) (by linarith) (by linarith) (by linarith) (recC_near hw h)

omit H in
theorem mid_near {w w' : ℂ} (hw : w ∈ mid A L) (h : ‖w' - w‖ ≤ 1) : w' ∈ recC (-A) A 0 L :=
  recC_mono (by linarith) (by linarith) (by linarith) (by linarith) (recC_near hw h)

theorem inB2 {w : ℂ} (hw : w ∈ recC (-A) A 0 L) : InB (L + 2) w := (H.rec_inB hw).mono (by linarith)
theorem inB3 {w : ℂ} (hw : w ∈ recC (-A) A 0 L) : InB (L + 3) w := (H.rec_inB hw).mono (by linarith)

theorem P_rec {p : ℂ} (hp : p ∈ P) : p ∈ recC (-A) A 0 L := ((H.mem p).mp hp).1

theorem idx {p : ℂ} (hp : p ∈ P) : ∃ i, sphPt F N p = X i := ((H.mem p).mp hp).2

theorem sepP {p p' : ℂ} (hp : p ∈ P) (hp' : p' ∈ P) (hne : p ≠ p') : 563 / 1000 ≤ ‖p - p'‖ := by
  obtain ⟨i, hi⟩ := H.idx hp
  obtain ⟨j, hj⟩ := H.idx hp'
  exact H.cx.sep (H.inB3 (H.P_rec hp)) (H.inB3 (H.P_rec hp')) hi hj hne

/-- A point of the middle part is uncovered iff it is in no cell of `P`. -/
theorem uncov_iff {w : ℂ} (hw : w ∈ mid A L) : sphPt F N w ∈ Excess.uncovered X ↔ ∀ p ∈ P, w ∉ rawK X F p := by
  constructor
  · intro h p hp hK
    obtain ⟨i, hi⟩ := H.idx hp
    exact H.cx.uncov_of (H.inB3 (H.P_rec hp)) hi hK h
  · intro h
    by_contra hc
    obtain ⟨p, i, hi, h1, -, h2⟩ := H.cx.covered (H.inB2 (Pk.mid_rec hw)) hc
    exact h p ((H.mem p).mpr ⟨Pk.mid_near hw (by linarith), i, hi⟩) h2

end Pk

/-- The gnomonic map at `p`. -/
def gk (F : Frame) (N : ℕ) (p : ℂ) : ℂ → ℂ := gm F (tN N) (sphPt F N p)

/-- The corrected trial potential. -/
def zP (X : Configuration N) (F : Frame) (P : Finset ℂ) (w : ℂ) : ℝ :=
  rawZ X F w + ∑ p ∈ P, cut ‖w - p‖ * kap (gk F N p) p w

namespace Pk

variable (H : Pk X F A L P)
include H

/-- On a cell the corrected potential is the corrected pull-back of Chandler's potential. -/
theorem zP_cell {p w : ℂ} (hp : p ∈ P) {i : Fin N} (hi : sphPt F N p = X i) (hw : w ∈ rawK X F p) :
    zP X F P w = zt (gm F (tN N) (X i)) p (Fp X i) w := by
  have hp3 := H.inB3 (H.P_rec hp)
  have h1 := ((H.cx.mem_rawK hp3 hi).mp hw).1
  have hw3 : InB (L + 3) w := ((H.inB2 (H.P_rec hp)).near h1).mono (by linarith)
  have hs : ∑ p' ∈ P, cut ‖w - p'‖ * kap (gk F N p') p' w = cut ‖w - p‖ * kap (gk F N p) p w := by
    refine Finset.sum_eq_single p (fun p' hp' hne => ?_) fun h => absurd hp h
    obtain ⟨j, hj⟩ := H.idx hp'
    have := H.cx.far (H.inB2 (H.P_rec hp)) (H.inB3 (H.P_rec hp')) hi hj hne hw
    rw [cut_eq_zero (by linarith [rOut_lt]), zero_mul]
  rw [zP, hs, H.cx.rawZ_eq hp3 hw3 hi h1, zt, gk, hi]

/-- Off the cells the potential vanishes. -/
theorem zP_off {w : ℂ} (hw : w ∈ mid A L) (h : ∀ p ∈ P, w ∉ rawK X F p) : zP X F P w = 0 := by
  have hu := (H.uncov_iff hw).mpr h
  have h1 : rawZ X F w = 0 := by
    rw [rawZ, Excess.trialPot_eq H.cx.hN]
    unfold placedTrial cellTrial
    exact if_neg (hu _)
  rw [zP, h1, zero_add]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨i, hi⟩ := H.idx hp
  have h2 : 27 / 100 ≤ ‖w - p‖ := by
    by_contra hc
    exact h p hp (H.cx.ball_sub (H.inB2 (H.P_rec hp)) hi (by rw [mem_ball, dist_eq_norm]; exact not_le.mp hc))
  rw [cut_eq_zero (by linarith [rOut_lt]), zero_mul]

open Classical in
/-- Sums over the configuration: points in the rectangle and the others. -/
theorem sum_split : ∃ R : Finset Point, (∀ y ∈ R, ∀ w ∈ recC (-A) A 0 L, sphPt F N w ≠ y) ∧
    ∀ f : Point → ℝ, ∑ i, f (X i) = ∑ p ∈ P, f (sphPt F N p) + ∑ y ∈ R, f y := by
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

end Pk

/-! ## The Lipschitz extension -/

/-- Lipschitz near a point. -/
def LL (f : ℂ → ℝ) (w : ℂ) : Prop := ∃ K : ℝ≥0, ∃ V ∈ 𝓝 w, LipschitzOnWith K f V

theorem LL.of_contDiffAt {f : ℂ → ℝ} {w : ℂ} (h : ContDiffAt ℝ 1 f w) : LL f w := by
  obtain ⟨K, V, hV, hK⟩ := h.exists_lipschitzOnWith; exact ⟨K, V, hV, hK⟩

theorem LL.congr {f g : ℂ → ℝ} {w : ℂ} (h : LL f w) (he : g =ᶠ[𝓝 w] f) : LL g w := by
  obtain ⟨K, V, hV, hK⟩ := h
  refine ⟨K, V ∩ {z | g z = f z}, inter_mem hV he, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [hx.2, hy.2]; exact hK.dist_le_mul x hx.1 y hy.1

theorem LL.add {f g : ℂ → ℝ} {w : ℂ} (hf : LL f w) (hg : LL g w) : LL (fun z => f z + g z) w := by
  obtain ⟨K, V, hV, hK⟩ := hf
  obtain ⟨K', V', hV', hK'⟩ := hg
  exact ⟨K + K', V ∩ V', inter_mem hV hV', (hK.mono inter_subset_left).add (hK'.mono inter_subset_right)⟩

theorem LL.const (c : ℝ) (w : ℂ) : LL (fun _ => c) w := LL.of_contDiffAt contDiffAt_const

theorem LL.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {w : ℂ} (h : ∀ i ∈ s, LL (f i) w) : LL (fun z => ∑ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LL.const 0 w
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The regular part of `log|gk|` minus the logarithm of the chord. -/
def hin (F : Frame) (N : ℕ) (p w : ℂ) : ℝ :=
  (log (1 + cs F (tN N) (sphPt F N p) w) - log 2) / 2 - log (tN N) - log (cs F (tN N) (sphPt F N p) w)

/-- The correction at one point. -/
def hP (F : Frame) (N : ℕ) (p w : ℂ) : ℝ :=
  if ‖w - p‖ < 1 / 10 then hin F N p w
  else cut ‖w - p‖ * kap (gk F N p) p w + log ‖w - p‖ - log (dist (sphPt F N w) (sphPt F N p))

namespace Cx

variable (H : Cx X L)
include H

omit H in
theorem Bx_nhds {w : ℂ} (hw : InB (L + 2) w) : Bx L ∈ 𝓝 w := by
  refine Filter.mem_of_superset (closedBall_mem_nhds w one_pos) fun z hz => ?_
  exact (hw.near (by simpa [dist_eq_norm] using hz : ‖z - w‖ ≤ 1)).mono (by linarith)

theorem Ψ_contDiffAt {w : ℂ} (hw : InB (L + 3) w) : ContDiffAt ℝ 1 (fun w : ℂ => F.Ψ ((tN N : ℂ) * w)) w := by
  have h1 : ContDiffAt ℝ 1 F.Ψ ((tN N : ℂ) * w) := (F.contDiffAt_Ψ (by linarith [(H.inB hw).2, H.hl])).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun w : ℂ => (tN N : ℂ) * w) w := contDiffAt_const.mul contDiffAt_id
  exact h1.comp w h2

theorem dist_eq {w : ℂ} (hw : InB (L + 3) w) (y : Point) : dist (sphPt F N w) y = ‖F.Ψ ((tN N : ℂ) * w) - y‖ := by
  rw [← H.coe hw, ← dist_eq_norm]; rfl

theorem LL_logdist {w : ℂ} (hw : InB (L + 2) w) {y : Point} (hy : sphPt F N w ≠ y) :
    LL (fun w => log (dist (sphPt F N w) y)) w := by
  have hw3 := hw.mono (show L + 2 ≤ L + 3 by linarith)
  have hne : F.Ψ ((tN N : ℂ) * w) - y ≠ 0 := by
    rw [← H.coe hw3]; exact sub_ne_zero.mpr fun h => hy (Subtype.ext h)
  have h1 := (((H.Ψ_contDiffAt (F := F) hw3).sub contDiffAt_const).norm ℝ hne).log (norm_ne_zero_iff.mpr hne)
  refine (LL.of_contDiffAt h1).congr ?_
  filter_upwards [Cx.Bx_nhds hw] with z hz
  rw [H.dist_eq hz]

theorem cs_contDiffAt {w : ℂ} (hw : InB (L + 3) w) (x : Point) : ContDiffAt ℝ 1 (cs F (tN N) x) w :=
  (H.Ψ_contDiffAt hw).inner ℝ contDiffAt_const

/-- `log|gk| − log dist` near the point. -/
theorem hin_eq {p w : ℂ} {i : Fin N} (hp : InB (L + 3) p) (hw : InB (L + 3) w) (hi : sphPt F N p = X i) (hne : w ≠ p)
    (hr : ‖w - p‖ ≤ 1) : hin F N p w = log ‖gk F N p w‖ - log (dist (sphPt F N w) (sphPt F N p)) := by
  have hn := H.nr hp hw hi hr
  have hc := hn.cs_pos
  have ht := H.t0
  have hd : 0 < dist (sphPt F N w) (sphPt F N p) := dist_pos.mpr fun h => hne (H.inj hw hp h)
  have e1 := hn.gm_normsq
  have e2 : dist (sphPt F N w) (sphPt F N p) ^ 2 = 2 * (1 - cs F (tN N) (X i) w) := by
    rw [H.dist_eq hw, hi, hn.cs_eq]; ring
  have hc1 : cs F (tN N) (X i) w < 1 := by nlinarith [pow_pos hd 2]
  unfold hin gk
  rw [hi] at hd e2 ⊢
  set c := cs F (tN N) (X i) w
  have l1 : 2 * log ‖gm F (tN N) (X i) w‖ = log (1 - c) + log (1 + c) - 2 * log (tN N) - 2 * log c := by
    have h3 : (1 - c ^ 2) = (1 - c) * (1 + c) := by ring
    have h4 := congrArg log e1
    rw [Real.log_pow, h3, Real.log_div (mul_ne_zero (by linarith) (by linarith)) (by positivity),
      Real.log_mul (by linarith) (by linarith), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
    push_cast at h4; linarith
  have l2 : 2 * log (dist (sphPt F N w) (X i)) = log 2 + log (1 - c) := by
    have h4 := congrArg log e2
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h4
    push_cast at h4; linarith
  linarith

theorem LL_hP {p w : ℂ} {i : Fin N} (hp : InB (L + 2) p) (hw : InB (L + 2) w) (hi : sphPt F N p = X i) : LL (hP F N p) w := by
  have hp3 := hp.mono (show L + 2 ≤ L + 3 by linarith)
  have hw3 := hw.mono (show L + 2 ≤ L + 3 by linarith)
  have hc : Continuous fun z : ℂ => ‖z - p‖ := by fun_prop
  by_cases h1 : ‖w - p‖ < 1 / 10
  · have hc0 : 0 < cs F (tN N) (sphPt F N p) w := by rw [hi]; exact (H.nr hp3 hw3 hi (by linarith)).cs_pos
    have hcd := H.cs_contDiffAt (F := F) hw3 (sphPt F N p)
    have h2 : ContDiffAt ℝ 1 (hin F N p) w := by
      unfold hin
      exact ((((contDiffAt_const.add hcd).log (by positivity)).sub contDiffAt_const).div_const 2 |>.sub contDiffAt_const).sub
        (hcd.log hc0.ne')
    refine (LL.of_contDiffAt h2).congr ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with z hz
    rw [hP, if_pos hz]
  · have hne : w ≠ p := fun h => h1 (by rw [h, sub_self, norm_zero]; norm_num)
    have hsne : sphPt F N w ≠ sphPt F N p := fun h => hne (H.inj hw3 hp3 h)
    have hlog : ContDiffAt ℝ 1 (fun z : ℂ => log ‖z - p‖) w :=
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hne)).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hld : LL (fun z => -log (dist (sphPt F N z) (sphPt F N p))) w := by
      obtain ⟨K, V, hV, hK⟩ := H.LL_logdist hw hsne; exact ⟨K, V, hV, hK.neg⟩
    -- the second expression near `w`
    have h2 : hP F N p =ᶠ[𝓝 w] fun z => (cut ‖z - p‖ * kap (gk F N p) p z + log ‖z - p‖) + -log (dist (sphPt F N z) (sphPt F N p)) := by
      filter_upwards [Cx.Bx_nhds hw, isOpen_ne.mem_nhds hne] with z hz hzp
      unfold hP
      split_ifs with h
      · rw [H.hin_eq hp3 hz hi hzp (by linarith), cut_eq_one (by linarith [rIn_gt]), kap]; ring
      · ring
    refine LL.congr (LL.add ?_ hld) h2
    by_cases h3 : ‖w - p‖ < 1 / 2
    · have hr : ‖w - p‖ ≤ 1 := by linarith
      have hc0 : 0 < cs F (tN N) (sphPt F N p) w := by rw [hi]; exact (H.nr hp3 hw3 hi hr).cs_pos
      have hg : ContDiffAt ℝ 1 (gk F N p) w := by
        unfold gk gm
        exact (contDiffAt_const.div (H.cs_contDiffAt hw3 _) hc0.ne').smul ((prj _).contDiff.contDiffAt.comp w (H.Ψ_contDiffAt hw3))
      have hg0 : gk F N p w ≠ 0 := by unfold gk; rw [hi]; exact (H.ni hp hi).φ_ne hne hr
      have hct : ContDiffAt ℝ 1 (fun z : ℂ => cut ‖z - p‖) w :=
        cut_contDiff.contDiffAt.comp w ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hne))
      refine LL.of_contDiffAt (ContDiffAt.add (hct.mul ?_) hlog)
      unfold kap
      exact ((hg.norm ℝ hg0).log (norm_ne_zero_iff.mpr hg0)).sub hlog
    · refine (LL.of_contDiffAt hlog).congr ?_
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show rOut < ‖w - p‖ by linarith [rOut_lt]))] with z hz
      rw [cut_eq_zero (le_of_lt hz)]; ring

end Cx

namespace Pk

variable (H : Pk X F A L P)
include H

/-- **The potential of the piece.** -/
theorem exists_Z : ∃ Z : ℂ → ℝ, (∃ M, LipschitzWith M Z) ∧ (∀ w ∈ mid A L, w ∉ P → logPot P Z w = zP X F P w) ∧
    ∀ p ∈ P, p ∈ mid A L → regAt P Z p = coreShift := by
  have hN := H.cx.hN
  obtain ⟨R, hR1, hR2⟩ := H.sum_split
  obtain ⟨C, hC⟩ := placedCorrection_lipschitz hN (Excess.injective_of_separated hN H.cx.hs) H.cx.hs
  set Z₁ : ℂ → ℝ := fun w => (placedCorrection hN X (sphPt F N w) + ∑ p ∈ P, hP F N p w) +
    ∑ y ∈ R, -log (dist (sphPt F N w) y) with hZ₁
  have hloc : LocallyLipschitzOn (mid A L) Z₁ := by
    intro w hw
    have hwr := Pk.mid_rec hw
    have hw2 := H.inB2 hwr
    have h1 : LL (fun w => placedCorrection hN X (sphPt F N w)) w := by
      have hK : LipschitzOnWith ⟨1001 / 1000 * tN N, by have := H.cx.t0; positivity⟩ (sphPt F N) (Bx L) := by
        refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
        have := (H.cx.dist_bounds (F := F) ha hb).2
        rw [_root_.dist_eq_norm a b]
        calc _ ≤ _ := this
          _ = 1001 / 1000 * tN N * ‖a - b‖ := by ring
      exact ⟨_, _, Cx.Bx_nhds hw2, hC.comp_lipschitzOnWith hK⟩
    have h2 : LL (fun w => ∑ p ∈ P, hP F N p w) w := LL.sum P fun p hp => by
      obtain ⟨i, hi⟩ := H.idx hp
      exact H.cx.LL_hP (H.inB2 (H.P_rec hp)) hw2 hi
    have h3 : LL (fun w => ∑ y ∈ R, -log (dist (sphPt F N w) y)) w := LL.sum R fun y hy => by
      obtain ⟨K, V, hV, hK⟩ := H.cx.LL_logdist hw2 (hR1 y hy w hwr); exact ⟨K, V, hV, hK.neg⟩
    obtain ⟨K, V, hV, hK⟩ := (h1.add h2).add h3
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  have hcomp : IsCompact (mid A L) := by
    refine Metric.isCompact_of_isClosed_isBounded (recC_closed _ _ _ _) ((Bx_bounded L).subset fun w hw => H.inB3 (Pk.mid_rec hw))
  obtain ⟨M, hM⟩ := hloc.exists_lipschitzOnWith_of_compact hcomp
  obtain ⟨Z, hZ, hZe⟩ := hM.extend_real
  refine ⟨Z, ⟨M, hZ⟩, fun w hw hwP => ?_, fun p hp hpm => ?_⟩
  · have hwr := Pk.mid_rec hw
    have hw3 := H.inB3 hwr
    have hnp : ∀ i, sphPt F N w ≠ X i := fun i h => hwP ((H.mem w).mpr ⟨hwr, i, h⟩)
    have h1 : ∀ p ∈ P, hP F N p w = cut ‖w - p‖ * kap (gk F N p) p w + log ‖w - p‖ + -log (dist (sphPt F N w) (sphPt F N p)) := by
      intro p hp
      obtain ⟨i, hi⟩ := H.idx hp
      unfold hP
      split_ifs with h
      · rw [H.cx.hin_eq (H.inB3 (H.P_rec hp)) hw3 hi (fun e => hwP (e ▸ hp)) (by linarith), cut_eq_one (by linarith [rIn_gt]), kap]; ring
      · ring
    have h2 := hR2 fun y => -log (dist (sphPt F N w) y)
    have h3 : rawZ X F w = configurationPotential X (sphPt F N w) + placedCorrection hN X (sphPt F N w) := trialPot_split hN X hnp
    have h4 : configurationPotential X (sphPt F N w) = ∑ i, -log (dist (sphPt F N w) (X i)) := rfl
    rw [logPot, ← hZe hw, zP, h3, h4, h2]
    simp only [hZ₁]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  · obtain ⟨i, hi⟩ := H.idx hp
    have hp3 := H.inB3 (H.P_rec hp)
    have hpole := placed_pole_value hN (Excess.injective_of_separated hN H.cx.hs) i
    rw [trialPoleValue] at hpole
    have h5 : regularPotential X i (X i) = ∑ p' ∈ P.erase p, -log (dist (sphPt F N p) (sphPt F N p')) +
        ∑ y ∈ R, -log (dist (sphPt F N p) y) := by
      classical
      have h6 := hR2 fun y => if y = X i then 0 else -log (dist (X i) y)
      have h7 : regularPotential X i (X i) = ∑ j, if X j = X i then 0 else -log (dist (X i) (X j)) := by
        unfold regularPotential
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun j hj => (if_neg fun h => (Finset.mem_erase.mp hj).1 (H.cx.idx_inj h)).symm
      rw [h7, h6, ← Finset.add_sum_erase _ _ hp, if_pos hi, zero_add, hi]
      congr 1
      · refine Finset.sum_congr rfl fun p' hp' => if_neg fun h => (Finset.mem_erase.mp hp').1 ?_
        exact H.cx.inj (H.inB3 (H.P_rec (Finset.mem_of_mem_erase hp'))) hp3 (h.trans hi.symm)
      · exact Finset.sum_congr rfl fun y hy => if_neg fun h => hR1 y hy p (H.P_rec hp) (hi.trans h.symm)
    have h6 : hP F N p p = -log (tN N) := by
      have hc1 : cs F (tN N) (sphPt F N p) p = 1 := by
        rw [cs, ← H.cx.coe hp3, inner_self_pt]
      rw [hP, if_pos (by rw [sub_self, norm_zero]; norm_num), hin, hc1, Real.log_one]
      norm_num
    have h7 : ∀ p' ∈ P.erase p, hP F N p' p = log ‖p - p'‖ + -log (dist (sphPt F N p) (sphPt F N p')) := by
      intro p' hp'
      have h8 := H.sepP hp (Finset.mem_of_mem_erase hp') (Ne.symm (Finset.mem_erase.mp hp').1)
      rw [hP, if_neg (by linarith), cut_eq_zero (by linarith [rOut_lt])]; ring
    rw [regAt, ← hZe hpm]
    simp only [hZ₁]
    rw [← Finset.add_sum_erase _ _ hp, h6, Finset.sum_congr rfl h7, Finset.sum_add_distrib]
    rw [hi] at h5 ⊢
    rw [h5, densityScale_eq hN, Real.log_inv] at hpole
    linarith

end Pk

end Paper3.SqrtLimit.X.PieceAux
