import SqrtLimit.X.Piece.Mis

/-!
# X1, part 16: the inequality with the excess measure

`mis_ae` integrated over a set `Ω`, together with the point terms and the uncovered area, gives `excess_ineq`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (σ pole)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.C (rIn rOut corr corr_of_ge cut_eq_zero)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ}

theorem inner_meas (A L : ℝ) : MeasurableSet (inner A L) := (recC_closed _ _ _ _).measurableSet

/-- What we need of the potential. -/
structure ZP (X : Configuration N) (F : Frame) (A L : ℝ) (P : Finset ℂ) (Z : ℂ → ℝ) : Prop where
  eq : ∀ w ∈ mid A L, w ∉ P → logPot P Z w = zP X F P w
  reg : ∀ p ∈ P, p ∈ mid A L → regAt P Z p = coreShift

namespace Pk

variable (H : Pk X F A L P) {Z : ℂ → ℝ} (hZ : ZP X F A L P Z)
include H

/-- A point is a point of its own cell. -/
theorem self_mem {p : ℂ} (hp : p ∈ P) : p ∈ rawK X F p := by
  obtain ⟨i, hi⟩ := H.idx hp
  exact H.cx.ball_sub (H.inB2 (H.P_rec hp)) hi (mem_ball_self (by norm_num))

omit H in
theorem inner_nhds {w : ℂ} (hw : w ∈ inner A L) : mid A L ∈ 𝓝 w :=
  Filter.mem_of_superset (closedBall_mem_nhds w one_pos) fun _ hz => Pk.inner_near hw (by simpa [dist_eq_norm] using hz)

/-- Near a point off the cells everything vanishes. -/
theorem off_nhds {w : ℂ} (hw : w ∈ inner A L) (h : ∀ p ∈ P, w ∉ rawK X F p) :
    (∀ᶠ z in 𝓝 w, sphPt F N z ∈ Excess.uncovered X) ∧ ∀ᶠ z in 𝓝 w, z ∈ mid A L ∧ ∀ p ∈ P, z ∉ rawK X F p := by
  have hu := (H.uncov_iff (Pk.inner_mid hw)).mpr h
  have hopen : IsOpen (Excess.uncovered X) := by
    have : Excess.uncovered X = ⋂ i, (sphericalClip (X i) (densityScale N) clipRadius)ᶜ := by ext y; simp [Excess.uncovered]
    rw [this]
    exact isOpen_iInter_of_finite fun i => (sphericalClip_closed _ _ _).isOpen_compl
  have hw2 := H.inB2 (Pk.mid_rec (Pk.inner_mid hw))
  have hc : ContinuousAt (sphPt F N) w := (H.cx.sphPt_continuousOn (F := F)).continuousAt (Cx.Bx_nhds hw2)
  have h1 : ∀ᶠ z in 𝓝 w, sphPt F N z ∈ Excess.uncovered X := hc.preimage_mem_nhds (hopen.mem_nhds hu)
  refine ⟨h1, ?_⟩
  filter_upwards [h1, Pk.inner_nhds hw] with z hz hzm using ⟨hzm, (H.uncov_iff hzm).mp hz⟩

/-- The repairs vanish off the cells. -/
theorem cr_off {w : ℂ} (h : ∀ p ∈ P, w ∉ rawK X F p) : ∀ p ∈ P, rOut ≤ ‖w - p‖ := by
  intro p hp
  obtain ⟨i, hi⟩ := H.idx hp
  by_contra hc
  exact h p hp (H.cx.ball_sub (H.inB2 (H.P_rec hp)) hi (by rw [mem_ball, dist_eq_norm]; linarith [rOut_lt, not_le.mp hc]))

include hZ

theorem logPot_nhds {p w : ℂ} (hw : w ∈ inner A L) (hp : p ∈ P) (hint : w ∈ interior (rawK X F p)) (hne : w ≠ p) :
    logPot P Z =ᶠ[𝓝 w] zP X F P := by
  obtain ⟨i, hi⟩ := H.idx hp
  filter_upwards [Pk.inner_nhds hw, mem_interior_iff_mem_nhds.mp hint, isOpen_ne.mem_nhds hne] with z hz hzK hzne
  refine hZ.eq z hz fun hzP => ?_
  obtain ⟨j, hj⟩ := H.idx hzP
  have := H.cx.far (H.inB2 (H.P_rec hp)) (H.inB3 (H.P_rec hzP)) hi hj hzne hzK
  rw [sub_self, norm_zero] at this; norm_num at this

theorem off_zero {w : ℂ} (hw : w ∈ inner A L) (h : ∀ p ∈ P, w ∉ rawK X F p) :
    logPot P Z w = 0 ∧ gradient (logPot P Z) w = 0 := by
  have h1 : logPot P Z =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(H.off_nhds hw h).2] with z hz
    rw [hZ.eq z hz.1 fun hzP => hz.2 z hzP (H.self_mem hzP), H.zP_off hz.1 hz.2]
  refine ⟨h1.eq_of_nhds, ?_⟩
  rw [gradient, h1.fderiv_eq]; simp

/-- **The flattening error, pointwise.** -/
theorem err_ae : ∀ᵐ w ∂volume.restrict (inner A L),
    ‖Ef X F A L P w - gradient (logPot P Z) w - (tN N : ℂ) * psh F ((tN N : ℂ) * w) (Excess.mismatch X (sphPt F N w))‖ ≤ CE * ep N L ∧
      ⟪Excess.mismatch X (sphPt F N w), (sphPt F N w : Space)⟫_ℝ = 0 := by
  have hsub : inner A L ⊆ Bx L := fun w hw => H.inB3 (Pk.mid_rec (Pk.inner_mid hw))
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub (H.cx.ae_sph (F := F) (P := fun y =>
    Excess.IsSurfaceGradient (Excess.trialPot X) (Excess.trialField X y) y) (Excess.trialField_spec H.cx.hN H.cx.hs))
  have h2 : ∀ᵐ w : ℂ, ∀ p ∈ P, ∀ i, sphPt F N p = X i → w ∈ rawK X F p → CPt X F P p i w := by
    refine (Finset.eventually_all P).mpr fun p hp => ?_
    rw [ae_all_iff]
    intro i
    by_cases hi : sphPt F N p = X i
    · have h3 := H.cpt_ae hp hi
      rw [ae_restrict_iff' (H.cx.rawK_closed (H.inB2 (H.P_rec hp)) hi).measurableSet] at h3
      filter_upwards [h3] with w hw _ hwK using hw hwK
    · exact Eventually.of_forall fun w h => absurd h hi
  filter_upwards [h1, ae_restrict_of_ae h2, ae_restrict_mem (inner_meas A L)] with w hS hcell hw
  have hwR : w ∈ Rc A L := Pk.mid_rec (Pk.inner_mid hw)
  have hmis : Excess.mismatch X (sphPt F N w) = Excess.poleField X (sphPt F N w) - Excess.trialField X (sphPt F N w) := rfl
  refine ⟨?_, by rw [hmis, inner_sub_left, poleField_tangent, hS.1, sub_zero]⟩
  by_cases h : ∀ p ∈ P, w ∉ rawK X F p
  · obtain ⟨h3, -⟩ := H.off_nhds hw h
    have h4 : Excess.trialPot X (sphPt F N w) = 0 := by
      rw [Excess.trialPot_eq H.cx.hN]; unfold placedTrial cellTrial
      exact if_neg (h3.self_of_nhds _)
    have hopen : IsOpen (Excess.uncovered X) := by
      have : Excess.uncovered X = ⋂ i, (sphericalClip (X i) (densityScale N) clipRadius)ᶜ := by ext y; simp [Excess.uncovered]
      rw [this]
      exact isOpen_iInter_of_finite fun i => (sphericalClip_closed _ _ _).isOpen_compl
    have h5 : Excess.trialPot X =ᶠ[𝓝 (sphPt F N w)] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds h3.self_of_nhds] with y hy
      rw [Excess.trialPot_eq H.cx.hN]; unfold placedTrial cellTrial
      exact if_neg (hy _)
    have h6 : Excess.trialField X (sphPt F N w) = 0 := by
      have h7 : Excess.IsSurfaceGradient (Excess.trialPot X) 0 (sphPt F N w) := by
        refine ⟨inner_zero_left _, fun {γ r v} k1 k2 k3 => ?_⟩
        rw [inner_zero_right]
        refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
        rw [← k1] at h5
        exact k2.eventually h5
      exact hS.unique h7
    have h8 : Ef X F A L P w = rawE X F w := by
      rw [Ef, indicator_of_mem hwR, Finset.sum_eq_zero fun p hp => ?_, sub_zero]
      rw [cr, corr_of_ge (H.cr_off h p hp)]
    rw [h8, (H.off_zero hZ hw h).2, hmis, h6, sub_zero, sub_zero, Pk.rawE_eq, sub_self, norm_zero]
    have := CE_pos; have := H.cx.ep0; positivity
  · push Not at h
    obtain ⟨p, hp, hwK⟩ := h
    obtain ⟨i, hi⟩ := H.idx hp
    have hc := hcell p hp i hi hwK
    have h3 := H.cell_err hp hi hwR hc hS
    have h4 : gradient (logPot P Z) w = gradient (zP X F P) w := by
      rw [gradient, (H.logPot_nhds hZ hw hp hc.int hc.ne).fderiv_eq]; rfl
    rw [H.Ef_cell hp hi hwK hwR, h4, hmis, psh_sub, mul_sub, Pk.rawE_eq]
    refine le_trans (le_of_eq ?_) h3
    congr 1; ring

theorem sq_ae {δ : ℝ} (hδ : 0 < δ) (hep : 8 * ep N L ≤ δ) (hep1 : 4 * ep N L ≤ 1) : ∀ᵐ w ∂volume.restrict (inner A L),
    ‖Ef X F A L P w - gradient (logPot P Z) w‖ ^ 2 ≤
      (1 + δ) * tN N ^ 2 * ‖Excess.mismatch X (sphPt F N w)‖ ^ 2 + (1 + 2 / δ) * (CE * ep N L) ^ 2 := by
  filter_upwards [H.err_ae hZ, ae_restrict_mem (inner_meas A L)] with w ⟨h1, h2⟩ hw
  have hwB : w ∈ Bx L := H.inB3 (Pk.mid_rec (Pk.inner_mid hw))
  have ht := H.cx.t0
  have he := H.cx.ep0
  set v := Excess.mismatch X (sphPt F N w)
  set m := (tN N : ℂ) * psh F ((tN N : ℂ) * w) v with hm
  set q := Ef X F A L P w - gradient (logPot P Z) w
  have him := (H.cx.inB hwB).2
  have hl := H.cx.hl
  -- the norm of the pushed mismatch
  have h3 : ‖m‖ ^ 2 ≤ (1 + 2 * ep N L) * (tN N ^ 2 * ‖v‖ ^ 2) := by
    have hvt : ⟪v, F.Ψ ((tN N : ℂ) * w)⟫_ℝ = 0 := by rw [← H.cx.coe hwB]; exact h2
    have k1 : ((tN N : ℂ) * w).im ^ 2 ≤ lb N L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have k0 : 0 ≤ lb N L := (abs_nonneg _).trans him
    have k2 := (abs_le.mp (F.strain_Ψ (z := (tN N : ℂ) * w) (by nlinarith) (psh F ((tN N : ℂ) * w) v))).1
    rw [dΨ_psh F (by linarith) hvt] at k2
    have k3 : 2 * ((tN N : ℂ) * w).im ^ 2 ≤ ep N L := by unfold ep; linarith
    have k4 := mul_le_mul_of_nonneg_right k3 (sq_nonneg ‖psh F ((tN N : ℂ) * w) v‖)
    have k5 : (1 - ep N L) * ‖psh F ((tN N : ℂ) * w) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
    have k6 : ‖psh F ((tN N : ℂ) * w) v‖ ^ 2 ≤ (1 + 2 * ep N L) * ‖v‖ ^ 2 := by
      have k7 : 1 ≤ (1 + 2 * ep N L) * (1 - ep N L) := by nlinarith
      have k8 := mul_le_mul_of_nonneg_left k5 (show 0 ≤ 1 + 2 * ep N L by linarith)
      have k9 := mul_le_mul_of_nonneg_right k7 (sq_nonneg ‖psh F ((tN N : ℂ) * w) v‖)
      linarith
    rw [hm, norm_tmul ht.le, mul_pow]
    have := mul_le_mul_of_nonneg_left k6 (sq_nonneg (tN N))
    linarith
  -- Young
  have h4 : ‖q‖ ≤ ‖m‖ + CE * ep N L := by
    have := norm_le_norm_add_norm_sub' q m
    linarith
  have hC : 0 ≤ CE * ep N L := by have := CE_pos; positivity
  have h5 : ‖q‖ ^ 2 ≤ (1 + δ / 2) * ‖m‖ ^ 2 + (1 + 2 / δ) * (CE * ep N L) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    have k1 : 2 * ‖m‖ * (CE * ep N L) ≤ δ / 2 * ‖m‖ ^ 2 + 2 / δ * (CE * ep N L) ^ 2 := by
      have k2 : 0 ≤ (δ * ‖m‖ - 2 * (CE * ep N L)) ^ 2 / (2 * δ) := by positivity
      have k3 : (δ * ‖m‖ - 2 * (CE * ep N L)) ^ 2 / (2 * δ) =
          δ / 2 * ‖m‖ ^ 2 + 2 / δ * (CE * ep N L) ^ 2 - 2 * ‖m‖ * (CE * ep N L) := by field_simp; ring
      linarith
    nlinarith
  have h6 : (1 + δ / 2) * (1 + 2 * ep N L) ≤ 1 + δ := by nlinarith [mul_le_mul_of_nonneg_left hep1 hδ.le]
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + δ / 2 by linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ tN N ^ 2 * ‖v‖ ^ 2 by positivity)
  linarith

/-- The integral of the mismatch. -/
theorem sq_int {δ : ℝ} (hδ : 0 < δ) (hep : 8 * ep N L ≤ δ) (hep1 : 4 * ep N L ≤ 1) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hs : Ω ⊆ inner A L) : ∫ w in Ω, ‖Ef X F A L P w - gradient (logPot P Z) w‖ ^ 2 ≤
      (1 + δ) * (∫ y in sphPt F N '' Ω, ‖Excess.mismatch X y‖ ^ 2 ∂σ) + (1 + 2 / δ) * (CE * ep N L) ^ 2 * volume.real Ω := by
  have hsB : inner A L ⊆ Bx L := fun w hw => H.inB3 (Pk.mid_rec (Pk.inner_mid hw))
  have hb : Bornology.IsBounded Ω := (Bx_bounded L).subset (hs.trans hsB)
  have hi := Excess.mismatch_sq_integrable H.cx.hN H.cx.hs
  have hint : IntegrableOn (fun w => ‖Excess.mismatch X (sphPt F N w)‖ ^ 2) Ω := by
    have ham : AEMeasurable (sphPt F N) (volume.restrict (Bx L)) := (H.cx.sphPt_continuousOn (F := F)).aemeasurable (Bx_meas L)
    have h1 : Integrable (fun y => ‖Excess.mismatch X y‖ ^ 2) (Measure.map (sphPt F N) (volume.restrict (Bx L))) := by
      rw [H.cx.map_sph]
      exact (hi.restrict).smul_measure ENNReal.ofReal_ne_top
    exact IntegrableOn.mono_set (h1.comp_aemeasurable ham) (hs.trans hsB)
  have h1 := ae_restrict_of_ae_restrict_of_subset hs (H.sq_ae hZ hδ hep hep1)
  have h2 : IntegrableOn (fun w => (1 + δ) * tN N ^ 2 * ‖Excess.mismatch X (sphPt F N w)‖ ^ 2 + (1 + 2 / δ) * (CE * ep N L) ^ 2) Ω :=
    (hint.const_mul _).add (integrableOn_const hb.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) h2 h1).trans (le_of_eq ?_)
  have h3 : IntegrableOn (fun _ : ℂ => (1 + 2 / δ) * (CE * ep N L) ^ 2) Ω := integrableOn_const hb.measure_lt_top.ne
  rw [integral_add (hint.const_mul _) h3, integral_const_mul, H.cx.integral_sph hi.aestronglyMeasurable hΩ (hs.trans hsB),
    setIntegral_const, smul_eq_mul]
  ring

end Pk

/-- The point term of the piece. -/
def aP (X : Configuration N) (F : Frame) (L c : ℝ) (p : ℂ) : ℝ :=
  open Classical in if h : ∃ i, sphPt F N p = X i then 2 * Excess.pointExcess X h.choose + c * ep N L else 0

/-- The charge. -/
def qP (X : Configuration N) (F : Frame) (p : ℂ) : ℝ :=
  open Classical in if h : ∃ i, sphPt F N p = X i then 6 - (Strain.deg (fun k => (X k : Space)) h.choose : ℝ) else 0

namespace Pk

variable (H : Pk X F A L P)
include H

theorem aP_eq {p : ℂ} {i : Fin N} (hi : sphPt F N p = X i) (c : ℝ) : aP X F L c p = 2 * Excess.pointExcess X i + c * ep N L := by
  have h : ∃ i, sphPt F N p = X i := ⟨i, hi⟩
  have e : h.choose = i := H.cx.idx_inj (by rw [← h.choose_spec, hi])
  rw [aP, dif_pos h, e]

theorem qP_eq {p : ℂ} {i : Fin N} (hi : sphPt F N p = X i) : qP X F p = 6 - (Strain.deg (fun k => (X k : Space)) i : ℝ) := by
  have h : ∃ i, sphPt F N p = X i := ⟨i, hi⟩
  have e : h.choose = i := H.cx.idx_inj (by rw [← h.choose_spec, hi])
  rw [qP, dif_pos h, e]

open Classical in
/-- The point terms. -/
theorem sum_point {Ω : Set ℂ} (hs : Ω ⊆ Rc A L) (c : ℝ) :
    (∑ p ∈ P, Ω.indicator (aP X F L c) p) / 2 = ∑ i ∈ Finset.univ.filter (fun i => X i ∈ sphPt F N '' Ω), Excess.pointExcess X i +
      c * ep N L / 2 * ∑ p ∈ P, Ω.indicator (fun _ => (1 : ℝ)) p := by
  obtain ⟨R, hR1, hR2⟩ := H.sum_split
  set f : Point → ℝ := fun y => if h : ∃ i, X i = y then (if y ∈ sphPt F N '' Ω then Excess.pointExcess X h.choose else 0) else 0 with hf
  have hfX : ∀ i, f (X i) = if X i ∈ sphPt F N '' Ω then Excess.pointExcess X i else 0 := fun i => by
    have h : ∃ j, X j = X i := ⟨i, rfl⟩
    have e : h.choose = i := H.cx.idx_inj h.choose_spec
    simp only [hf]; rw [dif_pos h, e]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => X i ∈ sphPt F N '' Ω), Excess.pointExcess X i = ∑ p ∈ P, f (sphPt F N p) := by
    have h2 := hR2 f
    rw [Finset.sum_eq_zero (s := R) fun y hy => ?_, add_zero] at h2
    · rw [← h2, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => (hfX i).symm
    · have : y ∉ sphPt F N '' Ω := by rintro ⟨w, hw, he⟩; exact hR1 y hy w (hs hw) he
      simp only [hf, if_neg this]; split_ifs <;> rfl
  rw [h1, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, hi⟩ := H.idx hp
  rw [hi, hfX]
  by_cases h : p ∈ Ω
  · rw [indicator_of_mem h, indicator_of_mem h, if_pos ⟨p, h, hi⟩, H.aP_eq hi]; ring
  · have : X i ∉ sphPt F N '' Ω := by
      rintro ⟨w, hw, he⟩
      exact h (H.cx.inj (H.inB3 (H.P_rec hp)) (H.inB3 (hs hw)) (hi.trans he.symm) ▸ hw)
    rw [indicator_of_notMem h, indicator_of_notMem h, if_neg this]; ring

/-- The uncovered area. -/
theorem area_unc {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hs : Ω ⊆ mid A L) :
    σ.real (sphPt F N '' Ω ∩ Excess.uncovered X) = tN N ^ 2 * volume.real (Ω \ ⋃ p ∈ P, rawK X F p) := by
  have hsR : Ω ⊆ Bx L := fun w hw => H.inB3 (Pk.mid_rec (hs hw))
  have e : sphPt F N '' Ω ∩ Excess.uncovered X = sphPt F N '' (Ω \ ⋃ p ∈ P, rawK X F p) := by
    ext y; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hu⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      simp only [mem_iUnion, not_exists]
      exact fun p hp => (H.uncov_iff (hs hw)).mp hu p hp
    · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
      simp only [mem_iUnion, not_exists] at hn
      exact ⟨⟨w, hw, rfl⟩, (H.uncov_iff (hs hw)).mpr fun p hp => hn p hp⟩
  have hm : MeasurableSet (Ω \ ⋃ p ∈ P, rawK X F p) := hΩ.diff (Finset.measurableSet_biUnion _ fun p hp => by
    obtain ⟨i, hi⟩ := H.idx hp
    exact (H.cx.rawK_closed (H.inB2 (H.P_rec hp)) hi).measurableSet)
  rw [e, measureReal_def, H.cx.area_image hm (sdiff_subset.trans hsR), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    measureReal_def]

/-- **Margins, field mismatch and uncovered area are paid by the excess.** -/
theorem excess_ineq {Z : ℂ → ℝ} (hZ : ZP X F A L P Z) {δ c s : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hep : 8 * ep N L ≤ δ)
    (hs1 : (1 + 2 / δ) * CE ^ 2 * ep N L ≤ s) (hs2 : c * ep N L ≤ s) {Ω : Set ℂ} (hΩs : Ω ⊆ inner A L) (hΩ : MeasurableSet Ω) :
    (∫ w in Ω, ‖Ef X F A L P w - gradient (logPot P Z) w‖ ^ 2) / (4 * π) + (∑ p ∈ P, Ω.indicator (aP X F L c) p) / 2 +
      alp / 2 * volume.real (Ω \ ⋃ p ∈ P, rawK X F p) ≤
        (1 + δ) * (exM X F (Rc A L)).real Ω + s * (volume.real Ω + ∑ p ∈ P, Ω.indicator (fun _ => (1 : ℝ)) p) := by
  classical
  have hΩm : Ω ⊆ mid A L := fun w hw => Pk.inner_mid (hΩs hw)
  have hΩR : Ω ⊆ Rc A L := fun w hw => Pk.mid_rec (hΩm hw)
  have hπ := pi_gt_three
  have he := H.cx.ep0
  have he1 := H.cx.he
  have hN : (0 : ℝ) < N := by exact_mod_cast H.cx.hN
  have h1 := H.sq_int hZ hδ hep (by linarith) hΩ hΩs
  have h2 := Excess.excessMeasure_real H.cx.hN H.cx.hs (H.cx.image_meas (F := F) hΩ (hΩR.trans H.Rc_sub))
  rw [H.cx.exM_real (Rc_meas A L) H.Rc_sub hΩ hΩR, h2, H.area_unc hΩ hΩm, H.sum_point hΩR]
  set I := ∫ y in sphPt F N '' Ω, ‖Excess.mismatch X y‖ ^ 2 ∂σ with hI
  set S := ∑ i ∈ Finset.univ.filter (fun i => X i ∈ sphPt F N '' Ω), Excess.pointExcess X i with hS
  set V := volume.real (Ω \ ⋃ p ∈ P, rawK X F p)
  set n := ∑ p ∈ P, Ω.indicator (fun _ => (1 : ℝ)) p
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Excess.pointExcess_nonneg H.cx.hN H.cx.hs i
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun p _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hv0 : 0 ≤ volume.real Ω := measureReal_nonneg
  have hal : 0 ≤ alp := Excess.edgePressure_nonneg
  have e1 : -edgePressure * N / (8 * π) * (tN N ^ 2 * V) = alp / 2 * V := by
    have h6 : tN N ^ 2 = 4 * π / N := Real.sq_sqrt (by positivity)
    rw [h6]; unfold alp; field_simp; ring
  rw [e1]
  have k1 : (∫ w in Ω, ‖Ef X F A L P w - gradient (logPot P Z) w‖ ^ 2) / (4 * π) ≤ (1 + δ) * (I / (4 * π)) + s * volume.real Ω := by
    rw [div_le_iff₀ (by positivity)]
    have k2 : (1 + 2 / δ) * (CE * ep N L) ^ 2 ≤ s := by
      refine le_trans ?_ hs1
      have : ep N L ^ 2 ≤ ep N L := by nlinarith
      have h3 : 0 ≤ (1 + 2 / δ) * CE ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have hs0 : 0 ≤ s := by
      refine le_trans ?_ hs2; positivity
    have k3 := mul_le_mul_of_nonneg_right k2 hv0
    have k4 : s * volume.real Ω ≤ s * volume.real Ω * (4 * π) := le_mul_of_one_le_right (by positivity) (by linarith)
    have k5 : ((1 + δ) * (I / (4 * π)) + s * volume.real Ω) * (4 * π) = (1 + δ) * I + s * volume.real Ω * (4 * π) := by field_simp
    rw [k5]; linarith
  have k6 := mul_le_mul_of_nonneg_right hs2 hn0
  have k7 : 0 ≤ c * ep N L * n := by positivity
  have k8 : 0 ≤ δ * S := by positivity
  have k9 : 0 ≤ δ * (alp / 2 * V) := by positivity
  linarith

end Pk

end Paper3.SqrtLimit.X.PieceAux
