import SqrtLimit.X.Glue.Pot

/-!
# Node X7, part 9: the energy of the trial potential

`tau_S`: `HasTrial` on the set of the block with the renormalised density `OM`. `tau_le`: the kept cells are bounded by
`Piece.cell`, the used hexagons have exactly the energy `e_hex` minus the mismatch with the lattice field, and the rest
is an integral with the multiplicity `mm`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open Paper3.SqrtUpper (eHex)

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- `1 −` the number of kept cells and used hexagons over `w`. -/
def mm (c : Cut D κ T m Y R η βl βr) (w : ℂ) : ℝ :=
  1 - ∑ p ∈ P1 c, (D.K p).indicator (fun _ => (1 : ℝ)) w - ∑ t ∈ US c, (hx c t).indicator (fun _ => (1 : ℝ)) w

theorem P1_sub {p : ℂ} (hp : p ∈ P1 c) : (∀ s, uu c s p ≤ 0) ∧ ∀ e, Y ≤ vv c e p := by
  have h := dep_ge.1 (mem_P1.1 hp).2
  simpa using h

/-- All points within distance `2` of a kept point are in `inner`. -/
theorem P1_inner (hF : Fine c) {p w : ℂ} (hp : p ∈ P1 c) (hw : ‖w - p‖ ≤ 2) : w ∈ inner A L := by
  obtain ⟨h1, h2⟩ := P1_sub hp
  have := hF.hY
  refine mem_inner hF (fun s => ?_) fun e => ?_
  · have := abs_le.1 (abs_uu_sub (c := c) s w p); linarith [h1 s]
  · have := abs_le.1 (abs_vv_sub (c := c) e w p); linarith [h2 e]

theorem K_near {p w : ℂ} (hp : p ∈ D.P) (hw : w ∈ D.K p) : ‖w - p‖ ≤ 3 / 4 := by
  have := D.K_sub p hp hw; rwa [mem_closedBall, dist_eq_norm] at this

theorem K_core (hF : Fine c) {p w : ℂ} (hp : p ∈ P1 c) (hw : ‖w - p‖ ≤ 3 / 4) : w ∈ core c := by
  obtain ⟨h1, h2⟩ := P1_sub hp
  have := hF.hY
  refine ⟨fun s => ?_, fun e => ?_⟩
  · have := abs_le.1 (abs_uu_sub (c := c) s w p); linarith [h1 s]
  · have := abs_le.1 (abs_vv_sub (c := c) e w p); linarith [h2 e]

theorem K_vol_ne_top {p : ℂ} (hp : p ∈ D.P) : volume (D.K p) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_closedBall_lt_top (x := p) (r := 3 / 4)).ne (measure_mono (D.K_sub p hp))

/-- At almost every point of a cell the other points are at distance `≥ 1/5`. -/
theorem K_others {Q : Finset ℂ} {p w : ℂ} (hin : ∀ w, ‖w - p‖ ≤ 1 → w ∈ inner A L) (hp : p ∈ D.P) (hG : Gen c Q w)
    (hw : w ∈ D.K p) : ∀ p' ∈ D.P, p' ≠ p → 1 / 5 ≤ ‖w - p'‖ := by
  intro p' hp' hne
  by_contra h
  push Not at h
  have h1 := K_near hp hw
  refine hG.one_K p' hp' p hp hne ⟨D.ball_sub_K p' hp' (hin p' ?_) (by rwa [mem_ball, dist_eq_norm]), hw⟩
  rw [show p' - p = (w - p) - (w - p') by ring]
  exact (norm_sub_le _ _).trans (by linarith)

theorem th_one {w : ℂ} (h1 : ∀ s, uu c s w < 2) (h2 : ∀ e, Y - 1 < vv c e w) : th c w = 1 ∧ gradient (th c) w = 0 := by
  refine ⟨th_eq_one (fun s => (h1 s).le) fun e => (h2 e).le, gradient_eq_zero_of (c := 1) ?_⟩
  have a1 : ∀ᶠ v in 𝓝 w, ∀ s, uu c s v < 2 :=
    eventually_all.2 fun s => (continuous_uu s).continuousAt.eventually (gt_mem_nhds (h1 s))
  have a2 : ∀ᶠ v in 𝓝 w, ∀ e, Y - 1 < vv c e v :=
    eventually_all.2 fun e => (continuous_vv e).continuousAt.eventually (lt_mem_nhds (h2 e))
  filter_upwards [a1, a2] with v h3 h4 using th_eq_one (fun s => (h3 s).le) fun e => (h4 e).le

theorem not_free {w : ℂ} (h1 : ∀ s, uu c s w ≤ 5.86) (h2 : ∀ e, Y - 2 ≤ vv c e w) : ¬ Free c w := by
  rintro (⟨s, h⟩ | ⟨e, h⟩)
  · linarith [h1 s]
  · linarith [h2 e]

/-- On the cell of a kept point the trial potential is that of the piece. -/
theorem OM_kept (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p w : ℂ} (hp : p ∈ P1 c) (hG : Gen c Q w)
    (hw : ‖w - p‖ ≤ 3 / 4) (ho : ∀ p' ∈ D.P, p' ≠ p → 1 / 5 ≤ ‖w - p'‖) :
    zT c Q w = zp D w ∧ gT c Q w = gp D w ∧ OM c Q w = omg (Zh D) {p} D.P (fun _ => 1 / 10) w := by
  obtain ⟨h1, h2⟩ := P1_sub hp
  have hpP := (mem_P1.1 hp).1
  have hu (s) : uu c s w ≤ 3 / 4 := by have := abs_le.1 (abs_uu_sub (c := c) s w p); linarith [h1 s]
  have hv (e) : Y - 3 / 4 ≤ vv c e w := by have := abs_le.1 (abs_vv_sub (c := c) e w p); linarith [h2 e]
  obtain ⟨t1, t2⟩ := th_one (c := c) (w := w) (fun s => by linarith [hu s]) fun e => by linarith [hv e]
  obtain ⟨a1, a2⟩ := AI_off hG fun p' hp' => by
    have := ho p' (mem_P0.1 hp').1 (P1_P0 hp hp').symm; linarith
  have hfar := far_kept hF hQ hp (w := w) (fun p' hp' hne => by have := ho p' hp' hne; linarith)
    (not_free (fun s => by linarith [hu s]) fun e => by linarith [hv e])
  have hpt : p ∈ pt c Q := mem_pt.2 (Or.inl (Or.inl hp))
  obtain ⟨z1, z2, z3⟩ := zT_one hpt hfar
  rw [rr_P1 hF hQ hp] at z1 z2 z3
  have e1 : AA c w = Zh D w := by rw [AA, t1, a1, one_mul]
  have e2 : gradient (AA c) w = gradient (Zh D) w := by rw [grad_AA hG, t1, t2, a2, smul_zero, add_zero, one_smul]
  have b1 : zz (Zh D) D.P (fun _ => 1 / 10) w = zp D w := by rw [← logPot_eq]; rfl
  have b2 : gz (Zh D) D.P (fun _ => 1 / 10) w = gp D w := hG.gZ.symm
  have b3 : zz (Zh D) D.P (fun _ => 1 / 10) w = Zh D w + pol (1 / 10) (w - p) := by
    rw [zz, Finset.sum_eq_single_of_mem p hpP fun p' hp' hne => pol_of_le (by have := ho p' hp' hne; linarith)]
  have b4 : gz (Zh D) D.P (fun _ => 1 / 10) w = gradient (Zh D) w + epol (1 / 10) p w := by
    rw [gz, Finset.sum_eq_single_of_mem p hpP fun p' hp' hne => epol_of_le (by have := ho p' hp' hne; linarith)]
  refine ⟨by rw [z1, e1, ← b1, b3], by rw [z2, e2, ← b2, b4], ?_⟩
  have e3 : sing {p} (fun _ => 1 / 10) w = (ball p (1 / 10)).indicator (fun w => (‖w - p‖ ^ 2)⁻¹) w := by
    rw [sing, Finset.sum_singleton]
  change -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π) = _
  rw [z1, z2, z3, e1, e2, omg, b3, b4, e3]

theorem AA_kept (hF : Fine c) {p : ℂ} (hp : p ∈ P1 c) : AA c p = Zh D p := by
  obtain ⟨h1, h2⟩ := P1_sub hp
  have a1 : ∀ p' ∈ P0 c, psi p' p = 0 := fun p' hp' => psi_eq_zero (by
    have := D.sep p (mem_P1.1 hp).1 p' (mem_P0.1 hp').1 (P1_P0 hp hp'); linarith)
  rw [AA, th_eq_one (fun s => (h1 s).trans (by norm_num)) (fun e => by linarith [h2 e]), AI, Finset.sum_eq_zero a1,
    Finset.sum_eq_zero fun t ht => by rw [a1 _ (US_P0 ht), zero_mul]]
  ring

/-- **The energy of a kept cell.** -/
theorem kept_energy (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p : ℂ} (hp : p ∈ P1 c) :
    IntegrableOn (OM c Q) (D.K p) ∧ 2 * AA c p + log (1 / 10) - 1 + ∫ w in D.K p, OM c Q w ≤
      eHex + D.a p + gam * D.q p + alp * (1 - volume.real (D.K p)) := by
  obtain ⟨K, hK⟩ := Zh_lipschitz D
  have hpP := (mem_P1.1 hp).1
  have hin : p ∈ inner A L := P1_inner hF hp (by simp)
  have hin' : ∀ w, ‖w - p‖ ≤ 1 → w ∈ inner A L := fun w hw => P1_inner hF hp (hw.trans (by norm_num))
  have hKb : Bornology.IsBounded (D.K p) := isBounded_closedBall.subset (D.K_sub p hpP)
  have hKm := D.measurable_K p hpP
  have hB : Balls (D.K p) {p} D.P fun _ => 1 / 10 := by
    refine ⟨Finset.singleton_subset_iff.2 hpP, fun _ _ => by norm_num, fun p' hp' => ?_, fun p' hp' p'' hp'' hne => ?_,
      fun p' hp' hne => ?_⟩
    · rw [Finset.mem_singleton.1 hp']
      exact (ball_subset_ball (by norm_num)).trans (D.ball_sub_K p hpP hin)
    · exact absurd ((Finset.mem_singleton.1 hp').trans (Finset.mem_singleton.1 hp'').symm) hne
    · have hne' : p ≠ p' := fun h => hne (Finset.mem_singleton.2 h.symm)
      by_cases h : ‖p' - p‖ ≤ 1
      · exact measure_mono_null (inter_subset_inter_right _
          ((ball_subset_ball (by norm_num)).trans (D.ball_sub_K p' hp' (hin' p' h)))) (D.null_K p hpP p' hp' hne')
      · rw [eq_empty_of_forall_notMem (s := D.K p ∩ ball p' (1 / 10)) fun w hw => ?_, measure_empty]
        have h1 := K_near hpP hw.1
        have h2 := hw.2
        rw [mem_ball, dist_eq_norm] at h2
        apply h
        rw [show p' - p = (w - p) - (w - p') by ring]
        exact (norm_sub_le _ _).trans (by linarith)
  have h1 := hB.hasTrial hKm hKb hK
  rw [Zl_Zh] at h1
  obtain ⟨τ, h2, h3⟩ := D.cell p hpP hin
  have h4 := HasTrial.unique h1 h2
  have h5 : regAt D.P D.Z p = Zh D p + log (1 / 10) - 1 / 2 := by
    rw [← Zl_Zh]
    refine regAt_Zl (r := fun _ => 1 / 10) hpP (by norm_num) fun p' hp' hne => ?_
    have := D.sep p hpP p' hp' hne.symm; linarith
  have hae : ∀ᵐ w ∂(volume.restrict (D.K p)), omg (Zh D) {p} D.P (fun _ => 1 / 10) w = OM c Q w := by
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae (ae_gen hF Q)] with w hw hG
    exact (OM_kept hF hQ hp hG (K_near hpP hw) (K_others hin' hpP hG hw)).2.2.symm
  refine ⟨(hB.omg_integrable hKm hKb hK).congr hae, ?_⟩
  rw [← integral_congr_ae hae, AA_kept hF hp]
  rw [Finset.sum_singleton, h5] at h4
  linarith

/-- **The energy of a used hexagon.** -/
theorem used_energy (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} (ht : t ∈ US c) :
    IntegrableOn (OM c Q) (hx c t) ∧ 2 * AA c (ct c t) + log (1 / 10) - 1 + ∫ w in hx c t, OM c Q w =
      eHex - (∫ w in hx c t, ‖Fx c t w - gT c Q w‖ ^ 2) / (2 * π) := by
  obtain ⟨K, hK, -⟩ := lb_AA hF
  set l := ct c t
  have hHm : MeasurableSet (hx c t) := measurableSet_hx t
  have hHb : Bornology.IsBounded (hx c t) := (isCompact_hexCell _ _).isBounded
  have hB : Balls (hx c t) {l} {l} fun _ => 1 / 10 := by
    refine ⟨subset_rfl, fun _ _ => by norm_num, fun p' hp' => ?_, fun p' hp' p'' hp'' hne => ?_, fun p' hp' hne => absurd hp' hne⟩
    · rw [Finset.mem_singleton.1 hp']
      exact (ball_subset_ball (by norm_num)).trans (ball_sub_hexCell _ _)
    · exact absurd ((Finset.mem_singleton.1 hp').trans (Finset.mem_singleton.1 hp'').symm) hne
  have h1 := hB.hasTrial hHm hHb hK
  obtain ⟨M, hM⟩ := Zl_lipschitz (P := {l}) (r := fun _ => 1 / 10) hK fun _ _ => by norm_num
  have h2 := hex_energy (an c t) l hM h1
  have h5 : regAt {l} (Zl (AA c) {l} fun _ => 1 / 10) l = AA c l + log (1 / 10) - 1 / 2 :=
    regAt_Zl (r := fun _ => 1 / 10) (Finset.mem_singleton_self l) (by norm_num) fun p' hp' hne =>
      absurd (Finset.mem_singleton.1 hp') hne
  have hlt : l ∈ pt c Q := mem_pt.2 (Or.inl (Or.inr ⟨t, ht, rfl⟩))
  have hval : ∀ w ∈ hx c t, zz (AA c) {l} (fun _ => 1 / 10) w = zT c Q w ∧
      gz (AA c) {l} (fun _ => 1 / 10) w = gT c Q w ∧ omg (AA c) {l} {l} (fun _ => 1 / 10) w = OM c Q w := by
    intro w hw
    obtain ⟨z1, z2, z3⟩ := zT_one hlt (far_used hF hQ ht hw)
    rw [rr_ct hF hQ ht] at z1 z2 z3
    have e1 : zz (AA c) {l} (fun _ => 1 / 10) w = zT c Q w := by rw [z1, zz, Finset.sum_singleton]
    have e2 : gz (AA c) {l} (fun _ => 1 / 10) w = gT c Q w := by rw [z2, gz, Finset.sum_singleton]
    refine ⟨e1, e2, ?_⟩
    change _ = -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π)
    rw [omg, e1, e2, z3, sing, Finset.sum_singleton]
  have e3 : ∫ w in hx c t, omg (AA c) {l} {l} (fun _ => 1 / 10) w = ∫ w in hx c t, OM c Q w :=
    setIntegral_congr_fun hHm fun w hw => (hval w hw).2.2
  have e4 : ∫ w in hexCell (an c t) l, ‖U.Flat.Ef (U.Flat.rot (an c t)) l w -
      gradient (logPot {l} (Zl (AA c) {l} fun _ => 1 / 10)) w‖ ^ 2 = ∫ w in hx c t, ‖Fx c t w - gT c Q w‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hHm, ae_restrict_of_ae (gradient_zz (P := {l}) (r := fun _ => 1 / 10) hK
      fun _ _ => by norm_num)] with w hw hg
    rw [logPot_Zl, hg, (hval w hw).2.1, Fx, hexE, indicator_of_mem (show w ∈ hexCell (an c t) (ct c t) from hw)]
  refine ⟨(hB.omg_integrable hHm hHb hK).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hHm] with w hw using (hval w hw).2.2
  · rw [e4, Finset.sum_singleton, h5] at h2
    have h6 : eHex = 2 * (AA c l + log (1 / 10) - 1 / 2) - log (1 / 10) +
        (∫ w in hx c t, omg (AA c) {l} {l} (fun _ => 1 / 10) w) + (∫ w in hx c t, ‖Fx c t w - gT c Q w‖ ^ 2) / (2 * π) := h2
    rw [e3] at h6
    linarith

/-- What the set of the block must contain. -/
structure SetOK (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (S : Set ℂ) : Prop where
  meas : MeasurableSet S
  bdd : Bornology.IsBounded S
  core_sub : core c ⊆ S
  hx_sub : ∀ t ∈ US c, hx c t ⊆ S
  new_sub : ∀ q ∈ Q, ball q (1 / 20) ⊆ S

theorem balls_S (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {S : Set ℂ} (hS : SetOK c Q S) :
    Balls S (pt c Q) (pt c Q) (rr Q) := by
  have hη := hF.hη
  refine ⟨subset_rfl, fun p _ => rr_pos Q p, fun p hp => ?_, fun p hp p' hp' hne => ?_, fun p hp h => absurd hp h⟩
  · rcases mem_pt.1 hp with (h | ⟨t, ht, rfl⟩) | h
    · rw [rr_P1 hF hQ h]
      exact fun w hw => hS.core_sub (K_core hF h (by rw [mem_ball, dist_eq_norm] at hw; linarith))
    · rw [rr_ct hF hQ ht]
      exact ((ball_subset_ball (by norm_num)).trans (ball_sub_hexCell _ _)).trans (hS.hx_sub t ht)
    · rw [rr_Q h]; exact hS.new_sub p h
  · refine disjoint_left.2 fun w hw hw' => ?_
    have key : FarBut c Q p w := by
      rw [mem_ball, dist_eq_norm] at hw
      rcases mem_pt.1 hp with (h | ⟨t, ht, rfl⟩) | h
      · rw [rr_P1 hF hQ h] at hw
        refine far_kept hF hQ h (fun q hq hne => ?_) fun hf => ?_
        · by_contra h'; push Not at h'
          exact hne (P_far hq (mem_P1.1 h).1 (w := w) (by linarith))
        · have := free_P1 hf h; linarith
      · rw [rr_ct hF hQ ht] at hw
        exact far_used hF hQ ht (ball_sub_hexCell _ _ (by rw [mem_ball, dist_eq_norm]; linarith))
      · rw [rr_Q h] at hw
        have hf : Free c w := hQ.at h hw.le
        intro p'' hp'' hne'
        rcases mem_pt.1 hp'' with (h' | ⟨t, ht, rfl⟩) | h'
        · rw [rr_P1 hF hQ h']; have := free_P1 hf h'; linarith
        · rw [rr_ct hF hQ ht]
          by_contra h3; push Not at h3
          exact free_hx hF hf (US_sub ht) (ball_sub_hexCell _ _ (by rw [mem_ball, dist_eq_norm]; linarith))
        · rw [rr_Q h']
          have h3 := hQ.2 p h p'' h' hne'.symm
          have h4 : ‖p - p''‖ ≤ ‖w - p‖ + ‖w - p''‖ := by
            rw [show p - p'' = (w - p'') - (w - p) by ring, add_comm]; exact norm_sub_le _ _
          linarith
    have := key p' hp' hne.symm
    rw [mem_ball, dist_eq_norm] at hw'
    linarith

/-- **The energy of the trial potential of the block.** -/
theorem tau_S (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {S : Set ℂ} (hS : SetOK c Q S) :
    IntegrableOn (OM c Q) S ∧ HasTrial S (pt c Q) (pt c Q) (Zl (AA c) (pt c Q) (rr Q))
      ((∑ p ∈ pt c Q, (2 * AA c p + log (rr Q p) - 1)) + ∫ w in S, OM c Q w) := by
  obtain ⟨K, hK, -⟩ := lb_AA hF
  have hB := balls_S hF hQ hS
  refine ⟨hB.omg_integrable hS.meas hS.bdd hK, ?_⟩
  have h := hB.hasTrial hS.meas hS.bdd hK
  have e : ∑ p ∈ pt c Q, (2 * regAt (pt c Q) (Zl (AA c) (pt c Q) (rr Q)) p - log (rr Q p)) =
      ∑ p ∈ pt c Q, (2 * AA c p + log (rr Q p) - 1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [regAt_Zl hp (rr_pos Q p) (hB.far hp (w := p) (by rw [sub_self, norm_zero]; exact rr_pos Q p))]
    ring
  rw [e] at h
  exact h

theorem mm_split {S : Set ℂ} (hF : Fine c) {Q : Finset ℂ} (hS : SetOK c Q S) {f : ℂ → ℝ} (hf : IntegrableOn f S) :
    IntegrableOn (fun w => mm c w * f w) S ∧ ∫ w in S, f w = (∑ p ∈ P1 c, ∫ w in D.K p, f w) +
      (∑ t ∈ US c, ∫ w in hx c t, f w) + ∫ w in S, mm c w * f w := by
  have hK (p) (hp : p ∈ P1 c) : D.K p ⊆ S := fun w hw => hS.core_sub (K_core hF hp (K_near (mem_P1.1 hp).1 hw))
  have hKm (p) (hp : p ∈ P1 c) := D.measurable_K p (mem_P1.1 hp).1
  have i1 : ∀ p ∈ P1 c, IntegrableOn ((D.K p).indicator f) S := fun p hp => hf.indicator (hKm p hp)
  have i2 : ∀ t ∈ US c, IntegrableOn ((hx c t).indicator f) S := fun t _ => hf.indicator (measurableSet_hx t)
  have i3 : IntegrableOn (fun w => ∑ p ∈ P1 c, (D.K p).indicator f w) S := integrable_finsetSum _ i1
  have i4 : IntegrableOn (fun w => ∑ t ∈ US c, (hx c t).indicator f w) S := integrable_finsetSum _ i2
  have e : ∀ w, mm c w * f w = f w - ∑ p ∈ P1 c, (D.K p).indicator f w - ∑ t ∈ US c, (hx c t).indicator f w := by
    intro w
    rw [mm, sub_mul, sub_mul, one_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : w ∈ D.K p <;> simp [h]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : w ∈ hx c p <;> simp [h]
  have i5 : IntegrableOn (fun w => mm c w * f w) S := by
    simp only [e]; exact (hf.sub i3).sub i4
  refine ⟨i5, ?_⟩
  have i6 : IntegrableOn (fun w => f w - ∑ p ∈ P1 c, (D.K p).indicator f w) S := hf.sub i3
  have e1 : ∑ p ∈ P1 c, ∫ w in S, (D.K p).indicator f w = ∑ p ∈ P1 c, ∫ w in D.K p, f w :=
    Finset.sum_congr rfl fun p hp => by
      rw [setIntegral_indicator (hKm p hp), inter_eq_self_of_subset_right (hK p hp)]
  have e2 : ∑ t ∈ US c, ∫ w in S, (hx c t).indicator f w = ∑ t ∈ US c, ∫ w in hx c t, f w :=
    Finset.sum_congr rfl fun t ht => by
      rw [setIntegral_indicator (measurableSet_hx t), inter_eq_self_of_subset_right (hS.hx_sub t ht)]
  simp only [e]
  rw [integral_sub i6 i4, integral_sub hf i3, integral_finsetSum _ i1, integral_finsetSum _ i2, e1, e2]
  ring

/-- **The energy, cell by cell.** -/
theorem tau_le (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {S : Set ℂ} (hS : SetOK c Q S) :
    (∑ p ∈ pt c Q, (2 * AA c p + log (rr Q p) - 1)) + ∫ w in S, OM c Q w ≤
      (∑ p ∈ P1 c, (eHex + D.a p + gam * D.q p + alp * (1 - volume.real (D.K p)))) + (US c).card * eHex -
        (∑ t ∈ US c, ∫ w in hx c t, ‖Fx c t w - gT c Q w‖ ^ 2) / (2 * π) + ∫ w in S, mm c w * OM c Q w := by
  have h1 := (mm_split hF hS (tau_S hF hQ hS).1).2
  have h2 : ∑ p ∈ P1 c, (2 * AA c p + log (1 / 10) - 1 + ∫ w in D.K p, OM c Q w) ≤
      ∑ p ∈ P1 c, (eHex + D.a p + gam * D.q p + alp * (1 - volume.real (D.K p))) :=
    Finset.sum_le_sum fun p hp => (kept_energy hF hQ hp).2
  have h3 : ∑ t ∈ US c, (2 * AA c (ct c t) + log (1 / 10) - 1 + ∫ w in hx c t, OM c Q w) =
      (US c).card * eHex - (∑ t ∈ US c, ∫ w in hx c t, ‖Fx c t w - gT c Q w‖ ^ 2) / (2 * π) := by
    rw [Finset.sum_congr rfl fun t ht => (used_energy hF hQ ht).2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_div]
  have h4 : ∑ q ∈ Q, (2 * AA c q + log (rr Q q) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun q hq => ?_
    rw [rr_Q hq, AA, free_th (hQ.at hq (by simp))]
    have := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num)
    linarith
  have h5 : ∑ p ∈ P1 c, (2 * AA c p + log (rr Q p) - 1) = ∑ p ∈ P1 c, (2 * AA c p + log (1 / 10) - 1) :=
    Finset.sum_congr rfl fun p hp => by rw [rr_P1 hF hQ hp]
  have h6 : ∑ t ∈ US c, (2 * AA c (ct c t) + log (rr Q (ct c t)) - 1) =
      ∑ t ∈ US c, (2 * AA c (ct c t) + log (1 / 10) - 1) :=
    Finset.sum_congr rfl fun t ht => by rw [rr_ct hF hQ ht]
  rw [sum_pt hF hQ, h1, h5, h6]
  rw [Finset.sum_add_distrib] at h2 h3
  linarith

end Paper3.SqrtLimit.X.GlueAux
