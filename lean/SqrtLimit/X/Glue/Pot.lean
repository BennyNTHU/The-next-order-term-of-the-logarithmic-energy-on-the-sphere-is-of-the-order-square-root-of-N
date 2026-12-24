import SqrtLimit.X.Glue.Field

/-!
# Node X7, part 8: the trial function

`AA` is bounded and Lipschitz (`lb_AA`); `Gen` collects what holds at almost every point; `AI_*` gives the value and the
gradient of the inner part `AI` according to the point of the piece next to `w`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## The regular part of the potential of the piece -/

theorem Zl_Zh : Zl (Zh D) D.P (fun _ => 1 / 10) = D.Z := by funext w; simp [Zl, Zh]

theorem logPot_eq : logPot D.P D.Z = zz (Zh D) D.P fun _ => 1 / 10 := by rw [← logPot_Zl, Zl_Zh]

variable (D) in
theorem Zh_lipschitz : ∃ K : ℝ≥0, LipschitzWith K (Zh D) := by
  obtain ⟨M, hM⟩ := D.lipschitz_Z
  obtain ⟨K, hK⟩ := Zl_lipschitz (A := fun _ => (0 : ℝ)) (P := D.P) (r := fun _ => 1 / 10) (LipschitzWith.const 0)
    (fun _ _ => by norm_num)
  have : Zl (fun _ => (0 : ℝ)) D.P (fun _ => 1 / 10) = fun w => ∑ p ∈ D.P, ell (1 / 10) (w - p) := by
    funext w; simp [Zl]
  rw [this] at hK
  exact ⟨M + K, hM.sub hK⟩

/-! ## The local lattice potentials -/

theorem Bt_lip (t : Bool × ℂ) : LipschitzWith CL (Bt c t) := by
  classical
  unfold Bt
  split_ifs with h
  · exact (exists_local.choose_spec (an c t) (ot c t) (ct c t) h).choose_spec.1
  · exact (LipschitzWith.const (0 : ℝ)).weaken zero_le

theorem Bt_bound (t : Bool × ℂ) (w : ℂ) : |Bt c t w| ≤ CL := by
  classical
  unfold Bt
  split_ifs with h
  · exact (exists_local.choose_spec (an c t) (ot c t) (ct c t) h).choose_spec.2.1 w
  · simp

theorem lb_Bt (t : Bool × ℂ) : Lb (Bt c t) := ⟨CL, Bt_lip t, Bt_bound t⟩

theorem Bt_eq (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hne : w ≠ ct c t) (hw : ‖w - ct c t‖ < 3 / 10) :
    Zt c t w = Bt c t w + pol (1 / 10) (w - ct c t) := by
  classical
  unfold Bt
  rw [dif_pos (ZZ_lat hF ht)]
  exact (exists_local.choose_spec (an c t) (ot c t) (ct c t) (ZZ_lat hF ht)).choose_spec.2.2 w hne hw

theorem Bt_grad (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) :
    ∀ᵐ w : ℂ, ‖w - ct c t‖ < 3 / 10 → gradient (Bt c t) w = Et c t w - epol (1 / 10) (ct c t) w :=
  gradient_local (ZZ_lat hF ht) (Bt_lip t) fun _ h1 h2 => Bt_eq hF ht h1 h2

/-! ## `AA` is bounded and Lipschitz -/

theorem isBounded_core (hF : Fine c) : Bornology.IsBounded (core c) :=
  (isBounded_recC (-A) A 0 L).subset fun _ h => inner_sub (mem_inner_of_core hF h)

theorem lb_thZh (hF : Fine c) : Lb fun w => th c w * Zh D w := by
  obtain ⟨K, hK⟩ := Zh_lipschitz D
  obtain ⟨M, hM⟩ := (isBounded_core hF).isCompact_closure.exists_bound_of_continuousOn hK.continuous.continuousOn
  exact lb_mul_of lb_th hK (M := M) fun w hw => hM w (subset_closure (th_core hF hw))

theorem lb_AA (hF : Fine c) : Lb (AA c) := by
  have h1 := (lb_thZh hF).mul ((Lb.const 1).sub (Lb.sum (P0 c) fun p _ => lb_psi p))
  have h2 := (lb_th (c := c)).mul (Lb.sum (US c) (f := fun t w => psi t.2 w * Bt c t w) fun t _ => (lb_psi t.2).mul (lb_Bt t))
  have h3 := h1.add h2
  refine cast (congrArg Lb (funext fun w => ?_)) h3
  simp only [AA, AI]; ring

/-! ## Almost every point -/

/-- What holds at almost every point `w`. -/
structure Gen (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : Prop where
  dZ : DifferentiableAt ℝ (Zh D) w
  dth : DifferentiableAt ℝ (th c) w
  dpsi : ∀ p ∈ D.P, DifferentiableAt ℝ (psi p) w
  dB : ∀ t ∈ ZZ c, DifferentiableAt ℝ (Bt c t) w
  gZ : gradient (logPot D.P D.Z) w = gradient (Zh D) w + ∑ p ∈ D.P, epol (1 / 10) p w
  gB : ∀ t ∈ ZZ c, ‖w - ct c t‖ < 3 / 10 → gradient (Bt c t) w = Et c t w - epol (1 / 10) (ct c t) w
  ne_P : ∀ p ∈ D.P, w ≠ p ∧ ‖w - p‖ ≠ 0.12 ∧ ‖w - p‖ ≠ 0.18
  ne_ct : ∀ t ∈ ZZ c, w ≠ ct c t
  one_K : ∀ p ∈ D.P, ∀ p' ∈ D.P, p ≠ p' → ¬(w ∈ D.K p ∧ w ∈ D.K p')

theorem rr_pos (Q : Finset ℂ) (p : ℂ) : 0 < rr Q p := by unfold rr; split_ifs <;> norm_num

theorem ae_gen (hF : Fine c) (Q : Finset ℂ) : ∀ᵐ w : ℂ, Gen c Q w := by
  obtain ⟨K, hK⟩ := Zh_lipschitz D
  have h1 : ∀ᵐ w : ℂ, DifferentiableAt ℝ (Zh D) w := hK.ae_differentiableAt
  have h2 := (lb_th (c := c)).ae_diff
  have h3 : ∀ᵐ w : ℂ, ∀ p ∈ D.P, DifferentiableAt ℝ (psi p) w :=
    (Finset.eventually_all _).2 fun p _ => (lb_psi p).ae_diff
  have h4 : ∀ᵐ w : ℂ, ∀ t ∈ ZZ c, DifferentiableAt ℝ (Bt c t) w :=
    (Finset.eventually_all _).2 fun t _ => (lb_Bt t).ae_diff
  have h5 := gradient_zz (P := D.P) (r := fun _ => 1 / 10) hK fun _ _ => by norm_num
  have h6 : ∀ᵐ w : ℂ, ∀ t ∈ ZZ c, ‖w - ct c t‖ < 3 / 10 → gradient (Bt c t) w = Et c t w - epol (1 / 10) (ct c t) w :=
    (Finset.eventually_all _).2 fun t ht => Bt_grad hF ht
  have h7 := ae_good D.P fun _ => 0.12
  have h8 := ae_good D.P fun _ => 0.18
  have h9 : ∀ᵐ w : ℂ, ∀ t ∈ ZZ c, w ≠ ct c t :=
    (Finset.eventually_all _).2 fun t _ => Measure.ae_ne volume (ct c t)
  have h10 : ∀ᵐ w : ℂ, ∀ p ∈ D.P, ∀ p' ∈ D.P, p ≠ p' → ¬(w ∈ D.K p ∧ w ∈ D.K p') :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' => by
      by_cases h : p = p'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (measure_eq_zero_iff_ae_notMem.1 (D.null_K p hp p' hp' h)).mono fun w hw _ => hw
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with w a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨a1, a2, a3, a4, by rw [logPot_eq]; exact a5, a6, fun p hp => ⟨(a7 p hp).1, (a7 p hp).2, (a8 p hp).2⟩, a9, a10⟩

/-! ## The inner part -/

/-- `z` and `∇z`. -/
def zp (D : Piece C₀ δ A L) (w : ℂ) : ℝ := logPot D.P D.Z w
def gp (D : Piece C₀ δ A L) (w : ℂ) : ℂ := gradient (logPot D.P D.Z) w

theorem Zh_far {w : ℂ} (h : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖) : Zh D w = zp D w := by
  rw [zp, logPot_eq, zz, Finset.sum_eq_zero fun p hp => pol_of_le (h p hp), add_zero]

theorem gZh_far {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) (h : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖) : gradient (Zh D) w = gp D w := by
  rw [gp, hG.gZ, Finset.sum_eq_zero fun p hp => epol_of_le (h p hp), add_zero]

theorem grad_AI {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) : DifferentiableAt ℝ (AI c) w ∧ gradient (AI c) w =
    (1 - ∑ p ∈ P0 c, psi p w) • gradient (Zh D) w - Zh D w • ∑ p ∈ P0 c, gradient (psi p) w +
      ∑ t ∈ US c, (psi t.2 w • gradient (Bt c t) w + Bt c t w • gradient (psi t.2) w) := by
  have d1 (p : ℂ) (hp : p ∈ P0 c) := hG.dpsi p (mem_P0.1 hp).1
  have d2 (t : Bool × ℂ) (ht : t ∈ US c) := hG.dpsi t.2 (mem_ZZ.1 (US_sub ht)).1
  have d3 (t : Bool × ℂ) (ht : t ∈ US c) := hG.dB t (US_sub ht)
  have d4 : DifferentiableAt ℝ (fun w => ∑ p ∈ P0 c, psi p w) w := DifferentiableAt.fun_sum fun p hp => d1 p hp
  have d5 : DifferentiableAt ℝ (fun w => 1 - ∑ p ∈ P0 c, psi p w) w := d4.const_sub 1
  have d6 : DifferentiableAt ℝ (fun w => Zh D w * (1 - ∑ p ∈ P0 c, psi p w)) w := hG.dZ.mul d5
  have d7 (t : Bool × ℂ) (ht : t ∈ US c) : DifferentiableAt ℝ (fun w => psi t.2 w * Bt c t w) w := (d2 t ht).mul (d3 t ht)
  have d8 : DifferentiableAt ℝ (fun w => ∑ t ∈ US c, psi t.2 w * Bt c t w) w := DifferentiableAt.fun_sum fun t ht => d7 t ht
  refine ⟨d6.add d8, ?_⟩
  change gradient (fun w => Zh D w * (1 - ∑ p ∈ P0 c, psi p w) + ∑ t ∈ US c, psi t.2 w * Bt c t w) w = _
  rw [gradient_add' d6 d8, gradient_mul' hG.dZ d5, gradient_const_sub', gradient_sum' _ d1, gradient_sum' _ d7,
    Finset.sum_congr rfl fun t ht => gradient_mul' (d2 t ht) (d3 t ht)]
  module

theorem psi_far {p p' w : ℂ} (hp : p ∈ D.P) (hp' : p' ∈ D.P) (hne : p' ≠ p) (h : ‖w - p‖ ≤ 1 / 4) :
    psi p' w = 0 ∧ gradient (psi p') w = 0 := by
  have h1 : 1 / 4 ≤ ‖w - p'‖ := by
    by_contra h'
    push Not at h'
    exact hne (P_far hp' hp (w := w) (by linarith))
  exact ⟨psi_eq_zero (by linarith), grad_psi_out (by linarith)⟩

/-- Off the dropped points `AI = Zh`. -/
theorem AI_off {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) (h : ∀ p ∈ P0 c, 0.18 < ‖w - p‖) :
    AI c w = Zh D w ∧ gradient (AI c) w = gradient (Zh D) w := by
  have a1 : ∀ p ∈ P0 c, psi p w = 0 := fun p hp => psi_eq_zero (h p hp).le
  have a2 : ∀ p ∈ P0 c, gradient (psi p) w = 0 := fun p hp => grad_psi_out (h p hp)
  constructor
  · rw [AI, Finset.sum_eq_zero a1, Finset.sum_eq_zero fun t ht => by rw [a1 _ (US_P0 ht), zero_mul]]; ring
  · rw [(grad_AI hG).2, Finset.sum_eq_zero a1, Finset.sum_eq_zero a2, Finset.sum_eq_zero fun t ht => by
      rw [a1 _ (US_P0 ht), a2 _ (US_P0 ht), zero_smul, smul_zero, add_zero]]
    simp

/-- Near a used point. -/
theorem AI_used (hF : Fine c) {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) {t : Bool × ℂ} (ht : t ∈ US c) (h : ‖w - t.2‖ ≤ 1 / 4) :
    AI c w = (1 - psi t.2 w) * Zh D w + psi t.2 w * Bt c t w ∧
    gradient (AI c) w = (1 - psi t.2 w) • gradient (Zh D) w + psi t.2 w • gradient (Bt c t) w +
      (Bt c t w - Zh D w) • gradient (psi t.2) w := by
  have hp := (mem_ZZ.1 (US_sub ht)).1
  have b1 : ∀ p ∈ P0 c, p ≠ t.2 → psi p w = 0 ∧ gradient (psi p) w = 0 := fun p hp' hne =>
    psi_far hp (mem_P0.1 hp').1 hne h
  have b2 : ∀ t' ∈ US c, t' ≠ t → psi t'.2 w = 0 ∧ gradient (psi t'.2) w = 0 := fun t' ht' hne =>
    psi_far hp (mem_ZZ.1 (US_sub ht')).1 (fun h' => hne (ZZ_ext hF (US_sub ht') (US_sub ht) h')) h
  constructor
  · rw [AI, Finset.sum_eq_single_of_mem t.2 (US_P0 ht) fun p hp' hne => (b1 p hp' hne).1,
      Finset.sum_eq_single_of_mem t ht fun t' ht' hne => by rw [(b2 t' ht' hne).1, zero_mul]]
    ring
  · rw [(grad_AI hG).2, Finset.sum_eq_single_of_mem t.2 (US_P0 ht) fun p hp' hne => (b1 p hp' hne).1,
      Finset.sum_eq_single_of_mem t.2 (US_P0 ht) fun p hp' hne => (b1 p hp' hne).2,
      Finset.sum_eq_single_of_mem t ht fun t' ht' hne => by
        rw [(b2 t' ht' hne).1, (b2 t' ht' hne).2, zero_smul, smul_zero, add_zero]]
    module

/-- Near a dropped point without hexagon. -/
theorem AI_unused {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) {p : ℂ} (hp : p ∈ P0 c) (hu : ∀ t ∈ US c, t.2 ≠ p)
    (h : ‖w - p‖ ≤ 1 / 4) :
    AI c w = (1 - psi p w) * Zh D w ∧
    gradient (AI c) w = (1 - psi p w) • gradient (Zh D) w - Zh D w • gradient (psi p) w := by
  have hpP := (mem_P0.1 hp).1
  have b1 : ∀ p' ∈ P0 c, p' ≠ p → psi p' w = 0 ∧ gradient (psi p') w = 0 := fun p' hp' hne =>
    psi_far hpP (mem_P0.1 hp').1 hne h
  have b2 : ∀ t' ∈ US c, psi t'.2 w = 0 ∧ gradient (psi t'.2) w = 0 := fun t' ht' =>
    psi_far hpP (mem_ZZ.1 (US_sub ht')).1 (hu t' ht') h
  constructor
  · rw [AI, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => (b1 p' hp' hne).1,
      Finset.sum_eq_zero fun t' ht' => by rw [(b2 t' ht').1, zero_mul]]
    ring
  · rw [(grad_AI hG).2, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => (b1 p' hp' hne).1,
      Finset.sum_eq_single_of_mem p hp fun p' hp' hne => (b1 p' hp' hne).2,
      Finset.sum_eq_zero fun t' ht' => by
        rw [(b2 t' ht').1, (b2 t' ht').2, zero_smul, smul_zero, add_zero]]
    module

/-! ## The trial potential -/

/-- The trial potential, its gradient and its renormalised density. -/
def zT (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℝ := zz (AA c) (pt c Q) (rr Q) w
def gT (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℂ := gz (AA c) (pt c Q) (rr Q) w
def OM (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℝ := omg (AA c) (pt c Q) (pt c Q) (rr Q) w

theorem grad_AA {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) :
    gradient (AA c) w = th c w • gradient (AI c) w + AI c w • gradient (th c) w :=
  gradient_mul' hG.dth (grad_AI hG).1

theorem rr_P1 (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p : ℂ} (hp : p ∈ P1 c) : rr Q p = 1 / 10 := by
  classical
  unfold rr
  rw [if_neg]
  exact fun h => Finset.disjoint_left.1 (pt_disj2 hF hQ) (Finset.mem_union_left _ hp) h

theorem rr_ct (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} (ht : t ∈ US c) : rr Q (ct c t) = 1 / 10 := by
  classical
  unfold rr
  rw [if_neg]
  exact fun h => Finset.disjoint_left.1 (pt_disj2 hF hQ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) h

theorem rr_Q {Q : Finset ℂ} {q : ℂ} (hq : q ∈ Q) : rr Q q = 1 / 20 := by unfold rr; rw [if_pos hq]

/-- The centre and the point of `t`. -/
theorem dist_ct (hF : Fine c) (t : Bool × ℂ) (w : ℂ) : |‖w - ct c t‖ - ‖w - t.2‖| ≤ 0.001 := by
  have h1 := ZZ_ct hF t
  have h2 := hF.hη
  have := abs_norm_sub_norm_le (w - ct c t) (w - t.2)
  rw [sub_sub_sub_cancel_left] at this
  linarith

/-- `w` is far from all poles of the block except `p`. -/
def FarBut (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (p w : ℂ) : Prop := ∀ p' ∈ pt c Q, p' ≠ p → rr Q p' ≤ ‖w - p'‖

theorem mem_pt {Q : Finset ℂ} {p : ℂ} : p ∈ pt c Q ↔ (p ∈ P1 c ∨ ∃ t ∈ US c, ct c t = p) ∨ p ∈ Q := by
  classical
  simp only [pt, Finset.mem_union, Finset.mem_image]

/-- Off the balls of the points of the piece, and not in a free place, there is no pole ball. -/
theorem far_all (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h1 : ∀ p ∈ D.P, 0.101 ≤ ‖w - p‖)
    (h2 : ¬ Free c w) : ∀ p' ∈ pt c Q, rr Q p' ≤ ‖w - p'‖ := by
  intro p' hp'
  rcases mem_pt.1 hp' with (h | ⟨t, ht, rfl⟩) | h
  · rw [rr_P1 hF hQ h]; linarith [h1 p' (mem_P1.1 h).1]
  · rw [rr_ct hF hQ ht]
    have := abs_le.1 (dist_ct hF t w)
    linarith [h1 t.2 (mem_ZZ.1 (US_sub ht)).1]
  · rw [rr_Q h]; exact new_zero hQ h2 p' h

/-- Near a kept point only this pole matters. -/
theorem far_kept (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p w : ℂ} (hp : p ∈ P1 c)
    (h1 : ∀ p' ∈ D.P, p' ≠ p → 0.101 ≤ ‖w - p'‖) (h2 : ¬ Free c w) : FarBut c Q p w := by
  intro p' hp' hne
  rcases mem_pt.1 hp' with (h | ⟨t, ht, rfl⟩) | h
  · rw [rr_P1 hF hQ h]; linarith [h1 p' (mem_P1.1 h).1 hne]
  · rw [rr_ct hF hQ ht]
    have := abs_le.1 (dist_ct hF t w)
    linarith [h1 t.2 (mem_ZZ.1 (US_sub ht)).1 (P1_P0 hp (US_P0 ht)).symm]
  · rw [rr_Q h]; exact new_zero hQ h2 p' h

/-- On the hexagon of a used point only this pole matters. -/
theorem far_used (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} (ht : t ∈ US c) {w : ℂ} (hw : w ∈ hx c t) :
    FarBut c Q (ct c t) w := by
  intro p' hp' hne
  have key : ∀ p ∈ D.P, p ≠ t.2 → 1 / 4 ≤ ‖w - p‖ := fun p hp hpt => by
    by_contra h'; push Not at h'; exact hpt (hx_ball hF (US_sub ht) hp hw h'.le)
  rcases mem_pt.1 hp' with (h | ⟨t', ht', rfl⟩) | h
  · rw [rr_P1 hF hQ h]; linarith [key p' (mem_P1.1 h).1 (P1_P0 h (US_P0 ht))]
  · rw [rr_ct hF hQ ht']
    have := abs_le.1 (dist_ct hF t' w)
    have h3 := key t'.2 (mem_ZZ.1 (US_sub ht')).1 fun h => hne (by rw [ZZ_ext hF (US_sub ht') (US_sub ht) h])
    linarith
  · rw [rr_Q h]; exact new_zero hQ (fun hf => free_hx hF hf (US_sub ht) hw) p' h

theorem zT_one {Q : Finset ℂ} {p w : ℂ} (hp : p ∈ pt c Q) (h : FarBut c Q p w) :
    zT c Q w = AA c w + pol (rr Q p) (w - p) ∧ gT c Q w = gradient (AA c) w + epol (rr Q p) p w ∧
      sing (pt c Q) (rr Q) w = (ball p (rr Q p)).indicator (fun w => (‖w - p‖ ^ 2)⁻¹) w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zT, zz, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => pol_of_le (h p' hp' hne)]
  · rw [gT, gz, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => epol_of_le (h p' hp' hne)]
  · rw [sing, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => indicator_of_notMem (by
      rw [mem_ball, dist_eq_norm, not_lt]; exact h p' hp' hne) _]

theorem zT_none {Q : Finset ℂ} {w : ℂ} (h : ∀ p' ∈ pt c Q, rr Q p' ≤ ‖w - p'‖) :
    zT c Q w = AA c w ∧ gT c Q w = gradient (AA c) w ∧ sing (pt c Q) (rr Q) w = 0 := by
  refine ⟨?_, ?_, sing_eq_zero h⟩
  · rw [zT, zz, Finset.sum_eq_zero fun p' hp' => pol_of_le (h p' hp'), add_zero]
  · rw [gT, gz, Finset.sum_eq_zero fun p' hp' => epol_of_le (h p' hp'), add_zero]

end Paper3.SqrtLimit.X.GlueAux
