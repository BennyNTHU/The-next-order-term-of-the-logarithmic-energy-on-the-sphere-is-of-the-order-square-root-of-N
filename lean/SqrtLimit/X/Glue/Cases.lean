import SqrtLimit.X.Glue.Tau

/-!
# Node X7, part 10: the pointwise values

At almost every point `w` of the block one of the following holds: `w` is free (`case_free`), within `0.12` of a kept
(`case_kept`), used (`case_used`) or other dropped (`case_none`) point, or off all balls (`case_off`).
`Th` is the density of the budget on the rectangles, `ff` the density `f`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The mismatch. -/
def ms (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℝ := ‖E1 c Q w - gT c Q w‖ ^ 2

/-- The mismatch of the piece. -/
def e2 (D : Piece C₀ δ A L) (w : ℂ) : ℝ := ‖D.E w - gp D w‖ ^ 2

/-- The density `f` on the block. -/
def ff (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℝ := 2 * π - rho c Q w

/-- The density of the budget on the rectangles. -/
def Th (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (w : ℂ) : ℝ := mm c w * OM c Q w + alp * mm c w + ms c Q w / π

/-- Off the balls of radius `0.12`. -/
def Off (D : Piece C₀ δ A L) (w : ℂ) : Prop := ∀ p ∈ D.P, 0.12 < ‖w - p‖

/-! ## Free points -/

theorem isOpen_free : IsOpen {w | Free c w} := by
  have : {w | Free c w} = (⋃ s, {w | 5.86 < uu c s w}) ∪ ⋃ e, {w | vv c e w < Y - 2} := by
    ext w; simp [Free]
  rw [this]
  exact (isOpen_iUnion fun s => isOpen_lt continuous_const (continuous_uu s)).union
    (isOpen_iUnion fun e => isOpen_lt (continuous_vv e) continuous_const)

theorem free_AA {Q : Finset ℂ} {w : ℂ} (h : Free c w) (hG : Gen c Q w) : AA c w = 0 ∧ gradient (AA c) w = 0 := by
  have h1 : gradient (th c) w = 0 := gradient_eq_zero_of (c := 0) (by
    filter_upwards [isOpen_free.mem_nhds h] with v hv using free_th hv)
  rw [grad_AA hG, h1, AA, free_th h]; simp

theorem case_free (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h : Free c w) (hG : Gen c Q w) (hw : w ∉ Q) :
    mm c w = 1 ∧ OM c Q w ≤ 400 / π ∧ ms c Q w = 0 ∧ 2 * π - 800 ≤ ff c Q w ∧ ff c Q w ≤ 2 * π := by
  classical
  obtain ⟨a1, a2⟩ := free_AA h hG
  have hK : ∀ p ∈ P1 c, (D.K p).indicator (fun _ => (1 : ℝ)) w = 0 := fun p hp => indicator_of_notMem (fun hw => by
    have := free_P1 h hp
    have := K_near (mem_P1.1 hp).1 hw
    linarith) _
  have hx0 : ∀ t ∈ ZZ c, w ∉ hx c t := fun t ht => free_hx hF h ht
  have hm : mm c w = 1 := by
    rw [mm, Finset.sum_eq_zero hK, Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t (US_sub ht)) _]; norm_num
  have hN : NN c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t ht) _
  have hg : gradient (chi c) w = 0 := grad_chi_out (by linarith [free_dep h])
  have hrho : rho c Q w = ∑ q ∈ Q, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w := by
    rw [rho, free_chi h, hN, hg, inner_zero_right]; ring
  have hE := E1_free hF Q h
  have hfar : ∀ p' ∈ pt c Q, p' ∉ Q → rr Q p' ≤ ‖w - p'‖ := by
    intro p' hp' hq
    rcases mem_pt.1 hp' with (h' | ⟨t, ht, rfl⟩) | h'
    · rw [rr_P1 hF hQ h']; have := free_P1 h h'; linarith
    · rw [rr_ct hF hQ ht]
      by_contra h3; push Not at h3
      exact hx0 t (US_sub ht) (ball_sub_hexCell _ _ (by rw [mem_ball, dist_eq_norm]; linarith))
    · exact absurd h' hq
  by_cases hex : ∃ q ∈ Q, ‖w - q‖ < 1 / 20
  · obtain ⟨q, hq, hwq⟩ := hex
    have ho : ∀ q' ∈ Q, q' ≠ q → 1 / 20 ≤ ‖w - q'‖ := fun q' hq' hne => by
      have h3 := hQ.2 q hq q' hq' hne.symm
      have h4 : ‖q - q'‖ ≤ ‖w - q‖ + ‖w - q'‖ := by
        rw [show q - q' = (w - q') - (w - q) by ring, add_comm]; exact norm_sub_le _ _
      linarith
    have hfb : FarBut c Q q w := fun p' hp' hne => by
      by_cases h' : p' ∈ Q
      · rw [rr_Q h']; exact ho p' h' hne
      · exact hfar p' hp' h'
    obtain ⟨z1, z2, z3⟩ := zT_one (mem_pt.2 (Or.inr hq)) hfb
    rw [rr_Q hq] at z1 z2 z3
    have hne : w ≠ q := fun h' => hw (h' ▸ hq)
    have e1 : E1 c Q w = epol (1 / 20) q w := by
      rw [hE, Finset.sum_eq_single_of_mem q hq fun q' hq' hne' => epol_of_le (ho q' hq' hne')]
    have e3 : rho c Q w = 800 := by
      rw [hrho, Finset.sum_eq_single_of_mem q hq fun q' hq' hne' => indicator_of_notMem (by
        rw [mem_ball, dist_eq_norm, not_lt]; exact ho q' hq' hne') _, indicator_of_mem (by rwa [mem_ball, dist_eq_norm])]
      norm_num
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · have h5 := sq_epol (a := 1 / 20) (by norm_num) hwq hne
      have h6 := pol_nonneg (a := 1 / 20) (by norm_num) (sub_ne_zero.2 hne)
      have hπ := pi_pos
      change -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π) ≤ _
      rw [z1, z2, z3, a1, a2, zero_add, zero_add, indicator_of_mem (by rwa [mem_ball, dist_eq_norm]), h5]
      have h7 : 0 ≤ ‖w - q‖ ^ 2 / (1 / 20) ^ 4 := by positivity
      have h8 : -(400 / π) ≤ (-2 / (1 / 20) ^ 2 + ‖w - q‖ ^ 2 / (1 / 20) ^ 4) / (2 * π) := by
        rw [neg_le_iff_add_nonneg, div_add_div _ _ (by positivity) (by positivity)]
        apply div_nonneg _ (by positivity)
        nlinarith
      linarith
    · rw [ms, e1, z2, a2, zero_add, sub_self]; simp
    · rw [ff, e3]
    · rw [ff, e3]; linarith
  · push Not at hex
    obtain ⟨z1, z2, z3⟩ := zT_none (c := c) (Q := Q) (w := w) fun p' hp' => by
      by_cases h' : p' ∈ Q
      · rw [rr_Q h']; exact hex p' h'
      · exact hfar p' hp' h'
    have e1 : E1 c Q w = 0 := by rw [hE, Finset.sum_eq_zero fun q' hq' => epol_of_le (hex q' hq')]
    have e3 : rho c Q w = 0 := by
      rw [hrho, Finset.sum_eq_zero fun q' hq' => indicator_of_notMem (by
        rw [mem_ball, dist_eq_norm, not_lt]; exact hex q' hq') _]
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · change -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π) ≤ _
      rw [z1, z2, z3, a1, a2]; simp; positivity
    · rw [ms, e1, z2, a2]; simp
    · rw [ff, e3]; linarith
    · rw [ff, e3]; linarith

/-! ## Points that are not free -/

theorem rho_not_free {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h : ¬ Free c w) :
    rho c Q w = 2 * π * (chi c w + (1 - chi c w) * NN c w) + ⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ := by
  rw [rho, Finset.sum_eq_zero fun q hq => indicator_of_notMem (by
    rw [mem_ball, dist_eq_norm, not_lt]; exact new_zero hQ h q hq) _, add_zero]

theorem E1_not_free {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h : ¬ Free c w) :
    E1 c Q w = chi c w • D.E w + (1 - chi c w) • FF c w := by
  rw [E1, sum_new_zero hQ h, add_zero]

theorem case_kept (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p w : ℂ} (hp : p ∈ P1 c) (hG : Gen c Q w)
    (h : ‖w - p‖ ≤ 0.12) : mm c w = 0 ∧ ms c Q w = e2 D w ∧ ff c Q w = 0 := by
  have hpP := (mem_P1.1 hp).1
  have ho : ∀ p' ∈ D.P, p' ≠ p → 1 / 5 ≤ ‖w - p'‖ := fun p' hp' hne => by
    by_contra h'; push Not at h'
    exact hne (P_far hp' hpP (w := w) (by linarith))
  obtain ⟨-, a2, -⟩ := OM_kept hF hQ hp hG (by linarith) ho
  have hK : w ∈ D.K p := D.ball_sub_K p hpP (P1_inner hF hp (by simp)) (by rw [mem_ball, dist_eq_norm]; linarith)
  have hnf : ¬ Free c w := fun hf => by have := free_P1 hf hp; linarith
  have hU : ∀ t ∈ US c, w ∉ hx c t := fun t ht hw =>
    P1_P0 hp (US_P0 ht) (hx_ball hF (US_sub ht) hpP hw (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · rw [mm, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => indicator_of_notMem (fun hw =>
      hG.one_K p' (mem_P1.1 hp').1 p hpP hne ⟨hw, hK⟩) _, indicator_of_mem hK,
      Finset.sum_eq_zero fun t ht => indicator_of_notMem (hU t ht) _]
    norm_num
  · rw [ms, E1_kept hQ hp (by linarith), a2, e2]
  · rw [ff, rho_not_free hQ hnf, chi_P1 hp (by linarith), grad_chi_near hpP (by linarith), inner_zero_right]; ring

theorem uu_lt_of_used (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ US c) {w : ℂ} (hw : w ∈ hx c t) : (∀ s, uu c s w ≤ 5.86) ∧
    ∀ e, Y - 2 ≤ vv c e w := by
  have h1 := hx_norm hF hw
  refine ⟨fun s => ?_, fun e => by linarith [hx_vv hF (US_sub ht) hw e]⟩
  by_cases hs : s = t.1
  · subst hs; exact (hx_uu (US_sub ht) hw).le
  · have h2 := uu_other hF hs w
    have h4 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
    have := (ZZ_uu hF (US_sub ht)).1
    have := hF.hY
    linarith

/-- The hexagons over a point next to `p`. -/
theorem NN_near (hF : Fine c) {p w : ℂ} (hp : p ∈ D.P) (hw : ‖w - p‖ ≤ 1 / 4) {t : Bool × ℂ} (ht : t ∈ ZZ c)
    (hpt : t.2 = p) : NN c w = 1 := by
  rw [NN, Finset.sum_eq_single_of_mem t ht fun t' ht' hne => indicator_of_notMem (fun h => hne ?_) _, indicator_of_mem]
  · exact hx_near hF (by rwa [hpt])
  · exact ZZ_ext hF ht' ht ((hx_ball hF ht' hp h hw).symm.trans hpt.symm)

theorem case_used (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} (ht : t ∈ US c) {w : ℂ} (hG : Gen c Q w)
    (h : ‖w - t.2‖ ≤ 0.12) : mm c w = 0 ∧ ff c Q w = 0 ∧
      E1 c Q w - gT c Q w = (1 - th c w) • gradient (Bt c t) w - Bt c t w • gradient (th c) w := by
  have hZ := US_sub ht
  have hpP := (mem_ZZ.1 hZ).1
  have hwx : w ∈ hx c t := hx_near hF (by linarith)
  have hnf : ¬ Free c w := fun hf => free_hx hF hf hZ hwx
  have hK : w ∈ D.K t.2 := D.ball_sub_K _ hpP (ZZ_inner hF hZ (by simp)) (by rw [mem_ball, dist_eq_norm]; linarith)
  have hU : ∀ t' ∈ US c, t' ≠ t → w ∉ hx c t' := fun t' ht' hne hw =>
    hne (ZZ_ext hF (US_sub ht') hZ (hx_ball hF (US_sub ht') hpP hw (by linarith)).symm)
  have hct : ‖w - ct c t‖ < 3 / 10 := by have := abs_le.1 (dist_ct hF t w); linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mm, Finset.sum_eq_zero fun p' hp' => indicator_of_notMem (fun hw =>
      hG.one_K p' (mem_P1.1 hp').1 t.2 hpP (P1_P0 hp' (US_P0 ht)) ⟨hw, hK⟩) _,
      Finset.sum_eq_single_of_mem t ht fun t' ht' hne => indicator_of_notMem (hU t' ht' hne) _, indicator_of_mem hwx]
    norm_num
  · rw [ff, rho_not_free hQ hnf, chi_P0 (US_P0 ht) (by linarith), grad_chi_near hpP (by linarith), inner_zero_right,
      NN_near hF hpP (by linarith) hZ rfl]
    ring
  · have hlt : ‖w - t.2‖ < 0.12 := lt_of_le_of_ne h (hG.ne_P _ hpP).2.1
    obtain ⟨a1, a2⟩ := AI_used hF hG ht (by linarith)
    rw [psi_eq_one h, sub_self, zero_mul, one_mul, zero_add] at a1
    rw [psi_eq_one h, sub_self, zero_smul, one_smul, zero_add, grad_psi_in hlt, smul_zero, add_zero] at a2
    obtain ⟨-, z2, -⟩ := zT_one (mem_pt.2 (Or.inl (Or.inr ⟨t, ht, rfl⟩))) (far_used hF hQ ht hwx)
    rw [E1_used hF hQ ht (by linarith), Fx_eq hF hZ hwx (hG.ne_ct t hZ), z2, rr_ct hF hQ ht, grad_AA hG, a1, a2,
      hG.gB t hZ hct]
    module

theorem case_none (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {p w : ℂ} (hp : p ∈ P0 c) (hu : ∀ t ∈ US c, t.2 ≠ p)
    (hnf : ¬ Free c w) (hG : Gen c Q w) (h : ‖w - p‖ ≤ 0.12) :
    mm c w * OM c Q w = 0 ∧ mm c w = 1 ∧ ms c Q w = 0 ∧ ff c Q w = 2 * π := by
  have hpP := (mem_P0.1 hp).1
  have hlt : ‖w - p‖ < 0.12 := lt_of_le_of_ne h (hG.ne_P _ hpP).2.1
  have hx0 : ∀ t ∈ ZZ c, w ∉ hx c t := fun t ht hw => by
    have h1 := hx_ball hF ht hpP hw (by linarith)
    by_cases h2 : t ∈ US c
    · exact hu t h2 h1.symm
    · exact P1_P0 (ZZ_P1 ht h2 hF) hp h1.symm
  have hF0 : FF c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t ht) _
  have hN : NN c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t ht) _
  obtain ⟨a1, a2⟩ := AI_unused hG hp hu (by linarith)
  rw [psi_eq_one h, sub_self, zero_mul] at a1
  rw [psi_eq_one h, sub_self, zero_smul, grad_psi_in hlt, smul_zero, sub_zero] at a2
  have hfar : ∀ p' ∈ pt c Q, rr Q p' ≤ ‖w - p'‖ := by
    intro p' hp'
    have key : ∀ q ∈ D.P, q ≠ p → 0.3 ≤ ‖w - q‖ := fun q hq hne => by
      by_contra h'; push Not at h'
      exact hne (P_far hq hpP (w := w) (by linarith))
    rcases mem_pt.1 hp' with (h' | ⟨t, ht, rfl⟩) | h'
    · rw [rr_P1 hF hQ h']; linarith [key p' (mem_P1.1 h').1 (P1_P0 h' hp)]
    · rw [rr_ct hF hQ ht]
      have := abs_le.1 (dist_ct hF t w)
      linarith [key t.2 (mem_ZZ.1 (US_sub ht)).1 (hu t ht)]
    · rw [rr_Q h']; exact new_zero hQ hnf p' h'
  obtain ⟨z1, z2, z3⟩ := zT_none hfar
  have b1 : AA c w = 0 := by rw [AA, a1, mul_zero]
  have b2 : gradient (AA c) w = 0 := by rw [grad_AA hG, a1, a2]; simp
  have hO : OM c Q w = 0 := by
    change -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π) = _
    rw [z1, z2, z3, b1, b2]; simp
  have hE : E1 c Q w = 0 := by rw [E1_not_free hQ hnf, hF0, chi_P0 hp (by linarith)]; simp
  refine ⟨by rw [hO, mul_zero], ?_, by rw [ms, hE, z2, b2]; simp, ?_⟩
  · have hK : ∀ p' ∈ P1 c, w ∉ D.K p' := fun p' hp' hw => by
      have h1 := K_near (mem_P1.1 hp').1 hw
      by_cases hin : p ∈ inner A L
      · exact hG.one_K p' (mem_P1.1 hp').1 p hpP (P1_P0 hp' hp)
          ⟨hw, D.ball_sub_K p hpP hin (by rw [mem_ball, dist_eq_norm]; linarith)⟩
      · refine hin (P1_inner hF hp' ?_)
        rw [show p - p' = (w - p') - (w - p) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
    rw [mm, Finset.sum_eq_zero fun p' hp' => indicator_of_notMem (hK p' hp') _,
      Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t (US_sub ht)) _]
    norm_num
  · rw [ff, rho_not_free hQ hnf, chi_P0 hp (by linarith), grad_chi_near hpP (by linarith), inner_zero_right, hN]; ring

/-- Off the balls there is no pole. -/
theorem case_off (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (hnf : ¬ Free c w) (ho : Off D w) :
    zT c Q w = AA c w ∧ gT c Q w = gradient (AA c) w ∧ OM c Q w = -2 * AA c w - ‖gradient (AA c) w‖ ^ 2 / (2 * π) := by
  obtain ⟨z1, z2, z3⟩ := zT_none (far_all hF hQ (fun p hp => by have := ho p hp; linarith) hnf)
  refine ⟨z1, z2, ?_⟩
  change -2 * zT c Q w - (‖gT c Q w‖ ^ 2 - sing (pt c Q) (rr Q) w) / (2 * π) = _
  rw [z1, z2, z3, sub_zero]

/-- The five cases. -/
theorem cases_point (D : Piece C₀ δ A L) (c : Cut D κ T m Y R η βl βr) (w : ℂ) : (∃ p ∈ P1 c, ‖w - p‖ ≤ 0.12) ∨ (∃ t ∈ US c, ‖w - t.2‖ ≤ 0.12) ∨
    (∃ p ∈ P0 c, (∀ t ∈ US c, t.2 ≠ p) ∧ ‖w - p‖ ≤ 0.12) ∨ Off D w := by
  by_cases h : Off D w
  · exact Or.inr (Or.inr (Or.inr h))
  · unfold Off at h
    push Not at h
    obtain ⟨p, hp, hw⟩ := h
    by_cases h1 : 0 ≤ dep c p
    · exact Or.inl ⟨p, mem_P1.2 ⟨hp, h1⟩, hw⟩
    · by_cases h2 : ∃ t ∈ US c, t.2 = p
      · obtain ⟨t, ht, rfl⟩ := h2; exact Or.inr (Or.inl ⟨t, ht, hw⟩)
      · push Not at h2
        exact Or.inr (Or.inr (Or.inl ⟨p, mem_P0.2 ⟨hp, not_le.1 h1⟩, h2, hw⟩))

end Paper3.SqrtLimit.X.GlueAux
