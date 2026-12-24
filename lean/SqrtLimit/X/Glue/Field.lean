import SqrtLimit.X.Glue.Geo

/-!
# Node X7, part 7: the field `E1`

The weak identity (`E1_weak`), the values near the points, and the bounded remainder at the poles (`E1_reg`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## Free places -/

theorem free_dep {w : ℂ} (h : Free c w) : dep c w < -2 := by
  by_contra h'
  push Not at h'
  obtain ⟨h1, h2⟩ := dep_ge.1 h'
  rcases h with ⟨s, h⟩ | ⟨e, h⟩
  · have := h1 s; linarith
  · have := h2 e; linarith

theorem free_chi {w : ℂ} (h : Free c w) : chi c w = 0 := chi_out (by linarith [free_dep h])

theorem free_th {w : ℂ} (h : Free c w) : th c w = 0 := by
  by_contra h'
  obtain ⟨h1, h2⟩ := th_ne_zero h'
  rcases h with ⟨s, h⟩ | ⟨e, h⟩
  · have := h1 s; linarith
  · have := h2 e; linarith

theorem hx_uu {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : w ∈ hx c t) : uu c t.1 w < 5.86 := by
  have h1 := hexCell_norm hw
  have h2 := abs_le.1 (abs_uu_sub (c := c) t.1 w (ct c t))
  have := (mem_ZZ.1 ht).2.2.2
  linarith

theorem hx_vv (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : w ∈ hx c t) (e : Bool) : Y - 0.861 ≤ vv c e w := by
  have h1 := hx_norm hF hw
  have h2 := abs_le.1 (abs_vv_sub (c := c) e w t.2)
  have := (mem_ZZ.1 ht).2.1 e
  linarith

theorem free_hx (hF : Fine c) {w : ℂ} (h : Free c w) {t : Bool × ℂ} (ht : t ∈ ZZ c) : w ∉ hx c t := by
  intro hw
  have h1 := hx_uu ht hw
  rcases h with ⟨s, h⟩ | ⟨e, h⟩
  · by_cases hs : s = t.1
    · subst hs; linarith
    · have h2 := uu_other hF hs w
      have h3 := hx_norm hF hw
      have h4 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
      have := (ZZ_uu hF ht).1
      have := hF.hY
      linarith
  · have := hx_vv hF ht hw e; linarith

theorem free_P1 {w p : ℂ} (h : Free c w) (hp : p ∈ P1 c) : 2 < ‖w - p‖ := by
  have h1 := free_dep h
  have h2 := (mem_P1.1 hp).2
  have h3 := abs_le.1 (abs_dep_sub (c := c) w p)
  linarith

/-- The free part `Q` of a choice of new points. -/
def FreeQ (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) : Prop :=
  (∀ q ∈ Q, ∀ w ∈ closedBall q (1 / 20), Free c w) ∧ ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 1 / 10 ≤ ‖q - q'‖

theorem FreeQ.at {Q : Finset ℂ} (h : FreeQ c Q) {q w : ℂ} (hq : q ∈ Q) (hw : ‖w - q‖ ≤ 1 / 20) : Free c w :=
  h.1 q hq w (by rwa [mem_closedBall, dist_eq_norm])

/-! ## Measurability -/

theorem measurable_chi : Measurable (chi c) := lb_chi.measurable
theorem measurable_Fx (t : Bool × ℂ) : Measurable (Fx c t) := measurable_hexE _ _
theorem measurable_FF : Measurable (FF c) := Finset.measurable_sum _ fun t _ => measurable_Fx t
theorem measurableSet_hx (t : Bool × ℂ) : MeasurableSet (hx c t) := measurableSet_hexCell _ _
theorem measurable_NN : Measurable (NN c) :=
  Finset.measurable_sum _ fun t _ => measurable_const.indicator (measurableSet_hx t)

theorem measurable_E1 (Q : Finset ℂ) : Measurable (E1 c Q) :=
  ((measurable_chi.smul D.measurable_E).add ((measurable_const.sub measurable_chi).smul measurable_FF)).add
    (Finset.measurable_sum _ fun q _ => measurable_epol _ q)

theorem measurable_rho (Q : Finset ℂ) : Measurable (rho c Q) := by
  refine ((measurable_const.mul (measurable_chi.add ((measurable_const.sub measurable_chi).mul measurable_NN))).add
    ((D.measurable_E.sub measurable_FF).inner (measurable_gradient _))).add
    (Finset.measurable_sum _ fun q _ => measurable_const.indicator measurableSet_ball)

/-! ## The weak identity -/

theorem lb_one_sub_chi : Lb fun w => 1 - chi c w := (Lb.const 1).sub lb_chi

theorem Fx_integrable (t : Bool × ℂ) : Integrable (Fx c t) := hexE_integrable _ _

theorem pt_disj1 (hF : Fine c) : Disjoint (P1 c) ((US c).image (ct c)) := by
  classical
  refine Finset.disjoint_left.2 fun p hp h => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
  have h1 := ZZ_ct hF t
  have := hF.hη
  exact P1_P0 hp (US_P0 ht) (P_far (mem_P1.1 hp).1 (mem_P0.1 (US_P0 ht)).1 (w := t.2) (by
    rw [sub_self, norm_zero]; linarith))

theorem pt_disj2 (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) : Disjoint (P1 c ∪ (US c).image (ct c)) Q := by
  classical
  refine Finset.disjoint_left.2 fun p hp hq => ?_
  have hf := hQ.at hq (w := p) (by simp)
  rcases Finset.mem_union.1 hp with h | h
  · have := free_P1 hf h; simp at this; linarith
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
    exact free_hx hF hf (US_sub ht) (ball_sub_hexCell _ _ (mem_ball_self (by norm_num)))

theorem ct_injOn (hF : Fine c) : Set.InjOn (ct c) (US c : Set (Bool × ℂ)) := fun _ ht _ ht' h =>
  ct_inj hF (US_sub ht) (US_sub ht') h

theorem sum_pt (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) (g : ℂ → ℝ) :
    ∑ p ∈ pt c Q, g p = ∑ p ∈ P1 c, g p + ∑ t ∈ US c, g (ct c t) + ∑ q ∈ Q, g q := by
  classical
  unfold pt
  rw [Finset.sum_union (pt_disj2 hF hQ), Finset.sum_union (pt_disj1 hF), Finset.sum_image (ct_injOn hF)]

theorem card_pt (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) :
    ((pt c Q).card : ℝ) = (P1 c).card + (US c).card + Q.card := by
  have := sum_pt hF hQ fun _ => 1
  simpa using this

theorem chi_ct (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - ct c t‖ ≤ 0.149) :
    (t ∈ US c → chi c w = 0) ∧ (t ∉ US c → chi c w = 1) := by
  have h1 : ‖w - t.2‖ ≤ 0.15 := by
    have h1 := ZZ_ct hF t
    have := hF.hη
    rw [show w - t.2 = (w - ct c t) - (t.2 - ct c t) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  exact ⟨fun h => chi_P0 (US_P0 h) h1, fun h => chi_P1 (ZZ_P1 ht h hF) h1⟩

theorem gradient_one_sub_chi (w : ℂ) : gradient (fun w => 1 - chi c w) w = -gradient (chi c) w := gradient_const_sub' 1

theorem integral_three {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') {f : ℂ → ℝ} {g : ι → ℂ → ℝ} {h : ι' → ℂ → ℝ}
    (hf : Integrable f) (hg : ∀ i ∈ s, Integrable (g i)) (hh : ∀ i ∈ s', Integrable (h i)) :
    ∫ w, (f w + ∑ i ∈ s, g i w + ∑ i ∈ s', h i w) =
      (∫ w, f w) + ∑ i ∈ s, (∫ w, g i w) + ∑ i ∈ s', ∫ w, h i w := by
  have h1 : Integrable fun w => ∑ i ∈ s, g i w := integrable_finsetSum _ hg
  have h2 : Integrable fun w => ∑ i ∈ s', h i w := integrable_finsetSum _ hh
  have h3 : Integrable fun w => f w + ∑ i ∈ s, g i w := hf.add h1
  rw [integral_add h3 h2, integral_add hf h1, integral_finsetSum _ hg, integral_finsetSum _ hh]

/-- **The weak identity of `E1`.** -/
theorem E1_wk (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) :
    Integrable (E1 c Q) ∧ Integrable (rho c Q) ∧ Wk (E1 c Q) (pt c Q) (fun _ => 2 * π) (rho c Q) := by
  classical
  obtain ⟨i1, i2, W1⟩ := piece_wk D (lb_chi (c := c)) (chi_supp hF)
  have hW2 (t : Bool × ℂ) := (hex_wk (an c t) (ct c t)).cut (hexE_integrable _ _) (hexInd_integrable _ _ _)
    (lb_one_sub_chi (c := c))
  have j1 (t : Bool × ℂ) : Integrable fun w => (1 - chi c w) • Fx c t w := by
    obtain ⟨K, h1, h2⟩ := lb_one_sub_chi (c := c)
    exact (Fx_integrable t).bdd_smul (C := K) h1.continuous.aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact h2 w)
  have j2 (t : Bool × ℂ) : Integrable fun w => (1 - chi c w) * (hx c t).indicator (fun _ => 2 * π) w +
      ⟪hexE (an c t) (ct c t) w, gradient (fun w => 1 - chi c w) w⟫_ℝ := by
    refine Integrable.add ?_ ((lb_one_sub_chi (c := c)).integrable_inner (Fx_integrable t))
    have := (lb_one_sub_chi (c := c)).integrable_mul (hexInd_integrable (an c t) (ct c t) (2 * π))
    exact this.congr (Eventually.of_forall fun w => mul_comm _ _)
  have h20 : (0 : ℝ) < 1 / 20 := by norm_num
  have j3 (q : ℂ) : Integrable ((ball q (1 / 20)).indicator fun _ => 2 / (1 / 20 : ℝ) ^ 2) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  -- decompositions
  have eE : ∀ w, E1 c Q w = chi c w • D.E w + ∑ t ∈ ZZ c, (1 - chi c w) • Fx c t w + ∑ q ∈ Q, epol (1 / 20) q w := by
    intro w; rw [E1, FF, Finset.smul_sum]
  have eR : ∀ w, rho c Q w = (2 * π * chi c w + ⟪D.E w, gradient (chi c) w⟫_ℝ) +
      ∑ t ∈ ZZ c, ((1 - chi c w) * (hx c t).indicator (fun _ => 2 * π) w +
        ⟪hexE (an c t) (ct c t) w, gradient (fun w => 1 - chi c w) w⟫_ℝ) +
      ∑ q ∈ Q, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w := by
    intro w
    have h1 : ∑ t ∈ ZZ c, (1 - chi c w) * (hx c t).indicator (fun _ => 2 * π) w = 2 * π * ((1 - chi c w) * NN c w) := by
      rw [NN, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : w ∈ hx c t <;> simp [h]; ring
    have h2 : ∑ t ∈ ZZ c, ⟪hexE (an c t) (ct c t) w, gradient (fun w => 1 - chi c w) w⟫_ℝ =
        -⟪FF c w, gradient (chi c) w⟫_ℝ := by
      rw [← sum_inner, gradient_one_sub_chi, inner_neg_right]; rfl
    rw [Finset.sum_add_distrib, h1, h2, rho, inner_sub_left]; ring
  have i2' : Integrable fun w => 2 * π * chi c w + ⟪D.E w, gradient (chi c) w⟫_ℝ := by
    refine Integrable.add ?_ i2
    have : Integrable (chi c) := integrable_of_off (isBounded_recC (-A + 1) (A - 1) 1 (L - 1)) measurable_chi
      (fun w hw => by by_contra h; exact hw (chi_supp hF w h)) (M := 1) fun w _ => by
        rw [abs_of_nonneg (chi_mem w).1]; exact (chi_mem w).2
    exact this.const_mul _
  have iE : Integrable (E1 c Q) := by
    rw [funext eE]
    exact (i1.add (integrable_finsetSum _ fun t _ => j1 t)).add (integrable_finsetSum _ fun q _ => epol_integrable h20 q)
  have iR : Integrable (rho c Q) := by
    rw [funext eR]
    exact (i2'.add (integrable_finsetSum _ fun t _ => j2 t)).add (integrable_finsetSum _ fun q _ => j3 q)
  refine ⟨iE, iR, fun φ hφ => ?_⟩
  have eI : ∀ w, ⟪E1 c Q w, gradient φ w⟫_ℝ = ⟪chi c w • D.E w, gradient φ w⟫_ℝ +
      ∑ t ∈ ZZ c, ⟪(1 - chi c w) • Fx c t w, gradient φ w⟫_ℝ + ∑ q ∈ Q, ⟪epol (1 / 20) q w, gradient φ w⟫_ℝ := by
    intro w; rw [eE, inner_add_left, inner_add_left, sum_inner, sum_inner]
  have k1 := hφ.integrable_inner i1
  have k2 (t : Bool × ℂ) := hφ.integrable_inner (j1 t)
  have k3 (q : ℂ) := hφ.integrable_inner (epol_integrable h20 q)
  have k1' := hφ.integrable_mul i2'
  have k2' (t : Bool × ℂ) := hφ.integrable_mul (j2 t)
  have k3' (q : ℂ) := hφ.integrable_mul (j3 q)
  have eS : ∫ w, rho c Q w * φ w = (∫ w, (2 * π * chi c w + ⟪D.E w, gradient (chi c) w⟫_ℝ) * φ w) +
      ∑ t ∈ ZZ c, (∫ w, ((1 - chi c w) * (hx c t).indicator (fun _ => 2 * π) w +
        ⟪hexE (an c t) (ct c t) w, gradient (fun w => 1 - chi c w) w⟫_ℝ) * φ w) +
      ∑ q ∈ Q, ∫ w, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w * φ w := by
    rw [← integral_three (ZZ c) Q k1' (fun t _ => k2' t) fun q _ => k3' q]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [eR, add_mul, Finset.sum_mul]
  have eL : ∫ w, ⟪E1 c Q w, gradient φ w⟫_ℝ = (∫ w, ⟪chi c w • D.E w, gradient φ w⟫_ℝ) +
      ∑ t ∈ ZZ c, (∫ w, ⟪(1 - chi c w) • Fx c t w, gradient φ w⟫_ℝ) +
      ∑ q ∈ Q, ∫ w, ⟪epol (1 / 20) q w, gradient φ w⟫_ℝ := by
    rw [← integral_three (ZZ c) Q k1 (fun t _ => k2 t) fun q _ => k3 q]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [eI]
  have hW2' (t : Bool × ℂ) : ∫ w, ⟪(1 - chi c w) • Fx c t w, gradient φ w⟫_ℝ =
      2 * π * (1 - chi c (ct c t)) * φ (ct c t) - ∫ w, ((1 - chi c w) * (hx c t).indicator (fun _ => 2 * π) w +
        ⟪hexE (an c t) (ct c t) w, gradient (fun w => 1 - chi c w) w⟫_ℝ) * φ w := by
    have := hW2 t φ hφ
    rw [Finset.sum_singleton] at this
    exact this
  rw [eL, eS, W1 φ hφ, Finset.sum_congr rfl fun t _ => hW2' t, Finset.sum_congr rfl fun q _ => epol_wk h20 q φ hφ]
  -- the points
  have s1 : ∑ p ∈ D.P, 2 * π * chi c p * φ p = ∑ p ∈ P1 c, 2 * π * φ p := by
    have hsub : P1 c ⊆ D.P := fun p hp => (mem_P1.1 hp).1
    rw [← Finset.sum_subset hsub fun p hp hp' => ?_]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [chi_P1 hp (by simp; norm_num), mul_one]
    · have : p ∈ P0 c := mem_P0.2 ⟨hp, by by_contra h; exact hp' (mem_P1.2 ⟨hp, not_lt.1 h⟩)⟩
      rw [chi_P0 this (by simp; norm_num)]; ring
  have s2 : ∑ t ∈ ZZ c, 2 * π * (1 - chi c (ct c t)) * φ (ct c t) = ∑ t ∈ US c, 2 * π * φ (ct c t) := by
    rw [← Finset.sum_subset US_sub fun t ht ht' => ?_]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [(chi_ct hF (US_sub ht) (by simp; norm_num)).1 ht]; ring
    · rw [(chi_ct hF ht (by simp; norm_num)).2 ht']; ring
  have s3 : ∑ q ∈ Q, ∑ p ∈ {q}, 2 * π * φ p = ∑ q ∈ Q, 2 * π * φ q := by simp only [Finset.sum_singleton]
  simp only [Finset.sum_sub_distrib]
  rw [s1, s2, s3, sum_pt hF hQ]
  simp only [hx]
  ring

/-- Off the block the field vanishes. -/
theorem E1_off (hF : Fine c) {Q : Finset ℂ} {w : ℂ} (h1 : w ∉ core c) (h2 : ∀ t ∈ ZZ c, w ∉ hx c t)
    (h3 : ∀ q ∈ Q, w ∉ ball q (1 / 20)) : E1 c Q w = 0 := by
  have a1 : chi c w = 0 := by by_contra h; exact h1 (chi_core hF h)
  have a2 : FF c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (h2 t ht) _
  have a3 : ∑ q ∈ Q, epol (1 / 20) q w = 0 := Finset.sum_eq_zero fun q hq => epol_of_le (by
    have := h3 q hq; rwa [mem_ball, dist_eq_norm, not_lt] at this)
  rw [E1, a1, a2, a3]; simp

/-! ## Values near the points -/

theorem FF_near (hF : Fine c) {p w : ℂ} (hp : p ∈ D.P) (hw : ‖w - p‖ ≤ 1 / 4) {t : Bool × ℂ} (ht : t ∈ ZZ c)
    (hpt : t.2 = p) : FF c w = Fx c t w := by
  refine Finset.sum_eq_single_of_mem t ht fun t' ht' hne => indicator_of_notMem (fun h => hne ?_) _
  exact ZZ_ext hF ht' ht ((hx_ball hF ht' hp h hw).symm.trans hpt.symm)

theorem hx_near (hF : Fine c) {t : Bool × ℂ} {w : ℂ} (hw : ‖w - t.2‖ ≤ 1 / 4) : w ∈ hx c t := by
  refine ball_sub_hexCell _ _ ?_
  have h1 := ZZ_ct hF t
  have := hF.hη
  rw [mem_ball, dist_eq_norm, show w - ct c t = (w - t.2) + (t.2 - ct c t) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem Fx_eq (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : w ∈ hx c t) (hne : w ≠ ct c t) :
    Fx c t w = Et c t w := by
  rw [Fx, hexE, indicator_of_mem (show w ∈ hexCell (an c t) (ct c t) from hw), Et, latE_eq_of_mem (ZZ_lat hF ht) hne hw]

theorem new_zero {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h : ¬ Free c w) : ∀ q ∈ Q, 1 / 20 ≤ ‖w - q‖ := by
  intro q hq
  by_contra h'
  push Not at h'
  exact h (hQ.at hq h'.le)

theorem sum_new_zero {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (h : ¬ Free c w) : ∑ q ∈ Q, epol (1 / 20) q w = 0 :=
  Finset.sum_eq_zero fun q hq => epol_of_le (new_zero hQ h q hq)

/-- Near a kept point `E1 = E`. -/
theorem E1_kept {Q : Finset ℂ} (hQ : FreeQ c Q) {p w : ℂ} (hp : p ∈ P1 c) (hw : ‖w - p‖ ≤ 0.15) :
    E1 c Q w = D.E w := by
  have h : ¬ Free c w := fun h => by have := free_P1 h hp; linarith
  rw [E1, chi_P1 hp hw, sum_new_zero hQ h]; simp

/-- Near a used point `E1` is the field of its hexagon. -/
theorem E1_used (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} {w : ℂ} (ht : t ∈ US c)
    (hw : ‖w - t.2‖ ≤ 0.15) : E1 c Q w = Fx c t w := by
  have h1 : w ∈ hx c t := hx_near hF (by linarith)
  have h : ¬ Free c w := fun h => free_hx hF h (US_sub ht) h1
  rw [E1, chi_P0 (US_P0 ht) hw, sum_new_zero hQ h, FF_near hF (mem_ZZ.1 (US_sub ht)).1 (by linarith) (US_sub ht) rfl]
  simp

/-- In a free place `E1` is the field of the new points. -/
theorem E1_free (hF : Fine c) (Q : Finset ℂ) {w : ℂ} (h : Free c w) : E1 c Q w = ∑ q ∈ Q, epol (1 / 20) q w := by
  have a2 : FF c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (free_hx hF h ht) _
  rw [E1, free_chi h, a2]; simp

/-! ## The remainder at the poles -/

/-- Bounded on `S`. -/
def Bd (S : Set ℂ) (f : ℂ → ℂ) : Prop := ∃ M : ℝ, ∀ w ∈ S, ‖f w‖ ≤ M

theorem Bd.add {S : Set ℂ} {f g : ℂ → ℂ} (hf : Bd S f) (hg : Bd S g) : Bd S fun w => f w + g w := by
  obtain ⟨M, h⟩ := hf
  obtain ⟨M', h'⟩ := hg
  exact ⟨M + M', fun w hw => (norm_add_le _ _).trans (add_le_add (h w hw) (h' w hw))⟩

theorem Bd.sum {ι : Type*} {S : Set ℂ} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, Bd S (f i)) :
    Bd S fun w => ∑ i ∈ s, f i w := by
  choose! M hM using h
  exact ⟨∑ i ∈ s, M i, fun w hw => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hM i hi w hw)⟩

theorem Bd.congr {S : Set ℂ} {f g : ℂ → ℂ} (hf : Bd S f) (h : ∀ w ∈ S, f w = g w) : Bd S g := by
  obtain ⟨M, hM⟩ := hf; exact ⟨M, fun w hw => h w hw ▸ hM w hw⟩

/-- A multiple of `polU p` that vanishes near `p`. -/
theorem bd_polU (S : Set ℂ) (p : ℂ) {g : ℂ → ℝ} (hg : ∀ w, |g w| ≤ 1) (h0 : ∀ w, ‖w - p‖ ≤ 0.1 → g w = 0) :
    Bd S fun w => g w • polU p w := by
  refine ⟨10, fun w _ => ?_⟩
  by_cases h : ‖w - p‖ ≤ 0.1
  · simp [h0 w h]
  · push Not at h
    rw [norm_smul, norm_polU, Real.norm_eq_abs]
    have : ‖w - p‖⁻¹ ≤ 10 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc _ ≤ 1 * 10 := mul_le_mul (hg w) this (by positivity) (by norm_num)
      _ = 10 := by norm_num

theorem epol_eq (a : ℝ) (q w : ℂ) : epol a q w = (if ‖w - q‖ < a then (a ^ 2)⁻¹ • (w - q) + (0 : ℂ) else polU q w) - polU q w := by
  unfold epol; split_ifs <;> simp

/-- `epol + polU` is bounded. -/
theorem bd_epol {a : ℝ} (ha : 0 < a) (S : Set ℂ) (q : ℂ) : Bd S fun w => epol a q w + polU q w := by
  refine ⟨a⁻¹, fun w _ => ?_⟩
  change ‖epol a q w + polU q w‖ ≤ _
  rw [epol_eq, sub_add_cancel]
  split_ifs with h
  · rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ (a ^ 2)⁻¹ * a := by gcongr
      _ = a⁻¹ := by field_simp
  · rw [norm_polU]; exact inv_anti₀ ha (not_lt.1 h)

theorem norm_ct_lt {t : Bool × ℂ} {w : ℂ} (h : ‖w - ct c t‖ ≤ 0.1) : w ∈ hx c t :=
  ball_sub_hexCell _ _ (by rw [mem_ball, dist_eq_norm]; linarith)

/-- **`E1` has the poles of the points `pt` with a bounded remainder.** -/
theorem E1_poles (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) :
    Bd {w | w ∉ pt c Q} fun w => E1 c Q w + ∑ p ∈ pt c Q, polU p w := by
  classical
  set S : Set ℂ := {w | w ∉ pt c Q} with hS
  -- the piece
  have b1 : Bd S fun w => chi c w • D.E w + ∑ p ∈ P1 c, polU p w := by
    obtain ⟨M, hM⟩ := D.field_bound
    have c1 : Bd S fun w => chi c w • (D.E w + ∑ p ∈ D.P, polU p w) := by
      refine ⟨max M 0, fun w hw => ?_⟩
      by_cases h : chi c w = 0
      · simp [h]
      · have h1 : w ∈ recC (-A) A 0 L := inner_sub (mem_inner_of_core hF (chi_core hF h))
        have h2 : w ∉ D.P := fun h2 => by
          by_cases h3 : 0 ≤ dep c w
          · exact hw (by simp only [pt, Finset.mem_union]; exact Or.inl (Or.inl (mem_P1.2 ⟨h2, h3⟩)))
          · exact h (chi_P0 (mem_P0.2 ⟨h2, not_le.1 h3⟩) (by simp; norm_num))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_mem w).1]
        have := (hM w h1 h2).trans (le_max_left M 0)
        calc _ ≤ 1 * max M 0 := mul_le_mul (chi_mem w).2 this (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    have c2 : Bd S fun w => ∑ p ∈ P1 c, (1 - chi c w) • polU p w := by
      refine Bd.sum _ fun p hp => bd_polU S p (fun w => ?_) fun w hw => ?_
      · rw [abs_of_nonneg (by linarith [(chi_mem (c := c) w).2])]; linarith [(chi_mem (c := c) w).1]
      · rw [chi_P1 hp (by linarith), sub_self]
    have c3 : Bd S fun w => ∑ p ∈ P0 c, (-chi c w) • polU p w := by
      refine Bd.sum _ fun p hp => bd_polU S p (fun w => ?_) fun w hw => ?_
      · rw [abs_neg, abs_of_nonneg (chi_mem w).1]; exact (chi_mem w).2
      · rw [chi_P0 hp (by linarith), neg_zero]
    refine ((c1.add c2).add c3).congr fun w _ => ?_
    have e : ∑ p ∈ D.P, polU p w = ∑ p ∈ P1 c, polU p w + ∑ p ∈ P0 c, polU p w :=
      (Finset.sum_filter_add_sum_filter_not D.P (fun p => 0 ≤ dep c p) _).symm
    rw [e, ← Finset.smul_sum, ← Finset.smul_sum]
    module
  -- the hexagons
  have b2 : Bd S fun w => (1 - chi c w) • FF c w + ∑ t ∈ US c, polU (ct c t) w := by
    have c1 : Bd S fun w => ∑ t ∈ ZZ c, (1 - chi c w) • (hx c t).indicator (fun w => U.Flat.Ef (U.Flat.rot (an c t)) (ct c t) w +
        polU (ct c t) w) w := by
      refine Bd.sum _ fun t ht => ?_
      obtain ⟨M, hM0, hM⟩ := Ef_pole' (an c t) (ct c t)
      refine ⟨M, fun w hw => ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(chi_mem (c := c) w).2])]
      by_cases h : w ∈ hx c t
      · rw [indicator_of_mem h]
        by_cases hne : w = ct c t
        · by_cases hu : t ∈ US c
          · exact absurd (by simp only [pt, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨t, hu, hne.symm⟩)) hw
          · rw [(chi_ct hF ht (by rw [hne]; simp; norm_num)).2 hu]; simpa using hM0
        · have := hM w h hne
          calc _ ≤ 1 * M := mul_le_mul (by linarith [(chi_mem (c := c) w).1]) this (norm_nonneg _) zero_le_one
            _ = M := one_mul _
      · rw [indicator_of_notMem h]; simpa using hM0
    have c2 : Bd S fun w => ∑ t ∈ US c, (1 - (1 - chi c w) * (hx c t).indicator (fun _ => (1 : ℝ)) w) • polU (ct c t) w := by
      refine Bd.sum _ fun t ht => bd_polU S _ (fun w => ?_) fun w hw => ?_
      · have h1 := chi_mem (c := c) w
        by_cases h : w ∈ hx c t
        · rw [indicator_of_mem h, abs_le]; constructor <;> linarith
        · rw [indicator_of_notMem h]; simp
      · rw [(chi_ct hF (US_sub ht) (by linarith)).1 ht, indicator_of_mem (norm_ct_lt hw)]; norm_num
    have c3 : Bd S fun w => ∑ t ∈ ZZ c \ US c, (-((1 - chi c w) * (hx c t).indicator (fun _ => (1 : ℝ)) w)) •
        polU (ct c t) w := by
      refine Bd.sum _ fun t ht => bd_polU S _ (fun w => ?_) fun w hw => ?_
      · have h1 := chi_mem (c := c) w
        by_cases h : w ∈ hx c t
        · rw [indicator_of_mem h, abs_le]; constructor <;> linarith
        · rw [indicator_of_notMem h]; simp
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
        rw [(chi_ct hF h1 (by linarith)).2 h2]; simp
    refine ((c1.add c2).add c3).congr fun w _ => ?_
    have e1 : ∑ t ∈ ZZ c, (1 - chi c w) • (hx c t).indicator (fun w => U.Flat.Ef (U.Flat.rot (an c t)) (ct c t) w +
        polU (ct c t) w) w = (1 - chi c w) • FF c w +
        ∑ t ∈ ZZ c, ((1 - chi c w) * (hx c t).indicator (fun _ => (1 : ℝ)) w) • polU (ct c t) w := by
      rw [FF, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : w ∈ hx c t
      · rw [Fx, hexE, indicator_of_mem h, indicator_of_mem (show w ∈ hexCell (an c t) (ct c t) from h),
          indicator_of_mem h, smul_add, mul_one]
      · rw [Fx, hexE, indicator_of_notMem h, indicator_of_notMem (show w ∉ hexCell (an c t) (ct c t) from h),
          indicator_of_notMem h]; simp
    rw [e1, ← Finset.sum_sdiff US_sub]
    simp only [sub_smul, neg_smul, one_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel
  have b3 : Bd S fun w => ∑ q ∈ Q, (epol (1 / 20) q w + polU q w) :=
    Bd.sum _ fun q _ => bd_epol (by norm_num) S q
  refine ((b1.add b2).add b3).congr fun w _ => ?_
  have e : ∑ p ∈ pt c Q, polU p w = ∑ p ∈ P1 c, polU p w + ∑ t ∈ US c, polU (ct c t) w + ∑ q ∈ Q, polU q w := by
    unfold pt
    rw [Finset.sum_union (pt_disj2 hF hQ), Finset.sum_union (pt_disj1 hF), Finset.sum_image (ct_injOn hF)]
  rw [E1, e, Finset.sum_add_distrib]
  abel

end Paper3.SqrtLimit.X.GlueAux
