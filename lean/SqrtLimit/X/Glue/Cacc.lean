import SqrtLimit.X.Glue.Exact

/-!
# Node X7, part 14: the field is close to the lattice field (Caccioppoli)

`cacc`: next to a point of the zone and off the balls, `∫ |E − ∇H|² ≤ 2 ∫ |E − ∇z|² + C ∫ (z − H)²`.
So `Piece.Close.field` is not used. (Its integral can be void: if a point of the piece lies exactly on the circle
`|p − w₀| = 2R`, with no lattice point next to it, the integrand is not integrable and the Bochner integral is `0`.)
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open Real hiding lattice
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open SphericalLogEnergy SphericalLogEnergy.Triangular
open U.Flat (rot rot_ne)

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## The lattice potential off the balls -/

theorem coord_not_mem {α : ℝ} {o w : ℂ} (h : ∀ l ∈ Lat α o, w ≠ l) : Complex.exp (-(α * Complex.I)) * (w - o) ∉ lattice := by
  intro h'
  refine h (o + Complex.exp (α * Complex.I) * (Complex.exp (-(α * Complex.I)) * (w - o)))
    ⟨_, by rwa [CutsAux.triLattice_eq], rfl⟩ ?_
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring

theorem theta_contDiffAt {z : ℂ} (hz : z ∉ lattice) : ContDiffAt ℝ 1 thetaPotential z := by
  have h1 := (thetaPotential_harmonicPart (z := z) fun h => hz ((thetaRatio_zero_iff z).1 h)).1
  have h2 : ContDiffAt ℝ 1 (fun w : ℂ => π * w.im ^ 2) z :=
    contDiffAt_const.mul ((Complex.imCLM.contDiff.contDiffAt).pow 2)
  have h3 := (h1.of_le (by norm_num)).add h2
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)

theorem latZ_contDiffAt {α : ℝ} {o w : ℂ} (h : ∀ l ∈ Lat α o, w ≠ l) : ContDiffAt ℝ 1 (latZ α o) w := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℂ => Complex.exp (-(α * Complex.I)) * (w - o)) w := by
    have : ContDiff ℝ 1 fun w : ℂ => Complex.exp (-(α * Complex.I)) * (w - o) := by fun_prop
    exact this.contDiffAt
  exact ((theta_contDiffAt (coord_not_mem h)).comp w h1).sub contDiffAt_const

/-- A global Lipschitz function that agrees with the lattice potential on a compact set off the balls. -/
theorem exists_latZ_ext (α : ℝ) (o : ℂ) {X : Set ℂ} (hX : IsCompact X) (h : ∀ w ∈ X, ∀ l ∈ Lat α o, w ≠ l) :
    ∃ (G : ℂ → ℝ) (K : ℝ≥0), LipschitzWith K G ∧ ∀ w ∈ X, G w = latZ α o w := by
  have h1 : LocallyLipschitzOn X (latZ α o) := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (latZ_contDiffAt (h w hw)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := h1.exists_lipschitzOnWith_of_compact hX
  obtain ⟨G, hG, hG'⟩ := hK.extend_real
  exact ⟨G, K, hG, fun w hw => (hG' hw).symm⟩

theorem latE_grad {α : ℝ} {o w : ℂ} (h : ∀ l ∈ Lat α o, w ≠ l) : gradient (latZ α o) w = latE α o w := by
  obtain ⟨l, hl, hw⟩ := exists_hexCell α o w
  exact (hasGradientAt_latZ hl (h l hl) ((hexCell_norm hw).trans_lt (by linarith [spacing_ge]))).gradient

theorem exists_latZ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (o w : ℂ), (∀ l ∈ Lat α o, 1 / 10 ≤ ‖w - l‖) → |latZ α o w| ≤ C := by
  set X : Set ℂ := closedBall 0 0.86 \ ball 0 (1 / 10) with hX
  have hXc : IsCompact X := (isCompact_closedBall _ _).diff isOpen_ball
  have hs := spacing_ge
  have hXl : ∀ y ∈ X, y ∉ lattice := fun y hy => by
    have h1 := mem_closedBall_zero_iff.1 hy.1
    have h2 := hy.2
    rw [mem_ball_zero_iff, not_lt] at h2
    exact not_mem_lattice (norm_pos_iff.1 (by linarith)) (by linarith)
  obtain ⟨M, hM⟩ := hXc.exists_bound_of_continuousOn (f := thetaPotential) fun y hy =>
    (theta_contDiffAt (hXl y hy)).continuousAt.continuousWithinAt
  refine ⟨max M 0 + |Sector.vertexValue|, by positivity, fun α o w h => ?_⟩
  obtain ⟨l, hl, hw⟩ := exists_hexCell α o w
  have h1 := h l hl
  have h2 := hexCell_norm hw
  rw [latZ_eq hl (fun h' => by rw [h', sub_self, norm_zero] at h1; norm_num at h1) (by linarith)]
  refine (abs_sub _ _).trans (add_le_add_left ((hM _ ⟨?_, ?_⟩).trans (le_max_left _ _)) _)
  · rwa [mem_closedBall_zero_iff, norm_coord]
  · rwa [mem_ball_zero_iff, not_lt, norm_coord]

/-! ## The neighbourhood of a point of the zone -/

section Near

variable {t : Bool × ℂ}

/-- Lattice points near `t` have partners. -/
theorem zone_partner (hF : Fine c) (ht : t ∈ ZZ c) {l : ℂ} (hl : l ∈ Lat (an c t) (ot c t)) (h : ‖l - t.2‖ ≤ 5) :
    ∃ p ∈ D.P, ‖p - l‖ ≤ η ∧ lamW c t.1 (iw c t.2) p = l := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 l t.2)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false l t.2)
  exact exists_partner hF hl (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)

theorem zone_window (hF : Fine c) (ht : t ∈ ZZ c) {w : ℂ} (h : ‖w - t.2‖ ≤ 5) :
    ‖w - cen c t.1 (iw c t.2)‖ < 2 * R := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false w t.2)
  exact mem_window hF (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)

theorem zone_inner (hF : Fine c) (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - t.2‖ ≤ 4) : w ∈ inner A L := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  have h5 := (mem_ZZ.1 ht).2.1
  have hY := hF.hY
  refine mem_inner hF (fun s => ?_) fun e => ?_
  · have a1 := abs_le.1 (abs_uu_sub (c := c) s w t.2)
    by_cases hs : s = t.1
    · subst hs; linarith
    · have := uu_other hF hs t.2; linarith
  · have a1 := abs_le.1 (abs_vv_sub (c := c) e w t.2)
    linarith [h5 e]

/-- Off the points by `0.102` one is off the lattice points by `1/10`. -/
theorem zone_off (hF : Fine c) (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - t.2‖ ≤ 4) (ho : ∀ p ∈ D.P, 0.102 ≤ ‖w - p‖) :
    ∀ l ∈ Lat (an c t) (ot c t), 1 / 10 < ‖w - l‖ := by
  intro l hl
  by_contra h'
  push Not at h'
  have hη := hF.hη
  obtain ⟨p, hp, h6, -⟩ := zone_partner hF ht hl (by
    rw [show l - t.2 = (w - t.2) - (w - l) by ring]; exact (norm_sub_le _ _).trans (by linarith))
  have h7 := ho p hp
  have h8 : ‖w - p‖ ≤ ‖w - l‖ + ‖p - l‖ := by
    rw [show w - p = (w - l) - (p - l) by ring]; exact norm_sub_le _ _
  linarith

open Classical in
/-- The lattice points within distance about `3` of `t`. -/
def nearLat (c : Cut D κ T m Y R η βl βr) (t : Bool × ℂ) : Finset ℂ :=
  (D.P.filter fun p => ‖p - t.2‖ ≤ 3).image fun p => lamW c t.1 (iw c t.2) p

theorem nearLat_mem (hF : Fine c) (ht : t ∈ ZZ c) {l : ℂ} (hl : l ∈ nearLat c t) :
    l ∈ Lat (an c t) (ot c t) ∧ ∃ p ∈ D.P, ‖p - l‖ ≤ η := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 p t.2)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false p t.2)
  exact ⟨lamW_mem hF hp1 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith), p, hp1, norm_lamW hF _ _ _⟩

/-- Near `t` the hexagons of `nearLat` cover simply. -/
theorem nearLat_cover (hF : Fine c) (ht : t ∈ ZZ c) : ∀ᵐ w : ℂ, ‖w - t.2‖ ≤ 2 →
    ∑ l ∈ nearLat c t, hexE (an c t) l w = Et c t w ∧
      ∑ l ∈ nearLat c t, (hexCell (an c t) l).indicator (fun _ => 2 * π) w = 2 * π := by
  classical
  have h1 : ∀ᵐ w : ℂ, ∀ l ∈ nearLat c t, w ≠ l := (Finset.eventually_all _).2 fun l _ => Measure.ae_ne volume l
  have h2 : ∀ᵐ w : ℂ, ∀ l ∈ nearLat c t, ∀ l' ∈ nearLat c t, l ≠ l' → w ∉ hexCell (an c t) l ∩ hexCell (an c t) l' :=
    (Finset.eventually_all _).2 fun l hl => (Finset.eventually_all _).2 fun l' hl' => by
      by_cases h : l = l'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (measure_eq_zero_iff_ae_notMem.1 (hexCell_null (nearLat_mem hF ht hl).1 (nearLat_mem hF ht hl').1 h)).mono
          fun w hw _ => hw
  filter_upwards [h1, h2] with w h1 h2 hw
  have hη := hF.hη
  obtain ⟨l, hl, hwl⟩ := exists_hexCell (an c t) (ot c t) w
  have h3 := hexCell_norm hwl
  obtain ⟨p, hp, h4, h5⟩ := zone_partner hF ht hl (by
    rw [show l - t.2 = (w - t.2) - (w - l) by ring]; exact (norm_sub_le _ _).trans (by linarith))
  have hln : l ∈ nearLat c t := by
    refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, h5⟩
    rw [show p - t.2 = (p - l) - (w - l) + (w - t.2) by ring]
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  have ho : ∀ l' ∈ nearLat c t, l' ≠ l → w ∉ hexCell (an c t) l' := fun l' hl' hne hw' => h2 l' hl' l hln hne ⟨hw', hwl⟩
  constructor
  · have e : ∀ l' ∈ nearLat c t, l' ≠ l → hexE (an c t) l' w = 0 := fun l' hl' hne => indicator_of_notMem (ho l' hl' hne) _
    rw [Finset.sum_eq_single_of_mem l hln e, hexE, indicator_of_mem hwl, Et, latE_eq_of_mem hl (h1 l hln) hwl]
  · rw [Finset.sum_eq_single_of_mem l hln fun l' hl' hne => indicator_of_notMem (ho l' hl' hne) _, indicator_of_mem hwl]

end Near

/-! ## Integrability -/

/-- `E − ∇z` is bounded on the rectangle. -/
theorem e2_bound (D : Piece C₀ δ A L) : ∃ M : ℝ, ∀ᵐ w : ℂ, w ∈ recC (-A) A 0 L → ‖D.E w - gp D w‖ ≤ M := by
  obtain ⟨M, hM⟩ := D.field_bound
  obtain ⟨K, hK⟩ := Zh_lipschitz D
  obtain ⟨M', hM'⟩ := Bd.sum (S := univ) D.P fun q _ => bd_epol (a := 1 / 10) (by norm_num) univ q
  have h5 := gradient_zz (P := D.P) (r := fun _ => 1 / 10) hK fun _ _ => by norm_num
  have h0 : ∀ᵐ w : ℂ, w ∉ D.P := ae_notMem_finset D.P
  refine ⟨M + (K + M'), ?_⟩
  filter_upwards [h5, h0] with w h5 h0 hw
  have e : D.E w - gp D w = (D.E w + ∑ p ∈ D.P, polU p w) - (gradient (Zh D) w + ∑ p ∈ D.P, (epol (1 / 10) p w + polU p w)) := by
    rw [gp, logPot_eq, h5, gz, Finset.sum_add_distrib]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hM w hw h0) ((norm_add_le _ _).trans
    (add_le_add (X.norm_gradient_le hK w) (hM' w (mem_univ _)))))

theorem measurable_gp : Measurable (gp D) := measurable_gradient _
theorem measurable_e2 : Measurable (e2 D) := (D.measurable_E.sub measurable_gp).norm.pow_const 2

theorem e2_integrableOn {X : Set ℂ} (hX : X ⊆ recC (-A) A 0 L) (hXm : MeasurableSet X) : IntegrableOn (e2 D) X := by
  obtain ⟨M, hM⟩ := e2_bound D
  refine Measure.integrableOn_of_bounded (M := M ^ 2)
    ((isBounded_recC _ _ _ _).subset hX).measure_lt_top.ne measurable_e2.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hXm, ae_restrict_of_ae hM] with w hw h
  rw [e2, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (hX hw)) 2

theorem sq_log_le {r : ℝ} (hr : 0 < r) : (log r) ^ 2 ≤ 16 * (r + r⁻¹) := by
  have h1 := abs_log_le (Real.sqrt_pos.2 hr)
  rw [Real.log_sqrt hr.le, abs_div, abs_two] at h1
  have h2 := Real.sq_sqrt hr.le
  have h3 : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, h2]
  have h4 : (log r) ^ 2 = |log r| ^ 2 := (sq_abs _).symm
  have h5 : |log r| ≤ 2 * (√r + (√r)⁻¹) := by linarith
  have h6 : |log r| ^ 2 ≤ (2 * (√r + (√r)⁻¹)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [h4]
  nlinarith [sq_nonneg (√r - (√r)⁻¹)]

theorem measurable_zp : Measurable (zp D) := by
  obtain ⟨M, hM⟩ := D.lipschitz_Z
  unfold zp logPot
  exact hM.continuous.measurable.sub (Finset.measurable_sum _ fun p _ => (measurable_id.sub_const p).norm.log)

/-- `z²` is integrable. -/
theorem zp_sq_integrable {X : Set ℂ} (hX : Bornology.IsBounded X) : IntegrableOn (fun w => zp D w ^ 2) X := by
  obtain ⟨M, hM⟩ := D.lipschitz_Z
  have hc {f : ℂ → ℝ} (h : Continuous f) : IntegrableOn f X :=
    (h.locallyIntegrable.integrableOn_isCompact hX.isCompact_closure).mono_set subset_closure
  have hb : IntegrableOn (fun w => 2 * D.Z w ^ 2 + 2 * (D.P.card * ∑ p ∈ D.P, 16 * (‖w - p‖ + ‖w - p‖⁻¹))) X := by
    refine ((hc (hM.continuous.pow 2)).const_mul 2).add (((integrable_finsetSum _ fun p _ => ?_).const_mul _).const_mul _)
    exact ((hc (by fun_prop)).add (integrableOn_inv hX p)).const_mul _
  refine hb.mono' (measurable_zp.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), zp, logPot]
  have h1 : (∑ p ∈ D.P, log ‖w - p‖) ^ 2 ≤ D.P.card * ∑ p ∈ D.P, (log ‖w - p‖) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ p ∈ D.P, (log ‖w - p‖) ^ 2 ≤ ∑ p ∈ D.P, 16 * (‖w - p‖ + ‖w - p‖⁻¹) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : ‖w - p‖ = 0
    · simp [h]
    · exact sq_log_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have h3 : (D.P.card : ℝ) * ∑ p ∈ D.P, (log ‖w - p‖) ^ 2 ≤ D.P.card * ∑ p ∈ D.P, 16 * (‖w - p‖ + ‖w - p‖⁻¹) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (D.Z w + ∑ p ∈ D.P, log ‖w - p‖)]

theorem measurable_latZ (α : ℝ) (o : ℂ) : Measurable (latZ α o) := by
  unfold latZ
  have h1 : Measurable thetaPotential := by
    unfold thetaPotential
    exact ((thetaRatio_differentiable.continuous.measurable.norm).log.neg).add (by fun_prop)
  exact (h1.comp (by fun_prop)).sub_const _

theorem measurable_latE (α : ℝ) (o : ℂ) : Measurable (latE α o) := by
  unfold latE
  exact ((measurable_gradient thetaPotential).comp (by fun_prop)).const_mul _

/-- The part of the window where `Close.pot` speaks. -/
theorem pot_small (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {X : Set ℂ} (hXm : MeasurableSet X)
    (hX : ∀ w ∈ X, ‖w - t.2‖ ≤ 4 ∧ ∀ p ∈ D.P, 0.102 ≤ ‖w - p‖) :
    IntegrableOn (fun w => (zp D w - Zt c t w) ^ 2) X ∧ ∫ w in X, (zp D w - Zt c t w) ^ 2 ≤ η := by
  have h := (closeW t.1 (iw c t.2)).pot
  set W : Set ℂ := ball (cen c t.1 (iw c t.2)) (2 * R) \ ⋃ l ∈ Lat (al c t.1 (iw c t.2)) (oo c t.1 (iw c t.2)), ball l (1 / 10)
  have hWm : MeasurableSet W := CutsAux.measurableSet_offBalls _ _ _ _
  have hsub : X ⊆ W := fun w hw => by
    obtain ⟨h1, h2⟩ := hX w hw
    refine ⟨by rw [mem_ball, dist_eq_norm]; exact zone_window hF ht (h1.trans (by norm_num)), fun h3 => ?_⟩
    obtain ⟨l, hl, h4⟩ := mem_iUnion₂.1 h3
    rw [mem_ball, dist_eq_norm] at h4
    linarith [zone_off hF ht h1 h2 l hl]
  have hint : IntegrableOn (fun w => (zp D w - Zt c t w) ^ 2) W := by
    obtain ⟨C, hC0, hC⟩ := exists_latZ_bound
    have hWb : Bornology.IsBounded W := isBounded_ball.subset sdiff_subset
    refine Integrable.mono' (((zp_sq_integrable (D := D) hWb).const_mul 2).add
      (integrableOn_const (C := 2 * C ^ 2) hWb.measure_lt_top.ne))
      ((measurable_zp.sub (measurable_latZ _ _)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hWm] with w hw
    have h1 : |Zt c t w| ≤ C := hC _ _ _ fun l hl => by
      have := hw.2
      by_contra h'
      push Not at h'
      exact this (mem_iUnion₂.2 ⟨l, hl, by rwa [mem_ball, dist_eq_norm]⟩)
    have h2 : (Zt c t w) ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (zp D w + Zt c t w)]
  refine ⟨hint.mono_set hsub, le_trans ?_ h⟩
  exact setIntegral_mono_set hint (Eventually.of_forall fun w => sq_nonneg _) (Eventually.of_forall hsub)

/-! ## Caccioppoli -/

/-- `1` at distance `≤ 0.105`, `0` at distance `≥ 0.12`. -/
def tnt (p w : ℂ) : ℝ := max 0 (min 1 (8 - ‖w - p‖ / 0.015))
def tnts (P : Finset ℂ) (w : ℂ) : ℝ := P.fold max 0 fun p => tnt p w

theorem lip_norm_sub (p : ℂ) : LipschitzWith 1 fun w : ℂ => ‖w - p‖ :=
  LipschitzWith.of_dist_le_mul fun w w' => by
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    have := abs_norm_sub_norm_le (w - p) (w' - p)
    rwa [sub_sub_sub_cancel_right] at this

theorem lip_tnt (p : ℂ) : LipschitzWith 67 (tnt p) := by
  refine lip_step (LipschitzWith.of_dist_le_mul fun w w' => ?_)
  have h := (lip_norm_sub p).dist_le_mul w w'
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  rw [Real.dist_eq, show 8 - ‖w - p‖ / 0.015 - (8 - ‖w' - p‖ / 0.015) = -((‖w - p‖ - ‖w' - p‖) / 0.015) by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 0.015), div_le_iff₀ (by norm_num)]
  have h3 : ((67 : ℝ≥0) : ℝ) = 67 := by norm_num
  rw [h3]; nlinarith [dist_nonneg (x := w) (y := w')]

theorem lip_tnts (P : Finset ℂ) : LipschitzWith 67 (tnts P) := by
  classical
  unfold tnts
  induction P using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : ℝ)).weaken (zero_le (a := (67 : ℝ≥0)))
  | insert p T hp ih =>
    simp only [Finset.fold_insert hp]
    simpa only [max_self] using (lip_tnt p).max ih

theorem tnts_mem (P : Finset ℂ) (w : ℂ) : 0 ≤ tnts P w ∧ tnts P w ≤ 1 :=
  ⟨Finset.le_fold_max 0 |>.2 (Or.inl le_rfl), Finset.fold_max_le 1 |>.2 ⟨zero_le_one, fun p _ =>
    max_le zero_le_one (min_le_left _ _)⟩⟩

theorem tnts_one {P : Finset ℂ} {p w : ℂ} (hp : p ∈ P) (h : ‖w - p‖ ≤ 0.105) : tnts P w = 1 := by
  refine le_antisymm (tnts_mem P w).2 ((Finset.le_fold_max 1).2 (Or.inr ⟨p, hp, ?_⟩))
  unfold tnt
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_sub_comm, div_le_iff₀ (by norm_num)]; linarith

theorem tnts_zero {P : Finset ℂ} {w : ℂ} (h : ∀ p ∈ P, 0.12 ≤ ‖w - p‖) : tnts P w = 0 := by
  refine le_antisymm ((Finset.fold_max_le 0).2 ⟨le_rfl, fun p hp => ?_⟩) (tnts_mem P w).1
  refine max_le le_rfl ((min_le_right _ _).trans ?_)
  rw [sub_nonpos, le_div_iff₀ (by norm_num)]; linarith [h p hp]

/-- The cut-off of the Caccioppoli inequality. -/
def cc (D : Piece C₀ δ A L) (q w : ℂ) : ℝ := min (max 0 (min 1 (2 - ‖w - q‖))) (1 - tnts D.P w)

theorem lip_cc (q : ℂ) : LipschitzWith 67 (cc D q) := by
  have h1 : LipschitzWith 1 fun w : ℂ => 2 - ‖w - q‖ := by
    simpa using (LipschitzWith.const (2 : ℝ)).sub (lip_norm_sub q)
  have h2 : LipschitzWith 67 fun w : ℂ => max 0 (min 1 (2 - ‖w - q‖)) := (lip_step h1).weaken (by norm_num)
  have h3 : LipschitzWith 67 fun w => 1 - tnts D.P w := by
    simpa using (LipschitzWith.const (1 : ℝ)).sub (lip_tnts D.P)
  have h4 := h2.min h3
  simp only [max_self] at h4
  exact h4

theorem cc_mem (q w : ℂ) : 0 ≤ cc D q w ∧ cc D q w ≤ 1 := by
  have := tnts_mem D.P w
  exact ⟨le_min (le_max_left _ _) (by linarith), (min_le_right _ _).trans (by linarith)⟩

theorem cc_one {q w : ℂ} (h1 : ‖w - q‖ ≤ 1) (h2 : Off D w) : cc D q w = 1 := by
  unfold cc
  rw [tnts_zero fun p hp => (h2 p hp).le, min_eq_left (show (1 : ℝ) ≤ 2 - ‖w - q‖ by linarith), max_eq_right zero_le_one,
    sub_zero, min_self]

theorem cc_supp {q w : ℂ} (h : cc D q w ≠ 0) : ‖w - q‖ < 2 ∧ ∀ p ∈ D.P, 0.105 < ‖w - p‖ := by
  constructor
  · by_contra h'
    push Not at h'
    apply h
    unfold cc
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    exact min_eq_left (by linarith [(tnts_mem D.P w).2])
  · intro p hp
    by_contra h'
    push Not at h'
    apply h
    unfold cc
    rw [tnts_one hp h', sub_self]
    exact min_eq_right (le_max_left _ _)

theorem lb_cc (q : ℂ) : Lb (cc D q) := lb_of (lip_cc q) (M := 1) fun w => by
  rw [abs_of_nonneg (cc_mem q w).1]; exact (cc_mem q w).2

theorem cc_zero_off (q : ℂ) {w : ℂ} (h : 2 ≤ ‖w - q‖) : cc D q w = 0 := by
  by_contra h'; linarith [(cc_supp h').1]

/-- **Caccioppoli.** -/
theorem cacc (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) :
    IntegrableOn (fun w => ‖D.E w - Et c t w‖ ^ 2) {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} ∧
    ∫ w in {w | ‖w - t.2‖ ≤ 1 ∧ Off D w}, ‖D.E w - Et c t w‖ ^ 2 ≤ 2 * (∫ w in closedBall t.2 2, e2 D w) + 4 * 10 ^ 4 * η := by
  classical
  set q := t.2 with hq
  set ψ := cc D q with hψ
  set Bq := closedBall q 2 with hBq
  have hBqm : MeasurableSet Bq := measurableSet_closedBall
  have hBqi : Bq ⊆ inner A L := fun w hw => zone_inner hF ht (by
    rw [mem_closedBall, dist_eq_norm] at hw; linarith)
  have hgcc : ∀ w, ‖gradient ψ w‖ ≤ 67 := fun w => by simpa using X.norm_gradient_le (lip_cc (D := D) q) w
  -- the compact set off the balls
  set X : Set ℂ := Bq ∩ {w | ∀ p ∈ D.P, 0.105 ≤ ‖w - p‖} with hX
  have hXcl : IsClosed {w : ℂ | ∀ p ∈ D.P, 0.105 ≤ ‖w - p‖} := by
    have : {w : ℂ | ∀ p ∈ D.P, 0.105 ≤ ‖w - p‖} = ⋂ p ∈ D.P, {w | 0.105 ≤ ‖w - p‖} := by ext w; simp
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_le continuous_const (by fun_prop)
  have hXc : IsCompact X := (isCompact_closedBall _ _).inter_right hXcl
  have hXoff : ∀ w ∈ X, ∀ l ∈ Lat (an c t) (ot c t), 1 / 10 < ‖w - l‖ := fun w hw =>
    zone_off hF ht (by have := hw.1; rw [mem_closedBall, dist_eq_norm] at this; linarith) fun p hp => by
      have := hw.2 p hp; linarith
  have hne : ∀ w ∈ X, ∀ l ∈ Lat (an c t) (ot c t), w ≠ l := fun w hw l hl h => by
    have := hXoff w hw l hl
    rw [h, sub_self, norm_zero] at this; norm_num at this
  obtain ⟨G, K, hG, hGX⟩ := exists_latZ_ext (an c t) (ot c t) hXc hne
  obtain ⟨K', hK'⟩ := Zh_lipschitz D
  set g : ℂ → ℝ := fun w => Zh D w - G w with hg
  have hgL : LipschitzWith (K' + K) g := hK'.sub hG
  have hsuppX : ∀ w, ψ w ≠ 0 → w ∈ X := fun w hw => by
    obtain ⟨h1, h2⟩ := cc_supp hw
    exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact h1.le, fun p hp => (h2 p hp).le⟩
  obtain ⟨Mg, hMg⟩ := hXc.exists_bound_of_continuousOn hgL.continuous.continuousOn
  -- the test function
  have hψL := lb_cc (D := D) q
  have hψg : Lb fun w => ψ w * g w := lb_mul_of hψL hgL (M := Mg) fun w hw => hMg w (hsuppX w hw)
  set φ : ℂ → ℝ := fun w => ψ w * (ψ w * g w) with hφ
  have hφL : Lb φ := hψL.mul hψg
  have hφP : ∀ p ∈ D.P, φ p = 0 := fun p hp => by
    have : ψ p = 0 := by
      by_contra h; have := (cc_supp h).2 p hp; rw [sub_self, norm_zero] at this; norm_num at this
    simp [hφ, this]
  have hone : Lb fun _ : ℂ => (1 : ℝ) := Lb.const 1
  have hgone : ∀ w : ℂ, gradient (fun _ : ℂ => (1 : ℝ)) w = 0 := fun w =>
    gradient_eq_zero_of (c := 1) (Eventually.of_forall fun _ => rfl)
  -- the identity of the piece
  have hφs : ∀ w, φ w ≠ 0 → w ∈ Bq := fun w hw => by
    have : ψ w ≠ 0 := fun h => hw (by simp [hφ, h])
    exact (hsuppX w this).1
  obtain ⟨-, i2, W1⟩ := piece_wk D hφL fun w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hBqi (hφs w hw)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have iφ : Integrable φ := integrable_of_off isBounded_closedBall hφL.measurable (fun w hw => by
    by_contra h; exact hw (hφs w h)) (M := hφL.choose) fun w _ => hφL.choose_spec.2 w
  have I1 : ∫ w, ⟪D.E w, gradient φ w⟫_ℝ = -(2 * π * ∫ w, φ w) := by
    have h1 := W1 _ hone
    simp only [hgone, inner_zero_right, integral_zero, mul_one] at h1
    rw [Finset.sum_eq_zero fun p hp => by rw [hφP p hp, mul_zero], integral_add (iφ.const_mul _) i2,
      integral_const_mul] at h1
    linarith
  -- the identity of the lattice
  have hgφ0 : ∀ w, 2 < ‖w - q‖ → gradient φ w = 0 := fun w hw => by
    refine gradient_eq_zero_of (c := 0) ?_
    filter_upwards [(by fun_prop : Continuous fun v : ℂ => ‖v - q‖).continuousAt.eventually (lt_mem_nhds hw)] with v hv
    simp only [hφ, hψ, cc_zero_off q hv.le, zero_mul]
  have hcov := nearLat_cover hF ht
  have e1 : ∀ᵐ w : ℂ, ⟪Et c t w, gradient φ w⟫_ℝ = ∑ l ∈ nearLat c t, ⟪hexE (an c t) l w, gradient φ w⟫_ℝ := by
    filter_upwards [hcov] with w hw
    rw [← sum_inner]
    by_cases h : ‖w - t.2‖ ≤ 2
    · rw [(hw h).1]
    · rw [hgφ0 w (not_le.1 h), inner_zero_right, inner_zero_right]
  have j1 (l : ℂ) : Integrable fun w => ⟪hexE (an c t) l w, gradient φ w⟫_ℝ := hφL.integrable_inner (hexE_integrable _ _)
  have iEt : Integrable fun w => ⟪Et c t w, gradient φ w⟫_ℝ :=
    (integrable_finsetSum _ fun l _ => j1 l).congr (e1.mono fun w hw => hw.symm)
  have I2 : ∫ w, ⟪Et c t w, gradient φ w⟫_ℝ = -(2 * π * ∫ w, φ w) := by
    rw [integral_congr_ae e1, integral_finsetSum _ fun l _ => j1 l]
    have h1 : ∀ l ∈ nearLat c t, ∫ w, ⟪hexE (an c t) l w, gradient φ w⟫_ℝ =
        -∫ w, (hexCell (an c t) l).indicator (fun _ => 2 * π) w * φ w := by
      intro l hl
      rw [hex_wk (an c t) l φ hφL, Finset.sum_singleton]
      obtain ⟨-, p, hp, hpl⟩ := nearLat_mem hF ht hl
      have : ψ l = 0 := by
        by_contra h
        have := (cc_supp h).2 p hp
        rw [norm_sub_rev] at this
        linarith [hF.hη]
      simp only [hφ, this]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ← integral_finsetSum _ fun l _ =>
      hφL.integrable_mul (hexInd_integrable _ _ _), ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcov] with w hw
    rw [← Finset.sum_mul]
    by_cases h : ‖w - t.2‖ ≤ 2
    · rw [(hw h).2]
    · have : φ w = 0 := by simp only [hφ, hψ, cc_zero_off q (not_le.1 h).le, zero_mul]
      rw [this]; simp
  -- the gradient of the test function
  set a : ℂ → ℂ := fun w => D.E w - Et c t w with ha
  have hgrad : ∀ᵐ w : ℂ, gradient φ w = (ψ w * ψ w) • (gp D w - Et c t w) + (2 * ψ w * (zp D w - Zt c t w)) • gradient ψ w := by
    have h1 : ∀ᵐ w : ℂ, DifferentiableAt ℝ g w := hgL.ae_differentiableAt
    have h2 : ∀ᵐ w : ℂ, DifferentiableAt ℝ (Zh D) w := hK'.ae_differentiableAt
    have h3 : ∀ᵐ w : ℂ, DifferentiableAt ℝ G w := hG.ae_differentiableAt
    filter_upwards [h1, h2, h3, hψL.ae_diff, hψg.ae_diff, ae_gen hF ∅] with w h1 h2 h3 h4 h5 hGen
    have e0 : gradient φ w = (ψ w * ψ w) • gradient g w + (2 * ψ w * g w) • gradient ψ w := by
      rw [hφ, gradient_mul' h4 h5, gradient_mul' h4 h1]; module
    by_cases h : ψ w = 0
    · rw [e0, h]; simp
    · obtain ⟨s1, s2⟩ := cc_supp h
      have hfar : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖ := fun p hp => by have := s2 p hp; linarith
      have ho : IsOpen {v : ℂ | ‖v - q‖ < 2 ∧ ∀ p ∈ D.P, 0.105 < ‖v - p‖} := by
        have : {v : ℂ | ‖v - q‖ < 2 ∧ ∀ p ∈ D.P, 0.105 < ‖v - p‖} = {v | ‖v - q‖ < 2} ∩ ⋂ p ∈ D.P, {v | 0.105 < ‖v - p‖} := by
          ext v; simp
        rw [this]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (by fun_prop))
      have hev : G =ᶠ[𝓝 w] latZ (an c t) (ot c t) := by
        filter_upwards [ho.mem_nhds ⟨s1, s2⟩] with v hv
        exact hGX v ⟨by rw [mem_closedBall, dist_eq_norm]; exact hv.1.le, fun p hp => (hv.2 p hp).le⟩
      have e3 : gradient G w = Et c t w := by
        rw [gradient_congr_nhds hev, latE_grad (hne w (hsuppX w h))]; rfl
      have e4 : gradient g w = gp D w - Et c t w := by
        have : gradient g w = gradient (Zh D) w - gradient G w := by
          unfold gradient; rw [hg, fderiv_fun_sub h2 h3, map_sub]
        rw [this, e3, gZh_far hGen hfar]
      have e5 : g w = zp D w - Zt c t w := by
        change Zh D w - G w = _
        rw [Zh_far hfar, hGX w (hsuppX w h)]; rfl
      rw [e0, e4, e5]
  -- integrability of the square
  have hψ0 (w) := cc_mem (D := D) q w
  obtain ⟨Me, hMe⟩ := e2_bound D
  set J : Set ℂ := {w | ψ w ≠ 0} with hJ
  have hJm : MeasurableSet J := hψL.measurable (measurableSet_singleton 0).compl
  have hJB : J ⊆ Bq := fun w hw => (hsuppX w hw).1
  have hfin : volume Bq ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨M1, hM1⟩ := D.field_bound
  have hab : ∃ M, ∀ᵐ w : ℂ, w ∈ J → ‖a w‖ ≤ M := by
    refine ⟨M1 + D.P.card * 10 + CH, Eventually.of_forall fun w hw => ?_⟩
    obtain ⟨s1, s2⟩ := cc_supp hw
    have k1 : ‖D.E w‖ ≤ M1 + D.P.card * 10 := by
      have h1 := hM1 w (inner_sub (hBqi (hJB hw))) fun h => by
        have := s2 w h; rw [sub_self, norm_zero] at this; norm_num at this
      have h2 : ‖∑ p ∈ D.P, polU p w‖ ≤ D.P.card * 10 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 10 fun p hp => ?_).trans (by rw [nsmul_eq_mul]))
        rw [norm_polU, inv_le_comm₀ (by linarith [s2 p hp]) (by norm_num)]; linarith [s2 p hp]
      calc ‖D.E w‖ = ‖(D.E w + ∑ p ∈ D.P, polU p w) - ∑ p ∈ D.P, polU p w‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have k2 : ‖Et c t w‖ ≤ CH := exists_latE_bound.choose_spec.2 _ _ _ fun l hl => (hXoff w (hsuppX w hw) l hl).le
    exact (norm_sub_le _ _).trans (add_le_add k1 k2)
  obtain ⟨Ma, hMa⟩ := hab
  have ham : Measurable a := D.measurable_E.sub (measurable_latE _ _)
  have i3 : IntegrableOn (fun w => ‖a w‖ ^ 2) J := by
    refine Measure.integrableOn_of_bounded (M := Ma ^ 2) (ne_top_of_le_ne_top hfin (measure_mono hJB))
      (ham.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hJm, ae_restrict_of_ae hMa] with w hw h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h hw) 2
  have i4 : Integrable fun w => (ψ w) ^ 2 * ‖a w‖ ^ 2 := by
    refine integrable_off (B := J) (fun w hw => ?_) ?_
    · have : ψ w = 0 := by by_contra h; exact hw h
      simp [this]
    · refine i3.mono' ((hψL.measurable.pow_const 2).mul (ham.norm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hψ0 w).1 (hψ0 w).2)
  -- the pot term
  obtain ⟨i5, I5⟩ := pot_small hF ht hJm fun w hw => by
    obtain ⟨s1, s2⟩ := cc_supp hw
    exact ⟨by linarith, fun p hp => by have := s2 p hp; linarith⟩
  have i6 : Integrable (J.indicator fun w => (zp D w - Zt c t w) ^ 2) := (integrable_indicator_iff hJm).2 i5
  have i7 : Integrable (Bq.indicator (e2 D)) := (integrable_indicator_iff hBqm).2 (e2_integrableOn (hBqi.trans inner_sub) hBqm)
  -- the pointwise inequality
  have hpt : ∀ᵐ w : ℂ, (ψ w) ^ 2 * ‖a w‖ ^ 2 / 2 ≤ ⟪a w, gradient φ w⟫_ℝ + Bq.indicator (e2 D) w +
      2 * 10 ^ 4 * J.indicator (fun w => (zp D w - Zt c t w) ^ 2) w := by
    filter_upwards [hgrad] with w hw
    by_cases h : ψ w = 0
    · rw [hw, h, indicator_of_notMem (show w ∉ J from fun h' => h' h)]
      simp
      exact indicator_nonneg (fun _ _ => e2_nonneg _) _
    · rw [indicator_of_mem (show w ∈ J from h), indicator_of_mem (hJB h), hw]
      have hgc : ‖gradient ψ w‖ ≤ 67 := hgcc w
      set v := D.E w - gp D w with hv
      have e : gp D w - Et c t w = a w - v := by rw [ha, hv]; ring
      rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      have c1 := real_inner_le_norm (a w) v
      have c2 := (abs_le.1 (abs_real_inner_le_norm (a w) (gradient ψ w))).1
      have c3 : e2 D w = ‖v‖ ^ 2 := rfl
      rw [c3]
      set x := ‖a w‖
      set y := ‖v‖
      set z := zp D w - Zt c t w
      set u := ψ w
      have hu := hψ0 w
      have hx : 0 ≤ x := norm_nonneg _
      have hy : 0 ≤ y := norm_nonneg _
      have d1 : u * u * ⟪a w, v⟫_ℝ ≤ u * u * (x * y) := mul_le_mul_of_nonneg_left c1 (mul_self_nonneg _)
      have d2 : |2 * u * z * ⟪a w, gradient ψ w⟫_ℝ| ≤ 2 * u * |z| * (x * 67) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.1] : 0 ≤ 2 * u)]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgc hx))
          (mul_nonneg (by linarith [hu.1]) (abs_nonneg _))
      have d3 := (abs_le.1 d2).1
      have d4 : u ^ 2 * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu.1 hu.2)
      have d5 := sq_abs z
      nlinarith [sq_nonneg (u * x - 2 * (u * y)), sq_nonneg (u * x - 268 * |z|)]
  have I6 : ∫ w, ⟪a w, gradient φ w⟫_ℝ = 0 := by
    have iE : Integrable fun w => ⟪D.E w, gradient φ w⟫_ℝ := i2
    have : ∀ w, ⟪a w, gradient φ w⟫_ℝ = ⟪D.E w, gradient φ w⟫_ℝ - ⟪Et c t w, gradient φ w⟫_ℝ := fun w => by
      rw [← inner_sub_left]
    simp only [this]
    rw [integral_sub iE iEt, I1, I2, sub_self]
  have i8 : Integrable fun w => ⟪a w, gradient φ w⟫_ℝ := by
    refine (Integrable.sub i2 iEt).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, ← inner_sub_left]; rfl
  have hfinal : ∫ w, (ψ w) ^ 2 * ‖a w‖ ^ 2 ≤ 2 * (∫ w in Bq, e2 D w) + 4 * 10 ^ 4 * η := by
    have k1 : Integrable fun w => ⟪a w, gradient φ w⟫_ℝ + Bq.indicator (e2 D) w := i8.add i7
    have k2 : Integrable fun w => 2 * 10 ^ 4 * J.indicator (fun w => (zp D w - Zt c t w) ^ 2) w := i6.const_mul _
    have h1 := integral_mono_ae (i4.div_const 2) (k1.add k2) hpt
    have h2 : ∫ w, (⟪a w, gradient φ w⟫_ℝ + Bq.indicator (e2 D) w +
        2 * 10 ^ 4 * J.indicator (fun w => (zp D w - Zt c t w) ^ 2) w) =
        (∫ w in Bq, e2 D w) + 2 * 10 ^ 4 * ∫ w in J, (zp D w - Zt c t w) ^ 2 := by
      rw [integral_add k1 k2, integral_add i8 i7, I6, integral_indicator hBqm, integral_const_mul, integral_indicator hJm]
      ring
    have h3 : ∫ w, (ψ w) ^ 2 * ‖a w‖ ^ 2 / 2 ≤ (∫ w in Bq, e2 D w) + 2 * 10 ^ 4 * ∫ w in J, (zp D w - Zt c t w) ^ 2 := by
      rw [← h2]; exact h1
    rw [integral_div] at h3
    linarith
  have hsub : {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} ⊆ J := fun w hw => by
    change ψ w ≠ 0
    rw [hψ, cc_one hw.1 hw.2]; exact one_ne_zero
  have hOm : MeasurableSet {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} := by
    have : {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} = {w | ‖w - t.2‖ ≤ 1} ∩ ⋂ p ∈ D.P, {w | 0.12 < ‖w - p‖} := by
      ext w; simp [Off]
    rw [this]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (Finset.measurableSet_biInter _ fun p _ => measurableSet_lt measurable_const (by fun_prop))
  refine ⟨i3.mono_set hsub, le_trans ?_ hfinal⟩
  have h1 : ∫ w in {w | ‖w - t.2‖ ≤ 1 ∧ Off D w}, ‖D.E w - Et c t w‖ ^ 2 =
      ∫ w in {w | ‖w - t.2‖ ≤ 1 ∧ Off D w}, (ψ w) ^ 2 * ‖a w‖ ^ 2 :=
    setIntegral_congr_fun hOm fun w hw => by
      have : ψ w = 1 := cc_one hw.1 hw.2
      simp only [this, one_pow, one_mul, ha]
  rw [h1]
  exact setIntegral_le_integral i4 (Eventually.of_forall fun w => by positivity)

end Paper3.SqrtLimit.X.GlueAux
