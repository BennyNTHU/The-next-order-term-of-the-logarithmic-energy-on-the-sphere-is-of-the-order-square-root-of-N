import SqrtLimit.X.Glue.Budget

/-!
# Node X7, part 25: the total

`density_split`: the densities of the budget are at most the bulk plus the rectangles. `total`: the budget of the glued
block, with explicit error terms.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open Paper3.SqrtUpper (eHex)

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The mismatch between the lattice field and the trial function on a used hexagon. -/
def qx (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) (t : Bool × ℂ) (w : ℂ) : ℝ := ‖Fx c t w - gT c Q w‖ ^ 2

theorem qx_int (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {t : Bool × ℂ} (ht : t ∈ US c) : IntegrableOn (qx c Q t) (hx c t) := by
  obtain ⟨K, hK, -⟩ := lb_AA hF
  obtain ⟨M1, h0, h1⟩ := Ef_pole' (an c t) (ct c t)
  obtain ⟨M2, h2⟩ := bd_epol (a := 1 / 10) (by norm_num) univ (ct c t)
  refine Measure.integrableOn_of_bounded (M := (M1 + (K + M2)) ^ 2) (isCompact_hexCell _ _).measure_lt_top.ne
    (((measurable_Fx t).sub (measurable_gT Q)).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_hx t), ae_restrict_of_ae (Measure.ae_ne volume (ct c t))] with w hw hne
  obtain ⟨-, z2, -⟩ := zT_one (mem_pt.2 (Or.inl (Or.inr ⟨t, ht, rfl⟩))) (far_used hF hQ ht hw)
  rw [rr_ct hF hQ ht] at z2
  have hwx : w ∈ hexCell (an c t) (ct c t) := hw
  have e : Fx c t w - gT c Q w = (U.Flat.Ef (U.Flat.rot (an c t)) (ct c t) w + polU (ct c t) w) -
      (gradient (AA c) w + (epol (1 / 10) (ct c t) w + polU (ct c t) w)) := by
    rw [z2, Fx, hexE, indicator_of_mem hwx]; ring
  rw [Real.norm_eq_abs, qx, abs_of_nonneg (by positivity), e]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h1 w hwx hne)
    ((norm_add_le _ _).trans (add_le_add (X.norm_gradient_le hK w) (h2 w (mem_univ _)))))) 2

/-- The kept rectangle. -/
def Om (c : Cut D κ T m Y R η βl βr) : Set ℂ := {w | 0 ≤ dep c w}

theorem Om_meas : MeasurableSet (Om c) := (isClosed_le continuous_const lip_dep.continuous).measurableSet

theorem Om_inner (hF : Fine c) : Om c ⊆ inner A L := fun w hw => by
  obtain ⟨h1, h2⟩ := dep_ge.1 hw
  have := hF.hY
  exact mem_inner hF (fun s => by linarith [h1 s]) fun e => by linarith [h2 e]

/-- The union of the disjoint boxes, and of the rectangles. -/
def WW (ch : Choice c) : Set ℂ := ⋃ i, BX ch i
def UU (ch : Choice c) : Set ℂ := ⋃ i, RB ch i

theorem WW_meas (ch : Choice c) : MeasurableSet (WW ch) := MeasurableSet.iUnion fun i => BX_meas ch i

theorem WW_Sc (hF : Fine c) (ch : Choice c) : WW ch ⊆ Sc ch := iUnion_subset fun i => BX_Sc hF i

theorem UU_ae (hF : Fine c) (ch : Choice c) : UU ch =ᵐ[volume] WW ch := by
  filter_upwards [ae_class hF ch, ae_gn c] with w h1 hg
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_contra hW
    have hno : ∀ i, w ∉ BX ch i := fun i hi => hW (mem_iUnion.2 ⟨i, hi⟩)
    have hS := RB_Sc hF i hi
    rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
    · exact hno (Sum.inl (s, j)) hi
    · have hi' : w ∈ Tb c s j (ch.tT s j) := hi
      have hlt : uu c s w < 2 := by
        by_contra h2
        push Not at h2
        exact hno (Sum.inr (Sum.inl (s, j))) ⟨lt_of_le_of_ne h2 (hg.u2 s).1.symm, hi'.2⟩
      rcases h1 hS hno with ⟨a1, -⟩ | ⟨s', i, a1, -⟩
      · linarith [a1 s, hi'.1]
      · by_cases hs : s' = s
        · subst hs; linarith
        · have := uu_other hF hs w
          have := hF.hY
          linarith [hi'.1]
    · exact hno (Sum.inr (Sum.inr (e, k))) hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, BX_sub_RB ch i hi⟩

/-- **The split of the density.** -/
theorem density_split (hF : Fine c) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    (∫ w in Sc ch, mm c w * OM c ch.Q w) + alp * (∫ w in Sc ch, mm c w) + (∫ w in Sc ch \ WW ch, ms c ch.Q w) / (2 * π) +
      (∫ w in WW ch, ms c ch.Q w) / π - (∑ t ∈ US c, ∫ w in hx c t, qx c ch.Q t w) / (2 * π) ≤
    (∑ i, ∫ w in BX ch i, Th c ch.Q w) + (∫ w in Om c, e2 D w) / (2 * π) + alp * volume.real (Om c \ ⋃ p ∈ D.P, D.K p) := by
  classical
  have hπ := pi_pos
  have hα := alp_nonneg
  have hok := Sc_ok hF ch
  have hfin : volume (Sc ch) ≠ ⊤ := hok.bdd.measure_lt_top.ne
  have hW := WW_meas ch
  have hWS := WW_Sc hF ch
  have hSm := Sc_meas ch
  have i1 := (mm_split hF hok (tau_S hF hQ hok).1).1
  have i2 := (cells_area hF hQ hn).1
  have i3 : IntegrableOn (ms c ch.Q) (Sc ch) := ms_int hF hQ hfin
  have iT := Th_int hF hQ hn
  have hOf : volume (Om c) ≠ ⊤ := inner_fin (Om_inner hF)
  have hKm : MeasurableSet (⋃ p ∈ D.P, D.K p) := D.P.measurableSet_biUnion fun p hp => D.measurable_K p hp
  -- the inside
  have e1 : ∫ w in WW ch, Th c ch.Q w = ∑ i, ∫ w in BX ch i, Th c ch.Q w := by
    unfold WW
    exact integral_iUnion_fintype (fun i => BX_meas ch i) (fun i i' h => BX_disj hF i i' h) fun i => iT.mono_set (BX_Sc hF i)
  have e2' : ∫ w in WW ch, Th c ch.Q w = (∫ w in WW ch, mm c w * OM c ch.Q w) + alp * (∫ w in WW ch, mm c w) +
      (∫ w in WW ch, ms c ch.Q w) / π := by
    have j1 := i1.mono_set hWS
    have j2 := (i2.mono_set hWS).const_mul alp
    have j3 := (i3.mono_set hWS).div_const π
    have j4 : IntegrableOn (fun w => mm c w * OM c ch.Q w + alp * mm c w) (WW ch) := j1.add j2
    unfold Th
    rw [integral_add j4 j3, integral_add j1 j2, integral_const_mul, integral_div]
  have s1 : ∫ w in Sc ch, mm c w * OM c ch.Q w = (∫ w in WW ch, mm c w * OM c ch.Q w) + ∫ w in Sc ch \ WW ch, mm c w * OM c ch.Q w :=
    (setIntegral_split hW hWS i1)
  have s2 : ∫ w in Sc ch, mm c w = (∫ w in WW ch, mm c w) + ∫ w in Sc ch \ WW ch, mm c w := setIntegral_split hW hWS i2
  -- the outside
  have k1 := i1.mono_set (sdiff_subset (s := Sc ch) (t := WW ch))
  have k2 := i2.mono_set (sdiff_subset (s := Sc ch) (t := WW ch))
  have k3 := i3.mono_set (sdiff_subset (s := Sc ch) (t := WW ch))
  have hqi : ∀ t ∈ US c, Integrable ((hx c t).indicator (qx c ch.Q t)) := fun t ht =>
    (integrable_indicator_iff (measurableSet_hx t)).2 (qx_int hF hQ ht)
  have k4 : IntegrableOn (fun w => ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) (Sc ch \ WW ch) :=
    (integrable_finsetSum _ hqi).integrableOn
  have q1 : ∫ w in Sc ch \ WW ch, ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w ≤ ∑ t ∈ US c, ∫ w in hx c t, qx c ch.Q t w := by
    rw [integral_finsetSum _ fun t ht => (hqi t ht).integrableOn]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← integral_indicator (measurableSet_hx t)]
    exact setIntegral_le_integral (hqi t ht) (Eventually.of_forall fun w => indicator_nonneg (fun _ _ => by unfold qx; positivity) _)
  set b : ℂ → ℝ := fun w => (Om c).indicator (fun w => e2 D w / (2 * π) + alp * (⋃ p ∈ D.P, D.K p)ᶜ.indicator (fun _ => (1 : ℝ)) w) w with hb
  have u1 : IntegrableOn (fun w => e2 D w / (2 * π)) (Om c) :=
    (e2_integrableOn ((Om_inner hF).trans inner_sub) Om_meas).div_const _
  have u0 : IntegrableOn ((⋃ p ∈ D.P, D.K p)ᶜ.indicator fun _ => (1 : ℝ)) (Om c) := (integrableOn_const hOf).indicator hKm.compl
  have u2 : IntegrableOn (fun w => alp * (⋃ p ∈ D.P, D.K p)ᶜ.indicator (fun _ => (1 : ℝ)) w) (Om c) :=
    Integrable.const_mul u0 _
  have hbi : Integrable b := (integrable_indicator_iff Om_meas).2 (u1.add u2)
  have hb0 : ∀ w, 0 ≤ b w := fun w => indicator_nonneg (fun w _ => add_nonneg (div_nonneg (e2_nonneg w) (by positivity))
    (mul_nonneg hα (indicator_nonneg (fun _ _ => zero_le_one) _))) _
  have hpt : ∀ᵐ w ∂(volume.restrict (Sc ch \ WW ch)), mm c w * OM c ch.Q w + alp * mm c w + ms c ch.Q w / (2 * π) -
      (∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π) ≤ b w := by
    filter_upwards [ae_restrict_mem (hSm.diff hW), ae_restrict_of_ae (ae_class hF ch), ae_restrict_of_ae (ae_gen hF ch.Q),
      ae_restrict_of_ae (ae_oneHx hF)] with w hw h1 hG hO
    rcases h1 hw.1 fun i hi => hw.2 (mem_iUnion.2 ⟨i, hi⟩) with ⟨a1, a2⟩ | ⟨s, i, a1, a2, a3, a4, a5⟩
    · obtain ⟨b1, b2, b3, -, b5⟩ := bulk hF hQ hG a1 fun e => by linarith [a2 e]
      have hO' : w ∈ Om c := dep_ge.2 ⟨fun s => by linarith [a1 s], fun e => by linarith [a2 e]⟩
      rw [hb]; simp only
      rw [indicator_of_mem hO', b1, b2, b3, Finset.sum_eq_zero fun t ht => indicator_of_notMem (b5 t ht) _]
      apply le_of_eq; ring
    · obtain ⟨b1, -, b3⟩ := outer hF hQ hG hO a1 a2 a3 a4 a5
      refine le_trans (le_of_eq ?_) (hb0 w)
      rw [b1, b3]
      have : ∑ t ∈ US c, (hx c t).indicator (fun w => ‖Fx c t w - gT c ch.Q w‖ ^ 2) w = ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w := rfl
      rw [this]; ring
  have hout : (∫ w in Sc ch \ WW ch, mm c w * OM c ch.Q w) + alp * (∫ w in Sc ch \ WW ch, mm c w) +
      (∫ w in Sc ch \ WW ch, ms c ch.Q w) / (2 * π) - (∫ w in Sc ch \ WW ch, ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π) ≤
      ∫ w, b w := by
    have l1 : IntegrableOn (fun w => mm c w * OM c ch.Q w + alp * mm c w) (Sc ch \ WW ch) := k1.add (k2.const_mul _)
    have l2 : IntegrableOn (fun w => mm c w * OM c ch.Q w + alp * mm c w + ms c ch.Q w / (2 * π)) (Sc ch \ WW ch) :=
      l1.add (k3.div_const _)
    have l3 : IntegrableOn (fun w => (∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π)) (Sc ch \ WW ch) := k4.div_const _
    have h1 := integral_mono_ae (l2.sub l3) hbi.integrableOn hpt
    have h2 : ∫ w in Sc ch \ WW ch, ((fun w => mm c w * OM c ch.Q w + alp * mm c w + ms c ch.Q w / (2 * π)) - fun w =>
        (∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π)) w = (∫ w in Sc ch \ WW ch, mm c w * OM c ch.Q w) +
        alp * (∫ w in Sc ch \ WW ch, mm c w) + (∫ w in Sc ch \ WW ch, ms c ch.Q w) / (2 * π) -
        (∫ w in Sc ch \ WW ch, ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π) := by
      simp only [Pi.sub_apply]
      rw [integral_sub l2 l3, integral_add l1 (k3.div_const _), integral_add k1 (k2.const_mul _), integral_const_mul, integral_div,
        integral_div]
    rw [← h2]
    exact h1.trans (setIntegral_le_integral hbi (Eventually.of_forall hb0))
  have hbv : ∫ w, b w = (∫ w in Om c, e2 D w) / (2 * π) + alp * volume.real (Om c \ ⋃ p ∈ D.P, D.K p) := by
    rw [hb, integral_indicator Om_meas, integral_add u1 u2, integral_div, integral_const_mul,
      setIntegral_indicator hKm.compl, setIntegral_const, smul_eq_mul, mul_one, ← Set.sdiff_eq]
  have q2 : (∫ w in Sc ch \ WW ch, ∑ t ∈ US c, (hx c t).indicator (qx c ch.Q t) w) / (2 * π) ≤
      (∑ t ∈ US c, ∫ w in hx c t, qx c ch.Q t w) / (2 * π) := by gcongr
  rw [s1, s2, ← e1, e2']
  rw [hbv] at hout
  linarith
where
  setIntegral_split {f : ℂ → ℝ} {W S : Set ℂ} (hW : MeasurableSet W) (hWS : W ⊆ S) (hf : IntegrableOn f S) :
      ∫ w in S, f w = (∫ w in W, f w) + ∫ w in S \ W, f w := by
    rw [← integral_inter_add_sdiff hW hf, inter_eq_self_of_subset_right hWS]

/-! ## The bulk -/

theorem P1_charge (hF : Fine c) : ∑ p ∈ P1 c, D.q p ≤ κ * L := by
  classical
  have h := c.charge
  refine le_trans (le_of_eq ?_) h
  unfold P1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : 0 ≤ dep c p ↔ p ∈ recC c.xl c.xr c.y₀ (c.y₀ + c.win * R - 2 * Y) := by
    rw [dep_ge]
    simp only [Bool.forall_bool, uu, vv, sg, xs, bb, hh, cond_true, cond_false, recC, mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases hp : 0 ≤ dep c p
  · rw [if_pos hp, indicator_of_mem (hiff.1 hp)]
  · rw [if_neg hp, indicator_of_notMem fun h => hp (hiff.2 h)]

theorem bulk_excess (hF : Fine c) (hδ : δ ≤ 1) (hL : 1 ≤ L) (hT : D.e.real (recC (-A) A 0 L) ≤ T * L) :
    ∑ p ∈ P1 c, D.a p + (∫ w in Om c, e2 D w) / (2 * π) + alp * volume.real (Om c \ ⋃ p ∈ D.P, D.K p) ≤
      2 * D.e.real (recC (-A) A 0 L) + 2 * (δ * (T * L)) + 76 * (δ * L) := by
  classical
  haveI := D.finite_e
  have hδ0 : 0 ≤ δ := D.s_nonneg.trans D.s_le
  have hin := Om_inner hF
  have h1 := excess' D hin Om_meas
  have h2 : ∑ p ∈ D.P, (Om c).indicator D.a p = ∑ p ∈ P1 c, D.a p := by
    unfold P1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : 0 ≤ dep c p
    · rw [if_pos hp, indicator_of_mem (show p ∈ Om c from hp)]
    · rw [if_neg hp, indicator_of_notMem (show p ∉ Om c from hp)]
  have hsub := hin.trans inner_sub
  have h3 : D.e.real (Om c) ≤ D.e.real (recC (-A) A 0 L) := measureReal_mono hsub
  have h4 : 0 ≤ D.e.real (Om c) := measureReal_nonneg
  obtain ⟨-, hA⟩ := A_ge hF
  have h5 := nP_le D (by linarith) (by linarith) hsub
  have h6 := vol_le (by linarith) (by linarith) hsub
  have h7 : volume.real (Om c) + nP D (Om c) ≤ 38 * (A * L) := by
    have : (A - -A + 1) * (L - 0 + 1) ≤ (3 * A) * (2 * L) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have h8 : D.s * (volume.real (Om c) + nP D (Om c)) ≤ 38 * (δ * L) := by
    have a1 : D.s * (volume.real (Om c) + nP D (Om c)) ≤ D.s * (38 * (A * L)) := mul_le_mul_of_nonneg_left h7 D.s_nonneg
    have a2 : (D.s * A) * L ≤ δ * L := mul_le_mul_of_nonneg_right D.s_mul_le (by linarith)
    linarith
  have h9 : δ * D.e.real (Om c) ≤ δ * (T * L) := mul_le_mul_of_nonneg_left (h3.trans hT) hδ0
  rw [h2] at h1
  have e1 : (∫ w in Om c, e2 D w) / (2 * π) = 2 * ((∫ w in Om c, e2 D w) / (4 * π)) := by field_simp; ring
  rw [e1]
  linarith

/-! ## The total -/

/-- The energy part of the budget. -/
theorem energy_total (hF : Fine c) (hδ : δ ≤ 1) (hL : 1 ≤ L) (hT : D.e.real (recC (-A) A 0 L) ≤ T * L) {ch : Choice c}
    (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    ((∑ p ∈ pt c ch.Q, (2 * AA c p + log (rr ch.Q p) - 1)) + ∫ w in Sc ch, OM c ch.Q w) +
      (∫ w in Sc ch \ WW ch, ms c ch.Q w) / (2 * π) + (∫ w in WW ch, ms c ch.Q w) / π ≤
    (pt c ch.Q).card * eHex + |eHex| * ch.Q.card + gam * (κ * L) + (∑ i, ∫ w in BX ch i, Th c ch.Q w) +
      (2 * D.e.real (recC (-A) A 0 L) + 2 * (δ * (T * L)) + 76 * (δ * L)) := by
  have h1 := tau_le hF hQ (Sc_ok hF ch)
  have h2 := density_split hF hQ hn
  have h3 := bulk_excess hF hδ hL hT
  have h4 := (cells_area hF hQ hn).2
  have h5 := mul_le_mul_of_nonneg_left (P1_charge hF) gam_nonneg
  have e1 : ∑ p ∈ P1 c, (eHex + D.a p + gam * D.q p + alp * (1 - volume.real (D.K p))) =
      (P1 c).card * eHex + ∑ p ∈ P1 c, D.a p + gam * (∑ p ∈ P1 c, D.q p) + alp * ((∫ w in Sc ch, mm c w) - ch.Q.card) := by
    rw [← h4]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have e2 := card_pt hF hQ
  have h6 : 0 ≤ alp * (ch.Q.card : ℝ) := mul_nonneg alp_nonneg (Nat.cast_nonneg _)
  have h7 : -(eHex * ch.Q.card) ≤ |eHex| * ch.Q.card := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Nat.cast_nonneg _)
  rw [e1] at h1
  change _ ≤ _ - (∑ t ∈ US c, ∫ w in hx c t, qx c ch.Q t w) / (2 * π) + _ at h1
  rw [e2]
  linarith

/-- The rectangles together. -/
theorem boxes_total (hF : Fine c) (hδ : 20000 * δ ≤ 1) (hs : 16 * R * (KF C₀ * (2 * bW R η δ)) ≤ 1 / 2) (hρ : ρw κ T Y δ ≤ R)
    {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    (∑ i, ∫ w in BX ch i, Th c ch.Q w) + 16 / π * ∑ i, ((rx1 ch i - rx0 ch i) ^ 2 + (ry1 ch i - ry0 ch i) ^ 2) * ∫ w, fd ch i w ^ 2 ≤
      2 * c.win * (KF C₀ * (26 * η + 1000 * (R * δ) + 2 * bW R η δ) + 240 * R ^ 3 * (KF C₀ * (2 * bW R η δ))) +
      2 * c.win * (1801 * KG C₀) + 4 * (A * Y) * (KE C₀ * (1 + 30 * R ^ 2)) := by
  have hδ0 : 0 ≤ δ := D.s_nonneg.trans D.s_le
  have hR := R_pos hF
  have hY := hF.hY
  have hη0 := hF.hη0
  have hδ1 : δ ≤ 1 := by linarith
  have hKF : 0 ≤ KF C₀ := by have := alp_nonneg; have := (BB_ge C₀).1; unfold KF; positivity
  have hbW : 0 ≤ bW R η δ := by unfold bW; positivity
  have hKG := KG_ge C₀
  have hKE : 0 ≤ KE C₀ := by have := KC_ge C₀; have := abs_nonneg C₀; unfold KE; positivity
  obtain ⟨-, hw1, -, hw3⟩ := nc_facts hF
  obtain ⟨hA1, hA2⟩ := A_ge hF
  have hπ : 16 / π ≤ 6 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
  have hπ0 : 0 ≤ 16 / π := by positivity
  set M1 := KF C₀ * (26 * η + 1000 * (R * δ) + 2 * bW R η δ) with hM1
  set M2 := 5 * R ^ 2 * (8 * R * (KF C₀ * (2 * bW R η δ))) with hM2
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  have hwn : ((c.win - 1 : ℕ) : ℝ) ≤ c.win := by exact_mod_cast Nat.sub_le _ _
  have cardB (n : ℕ) : (Fintype.card (Bool × Fin n) : ℝ) = 2 * n := by simp
  -- sums over the three families
  have key : ∀ (g : IX c → ℝ) (a1 a2 a3 : ℝ), (∀ b, g (Sum.inl b) ≤ a1) → (∀ b, g (Sum.inr (Sum.inl b)) ≤ a2) →
      (∀ b, g (Sum.inr (Sum.inr b)) ≤ a3) → 0 ≤ a1 → 0 ≤ a2 →
      ∑ i, g i ≤ 2 * c.win * a1 + 2 * c.win * a2 + 2 * nc c * a3 := by
    intro g a1 a2 a3 h1 h2 h3 h4 h5
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have t1 := Finset.sum_le_card_nsmul Finset.univ (fun b => g (Sum.inl b)) a1 fun b _ => h1 b
    have t2 := Finset.sum_le_card_nsmul Finset.univ (fun b => g (Sum.inr (Sum.inl b))) a2 fun b _ => h2 b
    have t3 := Finset.sum_le_card_nsmul Finset.univ (fun b => g (Sum.inr (Sum.inr b))) a3 fun b _ => h3 b
    rw [nsmul_eq_mul, Finset.card_univ, cardB] at t1 t2 t3
    have u1 : 2 * ((c.win - 1 : ℕ) : ℝ) * a1 ≤ 2 * c.win * a1 := mul_le_mul_of_nonneg_right (by linarith) h4
    have u2 : 2 * ((c.win - 1 : ℕ) : ℝ) * a2 ≤ 2 * c.win * a2 := mul_le_mul_of_nonneg_right (by linarith) h5
    linarith
  have s1 := key (fun i => ∫ w in BX ch i, Th c ch.Q w) M1 (KG C₀) (KE C₀ * (wc c * Y)) (fun b => Mb_Th hF hδ1 hQ hn b.1 b.2.2)
    (fun b => (gap_box hF hδ hQ hn b.1 b.2.2).1) (fun b => (col_box hF hδ1 hρ hQ hn b.1 b.2.2).1) hM10 (by linarith)
  have s2 := key (fun i => ((rx1 ch i - rx0 ch i) ^ 2 + (ry1 ch i - ry0 ch i) ^ 2) * ∫ w, fd ch i w ^ 2) M2 (300 * KG C₀)
    (5 * R ^ 2 * (KE C₀ * (wc c * Y))) (fun b => Mb_corr hF hδ1 hQ b.1 b.2) (fun b => gap_corr hF hδ hs hQ hn b.1 b.2)
    (fun b => col_corr hF hδ1 hρ hQ hn b.1 b.2) hM20 (by linarith)
  have hQ0 : 0 ≤ ∑ i, ((rx1 ch i - rx0 ch i) ^ 2 + (ry1 ch i - ry0 ch i) ^ 2) * ∫ w, fd ch i w ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (integral_nonneg fun w => sq_nonneg _)
  have s3 := (mul_le_mul_of_nonneg_right hπ hQ0).trans (mul_le_mul_of_nonneg_left s2 (by norm_num))
  have hcol : (2 * nc c : ℝ) * (wc c * Y) ≤ 4 * (A * Y) := by
    have : (nc c : ℝ) * wc c * Y ≤ 2 * A * Y := by rw [hw3]; exact mul_le_mul_of_nonneg_right hA1 (by linarith)
    linarith
  have hc1 : (2 * nc c : ℝ) * (KE C₀ * (wc c * Y)) ≤ KE C₀ * (4 * (A * Y)) := by
    calc _ = KE C₀ * ((2 * nc c : ℝ) * (wc c * Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcol hKE
  have hc2 : (2 * nc c : ℝ) * (5 * R ^ 2 * (KE C₀ * (wc c * Y))) ≤ 5 * R ^ 2 * (KE C₀ * (4 * (A * Y))) := by
    calc _ = 5 * R ^ 2 * ((2 * nc c : ℝ) * (KE C₀ * (wc c * Y))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc1 (by positivity)
  have e2 : 6 * (2 * (c.win : ℝ) * M2) = 2 * c.win * (240 * R ^ 3 * (KF C₀ * (2 * bW R η δ))) := by rw [hM2]; ring
  linarith

end Paper3.SqrtLimit.X.GlueAux
