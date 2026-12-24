import SqrtLimit.X.Glue.Strip

/-!
# Node X7, part 13: outside the rectangles

`bulk`: in the middle the block is the piece. `outer`: beyond the strips and away from the gaps it is a window lattice,
with every point in exactly one hexagon; there `f = 0` and the budget density vanishes.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- Two hexagons of one window lattice do not overlap at `w`. -/
def OneHx (c : Cut D κ T m Y R η βl βr) (w : ℂ) : Prop := ∀ t ∈ ZZ c, ∀ t' ∈ ZZ c, t.1 = t'.1 → iw c t.2 = iw c t'.2 →
  w ∈ hx c t → w ∈ hx c t' → t = t'

theorem ae_oneHx (hF : Fine c) : ∀ᵐ w : ℂ, OneHx c w := by
  refine (Finset.eventually_all _).2 fun t ht => (Finset.eventually_all _).2 fun t' ht' => ?_
  by_cases h : t.1 = t'.1 ∧ iw c t.2 = iw c t'.2 ∧ t ≠ t'
  · obtain ⟨h1, h2, h3⟩ := h
    have e1 : an c t' = an c t := by unfold an; rw [h1, h2]
    have e2 : ot c t' = ot c t := by unfold ot; rw [h1, h2]
    have h4 := ZZ_lat hF ht'
    rw [e1, e2] at h4
    have h5 := hexCell_null (ZZ_lat hF ht) h4 fun h => h3 (ct_inj hF ht ht' h)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with w hw _ _ a b
    refine absurd ⟨a, ?_⟩ hw
    have : hx c t' = hexCell (an c t) (ct c t') := by unfold hx; rw [e1]
    rwa [this] at b
  · refine Eventually.of_forall fun w h1 h2 _ _ => ?_
    by_contra h3; exact h ⟨h1, h2, h3⟩

theorem bulk (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (hG : Gen c Q w) (h1 : ∀ s, uu c s w ≤ -2)
    (h2 : ∀ e, Y + 2 ≤ vv c e w) :
    mm c w * OM c Q w = 0 ∧ mm c w = (⋃ p ∈ D.P, D.K p)ᶜ.indicator (fun _ => (1 : ℝ)) w ∧ ms c Q w = e2 D w ∧
      ff c Q w = 0 ∧ ∀ t ∈ US c, w ∉ hx c t := by
  classical
  have hY := hF.hY
  have hd : 2 ≤ dep c w := dep_ge.2 ⟨h1, h2⟩
  have hnf : ¬ Free c w := fun h => by linarith [free_dep h]
  have hx0 : ∀ t ∈ US c, w ∉ hx c t := fun t ht hw => by
    have a1 := hx_norm hF hw
    have a2 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
    linarith [h1 t.1, (mem_US.1 ht).2]
  have hin : w ∈ inner A L := mem_inner hF (fun s => by linarith [h1 s]) fun e => by linarith [h2 e]
  have hP0 : ∀ p ∈ P0 c, 2 < ‖w - p‖ := fun p hp => by
    have a1 := abs_le.1 (abs_dep_sub (c := c) w p)
    linarith [(mem_P0.1 hp).2]
  have hχ := chi_deep (c := c) (w := w) (by linarith)
  have hgχ := grad_chi_deep (c := c) (w := w) (by linarith)
  have hff : ff c Q w = 0 := by rw [ff, rho_not_free hQ hnf, hχ, hgχ, inner_zero_right]; ring
  have hE : E1 c Q w = D.E w := by rw [E1_not_free hQ hnf, hχ]; simp
  have hU0 : ∑ t ∈ US c, (hx c t).indicator (fun _ => (1 : ℝ)) w = 0 :=
    Finset.sum_eq_zero fun t ht => indicator_of_notMem (hx0 t ht) _
  by_cases hK : ∃ p ∈ D.P, w ∈ D.K p
  · obtain ⟨p, hp, hw⟩ := hK
    have hp1 : p ∈ P1 c := by
      refine mem_P1.2 ⟨hp, ?_⟩
      by_contra h'
      push Not at h'
      linarith [hP0 p (mem_P0.2 ⟨hp, h'⟩), K_near hp hw]
    have ho := K_others (fun w hw => P1_inner hF hp1 (hw.trans (by norm_num))) hp hG hw
    obtain ⟨-, a2, -⟩ := OM_kept hF hQ hp1 hG (K_near hp hw) ho
    have hm : mm c w = 0 := by
      rw [mm, hU0, Finset.sum_eq_single_of_mem p hp1 fun p' hp' hne => indicator_of_notMem (fun hw' =>
        hG.one_K p' (mem_P1.1 hp').1 p hp hne ⟨hw', hw⟩) _, indicator_of_mem hw]
      norm_num
    refine ⟨by rw [hm, zero_mul], ?_, by rw [ms, hE, a2, e2], hff, hx0⟩
    rw [hm, indicator_of_notMem]
    exact fun h' => h' (mem_iUnion₂.2 ⟨p, hp, hw⟩)
  · push Not at hK
    have hz := D.z_off w hin hK
    have hfar : ∀ p ∈ D.P, 1 / 5 ≤ ‖w - p‖ := fun p hp => by
      by_contra h'
      push Not at h'
      refine hK p hp (D.ball_sub_K p hp ?_ (by rwa [mem_ball, dist_eq_norm]))
      have a1 (s) := abs_le.1 (abs_uu_sub (c := c) s w p)
      have a2 (e) := abs_le.1 (abs_vv_sub (c := c) e w p)
      exact mem_inner hF (fun s => by linarith [h1 s, (a1 s).1]) fun e => by linarith [h2 e, (a2 e).2]
    have hoff : Off D w := fun p hp => by have := hfar p hp; linarith
    obtain ⟨z1, z2, z3⟩ := case_off hF hQ hnf hoff
    obtain ⟨t1, t2⟩ := th_one (c := c) (w := w) (fun s => by linarith [h1 s]) fun e => by linarith [h2 e]
    obtain ⟨a1, a2⟩ := AI_off hG fun p hp => by linarith [hP0 p hp]
    have hfar' : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖ := fun p hp => by linarith [hfar p hp]
    have hz1 : zp D w = 0 := hz.1
    have hz2 : gp D w = 0 := hz.2
    have b1 : AA c w = 0 := by rw [AA, a1, Zh_far hfar', hz1, mul_zero]
    have b2 : gradient (AA c) w = 0 := by rw [grad_AA hG, t2, a2, gZh_far hG hfar', hz2]; simp
    refine ⟨by rw [z3, b1, b2]; simp, ?_, by rw [ms, hE, z2, b2, e2, hz2], hff, hx0⟩
    rw [mm, hU0, Finset.sum_eq_zero fun p hp => indicator_of_notMem (hK p (mem_P1.1 hp).1) _, indicator_of_mem]
    · norm_num
    · intro h'
      obtain ⟨p, hp, hw⟩ := mem_iUnion₂.1 h'
      exact hK p hp hw

/-- Next to a point with `uu > 2` in window `i`, away from the gaps, there is a point of the zone. -/
theorem exists_zone (hF : Fine c) {s : Bool} {w : ℂ} (h1 : 2 < uu c s w) (h3 : uu c s w ≤ 3) (h2 : ∀ e, Y + 2 ≤ vv c e w)
    {i : Fin c.win} (hi1 : (i : ℝ) * R + 2 ≤ vv c false w) (hi2 : vv c false w ≤ ((i : ℝ) + 1) * R - 2) :
    ∃ t ∈ ZZ c, w ∈ hx c t := by
  have hη := hF.hη
  have hY := hF.hY
  obtain ⟨l, hl, hwl⟩ := exists_hexCell (al c s i) (oo c s i) w
  have k1 := hexCell_norm hwl
  have a1 := abs_le.1 (abs_uu_sub (c := c) s w l)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false w l)
  obtain ⟨p, hp, h6, h7⟩ := exists_partner hF hl (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
  have h8 : ‖w - p‖ ≤ 0.861 := by
    rw [show w - p = (w - l) - (p - l) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  have a3 (e) := abs_le.1 (abs_vv_sub (c := c) e w p)
  have a4 := abs_le.1 (abs_uu_sub (c := c) s w p)
  have hiw : iw c p = i := Fin.ext (iw_eq hF (by linarith [h2 true, (a3 true).2]) (by linarith [(a3 false).2])
    (by linarith [(a3 false).1]))
  have hct : ct c (s, p) = l := by unfold ct; simp only [hiw]; exact h7
  refine ⟨(s, p), mem_ZZ.2 ⟨hp, fun e => by simp only; linarith [h2 e, (a3 e).2], by simp only; linarith, ?_⟩, ?_⟩
  · rw [hct]; simp only; linarith
  · have : hx c (s, p) = hexCell (al c s i) l := by unfold hx an; rw [hct]; simp only [hiw]
    rwa [this]

theorem outer (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {s : Bool} {w : ℂ} (hG : Gen c Q w) (hO : OneHx c w)
    (h1 : 2 < uu c s w) (h2 : ∀ e, Y + 2 ≤ vv c e w) {i : Fin c.win} (hi1 : (i : ℝ) * R + 2 ≤ vv c false w)
    (hi2 : vv c false w ≤ ((i : ℝ) + 1) * R - 2) (h3 : uu c s w ≤ 3 ∨ ∃ t ∈ ZZ c, w ∈ hx c t) :
    mm c w = 0 ∧ ff c Q w = 0 ∧
      ms c Q w = ∑ t ∈ US c, (hx c t).indicator (fun w => ‖Fx c t w - gT c Q w‖ ^ 2) w := by
  have hY := hF.hY
  obtain ⟨t, ht, hwt⟩ : ∃ t ∈ ZZ c, w ∈ hx c t := by
    rcases h3 with h3 | h3
    · exact exists_zone hF h1 h3 h2 hi1 hi2
    · exact h3
  have key : ∀ t' ∈ ZZ c, w ∈ hx c t' → t'.1 = s ∧ iw c t'.2 = i ∧ t' ∈ US c := by
    intro t' ht' hw'
    have b1 := hx_norm hF hw'
    have b2 (e) := abs_le.1 (abs_vv_sub (c := c) e w t'.2)
    have b3 := abs_le.1 (abs_uu_sub (c := c) t'.1 w t'.2)
    have b4 : t'.1 = s := by
      by_contra hne
      have := uu_other hF hne w
      have := (ZZ_uu hF ht').1
      linarith
    refine ⟨b4, Fin.ext (iw_eq hF (by linarith [h2 true, (b2 true).2]) (by linarith [(b2 false).2])
      (by linarith [(b2 false).1])), mem_US.2 ⟨ht', ?_⟩⟩
    rw [b4] at b3 ⊢; linarith
  obtain ⟨c1, c2, c3⟩ := key t ht hwt
  have huniq : ∀ t' ∈ ZZ c, t' ≠ t → w ∉ hx c t' := fun t' ht' hne hw' => by
    obtain ⟨d1, d2, -⟩ := key t' ht' hw'
    exact hne (hO t' ht' t ht (d1.trans c1.symm) (d2.trans c2.symm) hw' hwt)
  have hdep : dep c w < -(1 / 4) := by
    by_contra h'; push Not at h'
    linarith [(dep_ge.1 h').1 s]
  obtain ⟨n1, n2⟩ := uu_lt_of_used hF c3 hwt
  have hnf := not_free n1 n2
  have hFF : FF c w = Fx c t w := Finset.sum_eq_single_of_mem t ht fun t' ht' hne => indicator_of_notMem (huniq t' ht' hne) _
  have hNN : NN c w = 1 := by
    rw [NN, Finset.sum_eq_single_of_mem t ht fun t' ht' hne => indicator_of_notMem (huniq t' ht' hne) _, indicator_of_mem hwt]
  have hE : E1 c Q w = Fx c t w := by rw [E1_not_free hQ hnf, chi_out hdep.le, hFF]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [mm, Finset.sum_eq_zero fun p hp => indicator_of_notMem (fun hw => ?_) _,
      Finset.sum_eq_single_of_mem t c3 fun t' ht' hne => indicator_of_notMem (huniq t' (US_sub ht') hne) _,
      indicator_of_mem hwt]
    · norm_num
    · have b1 := K_near (mem_P1.1 hp).1 hw
      have b3 := abs_le.1 (abs_uu_sub (c := c) s w p)
      linarith [(P1_sub hp).1 s]
  · rw [ff, rho_not_free hQ hnf, chi_out hdep.le, hNN, grad_chi_out hdep, inner_zero_right]; ring
  · rw [Finset.sum_eq_single_of_mem t c3 fun t' ht' hne => indicator_of_notMem (huniq t' (US_sub ht') hne) _,
      indicator_of_mem hwt, ms, hE]

end Paper3.SqrtLimit.X.GlueAux
