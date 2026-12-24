import SqrtLimit.X.Glue.Dens

/-!
# Node X7, part 23: regularity of the glued block

Square integrability of the field off the poles, boundedness of the remainder at the poles and of the mismatch.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The regular part of the trial potential, as a `Pre.Z`. -/
def ZT (c : Cut D κ T m Y R η βl βr) (Q : Finset ℂ) : ℂ → ℝ := Zl (AA c) (pt c Q) (rr Q)

theorem ZT_lip (hF : Fine c) (Q : Finset ℂ) : ∃ M : ℝ≥0, LipschitzWith M (ZT c Q) := by
  obtain ⟨K, hK, -⟩ := lb_AA hF
  exact Zl_lipschitz hK fun p _ => rr_pos Q p

theorem ZT_grad (hF : Fine c) (Q : Finset ℂ) : ∀ᵐ w : ℂ, gradient (logPot (pt c Q) (ZT c Q)) w = gT c Q w := by
  obtain ⟨K, hK, -⟩ := lb_AA hF
  unfold ZT
  rw [logPot_Zl]
  exact gradient_zz hK fun p _ => rr_pos Q p

theorem measurable_gT (Q : Finset ℂ) : Measurable (gT c Q) := measurable_gz _ _ _

/-- The mismatch is bounded. -/
theorem mis_bdd (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, w ∉ pt c Q → ‖E1 c Q w - gT c Q w‖ ≤ M := by
  obtain ⟨M1, h1⟩ := E1_poles hF hQ
  obtain ⟨K, hK, -⟩ := lb_AA hF
  obtain ⟨M2, h2⟩ := Bd.sum (S := univ) (pt c Q) fun q _ => bd_epol (rr_pos Q q) univ q
  refine ⟨max (M1 + (K + M2)) 0, le_max_right _ _, fun w hw => ?_⟩
  have e : E1 c Q w - gT c Q w = (E1 c Q w + ∑ p ∈ pt c Q, polU p w) -
      (gradient (AA c) w + ∑ p ∈ pt c Q, (epol (rr Q p) p w + polU p w)) := by
    rw [gT, gz, Finset.sum_add_distrib]; abel
  rw [e]
  exact ((norm_sub_le _ _).trans (add_le_add (h1 w hw) ((norm_add_le _ _).trans
    (add_le_add (X.norm_gradient_le hK w) (h2 w (mem_univ _)))))).trans (le_max_left _ _)

theorem measurable_ms (Q : Finset ℂ) : Measurable (ms c Q) := ((measurable_E1 Q).sub (measurable_gT Q)).norm.pow_const 2

theorem ms_nonneg (Q : Finset ℂ) (w : ℂ) : 0 ≤ ms c Q w := by unfold ms; positivity

theorem ms_int (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {X : Set ℂ} (hX : volume X ≠ ⊤) : IntegrableOn (ms c Q) X := by
  obtain ⟨M, hM0, hM⟩ := mis_bdd hF hQ
  refine Measure.integrableOn_of_bounded (M := M ^ 2) hX (measurable_ms Q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (ae_notMem_finset (pt c Q))] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (ms_nonneg Q w)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM w hw) 2

theorem E1_sq_int (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {S : Set ℂ} (hS : MeasurableSet S) (hX : volume S ≠ ⊤) {r : ℝ}
    (hr : 0 < r) : IntegrableOn (fun z => ‖E1 c Q z‖ ^ 2) (S \ ⋃ p ∈ pt c Q, ball p r) := by
  obtain ⟨M1, h1⟩ := E1_poles hF hQ
  refine Measure.integrableOn_of_bounded (M := (M1 + (pt c Q).card * r⁻¹) ^ 2)
    (ne_top_of_le_ne_top hX (measure_mono sdiff_subset)) ((measurable_E1 Q).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hS.diff ((pt c Q).measurableSet_biUnion fun p _ => measurableSet_ball))] with w hw
  have hfar : ∀ p ∈ pt c Q, r ≤ ‖w - p‖ := fun p hp => by
    by_contra h; push Not at h
    exact hw.2 (mem_iUnion₂.2 ⟨p, hp, by rwa [mem_ball, dist_eq_norm]⟩)
  have h2 := h1 w fun h => by have := hfar w h; rw [sub_self, norm_zero] at this; linarith
  have h3 : ‖∑ p ∈ pt c Q, polU p w‖ ≤ (pt c Q).card * r⁻¹ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r⁻¹ fun p hp => ?_).trans (by rw [nsmul_eq_mul]))
    rw [norm_polU]; exact inv_anti₀ hr (hfar p hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖E1 c Q w‖ = ‖(E1 c Q w + ∑ p ∈ pt c Q, polU p w) - ∑ p ∈ pt c Q, polU p w‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h3)

theorem E1_pole_bound (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) (S : Set ℂ) :
    ∃ r > 0, ∃ M : ℝ, ∀ p ∈ pt c Q, ∀ z ∈ S, z ≠ p → ‖z - p‖ < r → ‖E1 c Q z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M := by
  classical
  obtain ⟨M1, h1⟩ := E1_poles hF hQ
  obtain ⟨d, hd, hdP⟩ := exists_sep ((pt c Q ×ˢ pt c Q).filter fun q => q.1 ≠ q.2) (fun q => ‖q.1 - q.2‖) fun q hq =>
    norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hq).2)
  refine ⟨d / 2, by positivity, M1 + (pt c Q).card * (d / 2)⁻¹, fun p hp z _ hne hz => ?_⟩
  have hfar : ∀ p' ∈ pt c Q, p' ≠ p → d / 2 ≤ ‖z - p'‖ := fun p' hp' hne' => by
    have := hdP (p, p') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hp'⟩, hne'.symm⟩)
    simp only at this
    have h2 : ‖p - p'‖ ≤ ‖z - p'‖ + ‖z - p‖ := by
      rw [show p - p' = (z - p') - (z - p) by ring]; exact norm_sub_le _ _
    linarith
  have hz' : z ∉ pt c Q := fun h => by
    have := hfar z h hne; rw [sub_self, norm_zero] at this; linarith
  have e : E1 c Q z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ) =
      (E1 c Q z + ∑ p ∈ pt c Q, polU p z) - ∑ p' ∈ (pt c Q).erase p, polU p' z := by
    rw [← Finset.add_sum_erase _ _ hp]
    change E1 c Q z + polU p z = _
    ring
  have h3 : ‖∑ p' ∈ (pt c Q).erase p, polU p' z‖ ≤ (pt c Q).card * (d / 2)⁻¹ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (d / 2)⁻¹ fun p' hp' => ?_).trans ?_)
    · rw [norm_polU]
      exact inv_anti₀ (by positivity) (hfar p' (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp'))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) (by positivity)
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (h1 z hz') h3)

/-! ## The number of points -/

theorem card_area (hF : Fine c) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    volume.real (Sc ch) = (pt c ch.Q).card := by
  have h := (weak_Sc hF hQ (φ := fun _ => 1) contDiff_const).2
  have h0 : ∀ z : ℂ, gradient (fun _ : ℂ => (1 : ℝ)) z = 0 := fun z => gradient_eq_zero_of (c := 1) (Eventually.of_forall fun _ => rfl)
  simp only [h0, inner_zero_right, integral_zero, mul_one, Finset.sum_const, nsmul_eq_mul, setIntegral_const, smul_eq_mul,
    fd_neutral hF hn, Finset.sum_const_zero, add_zero] at h
  have hπ := pi_pos
  have h2 : 2 * π * (volume.real (Sc ch) - (pt c ch.Q).card) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

theorem cells_area (hF : Fine c) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    IntegrableOn (mm c) (Sc ch) ∧ ∑ p ∈ P1 c, (1 - volume.real (D.K p)) = (∫ w in Sc ch, mm c w) - ch.Q.card := by
  have hok := Sc_ok hF ch
  have hfin : volume (Sc ch) ≠ ⊤ := hok.bdd.measure_lt_top.ne
  obtain ⟨i1, h1⟩ := mm_split hF hok (f := fun _ => 1) (integrableOn_const hfin)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at i1 h1
  rw [card_area hF hQ hn, card_pt hF hQ] at h1
  have h2 : ∑ t ∈ US c, volume.real (hx c t) = (US c).card := by
    rw [Finset.sum_congr rfl fun t _ => show volume.real (hx c t) = 1 from volume_hexCell (an c t) (ct c t)]; simp
  rw [h2] at h1
  refine ⟨i1, ?_⟩
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end Paper3.SqrtLimit.X.GlueAux
