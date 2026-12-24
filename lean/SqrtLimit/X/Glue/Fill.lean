import SqrtLimit.X.Glue.Boxes

/-!
# Node X7, part 17: filling a family of boxes with new points

`fill`: in disjoint boxes `X b` with enough places one can choose `⌈v b⌉` points each, in general position. Boundedness
of the density `ff` and its values at free places.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The total mass of the new points. -/
def nw (Q : Finset ℂ) (w : ℂ) : ℝ := ∑ q ∈ Q, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w

theorem ff_new (Q : Finset ℂ) (w : ℂ) : ff c Q w = ff c ∅ w - nw Q w := by
  unfold ff rho nw; simp; ring

theorem measurable_ff (Q : Finset ℂ) : Measurable (ff c Q) := measurable_const.sub (measurable_rho Q)

theorem ball_vol (q : ℂ) : volume.real (ball q (1 / 20)) = π / 400 := by
  simp [measureReal_def, Complex.volume_ball]; ring

theorem fill {β : Type*} [DecidableEq β] (B : Finset β) (X₀ X₁ : β → Set ℂ) (h01 : ∀ b ∈ B, X₀ b ⊆ X₁ b)
    (hd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (X₁ b) (X₁ b')) (v : β → ℝ) (Cd : β → Finset ℂ)
    (h1 : ∀ b ∈ B, ∀ q ∈ Cd b, closedBall q (1 / 20) ⊆ X₀ b)
    (h2 : ∀ b ∈ B, ∀ q ∈ Cd b, ∀ q' ∈ Cd b, q ≠ q' → 1 / 10 ≤ ‖q - q'‖)
    (h0 : ∀ b ∈ B, 0 ≤ v b) (h3 : ∀ b ∈ B, v b + 1 ≤ (Cd b).card) :
    ∃ Q : Finset ℂ, (∀ q ∈ Q, ∃ b ∈ B, q ∈ Cd b) ∧ (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 1 / 10 ≤ ‖q - q'‖) ∧
      (Q.card : ℝ) ≤ ∑ b ∈ B, (v b + 1) ∧
      ∀ b ∈ B, ∀ Z : Set ℂ, MeasurableSet Z → X₀ b ⊆ Z → Z ⊆ X₁ b → ∫ w in Z, nw Q w = 2 * π * ⌈v b⌉₊ := by
  have hc : ∀ b, ∃ Qb : Finset ℂ, b ∈ B → Qb ⊆ Cd b ∧ Qb.card = ⌈v b⌉₊ := fun b => by
    by_cases hb : b ∈ B
    · have : ⌈v b⌉₊ ≤ (Cd b).card := by
        refine Nat.ceil_le.2 ?_
        linarith [h3 b hb]
      obtain ⟨Qb, a1, a2⟩ := Finset.exists_subset_card_eq this
      exact ⟨Qb, fun _ => ⟨a1, a2⟩⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose Qf hQf using hc
  refine ⟨B.biUnion Qf, fun q hq => ?_, fun q hq q' hq' hne => ?_, ?_, fun b hb Z hZ hZ0 hZ1 => ?_⟩
  · obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.1 hq
    exact ⟨b, hb, (hQf b hb).1 h⟩
  · obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨b', hb', h'⟩ := Finset.mem_biUnion.1 hq'
    by_cases hbb : b = b'
    · subst hbb; exact h2 b hb q ((hQf b hb).1 h) q' ((hQf b hb).1 h') hne
    · by_contra hlt
      push Not at hlt
      set z := (1 / 2 : ℝ) • (q + q') with hz
      have e1 : ‖z - q‖ = ‖q - q'‖ / 2 := by
        rw [show z - q = (-(1 / 2 : ℝ)) • (q - q') by rw [hz]; module, norm_smul]; norm_num; ring
      have e2 : ‖z - q'‖ = ‖q - q'‖ / 2 := by
        rw [show z - q' = (1 / 2 : ℝ) • (q - q') by rw [hz]; module, norm_smul]; norm_num; ring
      have hz1 : z ∈ X₁ b := h01 b hb (h1 b hb q ((hQf b hb).1 h) (by rw [mem_closedBall, dist_eq_norm, e1]; linarith))
      have hz2 : z ∈ X₁ b' := h01 b' hb' (h1 b' hb' q' ((hQf b' hb').1 h') (by
        rw [mem_closedBall, dist_eq_norm, e2]; linarith))
      exact disjoint_left.1 (hd b hb b' hb' hbb) hz1 hz2
  · refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun b hb => ?_
    rw [(hQf b hb).2]; exact (Nat.ceil_lt_add_one (h0 b hb)).le
  · have hdisj : ∀ q ∈ B.biUnion Qf, q ∉ Qf b → Z ∩ ball q (1 / 20) = ∅ := fun q hq hqb => by
      obtain ⟨b', hb', h'⟩ := Finset.mem_biUnion.1 hq
      have hbb : b ≠ b' := fun h => hqb (h ▸ h')
      refine eq_empty_of_forall_notMem fun w hw => ?_
      exact disjoint_left.1 (hd b hb b' hb' hbb) (hZ1 hw.1) (h01 b' hb' (h1 b' hb' q ((hQf b' hb').1 h') (ball_subset_closedBall hw.2)))
    have hin : ∀ q ∈ Qf b, Z ∩ ball q (1 / 20) = ball q (1 / 20) := fun q hq =>
      inter_eq_self_of_subset_right (ball_subset_closedBall.trans ((h1 b hb q ((hQf b hb).1 hq)).trans hZ0))
    have hi (q : ℂ) : Integrable ((ball q (1 / 20)).indicator fun _ => 2 / (1 / 20 : ℝ) ^ 2) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    unfold nw
    rw [integral_finsetSum _ fun q _ => (hi q).integrableOn]
    have e : ∀ q ∈ B.biUnion Qf, ∫ w in Z, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w =
        if q ∈ Qf b then 2 * π else 0 := fun q hq => by
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const]
      split_ifs with h
      · rw [hin q h, ball_vol, smul_eq_mul]; ring
      · rw [hdisj q hq h]; simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (B.biUnion Qf).filter (fun q => q ∈ Qf b) = Qf b := by
      ext q; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨b, hb, h⟩, h⟩⟩
    rw [this, (hQf b hb).2]; ring

/-! ## The density -/

theorem ff_free (hF : Fine c) {w : ℂ} (h : Free c w) : ff c ∅ w = 2 * π := by
  have hN : NN c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (free_hx hF h ht) _
  have hg : gradient (chi c) w = 0 := grad_chi_out (by linarith [free_dep h])
  rw [ff, rho, free_chi h, hN, hg, inner_zero_right]; simp

/-- Beyond `uu = 1` the density is `2π (1 − N)`. -/
theorem ff_out (Q : Finset ℂ) {s : Bool} {w : ℂ} (h : 1 < uu c s w) : ff c Q w = 2 * π * (1 - NN c w) - nw Q w := by
  have hd : dep c w < -(1 / 4) := by
    by_contra h'; push Not at h'
    linarith [(dep_ge.1 h').1 s]
  rw [ff_new, ff, rho, chi_out hd.le, grad_chi_out hd, inner_zero_right]; simp; ring

/-- The density is bounded. -/
theorem ff_bdd (hF : Fine c) (Q : Finset ℂ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |ff c Q w| ≤ M := by
  obtain ⟨M1, hM1⟩ := D.field_bound
  refine ⟨2 * π * 48 + (max M1 0 + D.P.card * 10 + 46 * CH) * 10 + Q.card * 800, ?_, fun w => ?_⟩
  · have := CH_nonneg; positivity
  · have hχ := chi_mem (c := c) w
    have hN := NN_mem hF w
    have hπ := pi_pos
    have h1 : 0 ≤ nw Q w ∧ nw Q w ≤ Q.card * 800 := by
      unfold nw
      refine ⟨Finset.sum_nonneg fun q _ => indicator_nonneg (fun _ _ => by norm_num) _, ?_⟩
      refine (Finset.sum_le_card_nsmul _ _ 800 fun q _ => ?_).trans (by rw [nsmul_eq_mul])
      by_cases h : w ∈ ball q (1 / 20)
      · rw [indicator_of_mem h]; norm_num
      · rw [indicator_of_notMem h]; norm_num
    have h2 : |⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ| ≤ (max M1 0 + D.P.card * 10 + 46 * CH) * 10 := by
      have hC := CH_nonneg
      by_cases hg : gradient (chi c) w = 0
      · rw [hg, inner_zero_right, abs_zero]; positivity
      have hfar : ∀ p ∈ D.P, 0.15 ≤ ‖w - p‖ := fun p hp => by
        by_contra h; push Not at h; exact hg (grad_chi_near hp h)
      have hdep : -(1 / 4) ≤ dep c w := by by_contra h; push Not at h; exact hg (grad_chi_out h)
      obtain ⟨d1, d2⟩ := dep_ge.1 hdep
      have hY := hF.hY
      have hin : w ∈ recC (-A) A 0 L := inner_sub (mem_inner hF (fun s => by linarith [d1 s]) fun e => by linarith [d2 e])
      have hE : ‖D.E w‖ ≤ max M1 0 + D.P.card * 10 := by
        have k1 := hM1 w hin fun h => by have := hfar w h; rw [sub_self, norm_zero] at this; norm_num at this
        have k2 : ‖∑ p ∈ D.P, polU p w‖ ≤ D.P.card * 10 := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 10 fun p hp => ?_).trans (by rw [nsmul_eq_mul]))
          rw [norm_polU, inv_le_comm₀ (by linarith [hfar p hp]) (by norm_num)]; linarith [hfar p hp]
        calc ‖D.E w‖ = ‖(D.E w + ∑ p ∈ D.P, polU p w) - ∑ p ∈ D.P, polU p w‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (k1.trans (le_max_left _ _)) k2)
      have hFF := FF_bound hF (w := w) fun p hp => by linarith [hfar p hp]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hE hFF)) (norm_grad_chi w)
        (norm_nonneg _) (by positivity))
    have h3 : 0 ≤ (1 - chi c w) * NN c w := mul_nonneg (by linarith [hχ.2]) hN.1
    have h4 : (1 - chi c w) * NN c w ≤ 1 * 46 := mul_le_mul (by linarith [hχ.1]) hN.2 hN.1 zero_le_one
    have e : ff c Q w = 2 * π * (1 - (chi c w + (1 - chi c w) * NN c w)) - ⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ - nw Q w := by
      unfold ff rho nw; ring
    have h5 : |2 * π * (1 - (chi c w + (1 - chi c w) * NN c w))| ≤ 2 * π * 48 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hχ.2], by linarith [hχ.1]⟩) (by positivity)
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h5 h2)) ?_)
    rw [abs_of_nonneg h1.1]; exact h1.2

theorem ff_int (hF : Fine c) (Q : Finset ℂ) {X : Set ℂ} (hf : volume X ≠ ⊤) :
    IntegrableOn (ff c Q) X ∧ IntegrableOn (fun w => ff c Q w ^ 2) X := by
  obtain ⟨M, hM0, hM⟩ := ff_bdd hF Q
  refine ⟨Measure.integrableOn_of_bounded (M := M) hf (measurable_ff Q).aestronglyMeasurable
    (Eventually.of_forall fun w => hM w), Measure.integrableOn_of_bounded (M := M ^ 2) hf
    ((measurable_ff Q).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w => ?_)⟩
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM w) 2

theorem nw_int (Q : Finset ℂ) : Integrable (nw Q) :=
  integrable_finsetSum _ fun q _ => (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

/-- `|∫ f| ≤ (λ ∫ f² + |X|/λ)/2`. -/
theorem abs_int_le {X : Set ℂ} (hf : volume X ≠ ⊤) {f : ℂ → ℝ} (h1 : IntegrableOn f X)
    (h2 : IntegrableOn (fun w => f w ^ 2) X) {l : ℝ} (hl : 0 < l) :
    |∫ w in X, f w| ≤ (l * (∫ w in X, f w ^ 2) + volume.real X / l) / 2 := by
  have h3 : ∫ w in X, |f w| ≤ ∫ w in X, (l * f w ^ 2 + 1 / l) / 2 := by
    refine integral_mono h1.abs (((h2.const_mul l).add (integrableOn_const hf)).div_const 2) fun w => ?_
    have h4 : 0 ≤ (l * |f w| - 1) ^ 2 / l := by positivity
    have h5 : (l * |f w| - 1) ^ 2 / l = l * f w ^ 2 - 2 * |f w| + 1 / l := by
      rw [sub_sq, mul_pow, sq_abs]; field_simp
    simp only
    linarith
  refine (abs_integral_le_integral_abs).trans (h3.trans (le_of_eq ?_))
  rw [integral_div, integral_add (h2.const_mul l) (integrableOn_const hf), integral_const_mul, setIntegral_const, smul_eq_mul]
  ring

end Paper3.SqrtLimit.X.GlueAux
