import SqrtLimit.G.Weak
import SqrtLimit.G.Shift
import SqrtLimit.P.Tele

/-!
# Node G, part 9: from the weak form to `L¹` (Step 5)

`W_s`, `s = λL`, is the mollification of Node P. `∇W_s` is controlled by `weak_bound`, `W - W_s` by `P.dist_moll`.
Order of the constants: `η → λ → δ → (t₁, L₀) → C`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {L : ℝ}

/-- The gradient of `W_{λL}` from the weak form of the gain. -/
lemma pd_moll_gain (O : OField Λ κ₀ (16 * L)) (hL : 0 < L) {lam B : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1 / 2)
    (hB : ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → tsupport φ ⊆ ball 0 2 → (∀ z, ‖fderiv ℝ φ z‖ ≤ 1) →
      (∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ 1) → ∀ i, ‖TW O.W i (resc 0 L φ)‖ ≤ B) {x : ℂ} (hx : x ∈ ball (0 : ℂ) L)
    (i : Fin 2) : ‖pd i (P.moll O.W (lam * L)) x‖ ≤ P.Meta / (lam ^ 4 * L ^ 2) * B := by
  have hs : 0 < lam * L := by positivity
  have hM := P.one_le_Meta
  have hM0 : 0 < P.Meta := by linarith
  set μ : ℝ := lam ^ 4 * L ^ 2 / P.Meta with hμ
  have hμ0 : 0 < μ := by positivity
  set φ : ℂ → ℝ := P.scl (P.etaT (lam * L) x) μ L 0 with hφ
  have hd : ContDiff ℝ 2 φ := P.contDiff_scl P.etaT_contDiff
  have hsupp : tsupport φ ⊆ ball 0 2 := by
    refine (closure_minimal (t := closedBall 0 (3 / 2)) (fun w hw => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num))
    have h1 : P.etaT (lam * L) x (L • (w - 0)) ≠ 0 := right_ne_zero_of_mul hw
    have h2 := mem_closedBall.1 (P.etaT_supp hs h1)
    have h3 := mem_ball_zero_iff.1 hx
    rw [sub_zero, dist_eq_norm] at h2
    have h4 : ‖L • w‖ ≤ L * (3 / 2) := by
      have := norm_sub_norm_le (L • w) x
      nlinarith
    rw [norm_smul, Real.norm_of_nonneg hL.le] at h4
    rw [mem_closedBall_zero_iff]; exact le_of_mul_le_mul_left h4 hL
  have h1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1 := fun z => by
    refine (P.norm_fderiv_scl_le (P.etaT_contDiff.of_le one_le_two) (P.etaT_fderiv_le hs) z).trans ?_
    rw [abs_of_pos hμ0, abs_of_pos hL]
    have : μ * L * (P.Meta / (lam * L) ^ 3) = lam := by rw [hμ]; field_simp
    rw [this]; linarith
  have h2 : ∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ 1 := fun z => by
    refine (P.norm_iteratedFDeriv_scl_le P.etaT_contDiff (P.etaT_iteratedFDeriv_le hs) z).trans ?_
    rw [abs_of_pos hμ0, abs_of_pos hL]
    have : μ * L ^ 2 * (P.Meta / (lam * L) ^ 4) = 1 := by rw [hμ]; field_simp
    rw [this]
  have h3 := hB φ hd hsupp h1 h2 i
  have h4 : TW O.W i (resc 0 L φ) = (μ : ℂ) * TW O.W i (P.etaT (lam * L) x) := by
    unfold TW
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have e : resc 0 L φ = fun z => μ * P.etaT (lam * L) x z := by
      funext z
      simp only [resc, hφ, P.scl, sub_zero, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have e2 : pd i (resc 0 L φ) z = μ * pd i (P.etaT (lam * L) x) z := by
      rw [e]; unfold pd
      rw [fderiv_const_mul ((P.etaT_contDiff.differentiable two_ne_zero) z)]; rfl
    simp only [e2]; push_cast; ring
  rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0.le] at h3
  rw [P.pd_moll O.measurable_W O.norm_W hs x i, norm_neg]
  change ‖TW O.W i (P.etaT (lam * L) x)‖ ≤ _
  have h5 : P.Meta / (lam ^ 4 * L ^ 2) = μ⁻¹ := by rw [hμ, inv_div]
  rw [h5, inv_mul_eq_div, le_div_iff₀ hμ0]; linarith

/-- The gain for a disk with centre `0`. -/
theorem gain_zero (hI : NodeI) (hΛ : 1 ≤ Λ) (hκ₀ : ∀ τ, 0 < κ₀ τ) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ C : ℝ, 0 < t₁ ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ O : OField Λ κ₀ (16 * L),
      O.e.real (ball 0 (16 * L)) ≤ t₁ * L → ∃ c : ℂ, ‖c‖ ≤ Λ ∧
        ∫ w in ball 0 L, ‖O.W w - c‖ ≤ L * (η * O.e.real (ball 0 (16 * L)) + C * (1 + log L) ^ 2) := by
  obtain ⟨K, hK, hweak⟩ := weak_bound hI hΛ
  have hM := P.one_le_Meta
  set D : ℝ := max (P.Cdist Λ) 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set lam : ℝ := min (1 / 2) (η / (4 * (D + 1))) with hlam
  have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hl1 : lam ≤ 1 / 2 := min_le_left _ _
  have hl2 : D * lam ≤ η / 4 := by
    have : lam ≤ η / (4 * (D + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set G : ℝ := 2 * π * P.Meta * K / lam ^ 4 with hG
  have hG0 : 0 ≤ G := by positivity
  set δ : ℝ := min 1 (η / (4 * (G + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : G * δ ≤ η / 4 := by
    have : δ ≤ η / (4 * (G + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨t₁, L₀, ht₁, hL₀, hw⟩ := hweak κ₀ hκ₀ δ hδ0 (min_le_left _ _)
  set L₁ : ℝ := max L₀ (1 / (2 * lam)) with hL₁
  have hL₁0 : 1 ≤ L₁ := hL₀.trans (le_max_left _ _)
  refine ⟨t₁, D ^ 2 / η + G * δ⁻¹ + Λ * π * L₁, ht₁, by positivity, fun L hL O hE => ?_⟩
  haveI := O.finite_e
  have hL0 : 0 < L := by linarith
  have hlog : 1 ≤ 1 + log L := by linarith [log_nonneg hL]
  have hlog2 : 1 ≤ (1 + log L) ^ 2 := one_le_pow₀ hlog
  set E := O.e.real (ball 0 (16 * L)) with hEdef
  have hE0 : 0 ≤ E := measureReal_nonneg
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball 0 L)) := ⟨by
    simpa using measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := L)⟩
  have hvol : (volume : Measure ℂ).real (ball 0 L) = π * L ^ 2 := volume_real_ball 0 hL0.le
  rcases le_total L L₁ with hsmall | hbig
  · refine ⟨0, by rw [norm_zero]; linarith, ?_⟩
    have h1 : ∫ w in ball 0 L, ‖O.W w - 0‖ ≤ Λ * (π * L ^ 2) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ)) (s := ball 0 L)
        (f := fun w => ‖O.W w - 0‖) (C := Λ) measure_ball_lt_top (fun w _ => by
          rw [norm_norm, sub_zero]; exact O.norm_W w)
      rw [hvol] at h
      exact (le_abs_self _).trans h
    refine h1.trans ?_
    have h2 : 0 ≤ D ^ 2 / η + G * δ⁻¹ := by positivity
    have h3 : Λ * π * L ≤ Λ * π * L₁ := by gcongr
    have h4 : Λ * π * L₁ ≤ (D ^ 2 / η + G * δ⁻¹ + Λ * π * L₁) * (1 + log L) ^ 2 := by
      have : 0 ≤ Λ * π * L₁ := by positivity
      nlinarith
    calc Λ * (π * L ^ 2) = L * (Λ * π * L) := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ η * E := by positivity
        linarith
  · have hs : 1 / 2 ≤ lam * L := by
      have : 1 / (2 * lam) ≤ L := (le_max_right _ _).trans hbig
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have hs0 : 0 < lam * L := by linarith
    refine ⟨P.moll O.W (lam * L) 0, P.norm_moll_le O.norm_W hs0 0, ?_⟩
    have hB := hw L ((le_max_left _ _).trans hbig) O hE
    have hgrad := fun x (hx : x ∈ ball (0 : ℂ) L) i => pd_moll_gain O hL0 hl0 hl1 hB hx i
    have hosc := fun x (hx : x ∈ ball (0 : ℂ) L) => P.moll_sub_center_le O.measurable_W O.norm_W hs0 hgrad hx
    have hdist := (P.dist_moll O hΛ hL hs (by nlinarith) (z := 0) (ball_subset_ball (by linarith))).1
    set E8 := O.e.real (ball 0 (8 * L)) with hE8
    have hE80 : 0 ≤ E8 := measureReal_nonneg
    have hE8E : E8 ≤ E := measureReal_mono (ball_subset_ball (by linarith))
    have hmm := P.measurable_moll O.measurable_W O.norm_W hs0
    have hbd : ∀ {f : ℂ → ℂ} {c : ℝ}, Measurable f → (∀ w, ‖f w‖ ≤ c) →
        Integrable (fun w => ‖f w‖) (volume.restrict (ball 0 L)) := fun {f c} hf hc =>
      Integrable.of_bound hf.norm.aestronglyMeasurable c (Filter.Eventually.of_forall fun w => by
        rw [norm_norm]; exact hc w)
    have i1 := hbd (O.measurable_W.sub hmm) (c := Λ + Λ) (fun w =>
      (norm_sub_le _ _).trans (add_le_add (O.norm_W w) (P.norm_moll_le O.norm_W hs0 w)))
    have i2 := hbd (hmm.sub_const (P.moll O.W (lam * L) 0)) (c := Λ + Λ) (fun w =>
      (norm_sub_le _ _).trans (add_le_add (P.norm_moll_le O.norm_W hs0 w) (P.norm_moll_le O.norm_W hs0 0)))
    have i0 := hbd (O.measurable_W.sub_const (P.moll O.W (lam * L) 0)) (c := Λ + Λ) (fun w =>
      (norm_sub_le _ _).trans (add_le_add (O.norm_W w) (P.norm_moll_le O.norm_W hs0 0)))
    have hsecond : ∫ w in ball 0 L, ‖P.moll O.W (lam * L) w - P.moll O.W (lam * L) 0‖ ≤ L * (G * (δ * E + δ⁻¹)) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ)) (s := ball 0 L)
        (f := fun w => ‖P.moll O.W (lam * L) w - P.moll O.W (lam * L) 0‖) measure_ball_lt_top (fun w hw => by
          rw [norm_norm]; exact hosc w hw)
      rw [hvol] at h
      refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
      rw [hG, ← hEdef]; field_simp
    have hfirst : ∫ w in ball 0 L, ‖O.W w - P.moll O.W (lam * L) w‖ ≤
        L * (η / 2 * E + D ^ 2 / η * (1 + log L) ^ 2) := by
      refine hdist.trans ?_
      have a1 : P.Cdist Λ ≤ D := le_max_left _ _
      have a2 : 0 ≤ L * (1 + log L) * √E8 + lam * L * E8 := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans ?_
      have a3 : D * (1 + log L) * √E8 ≤ η / 4 * E + D ^ 2 / η * (1 + log L) ^ 2 := by
        have b1 : √E8 ^ 2 = E8 := Real.sq_sqrt hE80
        have b2 : 0 ≤ (η / 2 * √E8 - D * (1 + log L)) ^ 2 / η := by positivity
        have b3 : (η / 2 * √E8 - D * (1 + log L)) ^ 2 / η =
            η / 4 * √E8 ^ 2 + D ^ 2 / η * (1 + log L) ^ 2 - D * (1 + log L) * √E8 := by field_simp; ring
        have b4 : η / 4 * E8 ≤ η / 4 * E := by gcongr
        rw [b3, b1] at b2; linarith
      have a4 : D * lam * E8 ≤ η / 4 * E := mul_le_mul hl2 hE8E hE80 (by positivity)
      calc _ = L * (D * (1 + log L) * √E8 + D * lam * E8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL0.le
    calc ∫ w in ball 0 L, ‖O.W w - P.moll O.W (lam * L) 0‖
        ≤ ∫ w in ball 0 L, (‖O.W w - P.moll O.W (lam * L) w‖ +
            ‖P.moll O.W (lam * L) w - P.moll O.W (lam * L) 0‖) :=
          integral_mono i0 (i1.add i2) fun w => norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := integral_add i1 i2
      _ ≤ L * (η / 2 * E + D ^ 2 / η * (1 + log L) ^ 2) + L * (G * (δ * E + δ⁻¹)) := add_le_add hfirst hsecond
      _ ≤ _ := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hL0.le
          have c1 : G * δ * E ≤ η / 4 * E := by gcongr
          have c2 : G * δ⁻¹ ≤ G * δ⁻¹ * (1 + log L) ^ 2 := le_mul_of_one_le_right (by positivity) hlog2
          have c3 : 0 ≤ Λ * π * L₁ * (1 + log L) ^ 2 := by positivity
          have c4 : 0 ≤ η * E := by positivity
          nlinarith

end Paper3.SqrtLimit.G
