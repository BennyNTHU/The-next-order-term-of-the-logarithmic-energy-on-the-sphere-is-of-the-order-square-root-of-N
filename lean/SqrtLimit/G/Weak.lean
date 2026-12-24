import SqrtLimit.G.Block2

/-!
# Node G, part 7: the weak form of the gain (Steps 3 and 4 with the choice of the constants)

`weak_bound`: for a normalised test function `φ`, `|∫ W ∂_i(φ(·/L))| ≤ K (δ E + δ⁻¹)` with `K` independent of `δ`, if
`E ≤ t₁ L` and `L ≥ L₀`. Order of the constants: `δ → τ → k → κ → m → d → R₁ → (t₁, L₀)`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

lemma exists_tau {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ τ : ℝ, 1 ≤ τ ∧ (1 + log τ) ^ 2 ≤ δ * τ := by
  set x : ℝ := 16 / δ with hx
  have h16 : 16 ≤ x := by rw [hx, le_div_iff₀ hδ]; linarith
  have hδx : δ * x = 16 := by rw [hx]; field_simp
  refine ⟨x ^ 4, one_le_pow₀ (by linarith), ?_⟩
  have h1 : log (x ^ 4) ≤ 4 * (x - 1) := by
    rw [log_pow]; push_cast
    linarith [log_le_sub_one_of_pos (show 0 < x by linarith)]
  have h2 : 0 ≤ log (x ^ 4) := log_nonneg (one_le_pow₀ (by linarith))
  calc (1 + log (x ^ 4)) ^ 2 ≤ (4 * x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 16 * x ^ 2 := by ring
    _ ≤ 16 * x ^ 3 := by gcongr <;> [linarith; norm_num]
    _ = δ * x ^ 4 := by rw [← hδx]; ring

lemma integral_sq_fderiv_resc {f : ℂ → ℝ} (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 < L) :
    ∫ z, ‖fderiv ℝ (resc 0 L f) z‖ ^ 2 = ∫ w, ‖fderiv ℝ f w‖ ^ 2 := by
  have h := integral_resc 0 hL (fun w => (L⁻¹ * ‖fderiv ℝ f w‖) ^ 2)
  simp only [norm_fderiv_resc hL hf]
  rw [h, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]; field_simp

/-- The constant `A` of the blocks. -/
def AA (C₁ : ℝ) : ℝ := 22 * C₁ + 18 * π * C₁ ^ 2

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {L : ℝ}

/-- The function `F` of Node I. -/
lemma TW_F (hΛ : 1 ≤ Λ) {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ} {ϱ : ℂ → ℝ}
    (c : Cfg O τ κ k d R₁ δ Q P ϱ) (hRL : R₁ ≤ L) {C₁ N : ℝ} (hC₁ : 1 ≤ C₁) (hN : 1 ≤ N) {F : ℂ → ℝ}
    (hF : ContDiff ℝ 2 F) (hFs : tsupport F ⊆ ball 0 3) (hF1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C₁)
    (hF2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C₁ / (R₁ / L)) (hF3 : ∫ z, ‖iteratedFDeriv ℝ 2 F z‖ ^ 2 ≤ C₁ * N)
    (hFQ : ∀ q ∈ Q, ∀ w ∈ ball (L⁻¹ • q) (R₁ / L), fderiv ℝ F w = 0) (i : Fin 2) :
    ‖TW O.W i (resc 0 L F)‖ ≤ 2 * (K₂ Λ (AA C₁) *
      (δ * O.e.real (ball 0 (16 * L)) + δ⁻¹ * N + P.card * κ + P.card * (d ^ 2 / R₁))) := by
  have hτ := c.hτ
  have hd := c.hd
  have hR : 0 < R₁ := by linarith [c.hdR]
  have hL : 0 < L := by linarith
  have hFc : HasCompactSupport F := compactSupport_of_ball hFs
  have hAA : 4 * C₁ ≤ AA C₁ := by unfold AA; nlinarith [mul_pos pi_pos (pow_pos (show 0 < C₁ by linarith) 2)]
  refine TW_identity O.measurable_W O.norm_W hF hFc 0 hL (fun a b j => ?_) i
  have hbd := (contDiff_blk hF a b).differentiable one_ne_zero
  have hsup : tsupport (blk a b F) ⊆ ball 0 3 := ((tsupport_blk F a b).trans (tsupport_fderiv_subset ℝ)).trans hFs
  have hb1 : ∀ w, ‖fderiv ℝ (blk a b F) w‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 F w‖ + C₁ := fun w => by
    by_cases hw : w ∈ ball (0 : ℂ) 3
    · refine (norm_fderiv_blk hF a b w).trans (add_le_add ?_ (hF1 w))
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hw).le (norm_nonneg _)
    · rw [fderiv_eq_zero_off fun h => hw (hsup h), norm_zero]; positivity
  refine block_bound hΛ c j (by linarith) (by linarith) (contDiff_resc (contDiff_blk hF a b)) ?_ ?_ ?_ ?_ ?_
  · have := tsupport_resc_ball (p := 0) hL hsup
    rwa [mul_comm] at this
  · intro z
    refine (?_ : |blk a b F (L⁻¹ • (z - 0))| ≤ 3 * C₁).trans (by linarith)
    set w := L⁻¹ • (z - 0)
    by_cases hw : w ∈ ball (0 : ℂ) 3
    · refine (abs_blk_le F a b w).trans ?_
      exact mul_le_mul (mem_ball_zero_iff.1 hw).le (hF1 w) (norm_nonneg _) (by norm_num)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hsup h), abs_zero]; positivity
  · intro z
    rw [norm_fderiv_resc hL hbd]
    calc _ ≤ L⁻¹ * (3 * (C₁ / (R₁ / L)) + C₁) := by
          refine mul_le_mul_of_nonneg_left ((hb1 _).trans ?_) (by positivity)
          linarith [hF2 (L⁻¹ • (z - 0))]
      _ = 3 * C₁ / R₁ + C₁ / L := by field_simp
      _ ≤ 3 * C₁ / R₁ + C₁ / R₁ := by gcongr
      _ = 4 * C₁ / R₁ := by ring
      _ ≤ _ := by gcongr
  · rw [integral_sq_fderiv_resc hbd hL]
    have hc2 : Continuous fun w => ‖iteratedFDeriv ℝ 2 F w‖ := (hF.continuous_iteratedFDeriv le_rfl).norm
    have i1 : Integrable fun w => ‖iteratedFDeriv ℝ 2 F w‖ ^ 2 := integrable_sq hc2 (hFc.iteratedFDeriv 2).norm
    have i2 : Integrable ((ball (0 : ℂ) 3).indicator fun _ => 2 * C₁ ^ 2) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    have hbc : Continuous fun w => ‖fderiv ℝ (blk a b F) w‖ :=
      ((contDiff_blk hF a b).continuous_fderiv one_ne_zero).norm
    have i0 := integrable_sq hbc ((compactSupport_of_ball hsup).fderiv ℝ).norm
    calc ∫ w, ‖fderiv ℝ (blk a b F) w‖ ^ 2
        ≤ ∫ w, (18 * ‖iteratedFDeriv ℝ 2 F w‖ ^ 2 + (ball (0 : ℂ) 3).indicator (fun _ => 2 * C₁ ^ 2) w) := by
          refine integral_mono i0 ((i1.const_mul 18).add i2) fun w => ?_
          by_cases hw : w ∈ ball (0 : ℂ) 3
          · simp only [indicator_of_mem hw]
            have := pow_le_pow_left₀ (norm_nonneg _) (hb1 w) 2
            nlinarith [sq_nonneg (3 * ‖iteratedFDeriv ℝ 2 F w‖ - C₁)]
          · simp only [indicator_of_notMem hw]
            rw [fderiv_eq_zero_off fun h => hw (hsup h), norm_zero, zero_pow two_ne_zero]; positivity
      _ = 18 * (∫ w, ‖iteratedFDeriv ℝ 2 F w‖ ^ 2) + 2 * C₁ ^ 2 * (π * 3 ^ 2) := by
          rw [integral_add (i1.const_mul 18) i2, integral_const_mul, integral_indicator measurableSet_ball,
            setIntegral_const, volume_real_ball 0 (by norm_num)]
          simp only [smul_eq_mul]; ring
      _ ≤ 18 * (C₁ * N) + 2 * C₁ ^ 2 * (π * 3 ^ 2) * N := by
          have : 0 ≤ 2 * C₁ ^ 2 * (π * 3 ^ 2) := by positivity
          nlinarith
      _ ≤ AA C₁ * N := by unfold AA; nlinarith
  · intro q hq z hz
    have : L⁻¹ • (z - 0) ∈ ball (L⁻¹ • q) (R₁ / L) := by
      rw [mem_ball, sub_zero, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hL.le), div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left (mem_ball.1 hz) (inv_pos.2 hL)
    show blk a b F _ = 0
    unfold blk pd
    rw [hFQ q hq _ this]; simp

/-- The difference `φ - F`. -/
lemma TW_small (hΛ : 1 ≤ Λ) (O : OField Λ κ₀ (16 * L)) {δ C₁ : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L)
    (hLδ : 1 ≤ δ * L) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgs : tsupport g ⊆ ball 0 3) (hg0 : ∀ z, |g z| ≤ C₁ * δ)
    (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ 1 + C₁) (i : Fin 2) :
    ‖TW O.W i (resc 0 L g)‖ ≤ (C₀ * Λ * (1 + 2 * C₁) + 2 * Λ) * (δ * O.e.real (ball 0 (16 * L))) +
      18 * π * (1 + C₁) ^ 2 * δ⁻¹ := by
  haveI := O.finite_e
  have hL0 : 0 < L := by linarith
  have hC0 := C₀_nonneg
  have hd := hg.differentiable one_ne_zero
  have hs : tsupport (resc 0 L g) ⊆ ball 0 (L * 3) := tsupport_resc_ball hL0 hgs
  have hcs := compactSupport_of_ball hs
  have hcd : ContDiff ℝ 1 (resc 0 L g) := contDiff_resc hg
  have h1 : ∀ z, ‖fderiv ℝ (resc 0 L g) z‖ ≤ (1 + C₁) * δ := fun z => by
    rw [norm_fderiv_resc hL0 hd]
    have : L⁻¹ ≤ δ := by rw [inv_le_iff_one_le_mul₀ hL0]; exact hLδ
    calc _ ≤ δ * (1 + C₁) := mul_le_mul this (hg1 _) (norm_nonneg _) hδ.le
      _ = _ := mul_comm _ _
  have hm := TW_le_one O (by linarith) subset_rfl measurableSet_ball hcd hcs (a := C₁ * δ) (fun z => hg0 _) h1
    (fun y hy => ball_subset_ball' (by have := mem_ball.1 (hs hy); linarith)) i
  have hint : ∫ z, ‖fderiv ℝ (resc 0 L g) z‖ ^ 2 ≤ 9 * π * (1 + C₁) ^ 2 := by
    rw [integral_sq_fderiv_resc hd hL0]
    have h := norm_integral_le_ball (f := fun z => ‖fderiv ℝ g z‖ ^ 2) (p := 0) (r := 3) (B := (1 + C₁) ^ 2)
      (by norm_num) (fun z hz => by rw [fderiv_eq_zero_off fun h => hz (hgs h)]; simp) (fun z => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hg1 z) 2)
    refine (le_abs_self _).trans (h.trans (le_of_eq (by ring)))
  have hH : ∀ j, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ (resc 0 L g) z‖ ≤
      δ * (Λ * O.e.real (ball 0 (16 * L))) + δ⁻¹ * (9 * π * (1 + C₁) ^ 2) := fun j => by
    refine (H_le O subset_rfl measurableSet_ball (g := fun z => ‖fderiv ℝ (resc 0 L g) z‖)
      (hcd.continuous_fderiv one_ne_zero).norm (hcs.fderiv ℝ).norm (fun z => norm_nonneg _)
      (fun z hz => by
        rw [fderiv_eq_zero_off fun h => hz (ball_subset_ball (by linarith) (hs h)), norm_zero]) hδ i j).trans ?_
    have := mul_le_mul_of_nonneg_left hint (inv_pos.2 hδ).le
    linarith
  rw [Fin.sum_univ_two] at hm
  have := hH 0
  have := hH 1
  refine hm.trans ?_
  have e : C₀ * Λ * (C₁ * δ + (1 + C₁) * δ) * O.e.real (ball 0 (16 * L)) =
      C₀ * Λ * (1 + 2 * C₁) * (δ * O.e.real (ball 0 (16 * L))) := by ring
  rw [e]; linarith

set_option maxHeartbeats 1600000 in
theorem weak_bound (hI : NodeI) (hΛ : 1 ≤ Λ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ κ₀ : ℝ → ℝ, (∀ τ, 0 < κ₀ τ) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ t₁ L₀ : ℝ, 0 < t₁ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ O : OField Λ κ₀ (16 * L),
      O.e.real (ball 0 (16 * L)) ≤ t₁ * L → ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → tsupport φ ⊆ ball 0 2 →
        (∀ z, ‖fderiv ℝ φ z‖ ≤ 1) → (∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ 1) → ∀ i,
          ‖TW O.W i (resc 0 L φ)‖ ≤ K * (δ * O.e.real (ball 0 (16 * L)) + δ⁻¹) := by
  obtain ⟨C₁, hC₁, hI⟩ := hI
  have hC0 := C₀_nonneg
  have hCχ := one_le_Cχ
  have hK2 : 0 ≤ K₂ Λ (AA C₁) := by unfold K₂ K₁ AA; positivity
  refine ⟨C₀ * Λ * (1 + 2 * C₁) + 2 * Λ + 18 * π * (1 + C₁) ^ 2 + 8 * K₂ Λ (AA C₁), by positivity, ?_⟩
  intro κ₀ hκ₀ δ hδ hδ1
  obtain ⟨τ, hτ, hθ⟩ := exists_tau hδ hδ1
  set k : ℝ := min (κ₀ τ) 1 with hk
  have hk0 : 0 < k := lt_min (hκ₀ τ) one_pos
  have hk1 : k ≤ 1 := min_le_right _ _
  set κ : ℝ := δ * k with hκdef
  have hκ : 0 < κ := by positivity
  have hκkk : κ ≤ k := by rw [hκdef]; nlinarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((δ * κ) ^ 2)⁻¹
  have hm' : 1 ≤ m * (δ * κ) ^ 2 := by
    rwa [inv_le_iff_one_le_mul₀ (by positivity)] at hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hm'
    · exact h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set d : ℝ := 8 ^ m * (100 * τ) with hd
  have hd100 : 100 * τ ≤ d := by
    have : (1 : ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
    rw [hd]; nlinarith
  have hd0 : 0 < d := by linarith
  set R₁ : ℝ := 2 * d + d ^ 2 / (δ * k) with hR₁
  have hR2 : 2 * d ≤ R₁ := by rw [hR₁]; have : 0 ≤ d ^ 2 / (δ * k) := by positivity
                              linarith
  have hR3 : d ^ 2 / R₁ ≤ δ * k := by
    rw [div_le_iff₀ (by linarith)]
    have : d ^ 2 / (δ * k) ≤ R₁ := by rw [hR₁]; linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hR0 : 0 < R₁ := by linarith
  refine ⟨δ * (m * κ ^ 2) / (2 * C₁ * R₁), 2 * C₁ * R₁ / δ, by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ hδ]; nlinarith
  intro L hL O hE φ hφ hφs hφ1 hφ2 i
  haveI := O.finite_e
  have hLR : 2 * C₁ * R₁ ≤ δ * L := by rwa [div_le_iff₀ hδ, mul_comm L] at hL
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hR1L : R₁ ≤ δ * L := by nlinarith
  have hRL : R₁ ≤ L := by nlinarith
  obtain ⟨Q, P, ϱ, hQ, hP, hQc, hPc, hϱ, hdisj, hcov⟩ := comb O.e (τ := τ) (k := k) (κ := κ) (L := L) (m := m) hτ hκ
    (by nlinarith) hm1 (by linarith)
  set E := O.e.real (ball 0 (16 * L)) with hEdef
  have hE0 : 0 ≤ E := measureReal_nonneg
  have c : Cfg O τ κ k d R₁ δ Q P ϱ := ⟨hτ, hδ, hδ1, hθ, hκ, by linarith, by nlinarith, min_le_left _ _, hd100,
    by linarith, hR2, hP, hϱ, hdisj, hcov⟩
  classical
  set Y : Finset ℂ := Q.image fun q => L⁻¹ • q with hY
  have hYc : (Y.card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_image_le
  have hQN : C₁ * (Q.card + 1) * (R₁ / L) ≤ δ := by
    have h1 : (Q.card : ℝ) * (2 * C₁ * R₁) ≤ δ * L := by
      have h2 := hQc.trans hE
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
      have h3 : 0 < (m : ℝ) * κ ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ h3
      linarith
    rw [mul_div_assoc', div_le_iff₀ hL0]
    linarith
  obtain ⟨F, hF, hFs, hF0, hF1, hF2, hF3, hF4⟩ := hI φ hφ hφs hφ1 hφ2 Y (R₁ / L) δ (by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have := mem_ball_zero_iff.1 (hQ q hq)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le), inv_mul_lt_iff₀ hL0]; linarith) (by positivity) hδ1 (by
      refine le_trans ?_ hQN
      gcongr)
  have hTF := TW_F hΛ c hRL hC₁ (N := Q.card + 1) (by linarith [(Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card)])
    hF hFs hF1 hF2 (hF3.trans (by gcongr)) (fun q hq w hw => hF4 _ (Finset.mem_image_of_mem _ hq) w hw) i
  have hφs3 : tsupport φ ⊆ ball 0 3 := hφs.trans (ball_subset_ball (by norm_num))
  have hφd := hφ.differentiable two_ne_zero
  have hFd := hF.differentiable two_ne_zero
  have hg : ContDiff ℝ 1 (fun z => φ z - F z) := (hφ.sub hF).of_le one_le_two
  have hgs : tsupport (fun z => φ z - F z) ⊆ ball 0 3 := by
    refine (closure_mono (?_ : _ ⊆ tsupport φ ∪ tsupport F)).trans ?_
    · intro z hz
      by_contra h
      rw [mem_union, not_or] at h
      exact hz (by simp only; rw [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2, sub_zero])
    · rw [((isClosed_tsupport φ).union (isClosed_tsupport F)).closure_eq]; exact union_subset hφs3 hFs
  have hTg := TW_small hΛ O hδ (by nlinarith) (by nlinarith) hg hgs
    (fun z => by rw [abs_sub_comm]; exact hF0 z) (fun z => by
      have : fderiv ℝ (fun z => φ z - F z) z = fderiv ℝ φ z - fderiv ℝ F z := fderiv_fun_sub (hφd z) (hFd z)
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hφ1 z) (hF1 z))) i
  have hsplit : TW O.W i (resc 0 L φ) = TW O.W i (resc 0 L fun z => φ z - F z) + TW O.W i (resc 0 L F) := by
    rw [← TW_add O.measurable_W O.norm_W i (contDiff_resc hg) (compactSupport_of_ball (tsupport_resc_ball hL0 hgs))
      ((contDiff_resc hF).of_le one_le_two) (compactSupport_of_ball (tsupport_resc_ball hL0 hFs))]
    congr 1; funext z; simp [resc]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hTg hTF).trans ?_)
  -- the bracket of `block_bound`
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  have b1 : δ⁻¹ * Q.card ≤ δ * E := by
    rw [inv_mul_le_iff₀ hδ]
    have h3 : 0 < (m : ℝ) * κ ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    calc _ ≤ E := hQc
      _ ≤ E * (m * (δ * κ) ^ 2) := le_mul_of_one_le_right hE0 hm'
      _ = _ := by ring
  have b2 : P.card * κ ≤ δ * E := by
    calc P.card * κ = δ * (P.card * k) := by rw [hκdef]; ring
      _ ≤ _ := by gcongr
  have b3 : P.card * (d ^ 2 / R₁) ≤ δ * E := by
    calc P.card * (d ^ 2 / R₁) ≤ P.card * (δ * k) := by gcongr
      _ = δ * (P.card * k) := by ring
      _ ≤ _ := by gcongr
  have b4 : δ * E + δ⁻¹ * (Q.card + 1) + P.card * κ + P.card * (d ^ 2 / R₁) ≤ 4 * (δ * E + δ⁻¹) := by linarith
  have b5 := mul_le_mul_of_nonneg_left b4 hK2
  have hδE : 0 ≤ δ * E := by positivity
  have b6 : (C₀ * Λ * (1 + 2 * C₁) + 2 * Λ) * (δ * E) ≤ (C₀ * Λ * (1 + 2 * C₁) + 2 * Λ) * (δ * E + δ⁻¹) := by
    gcongr; linarith
  have b7 : 18 * π * (1 + C₁) ^ 2 * δ⁻¹ ≤ 18 * π * (1 + C₁) ^ 2 * (δ * E + δ⁻¹) := by gcongr; linarith
  linarith

end Paper3.SqrtLimit.G
