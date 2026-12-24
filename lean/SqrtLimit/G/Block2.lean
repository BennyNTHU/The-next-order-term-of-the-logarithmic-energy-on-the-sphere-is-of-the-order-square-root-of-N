import SqrtLimit.G.Block

/-!
# Node G, part 6: the estimate for one block, conclusion (Step 4)

`ψ = ψ₀ + Σ_p χ_p ψ`; `ψ₀` is supported in good points, and `∫W ∂_j(χ_pψ) = ψ(p) ∫W ∂_jχ_p + O(Λ d²/R₁)`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {L : ℝ}

/-- One term of the localisation at `p`. -/
lemma TW_chi_mul (hΛ : 1 ≤ Λ) {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ} {ϱ : ℂ → ℝ}
    (c : Cfg O τ κ k d R₁ δ Q P ϱ) {p : ℂ} (hp : p ∈ P) (j : Fin 2) {A : ℝ} (hA : 0 ≤ A) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (h0 : ∀ z, |ψ z| ≤ A) (h1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ A / R₁) :
    ‖TW O.W j (fun z => chi p (ϱ p) z * ψ z)‖ ≤ A * (K₁ Λ * κ) + 12 * π * Λ * Cχ * A * (d ^ 2 / R₁) := by
  obtain ⟨g1, g2, g3⟩ := c.hϱ p hp
  have hτ := c.hτ
  have hϱ : 0 < ϱ p := by linarith
  have hR : 0 < R₁ := by linarith [c.hdR, c.hd]
  have hC := one_le_Cχ
  have hχ : ContDiff ℝ 1 (chi p (ϱ p)) := contDiff_chi
  have hχc : HasCompactSupport (chi p (ϱ p)) := compactSupport_of_ball (tsupport_chi hϱ)
  have hs := integrable_mul_field O.measurable_W O.norm_W (continuous_pd hχ j) (compactSupport_pd hχc j)
  have hm := integrable_mul_field O.measurable_W O.norm_W (continuous_pd (hχ.mul hψ) j)
    (compactSupport_pd (hχc.mul_right (f' := ψ)) j)
  have e : TW O.W j (fun z => chi p (ϱ p) z * ψ z) = (ψ p : ℂ) * TW O.W j (chi p (ϱ p)) +
      ∫ z, (((pd j (chi p (ϱ p)) z * (ψ z - ψ p) + chi p (ϱ p) z * pd j ψ z : ℝ)) : ℂ) * O.W z := by
    have : ∀ z, (((pd j (chi p (ϱ p)) z * (ψ z - ψ p) + chi p (ϱ p) z * pd j ψ z : ℝ)) : ℂ) * O.W z =
        ((pd j (fun z => chi p (ϱ p) z * ψ z) z : ℝ) : ℂ) * O.W z -
          (ψ p : ℂ) * (((pd j (chi p (ϱ p)) z : ℝ) : ℂ) * O.W z) := fun z => by
      rw [pd_mul hχ hψ]; push_cast; ring
    simp only [this]
    have e2 := integral_sub hm (hs.const_mul (ψ p : ℂ))
    rw [integral_const_mul] at e2
    unfold TW
    refine Eq.trans ?_ (congrArg _ e2.symm)
    ring
  have hrest : ‖∫ z, (((pd j (chi p (ϱ p)) z * (ψ z - ψ p) + chi p (ϱ p) z * pd j ψ z : ℝ)) : ℂ) * O.W z‖ ≤
      3 * Λ * Cχ * A / R₁ * (π * (2 * ϱ p) ^ 2) := by
    refine norm_integral_le_ball (p := p) (by positivity) (fun z hz => ?_) (fun z => ?_)
    · have e1 : pd j (chi p (ϱ p)) z = 0 := by unfold pd; rw [ann_subset_or hϱ hz]; simp
      rw [e1, chi_zero hϱ hz]; simp
    · rw [norm_mul, Complex.norm_real]
      have hval : ‖pd j (chi p (ϱ p)) z * (ψ z - ψ p) + chi p (ϱ p) z * pd j ψ z‖ ≤ 3 * Cχ * A / R₁ := by
        by_cases hz : z ∈ ball p (2 * ϱ p)
        · have t1 : |pd j (chi p (ϱ p)) z| ≤ Cχ / ϱ p := (abs_pd_le _ _ _).trans (norm_fderiv_chi hϱ z)
          have t2 : |ψ z - ψ p| ≤ A / R₁ * (2 * ϱ p) := by
            have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (s := univ) (x := p) (y := z)
              (fun x _ => hψ.differentiable one_ne_zero x) (fun x _ => h1 x) convex_univ (mem_univ _) (mem_univ _)
            refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
          have t3 : |chi p (ϱ p) z| ≤ 1 := by rw [abs_of_nonneg (chi_nonneg z)]; exact chi_le_one z
          have t4 : |pd j ψ z| ≤ A / R₁ := (abs_pd_le _ _ _).trans (h1 z)
          calc _ ≤ |pd j (chi p (ϱ p)) z| * |ψ z - ψ p| + |chi p (ϱ p) z| * |pd j ψ z| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ Cχ / ϱ p * (A / R₁ * (2 * ϱ p)) + 1 * (A / R₁) :=
                add_le_add (mul_le_mul t1 t2 (abs_nonneg _) (by positivity))
                  (mul_le_mul t3 t4 (abs_nonneg _) zero_le_one)
            _ = (2 * Cχ + 1) * (A / R₁) := by field_simp
            _ ≤ (3 * Cχ) * (A / R₁) := by gcongr; linarith
            _ = _ := by ring
        · have e1 : pd j (chi p (ϱ p)) z = 0 := by unfold pd; rw [ann_subset_or hϱ hz]; simp
          rw [e1, chi_zero hϱ hz]; simp; positivity
      calc _ ≤ 3 * Cχ * A / R₁ * Λ := mul_le_mul hval (O.norm_W z) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hrest.trans ?_))
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (h0 p) (TW_chi hΛ c hp j) (norm_nonneg _) hA
  · have : (ϱ p) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hϱ.le (by linarith) 2
    calc 3 * Λ * Cχ * A / R₁ * (π * (2 * ϱ p) ^ 2) = 12 * π * Λ * Cχ * A * ((ϱ p) ^ 2 / R₁) := by ring
      _ ≤ _ := by gcongr

/-- The constant of `block_bound`. -/
def K₂ (Λ A : ℝ) : ℝ :=
  3 * C₀ * Λ * Cχ * A + 2 * Λ + 2 * A + 2 * A * (Λ + 4 * π * Cχ ^ 2) + A * K₁ Λ + 12 * π * Λ * Cχ * A

/-- At most one of the disks `B(p, 2ϱ_p)` contains `z`. -/
lemma sum_single {E : Type*} [AddCommMonoid E] {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ}
    {ϱ : ℂ → ℝ} (c : Cfg O τ κ k d R₁ δ Q P ϱ) (g : ℂ → E) (z : ℂ) (hg : ∀ p ∈ P, z ∉ ball p (2 * ϱ p) → g p = 0) :
    (∑ p ∈ P, g p = 0) ∨ ∃ p ∈ P, z ∈ ball p (2 * ϱ p) ∧ ∑ p ∈ P, g p = g p := by
  by_cases h : ∃ p ∈ P, z ∈ ball p (2 * ϱ p)
  · obtain ⟨p, hp, hz⟩ := h
    refine Or.inr ⟨p, hp, hz, Finset.sum_eq_single_of_mem p hp fun p' hp' hne => hg p' hp' fun hz' => ?_⟩
    exact disjoint_left.1 (c.hdisj p hp p' hp' hne.symm) hz hz'
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun p hp => hg p hp (h p hp))

theorem block_bound (hΛ : 1 ≤ Λ) {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ} {ϱ : ℂ → ℝ}
    (c : Cfg O τ κ k d R₁ δ Q P ϱ) (j : Fin 2) {A N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ ball 0 (3 * L)) (h0 : ∀ z, |ψ z| ≤ A)
    (h1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ A / R₁) (h2 : ∫ z, ‖fderiv ℝ ψ z‖ ^ 2 ≤ A * N)
    (hQ : ∀ q ∈ Q, ∀ z ∈ ball q R₁, ψ z = 0) :
    ‖TW O.W j ψ‖ ≤ K₂ Λ A * (δ * O.e.real (ball 0 (16 * L)) + δ⁻¹ * N + P.card * κ + P.card * (d ^ 2 / R₁)) := by
  haveI := O.finite_e
  have hτ := c.hτ
  have hκ := c.hκ
  have hδ := c.hδ
  have hd := c.hd
  have hdL := c.hdL
  have hR : 0 < R₁ := by linarith [c.hdR]
  have hC := one_le_Cχ
  have hC0 := C₀_nonneg
  have hϱ : ∀ p ∈ P, 0 < ϱ p := fun p hp => by linarith [(c.hϱ p hp).1]
  set E := O.e.real (ball 0 (16 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  have hψc : HasCompactSupport ψ := compactSupport_of_ball hs
  have hχψ : ∀ p, ContDiff ℝ 1 (fun z => chi p (ϱ p) z * ψ z) := fun p => contDiff_chi.mul hψ
  have hχψc : ∀ p, HasCompactSupport (fun z => chi p (ϱ p) z * ψ z) := fun p => hψc.mul_left
  set ψ₀ : ℂ → ℝ := fun z => (1 - ∑ p ∈ P, chi p (ϱ p) z) * ψ z with hψ₀
  have hX : ContDiff ℝ 1 (fun z => 1 - ∑ p ∈ P, chi p (ϱ p) z) :=
    contDiff_const.sub (ContDiff.sum fun p _ => contDiff_chi)
  have hψ₀d : ContDiff ℝ 1 ψ₀ := hX.mul hψ
  have hψ₀s : tsupport ψ₀ ⊆ tsupport ψ := tsupport_mono' fun z hz => by simp [hψ₀, hz]
  have hψ₀c : HasCompactSupport ψ₀ := compactSupport_of_ball (hψ₀s.trans hs)
  -- decomposition
  have hdec : TW O.W j ψ = TW O.W j ψ₀ + ∑ p ∈ P, TW O.W j (fun z => chi p (ϱ p) z * ψ z) := by
    rw [← TW_finset_sum O.measurable_W O.norm_W j P (fun p z => chi p (ϱ p) z * ψ z) (fun p _ => hχψ p)
      (fun p _ => hχψc p), ← TW_add O.measurable_W O.norm_W j hψ₀d hψ₀c (ContDiff.sum fun p _ => hχψ p) ?_]
    · congr 1; funext z; rw [hψ₀]; simp only; rw [← Finset.sum_mul]; ring
    · exact compactSupport_of_ball ((tsupport_mono' (f := ψ) fun z hz => by simp [hz]).trans hs)
  -- the size of `ψ₀`
  have hXle : ∀ z, |1 - ∑ p ∈ P, chi p (ϱ p) z| ≤ 1 := fun z => by
    rcases sum_single c (fun p => chi p (ϱ p) z) z (fun p hp hz => chi_zero (hϱ p hp) hz) with h | ⟨p, -, -, h⟩
    · rw [h]; simp
    · rw [h, abs_le]; constructor <;> linarith [chi_nonneg (p := p) (ϱ := ϱ p) z, chi_le_one (p := p) (ϱ := ϱ p) z]
  have hψ₀0 : ∀ z, |ψ₀ z| ≤ A := fun z => by
    rw [hψ₀]; simp only; rw [abs_mul]
    calc _ ≤ 1 * A := mul_le_mul (hXle z) (h0 z) (abs_nonneg _) zero_le_one
      _ = A := one_mul A
  have hψ₀1 : ∀ z, ‖fderiv ℝ ψ₀ z‖ ≤ ‖fderiv ℝ ψ z‖ + A * ∑ p ∈ P, ‖fderiv ℝ (chi p (ϱ p)) z‖ := fun z => by
    refine (norm_fderiv_mul hX hψ z).trans (add_le_add ?_ ?_)
    · calc _ ≤ 1 * ‖fderiv ℝ ψ z‖ := mul_le_mul_of_nonneg_right (hXle z) (norm_nonneg _)
        _ = _ := one_mul _
    · refine mul_le_mul (h0 z) ?_ (norm_nonneg _) hA
      have e1 : fderiv ℝ (fun z => 1 - ∑ p ∈ P, chi p (ϱ p) z) z = -∑ p ∈ P, fderiv ℝ (chi p (ϱ p)) z := by
        rw [fderiv_const_sub, fderiv_fun_sum fun p _ => contDiff_chi.differentiable one_ne_zero z]
      rw [e1, norm_neg]; exact norm_sum_le _ _
  have hDχ : ∀ z, ∑ p ∈ P, ‖fderiv ℝ (chi p (ϱ p)) z‖ ≤ Cχ / τ := fun z => by
    rcases sum_single c (fun p => ‖fderiv ℝ (chi p (ϱ p)) z‖) z
      (fun p hp hz => by rw [ann_subset_or (hϱ p hp) hz, norm_zero]) with h | ⟨p, hp, -, h⟩
    · rw [h]; positivity
    · rw [h]
      refine (norm_fderiv_chi (hϱ p hp) z).trans ?_
      have := (c.hϱ p hp).1
      gcongr; linarith
  have hb : ∀ z, ‖fderiv ℝ ψ₀ z‖ ≤ 2 * Cχ * A / τ := fun z => by
    refine (hψ₀1 z).trans ?_
    have t1 : A / R₁ ≤ A / τ := by gcongr; linarith [c.hdR]
    have t2 := mul_le_mul_of_nonneg_left (hDχ z) hA
    have t3 : A / τ ≤ Cχ * A / τ := by gcongr; nlinarith
    calc _ ≤ Cχ * A / τ + A * (Cχ / τ) := by linarith [h1 z]
      _ = _ := by ring
  -- the support of `ψ₀` consists of good points
  have hgood : ∀ y ∈ tsupport ψ₀, ball y (8 * τ) ⊆ ball 0 (16 * L) ∧ O.e.real (ball y (8 * τ)) ≤ κ₀ τ := by
    intro y hy
    have hy3 := mem_ball.1 (hs (hψ₀s hy))
    refine ⟨ball_subset_ball' (by linarith), ?_⟩
    refine le_trans ?_ c.hk
    by_contra hbad
    rw [not_le] at hbad
    refine absurd hy (notMem_tsupport_iff_eventuallyEq.2 ?_)
    rcases c.hcov y (mem_ball.2 (by linarith)) hbad with ⟨q, hq, hyq⟩ | ⟨p, hp, hyp⟩
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 (hyq.trans_le c.hdR))] with z hz
      simp [hψ₀, hQ q hq z hz]
    · have hp0 := hϱ p hp
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 (show dist y p < 6 / 5 * ϱ p by linarith))] with z hz
      have hz2 : z ∈ ball p (2 * ϱ p) := ball_subset_ball (by linarith) hz
      have : ∑ p ∈ P, chi p (ϱ p) z = 1 := by
        rw [Finset.sum_eq_single_of_mem p hp fun p' hp' hne => chi_zero (hϱ p' hp') fun hz' =>
          disjoint_left.1 (c.hdisj p hp p' hp' hne.symm) hz2 hz', chi_one hp0 (mem_ball.1 hz).le]
      simp [hψ₀, this]
  have hmain := TW_le_tau O (by linarith) hτ subset_rfl measurableSet_ball hψ₀d hψ₀c hψ₀0 hb hgood j
  rw [← hE] at hmain
  -- the terms with `H`
  have hH : ∀ i j, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ ψ₀ z‖ ≤
      δ * (Λ * E) + δ⁻¹ * (A * N) + A * (P.card * ((Λ + 4 * π * Cχ ^ 2) * κ)) := fun i j => by
    have b1 := H_le O subset_rfl measurableSet_ball (g := fun z => ‖fderiv ℝ ψ z‖)
      (hψ.continuous_fderiv one_ne_zero).norm (hψc.fderiv ℝ).norm (fun z => norm_nonneg _)
      (fun z hz => by
        rw [fderiv_eq_zero_off fun h => hz (ball_subset_ball (by linarith) (hs h)), norm_zero]) hδ i j
    have b2 : ∀ p ∈ P, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ (chi p (ϱ p)) z‖ ≤ (Λ + 4 * π * Cχ ^ 2) * κ := fun p hp => by
      have hp0 := hϱ p hp
      have h5 := H_le O (ann_subset c hp) (measurableSet_ann _ _) (g := fun z => ‖fderiv ℝ (chi p (ϱ p)) z‖)
        (contDiff_chi.continuous_fderiv one_ne_zero).norm
        ((compactSupport_of_ball (tsupport_chi hp0)).fderiv ℝ).norm (fun z => norm_nonneg _)
        (fun z hz => by rw [fderiv_chi_zero hp0 hz, norm_zero]) (inv_pos.2 hκ) i j
      have h6 := integral_sq_le (p := p) hp0 (g := fun z => ‖fderiv ℝ (chi p (ϱ p)) z‖) (c := Cχ)
        (fun z hz => by rw [ann_subset_or hp0 hz, norm_zero])
        (fun z => by rw [abs_norm]; exact norm_fderiv_chi hp0 z)
      have h7 : κ⁻¹ * (Λ * O.e.real (ann p (ϱ p))) ≤ Λ * κ := by
        have := (c.hϱ p hp).2.2
        calc κ⁻¹ * (Λ * O.e.real (ann p (ϱ p))) ≤ κ⁻¹ * (Λ * κ ^ 2) := by gcongr
          _ = Λ * κ := by field_simp
      have h8 := mul_le_mul_of_nonneg_left h6 hκ.le
      rw [inv_inv] at h5
      calc _ ≤ _ := h5
        _ ≤ Λ * κ + κ * (4 * π * Cχ ^ 2) := add_le_add h7 h8
        _ = _ := by ring
    have hi : ∀ {g : ℂ → ℝ}, Continuous g → HasCompactSupport g → Integrable fun z => ‖O.H i j z‖ * g z :=
      fun {g} hg hgc => Integrable.bdd_mul (c := Λ) (hg.integrable_of_hasCompactSupport hgc)
        (O.measurable_H i j).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by rw [norm_norm]; exact O.norm_H i j z)
    have i1 := hi (hψ.continuous_fderiv one_ne_zero).norm (hψc.fderiv ℝ).norm
    have i2 : ∀ p ∈ P, Integrable fun z => ‖O.H i j z‖ * ‖fderiv ℝ (chi p (ϱ p)) z‖ := fun p hp =>
      hi (contDiff_chi.continuous_fderiv one_ne_zero).norm
        ((compactSupport_of_ball (tsupport_chi (hϱ p hp))).fderiv ℝ).norm
    have i3 := integrable_finsetSum P i2
    have i0 := hi (hψ₀d.continuous_fderiv one_ne_zero).norm (hψ₀c.fderiv ℝ).norm
    calc ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ ψ₀ z‖
        ≤ ∫ z, (‖O.H i j z‖ * ‖fderiv ℝ ψ z‖ + A * ∑ p ∈ P, ‖O.H i j z‖ * ‖fderiv ℝ (chi p (ϱ p)) z‖) := by
          refine integral_mono i0 (i1.add (i3.const_mul A)) fun z => ?_
          have := mul_le_mul_of_nonneg_left (hψ₀1 z) (norm_nonneg (O.H i j z))
          simp only
          rw [← Finset.mul_sum]; linarith
      _ = (∫ z, ‖O.H i j z‖ * ‖fderiv ℝ ψ z‖) + A * ∑ p ∈ P, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ (chi p (ϱ p)) z‖ := by
          rw [integral_add i1 (i3.const_mul A), integral_const_mul, integral_finsetSum _ i2]
      _ ≤ (δ * (Λ * E) + δ⁻¹ * (A * N)) + A * (P.card * ((Λ + 4 * π * Cχ ^ 2) * κ)) := by
          refine add_le_add (b1.trans ?_) (mul_le_mul_of_nonneg_left ?_ hA)
          · have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hδ).le
            linarith
          · calc _ ≤ ∑ p ∈ P, (Λ + 4 * π * Cχ ^ 2) * κ := Finset.sum_le_sum b2
              _ = _ := by simp
  have hE1 : C₀ * (Λ * (1 + log τ) ^ 2) * (A / τ + 2 * Cχ * A / τ) * E ≤ 3 * C₀ * Λ * Cχ * A * (δ * E) := by
    have h5 : A / τ + 2 * Cχ * A / τ ≤ 3 * Cχ * A / τ := by
      rw [← add_div]; gcongr; nlinarith
    calc _ ≤ C₀ * (Λ * (δ * τ)) * (3 * Cχ * A / τ) * E := by have := c.hθ; gcongr
      _ = _ := by field_simp
  have hsum : ‖∑ p ∈ P, TW O.W j (fun z => chi p (ϱ p) z * ψ z)‖ ≤
      P.card * (A * (K₁ Λ * κ) + 12 * π * Λ * Cχ * A * (d ^ 2 / R₁)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp => TW_chi_mul hΛ c hp j hA hψ h0 h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hdec]
  refine (norm_add_le _ _).trans ((add_le_add hmain hsum).trans ?_)
  rw [Fin.sum_univ_two]
  have hK1 : 0 ≤ K₁ Λ := by unfold K₁; positivity
  -- bookkeeping
  have x1 : 0 ≤ δ * E := by positivity
  have x2 : 0 ≤ δ⁻¹ * N := by positivity
  have x3 : 0 ≤ (P.card : ℝ) * κ := by positivity
  have x4 : 0 ≤ (P.card : ℝ) * (d ^ 2 / R₁) := by positivity
  have c1 : 3 * C₀ * Λ * Cχ * A + 2 * Λ ≤ K₂ Λ A := by
    unfold K₂
    have : 0 ≤ 2 * A + 2 * A * (Λ + 4 * π * Cχ ^ 2) + A * K₁ Λ + 12 * π * Λ * Cχ * A := by positivity
    linarith
  have c2 : 2 * A ≤ K₂ Λ A := by
    unfold K₂
    have : 0 ≤ 3 * C₀ * Λ * Cχ * A + 2 * Λ + 2 * A * (Λ + 4 * π * Cχ ^ 2) + A * K₁ Λ + 12 * π * Λ * Cχ * A := by
      positivity
    linarith
  have c3 : 2 * A * (Λ + 4 * π * Cχ ^ 2) + A * K₁ Λ ≤ K₂ Λ A := by
    unfold K₂
    have : 0 ≤ 3 * C₀ * Λ * Cχ * A + 2 * Λ + 2 * A + 12 * π * Λ * Cχ * A := by positivity
    linarith
  have c4 : 12 * π * Λ * Cχ * A ≤ K₂ Λ A := by
    unfold K₂
    have : 0 ≤ 3 * C₀ * Λ * Cχ * A + 2 * Λ + 2 * A + 2 * A * (Λ + 4 * π * Cχ ^ 2) + A * K₁ Λ := by positivity
    linarith
  have y1 := mul_le_mul_of_nonneg_right c1 x1
  have y2 := mul_le_mul_of_nonneg_right c2 x2
  have y3 := mul_le_mul_of_nonneg_right c3 x3
  have y4 := mul_le_mul_of_nonneg_right c4 x4
  have z1 := hH j 0
  have z2 := hH j 1
  linarith

end Paper3.SqrtLimit.G
