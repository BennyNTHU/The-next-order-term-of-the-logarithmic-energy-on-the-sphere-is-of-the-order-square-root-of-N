import SqrtLimit.G.Field
import SqrtLimit.G.Combi

/-!
# Node G, part 5: the estimate for one block (Step 4)

`Cfg`: the configuration of bad points with all constants. `block_bound`: for a `C¹` function `ψ` with `|ψ| ≤ A`,
`|Dψ| ≤ A/R₁`, `∫|Dψ|² ≤ A N`, that vanishes near the points of `Q`,
`|∫ W ∂_jψ| ≤ C (δ E + N/δ + κ #P + #P d²/R₁)`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

/-! ## The cutoff functions -/

/-- `1` on `B(0,6/5)`, supported in `closedBall 0 (19/10)`. -/
def bχ : ContDiffBump (0 : ℂ) := ⟨6 / 5, 19 / 10, by norm_num, by norm_num⟩

lemma contDiff_bχ {n : ℕ∞} : ContDiff ℝ n (bχ : ℂ → ℝ) := bχ.contDiff

lemma exists_Cχ : ∃ C : ℝ, 1 ≤ C ∧ (∀ z, ‖fderiv ℝ bχ z‖ ≤ C) ∧ ∀ z, ‖iteratedFDeriv ℝ 2 bχ z‖ ≤ C :=
  exists_bound (contDiff_bχ (n := 2)) bχ.hasCompactSupport

/-- The bound for the derivatives of the cutoff. -/
def Cχ : ℝ := exists_Cχ.choose

lemma one_le_Cχ : 1 ≤ Cχ := exists_Cχ.choose_spec.1

lemma tsupport_bχ : tsupport (bχ : ℂ → ℝ) = closedBall 0 (19 / 10) := bχ.tsupport_eq

lemma tsupport_fderiv_bχ : tsupport (fderiv ℝ (bχ : ℂ → ℝ)) ⊆ {w | 6 / 5 ≤ ‖w‖ ∧ ‖w‖ ≤ 19 / 10} := by
  intro w hw
  refine ⟨?_, ?_⟩
  · have hcl : IsClosed {w : ℂ | 6 / 5 ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
    refine closure_minimal (fun z hz => ?_) hcl hw
    by_contra h
    simp only [mem_setOf_eq, not_le] at h
    refine hz ?_
    have : (bχ : ℂ → ℝ) =ᶠ[nhds z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with y hy
      exact bχ.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [this.fderiv_eq]; simp
  · have := tsupport_fderiv_subset ℝ hw
    rw [tsupport_bχ] at this
    simpa using this

/-- The cutoff at `p` with radius `ϱ`. -/
def chi (p : ℂ) (ϱ : ℝ) : ℂ → ℝ := resc p ϱ bχ

section
variable {p : ℂ} {ϱ : ℝ}

lemma contDiff_chi : ContDiff ℝ 1 (chi p ϱ) := contDiff_resc (contDiff_bχ (n := 1))

lemma tsupport_chi (hϱ : 0 < ϱ) : tsupport (chi p ϱ) ⊆ ball p (2 * ϱ) := by
  have := tsupport_resc_ball (p := p) hϱ (f := bχ) (r := 2) (by
    rw [tsupport_bχ]; exact closedBall_subset_ball (by norm_num))
  rwa [mul_comm] at this

lemma chi_zero (hϱ : 0 < ϱ) {z : ℂ} (hz : z ∉ ball p (2 * ϱ)) : chi p ϱ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_chi hϱ h)

lemma chi_nonneg (z : ℂ) : 0 ≤ chi p ϱ z := bχ.nonneg
lemma chi_le_one (z : ℂ) : chi p ϱ z ≤ 1 := bχ.le_one

lemma chi_one (hϱ : 0 < ϱ) {z : ℂ} (hz : dist z p ≤ 6 / 5 * ϱ) : chi p ϱ z = 1 := by
  refine bχ.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_resc_arg hϱ, div_le_iff₀ hϱ]; exact hz

lemma fderiv_chi_zero (hϱ : 0 < ϱ) {z : ℂ} (hz : z ∉ ann p ϱ) : fderiv ℝ (chi p ϱ) z = 0 := by
  unfold chi
  rw [fderiv_resc ((contDiff_bχ (n := 1)).differentiable one_ne_zero)]
  by_cases h : ϱ⁻¹ • (z - p) ∈ tsupport (fderiv ℝ (bχ : ℂ → ℝ))
  · have h1 := tsupport_fderiv_bχ h
    simp only [mem_setOf_eq, norm_resc_arg hϱ, le_div_iff₀ hϱ, div_le_iff₀ hϱ] at h1
    exact absurd ⟨by linarith, by linarith⟩ hz
  · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]

lemma norm_fderiv_chi (hϱ : 0 < ϱ) (z : ℂ) : ‖fderiv ℝ (chi p ϱ) z‖ ≤ Cχ / ϱ := by
  unfold chi
  rw [norm_fderiv_resc hϱ ((contDiff_bχ (n := 1)).differentiable one_ne_zero), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (exists_Cχ.choose_spec.2.1 _) (by positivity)

lemma ann_subset_or (hϱ : 0 < ϱ) {z : ℂ} (hz : z ∉ ball p (2 * ϱ)) : fderiv ℝ (chi p ϱ) z = 0 :=
  fderiv_eq_zero_off fun h => hz (tsupport_chi hϱ h)

/-- A bound for an integral over `B(p, 2ϱ)` of a square of size `1/ϱ²`. -/
lemma integral_sq_le (hϱ : 0 < ϱ) {g : ℂ → ℝ} {c : ℝ} (h0 : ∀ z, z ∉ ball p (2 * ϱ) → g z = 0)
    (hg : ∀ z, |g z| ≤ c / ϱ) : ∫ z, g z ^ 2 ≤ 4 * π * c ^ 2 := by
  have h := norm_integral_le_ball (f := fun z => g z ^ 2) (p := p) (r := 2 * ϱ) (B := (c / ϱ) ^ 2) (by positivity)
    (fun z hz => by simp [h0 z hz]) (fun z => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hg z) 2)
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  field_simp; ring

end

/-! ## The configuration -/

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {L : ℝ}

/-- The configuration of Step 2 together with the relations between the constants. -/
structure Cfg (O : OField Λ κ₀ (16 * L)) (τ κ k d R₁ δ : ℝ) (Q P : Finset ℂ) (ϱ : ℂ → ℝ) : Prop where
  hτ : 1 ≤ τ
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hθ : (1 + log τ) ^ 2 ≤ δ * τ
  hκ : 0 < κ
  hκ1 : κ ≤ 1
  hκk : κ ^ 2 ≤ k
  hk : k ≤ κ₀ τ
  hd : 100 * τ ≤ d
  hdL : d ≤ L
  hdR : 2 * d ≤ R₁
  hP : ∀ p ∈ P, p ∈ ball (0 : ℂ) (4 * L)
  hϱ : ∀ p ∈ P, 100 * τ ≤ ϱ p ∧ 8 * ϱ p ≤ d ∧ O.e.real (ann p (ϱ p)) ≤ κ ^ 2
  hdisj : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Disjoint (ball p (2 * ϱ p)) (ball p' (2 * ϱ p'))
  hcov : ∀ x ∈ ball (0 : ℂ) (4 * L), k < O.e.real (ball x (8 * τ)) →
    (∃ q ∈ Q, dist x q < 2 * d) ∨ ∃ p ∈ P, dist x p ≤ 11 / 10 * ϱ p

/-- The constant of `TW_chi`. -/
def K₁ (Λ : ℝ) : ℝ := 2 * (5 * C₀ * Λ * Cχ + 2 * Λ + 72 * π * Cχ ^ 2)

lemma ann_subset {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ} {ϱ : ℂ → ℝ}
    (c : Cfg O τ κ k d R₁ δ Q P ϱ) {p : ℂ} (hp : p ∈ P) : ann p (ϱ p) ⊆ ball 0 (16 * L) := fun x hx => by
  have h1 := c.hP p hp
  have h2 := c.hϱ p hp
  have h3 := c.hdL
  have h4 := c.hd
  have h5 := c.hτ
  rw [mem_ball] at *
  linarith [hx.2, dist_triangle x p 0]

/-- The weak derivative tested with a cutoff whose annulus has excess `≤ κ²`. -/
lemma TW_chi (hΛ : 1 ≤ Λ) {O : OField Λ κ₀ (16 * L)} {τ κ k d R₁ δ : ℝ} {Q P : Finset ℂ} {ϱ : ℂ → ℝ}
    (c : Cfg O τ κ k d R₁ δ Q P ϱ) {p : ℂ} (hp : p ∈ P) (j : Fin 2) : ‖TW O.W j (chi p (ϱ p))‖ ≤ K₁ Λ * κ := by
  haveI := O.finite_e
  have hτ := c.hτ
  have hκ := c.hκ
  obtain ⟨h1, h2, h3⟩ := c.hϱ p hp
  have hϱ : 0 < ϱ p := by linarith
  have hC := one_le_Cχ
  have hC0 := C₀_nonneg
  have hb2 : ContDiff ℝ 2 (bχ : ℂ → ℝ) := contDiff_bχ (n := 2)
  have hD1 := exists_Cχ.choose_spec.2.1
  have hD2 := exists_Cχ.choose_spec.2.2
  have hu0 : ∀ a b, ∀ w, |blk a b bχ w| ≤ 2 * Cχ := fun a b w => by
    refine (abs_blk_le _ a b w).trans ?_
    by_cases hw : w ∈ tsupport (fderiv ℝ (bχ : ℂ → ℝ))
    · have := tsupport_fderiv_bχ hw
      exact mul_le_mul (by linarith [this.2]) (hD1 w) (norm_nonneg _) (by norm_num)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero, mul_zero]; positivity
  have hu1 : ∀ a b, ∀ w, ‖fderiv ℝ (blk a b bχ) w‖ ≤ 3 * Cχ := fun a b w => by
    by_cases hw : w ∈ tsupport (fderiv ℝ (bχ : ℂ → ℝ))
    · have := tsupport_fderiv_bχ hw
      refine (norm_fderiv_blk hb2 a b w).trans ?_
      have h5 : ‖w‖ * ‖iteratedFDeriv ℝ 2 bχ w‖ ≤ 2 * Cχ :=
        mul_le_mul (by linarith [this.2]) (hD2 w) (norm_nonneg _) (by norm_num)
      linarith [hD1 w, show Cχ = exists_Cχ.choose from rfl]
    · rw [fderiv_eq_zero_off fun h => hw (tsupport_blk _ a b h), norm_zero]; positivity
  have hann : ∀ a b, ∀ y ∈ tsupport (resc p (ϱ p) (blk a b bχ)),
      6 / 5 * ϱ p ≤ dist y p ∧ dist y p ≤ 19 / 10 * ϱ p := fun a b y hy => by
    have := tsupport_fderiv_bχ (tsupport_blk _ a b (tsupport_resc _ _ _ hy))
    simpa only [mem_setOf_eq, norm_resc_arg hϱ, le_div_iff₀ hϱ, div_le_iff₀ hϱ] using this
  have hin : ∀ a b, ∀ y ∈ tsupport (resc p (ϱ p) (blk a b bχ)), y ∈ ann p (ϱ p) := fun a b y hy => by
    obtain ⟨h5, h6⟩ := hann a b y hy
    exact ⟨by linarith, by linarith⟩
  have hcs : ∀ a b, HasCompactSupport (resc p (ϱ p) (blk a b bχ)) := fun a b =>
    compactSupport_of_ball (p := p) (r := 8 * ϱ p) fun y hy => (hin a b y hy).2
  have hcd : ∀ a b, ContDiff ℝ 1 (resc p (ϱ p) (blk a b bχ)) := fun a b => contDiff_resc (contDiff_blk hb2 a b)
  have hder : ∀ a b, ∀ z, ‖fderiv ℝ (resc p (ϱ p) (blk a b bχ)) z‖ ≤ 3 * Cχ / ϱ p := fun a b z => by
    rw [norm_fderiv_resc hϱ ((contDiff_blk hb2 a b).differentiable one_ne_zero), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hu1 a b _) (by positivity)
  have hB : ∀ a b j, ‖TW O.W j (resc p (ϱ p) (blk a b bχ))‖ ≤ K₁ Λ * κ / 2 := by
    intro a b j
    have hsub := ann_subset c hp
    have hmain := TW_le_tau O (by linarith) hτ hsub (measurableSet_ann _ _) (hcd a b) (hcs a b)
      (a := 2 * Cχ) (b := 3 * Cχ / ϱ p) (fun z => hu0 a b _) (hder a b) (fun y hy => by
        obtain ⟨h5, h6⟩ := hann a b y hy
        have h7 : ball y (8 * τ) ⊆ ann p (ϱ p) := fun w hw => by
          rw [mem_ball] at hw
          exact ⟨by linarith [dist_triangle_left y p w], by linarith [dist_triangle w y p]⟩
        exact ⟨h7, (measureReal_mono h7).trans (h3.trans (c.hκk.trans c.hk))⟩) j
    have hH : ∀ i j, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ (resc p (ϱ p) (blk a b bχ)) z‖ ≤
        Λ * κ + 36 * π * Cχ ^ 2 * κ := fun i j => by
      have h5 := H_le O hsub (measurableSet_ann _ _) (g := fun z => ‖fderiv ℝ (resc p (ϱ p) (blk a b bχ)) z‖)
        ((hcd a b).continuous_fderiv one_ne_zero).norm ((hcs a b).fderiv ℝ).norm (fun z => norm_nonneg _)
        (fun z hz => by rw [fderiv_eq_zero_off fun h => hz (hin a b z h), norm_zero]) (inv_pos.2 hκ) i j
      have h6 := integral_sq_le (p := p) hϱ (g := fun z => ‖fderiv ℝ (resc p (ϱ p) (blk a b bχ)) z‖) (c := 3 * Cχ)
        (fun z hz => by
          rw [fderiv_eq_zero_off fun h => hz ?_, norm_zero]
          rw [mem_ball]; linarith [(hann a b z h).2]) (fun z => by rw [abs_norm]; exact hder a b z)
      have h7 : κ⁻¹ * (Λ * O.e.real (ann p (ϱ p))) ≤ Λ * κ := by
        calc κ⁻¹ * (Λ * O.e.real (ann p (ϱ p))) ≤ κ⁻¹ * (Λ * κ ^ 2) := by gcongr
          _ = Λ * κ := by field_simp
      have h8 := mul_le_mul_of_nonneg_left h6 hκ.le
      rw [inv_inv] at h5
      calc _ ≤ _ := h5
        _ ≤ Λ * κ + κ * (4 * π * (3 * Cχ) ^ 2) := add_le_add h7 h8
        _ = _ := by ring
    have hE : C₀ * (Λ * (1 + log τ) ^ 2) * (2 * Cχ / τ + 3 * Cχ / ϱ p) * O.e.real (ann p (ϱ p)) ≤
        5 * C₀ * Λ * Cχ * κ := by
      have h5 : 2 * Cχ / τ + 3 * Cχ / ϱ p ≤ 5 * Cχ / τ := by
        have : 3 * Cχ / ϱ p ≤ 3 * Cχ / τ := by gcongr; linarith
        calc _ ≤ 2 * Cχ / τ + 3 * Cχ / τ := by linarith
          _ = _ := by ring
      have h6 : (1 + log τ) ^ 2 ≤ τ := c.hθ.trans (by nlinarith [c.hδ1])
      have h7 : O.e.real (ann p (ϱ p)) ≤ κ := h3.trans (by nlinarith [c.hκ1])
      calc _ ≤ C₀ * (Λ * τ) * (5 * Cχ / τ) * κ := by gcongr
        _ = _ := by field_simp
    refine hmain.trans ?_
    rw [Fin.sum_univ_two]
    have h9 : K₁ Λ * κ / 2 = 5 * C₀ * Λ * Cχ * κ + ((Λ * κ + 36 * π * Cχ ^ 2 * κ) + (Λ * κ + 36 * π * Cχ ^ 2 * κ)) := by
      unfold K₁; ring
    rw [h9]
    exact add_le_add hE (add_le_add (hH j 0) (hH j 1))
  have := TW_identity O.measurable_W O.norm_W hb2 bχ.hasCompactSupport p hϱ hB j
  unfold chi; linarith

end Paper3.SqrtLimit.G
