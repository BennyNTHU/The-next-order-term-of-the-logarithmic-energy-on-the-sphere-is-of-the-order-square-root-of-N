import SqrtLimit.X.Identity
import ReferenceHexagonPolarIntegral

/-!
# Node X7, part 1: the pole bump

`pol a w = −log |w| + log a + |w|²/2a² − ½` on `|w| < a`, `0` outside; `ell a = log |·| + pol a` is Lipschitz (value
`log a − ½` at `0`). `epol a q` is the gradient of `pol a (· − q)`; its divergence is `2π(δ_q − uniform mass on the ball)`
(`epol_weak`). `Lb`: bounded Lipschitz functions, an algebra.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

/-! ## Bounded Lipschitz functions -/

/-- Bounded Lipschitz functions. -/
def Lb (φ : ℂ → ℝ) : Prop := ∃ K : ℝ≥0, LipschitzWith K φ ∧ ∀ w, |φ w| ≤ K

theorem lb_of {φ : ℂ → ℝ} {K : ℝ≥0} (h : LipschitzWith K φ) {M : ℝ} (hM : ∀ w, |φ w| ≤ M) : Lb φ :=
  ⟨K + M.toNNReal, h.weaken (le_add_of_nonneg_right zero_le), fun w => (hM w).trans <| by
    push_cast; exact (Real.le_coe_toNNReal M).trans (le_add_of_nonneg_left K.coe_nonneg)⟩

theorem Lb.const (c : ℝ) : Lb fun _ => c := lb_of (LipschitzWith.const c) (M := |c|) fun _ => le_rfl

theorem Lb.add {f g : ℂ → ℝ} (hf : Lb f) (hg : Lb g) : Lb fun w => f w + g w := by
  obtain ⟨K, h1, h2⟩ := hf
  obtain ⟨K', h3, h4⟩ := hg
  exact lb_of (h1.add h3) fun w => (abs_add_le _ _).trans (add_le_add (h2 w) (h4 w))

theorem Lb.neg {f : ℂ → ℝ} (hf : Lb f) : Lb fun w => -f w := by
  obtain ⟨K, h1, h2⟩ := hf
  exact ⟨K, h1.neg, fun w => by rw [abs_neg]; exact h2 w⟩

theorem Lb.sub {f g : ℂ → ℝ} (hf : Lb f) (hg : Lb g) : Lb fun w => f w - g w := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The product with a function that is Lipschitz and bounded where the other one does not vanish. -/
theorem lb_mul_of {f g : ℂ → ℝ} (hf : Lb f) {K : ℝ≥0} (hg : LipschitzWith K g) {M : ℝ}
    (hM : ∀ w, f w ≠ 0 → |g w| ≤ M) : Lb fun w => f w * g w := by
  obtain ⟨K', h1, h2⟩ := hf
  have key : ∀ w w', f w' ≠ 0 → |f w * g w - f w' * g w'| ≤ (K' * K + max M 0 * K') * dist w w' := by
    intro w w' h
    have e : f w * g w - f w' * g w' = f w * (g w - g w') + g w' * (f w - f w') := by ring
    have a1 := h2 w
    have a2 : |g w - g w'| ≤ K * dist w w' := by rw [← Real.dist_eq]; exact hg.dist_le_mul _ _
    have a3 : |f w - f w'| ≤ K' * dist w w' := by rw [← Real.dist_eq]; exact h1.dist_le_mul _ _
    have a4 : |g w'| ≤ max M 0 := (hM w' h).trans (le_max_left _ _)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 : |f w| * |g w - g w'| ≤ K' * (K * dist w w') := mul_le_mul a1 a2 (abs_nonneg _) K'.coe_nonneg
    have b2 : |g w'| * |f w - f w'| ≤ max M 0 * (K' * dist w w') :=
      mul_le_mul a4 a3 (abs_nonneg _) (le_max_right _ _)
    linarith
  refine lb_of (K := K' * K + M.toNNReal * K') (M := K' * max M 0) ?_ ?_
  · refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [Real.dist_eq]
    push_cast
    rw [Real.coe_toNNReal']
    by_cases h : f w' = 0
    · by_cases h' : f w = 0
      · rw [h, h']; simp; positivity
      · have := key w' w h'
        rwa [abs_sub_comm, dist_comm] at this
    · exact key w w' h
  · intro w
    by_cases h : f w = 0
    · rw [h]; simp; positivity
    · rw [abs_mul]
      exact mul_le_mul (h2 w) ((hM w h).trans (le_max_left _ _)) (abs_nonneg _) K'.coe_nonneg

theorem Lb.mul {f g : ℂ → ℝ} (hf : Lb f) (hg : Lb g) : Lb fun w => f w * g w := by
  obtain ⟨K, h1, h2⟩ := hg
  exact lb_mul_of hf h1 fun w _ => h2 w

theorem Lb.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} (h : ∀ i ∈ s, Lb (f i)) : Lb fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lb.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Lb.measurable {f : ℂ → ℝ} (h : Lb f) : Measurable f := h.choose_spec.1.continuous.measurable

theorem Lb.ae_diff {f : ℂ → ℝ} (h : Lb f) : ∀ᵐ w : ℂ, DifferentiableAt ℝ f w := h.choose_spec.1.ae_differentiableAt

theorem gradient_mul' {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    gradient (fun w => f w * g w) w = f w • gradient g w + g w • gradient f w := by
  unfold gradient
  rw [show (fun w => f w * g w) = f * g from rfl, fderiv_mul hf hg, map_add, map_smul, map_smul]

theorem gradient_add' {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    gradient (fun w => f w + g w) w = gradient f w + gradient g w := by
  unfold gradient
  rw [show (fun w => f w + g w) = f + g from rfl, fderiv_add hf hg, map_add]

theorem gradient_sum' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {w : ℂ} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) w) :
    gradient (fun w => ∑ i ∈ s, f i w) w = ∑ i ∈ s, gradient (f i) w := by
  unfold gradient
  rw [fderiv_fun_sum h, map_sum]

theorem gradient_const_sub' {f : ℂ → ℝ} {w : ℂ} (c : ℝ) : gradient (fun w => c - f w) w = -gradient f w := by
  unfold gradient
  rw [fderiv_const_sub, map_neg]

theorem gradient_eq_zero_of {f : ℂ → ℝ} {w : ℂ} {c : ℝ} (h : f =ᶠ[𝓝 w] fun _ => c) : gradient f w = 0 := by
  unfold gradient
  rw [h.fderiv_eq]; simp

theorem gradient_congr_nhds {f g : ℂ → ℝ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) : gradient f w = gradient g w := by
  unfold gradient; rw [h.fderiv_eq]

/-! ## The bump -/

/-- `log |·|` with a paraboloid inside the ball of radius `a`. -/
def ell (a : ℝ) (w : ℂ) : ℝ := if ‖w‖ < a then log a + ‖w‖ ^ 2 / (2 * a ^ 2) - 1 / 2 else log ‖w‖

/-- The pole bump. -/
def pol (a : ℝ) (w : ℂ) : ℝ := ell a w - log ‖w‖

/-- The gradient of `pol a (· − q)`. -/
def epol (a : ℝ) (q w : ℂ) : ℂ := if ‖w - q‖ < a then (a ^ 2)⁻¹ • (w - q) - polU q w else 0

variable {a : ℝ}

theorem ell_zero (ha : 0 < a) : ell a 0 = log a - 1 / 2 := by simp [ell, ha]

theorem pol_of_le {w : ℂ} (h : a ≤ ‖w‖) : pol a w = 0 := by simp [pol, ell, not_lt.2 h]

theorem ell_of_le {w : ℂ} (h : a ≤ ‖w‖) : ell a w = log ‖w‖ := by simp [ell, not_lt.2 h]

theorem epol_of_le {q w : ℂ} (h : a ≤ ‖w - q‖) : epol a q w = 0 := by simp [epol, not_lt.2 h]

theorem epol_of_lt {q w : ℂ} (h : ‖w - q‖ < a) : epol a q w = (a ^ 2)⁻¹ • (w - q) - polU q w := by simp [epol, h]

theorem measurable_epol (a : ℝ) (q : ℂ) : Measurable (epol a q) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (((measurable_id.sub_const q).const_smul ((a ^ 2)⁻¹)).sub (measurable_polU q)) measurable_const

theorem ell_lipschitz (ha : 0 < a) (q : ℂ) : LipschitzWith (a⁻¹).toNNReal fun w => ell a (w - q) := by
  -- a monotone function of the norm
  have key : ∀ r s : ℝ, 0 ≤ r → r ≤ s → ∀ u v : ℂ, ‖u‖ = r → ‖v‖ = s → |ell a v - ell a u| ≤ a⁻¹ * (s - r) := by
    intro r s hr hrs u v hu hv
    have h2 : ∀ t, a ≤ t → 0 ≤ log t - log a ∧ log t - log a ≤ a⁻¹ * (t - a) := by
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht
      refine ⟨sub_nonneg.2 (Real.log_le_log ha ht), ?_⟩
      rw [← Real.log_div ht0.ne' ha.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq (by field_simp))
    have h1 : ∀ t, 0 ≤ t → t ≤ a → 0 ≤ 1 / 2 - t ^ 2 / (2 * a ^ 2) ∧ 1 / 2 - t ^ 2 / (2 * a ^ 2) ≤ a⁻¹ * (a - t) := by
      intro t h0 h1
      have e : 1 / 2 - t ^ 2 / (2 * a ^ 2) = a⁻¹ * (a - t) * ((a + t) / (2 * a)) := by field_simp; ring
      have h3 : (a + t) / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h4 : 0 ≤ a⁻¹ * (a - t) := mul_nonneg (inv_pos.2 ha).le (by linarith)
      rw [e]
      exact ⟨mul_nonneg h4 (by positivity), mul_le_of_le_one_right h4 h3⟩
    simp only [ell, hu, hv]
    have hia := inv_pos.2 ha
    by_cases hs : s < a
    · rw [if_pos hs, if_pos (hrs.trans_lt hs)]
      have e : log a + s ^ 2 / (2 * a ^ 2) - 1 / 2 - (log a + r ^ 2 / (2 * a ^ 2) - 1 / 2) =
          a⁻¹ * (s - r) * ((s + r) / (2 * a)) := by field_simp; ring
      have h3 : (s + r) / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h4 : 0 ≤ a⁻¹ * (s - r) := mul_nonneg hia.le (by linarith)
      rw [e, abs_of_nonneg (mul_nonneg h4 (by have := hr.trans hrs; positivity))]
      exact mul_le_of_le_one_right h4 h3
    · push Not at hs
      rw [if_neg (not_lt.2 hs)]
      by_cases hr' : r < a
      · rw [if_pos hr']
        obtain ⟨a1, a2⟩ := h1 r hr hr'.le
        obtain ⟨a3, a4⟩ := h2 s hs
        rw [abs_of_nonneg (by linarith)]
        have : a⁻¹ * (s - r) = a⁻¹ * (a - r) + a⁻¹ * (s - a) := by ring
        linarith
      · push Not at hr'
        rw [if_neg (not_lt.2 hr')]
        have hr0 := ha.trans_le hr'
        have hs0 := ha.trans_le hs
        rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hr0 hrs)), ← Real.log_div hs0.ne' hr0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [show s / r - 1 = r⁻¹ * (s - r) by field_simp]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hr') (by linarith)
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 ha).le]
  have hd : |‖w - q‖ - ‖w' - q‖| ≤ dist w w' := by
    rw [dist_eq_norm]
    have := abs_norm_sub_norm_le (w - q) (w' - q)
    rwa [sub_sub_sub_cancel_right] at this
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (inv_pos.2 ha).le)
  rcases le_total ‖w - q‖ ‖w' - q‖ with h | h
  · rw [abs_sub_comm, abs_sub_comm ‖w - q‖, abs_of_nonneg (sub_nonneg.2 h)]
    exact key _ _ (norm_nonneg _) h _ _ rfl rfl
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key _ _ (norm_nonneg _) h _ _ rfl rfl

theorem pol_nonneg (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) : 0 ≤ pol a w := by
  by_cases h : ‖w‖ < a
  · have hn := norm_pos_iff.2 hw
    simp only [pol, ell, if_pos h]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (‖w‖ / a) ^ 2 by positivity)
    rw [Real.log_pow, Real.log_div hn.ne' ha.ne', div_pow] at h1
    push_cast at h1
    have e : ‖w‖ ^ 2 / (2 * a ^ 2) = ‖w‖ ^ 2 / a ^ 2 / 2 := by field_simp
    rw [e]; linarith
  · rw [pol_of_le (not_lt.1 h)]

theorem norm_smul_sub_polU {q w : ℂ} :
    ‖(a ^ 2)⁻¹ • (w - q) - polU q w‖ = |(a ^ 2)⁻¹ - (‖w - q‖ ^ 2)⁻¹| * ‖w - q‖ := by
  have e : (a ^ 2)⁻¹ • (w - q) - polU q w = ((a ^ 2)⁻¹ - (‖w - q‖ ^ 2)⁻¹) • (w - q) := by
    rw [sub_smul, polU, Complex.real_smul (x := (‖w - q‖ ^ 2)⁻¹), div_eq_inv_mul, Complex.ofReal_inv]
  rw [e, norm_smul, Real.norm_eq_abs]

theorem norm_epol_le (ha : 0 < a) (q w : ℂ) : ‖epol a q w‖ ≤ ‖w - q‖⁻¹ := by
  by_cases h : ‖w - q‖ < a
  · by_cases hw : w = q
    · subst hw; simp [epol, polU]
    · have hn := norm_pos_iff.2 (sub_ne_zero.2 hw)
      rw [epol_of_lt h, norm_smul_sub_polU]
      have h1 : (a ^ 2)⁻¹ ≤ (‖w - q‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hn.le h.le 2)
      have h2 : 0 < (a ^ 2)⁻¹ := by positivity
      rw [abs_of_nonpos (by linarith)]
      calc _ ≤ (‖w - q‖ ^ 2)⁻¹ * ‖w - q‖ := mul_le_mul_of_nonneg_right (by linarith) hn.le
        _ = _ := by field_simp
  · rw [epol_of_le (not_lt.1 h), norm_zero]; positivity

/-- `|epol|² − 1/r² = −2/a² + r²/a⁴`. -/
theorem sq_epol (ha : 0 < a) {q w : ℂ} (h : ‖w - q‖ < a) (hw : w ≠ q) :
    ‖epol a q w‖ ^ 2 - (‖w - q‖ ^ 2)⁻¹ = -2 / a ^ 2 + ‖w - q‖ ^ 2 / a ^ 4 := by
  have hn := norm_pos_iff.2 (sub_ne_zero.2 hw)
  rw [epol_of_lt h, norm_smul_sub_polU, mul_pow, sq_abs]
  field_simp; ring

theorem hasGradientAt_pol (ha : 0 < a) {q w : ℂ} (hw : w ≠ q) (h : ‖w - q‖ ≠ a) :
    HasGradientAt (fun w => pol a (w - q)) (epol a q w) w := by
  have hc : Continuous fun v : ℂ => ‖v - q‖ := by fun_prop
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [epol_of_lt h1]
    have hs : HasFDerivAt (fun w : ℂ => ‖w - q‖ ^ 2) (2 • (innerSL ℝ (w - q))) w := by
      have := HasFDerivAt.comp (g := fun x : ℂ => ‖x‖ ^ 2) w (hasStrictFDerivAt_norm_sq (w - q)).hasFDerivAt
        ((hasFDerivAt_id w).sub_const q)
      exact this.congr_fderiv (by ext; simp)
    have h2 := (((hs.const_mul (1 / (2 * a ^ 2))).const_add (log a - 1 / 2)).sub
      (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_log hw)))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with v hv
      simp only [pol, ell, if_pos hv, Pi.sub_apply]; ring
    · ext v
      simp only [map_sub, map_smul, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        nsmul_eq_mul, InnerProductSpace.toDual_apply_apply]
      push_cast; field_simp
  · rw [epol_of_le h1.le]
    have : (fun w => pol a (w - q)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with v hv using pol_of_le (le_of_lt hv)
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq this

/-! ## Polar coordinates -/

open SphericalLogEnergy.Sector in
theorem norm_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr)

/-- `∫_{η ≤ |w − q| < a} |w − q|⁻² = 2π log (a/η)`. -/
theorem integral_annulus {η : ℝ} (hη : 0 < η) (h : η ≤ a) (q : ℂ) :
    ∫ w in ball q a \ ball q η, (‖w - q‖ ^ 2)⁻¹ = 2 * π * log (a / η) := by
  have hm : MeasurableSet (ball q a \ ball q η) := measurableSet_ball.diff measurableSet_ball
  rw [← integral_indicator hm]
  have e : (ball q a \ ball q η).indicator (fun w => (‖w - q‖ ^ 2)⁻¹) =
      fun w => (Ico η a).indicator (fun r => (r ^ 2)⁻¹) ‖w - q‖ := by
    funext w
    have hi : w ∈ ball q a \ ball q η ↔ ‖w - q‖ ∈ Ico η a := by
      simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt, mem_Ico]; tauto
    by_cases hw : w ∈ ball q a \ ball q η
    · rw [indicator_of_mem hw, indicator_of_mem (hi.1 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw (hi.2 h))]
  rw [e, integral_sub_right_eq_self (fun w : ℂ => (Ico η a).indicator (fun r => (r ^ 2)⁻¹) ‖w‖) q,
    integral_fun_norm_addHaar volume fun r => (Ico η a).indicator (fun r => (r ^ 2)⁻¹) r]
  have hv : (volume : Measure ℂ).real (ball 0 1) = π := by simp [measureReal_def, Complex.volume_ball]
  rw [Complex.finrank_real_complex, hv]
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Ico η a).indicator (fun r => (r ^ 2)⁻¹) y = ∫ y in η..a, y⁻¹ := by
    rw [intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ico]
    congr 1; funext y
    by_cases hy : y ∈ Ico η a
    · have hy0 : 0 < y := hη.trans_le hy.1
      rw [indicator_of_mem (mem_Ioi.2 hy0), indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul,
        show 2 - 1 = 1 from rfl, pow_one]
      field_simp
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy0, indicator_of_notMem hy, smul_zero]
      · rw [indicator_of_notMem hy0]
  rw [e2, integral_inv_of_pos hη (hη.trans_le h)]
  simp; ring

open SphericalLogEnergy.Sector in
/-- The divergence of `epol` for `C¹` test functions. -/
theorem epol_weak_C1 (ha : 0 < a) (q : ℂ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ w, ⟪epol a q w, gradient φ w⟫_ℝ = 2 * π * φ q - ∫ w in ball q a, 2 / a ^ 2 * φ w := by
  -- both sides at the origin
  set F : ℂ → ℝ := fun w => ⟪epol a q w, gradient φ w⟫_ℝ + (ball q a).indicator (fun w => 2 / a ^ 2 * φ w) w with hF
  have hg := continuous_gradientC hφ
  have hB : Bornology.IsBounded (ball q a) := isBounded_ball
  obtain ⟨C, hC⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have i1 : Integrable fun w => ⟪epol a q w, gradient φ w⟫_ℝ := by
    have h1 : IntegrableOn (fun w => ⟪epol a q w, gradient φ w⟫_ℝ) (ball q a) := by
      refine ((integrableOn_inv hB q).mul_const C).mono'
        ((measurable_epol a q).inner hg.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_epol_le ha q w) (hC w (subset_closure hw)) (norm_nonneg _)
        (by positivity))
    refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
    by_contra h
    rw [mem_ball, dist_eq_norm, not_lt] at h
    exact hw (by simp only [epol_of_le h, inner_zero_left])
  have i2 : IntegrableOn (fun w => 2 / a ^ 2 * φ w) (ball q a) :=
    ((hφ.continuous.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall q a)).mono_set
      ball_subset_closedBall
  have i3 := i2.integrable_indicator measurableSet_ball
  suffices h : ∫ w, F w = 2 * π * φ q by
    rw [hF, integral_add i1 i3, integral_indicator measurableSet_ball] at h
    linarith
  have hFm : Measurable F := ((measurable_epol a q).inner hg.measurable).add
    ((hφ.continuous.measurable.const_mul _).indicator measurableSet_ball)
  rw [← integral_add_right_eq_self F q]
  have hFi : Integrable fun w => F (w + q) := (i1.add i3).comp_add_right q
  rw [(reference_polar_fubini (show Measurable fun w => F (w + q) from hFm.comp (measurable_id.add_const q)) hFi).1]
  have hray : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), r * F (polarPoint r θ + q) = φ q := by
    intro θ
    set γ : ℝ → ℝ := fun r => φ (polarPoint r θ + q) with hγ
    have hpd (r : ℝ) : HasDerivAt (fun r => polarPoint r θ + q) (polarPoint 1 θ) r := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.mul_const (Complex.exp (θ * Complex.I))).add_const q
      convert! h2 using 1
    have hγd (r : ℝ) : HasDerivAt γ (⟪polarPoint 1 θ, gradient φ (polarPoint r θ + q)⟫_ℝ) r := by
      have h1 := (hφ.differentiable one_ne_zero (polarPoint r θ + q)).hasFDerivAt.comp_hasDerivAt r (hpd r)
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      exact h1
    set k : ℝ → ℝ := fun r => (r ^ 2 / a ^ 2 - 1) * γ r with hk
    have hkd (r : ℝ) : HasDerivAt k (2 * r / a ^ 2 * γ r +
        (r ^ 2 / a ^ 2 - 1) * ⟪polarPoint 1 θ, gradient φ (polarPoint r θ + q)⟫_ℝ) r := by
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / a ^ 2 - 1) (2 * r / a ^ 2) r := by
        simpa using ((hasDerivAt_pow 2 r).div_const (a ^ 2)).sub_const 1
      exact h1.mul (hγd r)
    have hpc : Continuous fun r => polarPoint r θ + q := by unfold polarPoint; fun_prop
    have hcont : Continuous fun r => 2 * r / a ^ 2 * γ r +
        (r ^ 2 / a ^ 2 - 1) * ⟪polarPoint 1 θ, gradient φ (polarPoint r θ + q)⟫_ℝ := by
      have h1 : Continuous γ := hφ.continuous.comp hpc
      have h2 : Continuous fun r => ⟪polarPoint 1 θ, gradient φ (polarPoint r θ + q)⟫_ℝ :=
        continuous_const.inner (hg.comp hpc)
      fun_prop
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a) (fun r _ => hkd r)
      (hcont.intervalIntegrable _ _)
    have h4 : k a - k 0 = φ q := by
      have : polarPoint 0 θ = 0 := by simp [polarPoint]
      simp only [hk, hγ, this, zero_add]
      field_simp; ring
    rw [h4, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo] at h3
    rw [← h3, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (mem_Ioi.2 hr)]
      have hn : ‖polarPoint r θ + q - q‖ = r := by rw [add_sub_cancel_right, norm_polar hr]
      by_cases hra : r < a
      · rw [indicator_of_mem (mem_Ioo.2 ⟨hr, hra⟩)]
        have hb : polarPoint r θ + q ∈ ball q a := by rw [mem_ball, dist_eq_norm, hn]; exact hra
        have hp1 : polarPoint r θ = (r : ℝ) • polarPoint 1 θ := by simp [polarPoint]
        have e1 : epol a q (polarPoint r θ + q) = ((r / a ^ 2 - r⁻¹) : ℝ) • polarPoint 1 θ := by
          rw [epol_of_lt (by rw [hn]; exact hra), polU, hn, add_sub_cancel_right, hp1]
          simp only [Complex.real_smul]
          have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
          have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
          push_cast; field_simp
        simp only [hF]
        rw [indicator_of_mem hb, e1, real_inner_smul_left]
        simp only [hγ]
        field_simp; ring
      · rw [indicator_of_notMem (fun h => hra h.2)]
        have hb : polarPoint r θ + q ∉ ball q a := by rw [mem_ball, dist_eq_norm, hn]; exact hra
        simp only [hF]
        rw [indicator_of_notMem hb, epol_of_le (by rw [hn]; exact not_lt.1 hra), inner_zero_left]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from fun h => hr h),
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) a from fun h => hr h.1)]
  simp only [hray]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul]
  ring

end Paper3.SqrtLimit.X.GlueAux
