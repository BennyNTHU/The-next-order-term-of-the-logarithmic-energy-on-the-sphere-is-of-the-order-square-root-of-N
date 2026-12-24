import SqrtUpper.E.Basic

/-!
# Node E: the smoothed logarithmic kernel

`sK δ x y = −½ log(δ² + |y − x|²)` and its tangential gradient `sG δ x y`. The first lemmas are
copies of private lemmas of Chandler's `SphericalCrossInteraction` (Apache 2.0, verbatim up to
names); `pairing_sK` is `poleGradient_pairing` for the smoothed kernel.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric
open scoped NNReal InnerProductSpace

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

/-- The smoothed kernel `−½ log(δ² + |y − x|²)`. -/
def sK (δ : ℝ) (x y : Point) : ℝ := -(log (δ ^ 2 + dist y x ^ 2)) / 2

/-- Its tangential gradient in `y`. -/
def sG (δ : ℝ) (x y : Point) : Space :=
  (δ ^ 2 + dist y x ^ 2)⁻¹ • ((x : Space) - ⟪(y : Space), (x : Space)⟫_ℝ • (y : Space))

theorem sK_lipschitz {δ : ℝ} (hδ : 0 < δ) (x : Point) :
    ∃ L : ℝ≥0, LipschitzWith L (sK δ x) := by
  let f (r : ℝ) := -log (δ ^ 2 + r ^ 2) / 2
  have hd (r : ℝ) : HasDerivAt f (-r / (δ ^ 2 + r ^ 2)) r := by
    have h := (((hasDerivAt_id r).pow 2).const_add (δ ^ 2)).log (by dsimp; positivity)
    apply (h.neg.div_const 2).congr_deriv
    dsimp
    ring
  let L : ℝ≥0 := ⟨δ⁻¹, (inv_pos.mpr hδ).le⟩
  have hl : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt)
    intro r
    change ‖deriv f r‖ ≤ δ⁻¹
    rw [(hd r).deriv, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (show 0 < δ ^ 2 + r ^ 2 by positivity)]
    field_simp
    nlinarith [sq_nonneg (δ - |r|), sq_nonneg δ, sq_nonneg r, sq_abs r]
  exact ⟨_, hl.comp (LipschitzWith.of_dist_le_mul (K := 1) (f := fun y : Point => dist y x)
    (fun y w => by simpa [Real.dist_eq] using abs_dist_sub_le y w x))⟩

theorem continuous_sK {δ : ℝ} (hδ : 0 < δ) (x : Point) : Continuous (sK δ x) := by
  obtain ⟨_, h⟩ := sK_lipschitz hδ x; exact h.continuous

theorem sG_eq {δ : ℝ} (x y : Point) :
    sG δ x y = (dist y x ^ 2 / (δ ^ 2 + dist y x ^ 2)) • poleGradient x y := by
  by_cases h : y = x
  · subst y
    simp [sG, poleGradient, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  · rw [sG, poleGradient, smul_smul]
    congr 1
    field_simp [dist_ne_zero.mpr h]

theorem sG_norm_bound {δ : ℝ} (hδ : 0 < δ) (x y : Point) :
    ‖sG δ x y‖ ≤ δ⁻¹ ∧ ‖sG δ x y‖ ≤ (dist y x)⁻¹ := by
  let d := dist y x
  have hd : 0 ≤ d := dist_nonneg
  have hden : 0 < δ ^ 2 + d ^ 2 := by positivity
  have hn : ‖sG δ x y‖ ≤ d / (δ ^ 2 + d ^ 2) := by
    rw [sG_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    apply (mul_le_mul_of_nonneg_left (poleGradient_norm_le x y)
      (div_nonneg (sq_nonneg _) hden.le)).trans
    change d ^ 2 / (δ ^ 2 + d ^ 2) * d⁻¹ ≤ _
    by_cases hz : d = 0
    · simp [hz]
    · field_simp [hz]; norm_num
  constructor
  · apply hn.trans
    field_simp
    nlinarith [sq_nonneg (δ - d), sq_nonneg δ, sq_nonneg d]
  · apply hn.trans
    change d / (δ ^ 2 + d ^ 2) ≤ d⁻¹
    by_cases hz : d = 0
    · simp [hz]
    · field_simp
      nlinarith [sq_nonneg δ]

theorem measurable_sG (δ : ℝ) (x : Point) : Measurable (sG δ x) := by
  unfold sG; fun_prop

theorem sK_hasGradient {δ : ℝ} (hδ : 0 < δ) (x : Point) :
    HasMeridianGradient (sK δ x) (sG δ x) := by
  intro p
  apply ae_of_all
  intro θ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  let u := meridianUnit θ
  let q (s : ℝ) : Space := meridianPoint p u s
  let v := meridianVelocity p u r
  have H : HasDerivAt q v r := meridian_hasDerivAt p (norm_meridianUnit θ) hr
  have hnorm (s : ℝ) : ‖q s‖ ^ 2 = 1 := by
    rw [show ‖q s‖ = 1 from norm_eq_of_mem_sphere _]; norm_num
  have hortho : ⟪v, q r⟫_ℝ = 0 := by
    have h := H.norm_sq
    simp_rw [hnorm] at h
    have he := h.unique (hasDerivAt_const r 1)
    rw [real_inner_comm]
    linarith
  let c (t : ℝ) := dist (meridianPoint p u t) x
  have hden : 0 < δ ^ 2 + c r ^ 2 := by positivity
  have hd : HasDerivAt (fun t => δ ^ 2 + c t ^ 2) (-2 * ⟪v, (x : Space)⟫_ℝ) r := by
    have hi := H.inner ℝ (hasDerivAt_const r (x : Space))
    have h₁ := ((hi.const_mul 2).const_sub 2).const_add (δ ^ 2)
    have he : (fun t => δ ^ 2 + c t ^ 2) =
        (fun t => δ ^ 2 + (2 - 2 * ⟪q t, (x : Space)⟫_ℝ)) := by
      funext t; dsimp [c, q]; rw [spherical_chord_sq]
    rw [he]
    exact h₁.congr_deriv (by simp)
  have hz := ((hd.log hden.ne').neg.div_const 2)
  apply hz.congr_deriv
  change _ = ⟪v, (δ ^ 2 + c r ^ 2)⁻¹ • ((x : Space) - ⟪q r, (x : Space)⟫_ℝ • q r)⟫_ℝ
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hortho]
  ring

theorem sK_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {x y : Point} (hxy : y ≠ x) :
    ‖sK δ x y‖ ≤ ‖-log (dist y x)‖ + log 5 := by
  let d := dist y x
  have hd : 0 < d := dist_pos.mpr hxy
  have hd' : d ≤ 2 := dist_le_two y x
  have h₁ : 2 * log d ≤ log (δ ^ 2 + d ^ 2) := by
    rw [← Nat.cast_ofNat (n := 2), ← log_pow]
    exact log_le_log (sq_pos_of_pos hd) (by nlinarith [sq_nonneg δ])
  have h₂ : log (δ ^ 2 + d ^ 2) ≤ log 5 := by
    apply log_le_log (by positivity)
    nlinarith [sq_le_sq' (by linarith : -1 ≤ δ) hδ', sq_le_sq' (by linarith : -2 ≤ d) hd']
  change |-(log (δ ^ 2 + d ^ 2)) / 2| ≤ |-log d| + log 5
  have h₅ := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  rw [abs_neg]
  apply abs_le.mpr
  constructor <;> linarith [neg_le_abs (log d), abs_nonneg (log d), le_abs_self (log d)]

theorem sK_limit {x y : Point} (h : y ≠ x) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => sK (d n) x y) atTop (𝓝 (-log (dist y x))) := by
  have h' := ((hd.pow 2).add_const (dist y x ^ 2)).log
    (by simpa using pow_ne_zero 2 (dist_ne_zero.mpr h))
  have he : -(2 * log (dist y x)) / 2 = -log (dist y x) := by ring
  simpa [sK, log_pow, he] using h'.neg.div_const 2

theorem sG_limit {x y : Point} (h : y ≠ x) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => sG (d n) x y) atTop (𝓝 (poleGradient x y)) := by
  have h' := ((hd.pow 2).add_const (dist y x ^ 2)).inv₀
    (by simpa using pow_ne_zero 2 (dist_ne_zero.mpr h))
  simpa [sG, poleGradient] using
    h'.smul_const ((x : Space) - ⟪(y : Space), (x : Space)⟫_ℝ • (y : Space))

/-- `poleGradient_pairing` for the smoothed kernel. -/
theorem pairing_sK {δ : ℝ} (hδ : 0 < δ) (x y : Point) :
    ∫ z, ⟪poleGradient x z, sG δ y z⟫_ℝ ∂σ = 2 * π * sK δ y x - (∫ z, sK δ y z ∂σ) / 2 := by
  obtain ⟨_, hf⟩ := sK_lipschitz hδ y
  exact poleGradient_pairing pole x hf (measurable_sG δ y)
    ⟨_, fun z => (sG_norm_bound hδ y z).1⟩ (sK_hasGradient hδ y)

/-- The mean of the smoothed kernel tends to `4πκ`. -/
theorem tendsto_integral_sK {d : ℕ → ℝ} (hd0 : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1)
    (hd : Tendsto d atTop (𝓝 0)) (y : Point) {S : Set Point} :
    Tendsto (fun n => ∫ z in S, sK (d n) y z ∂σ) atTop (𝓝 (∫ z in S, lk y z ∂σ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖-log (dist z y)‖ + log 5)
    (fun n => (continuous_sK (hd0 n) y).measurable.aestronglyMeasurable)
    (((sphere_log_integrable pole y).norm.add (integrable_const _)).integrableOn)
  · intro n
    filter_upwards [ae_restrict_of_ae (ae_ne y)] with z hz using sK_bound (hd0 n) (hd1 n) hz
  · filter_upwards [ae_restrict_of_ae (ae_ne y)] with z hz
    have := sK_limit hz hd
    simpa [lk, dist_comm] using this

end Paper3.SqrtUpper.E
