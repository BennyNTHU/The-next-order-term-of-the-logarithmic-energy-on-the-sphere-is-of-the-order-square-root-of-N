/-
Node F, step 3: the facts about `σ` and `S²` that the filling uses.

* `measure_height_eq`: the level sets of the height `⟪y, pole⟫` are `σ`-null (Chandler's
  `sphereArea_ae_off_latitude`), so `σ` has no atoms;
* `measureReal_le_of_diam_le`: a set of chordal diameter `≤ r` has area `≤ 4π r²` (in
  Chandler's stereographic chart centred at a point of the set, the density is `≤ 4` and the
  preimage of a chordal ball of radius `r < 1` lies in the disc of radius `r`);
* elementary bounds: coordinates, distances and diameters on `S²`.
-/
import SqrtUpper.Statements
import SphericalCellArea

noncomputable section
open MeasureTheory Set Metric Real
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.F

open SphericalLogEnergy

/-- The height `⟪y, pole⟫` of a point of `S²`. -/
def height (y : Point) : ℝ := ⟪(y : Space), (pole : Space)⟫_ℝ

theorem continuous_height : Continuous height :=
  (continuous_subtype_val.inner continuous_const)

theorem abs_height_le (y : Point) : |height y| ≤ 1 := by
  unfold height
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere pole, one_mul]

theorem abs_coord_le (y : Point) (c : Fin 3) : |(y : Space) c| ≤ 1 := by
  have h := PiLp.norm_apply_le (y : Space) c
  rwa [norm_eq_of_mem_sphere y, Real.norm_eq_abs] at h

theorem abs_coord_sub_le (y z : Point) (c : Fin 3) :
    |(y : Space) c - (z : Space) c| ≤ dist y z := by
  have h := PiLp.norm_apply_le ((y : Space) - (z : Space)) c
  rw [Real.norm_eq_abs] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  simpa using h

theorem dist_le_two (y z : Point) : dist y z ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere z]; norm_num

theorem isBounded_point (S : Set Point) : Bornology.IsBounded S :=
  isBounded_iff.mpr ⟨2, fun y _ z _ => dist_le_two y z⟩

theorem diam_le_two (S : Set Point) : diam S ≤ 2 :=
  diam_le_of_forall_dist_le (by norm_num) fun y _ z _ => dist_le_two y z

/-- The level sets of the height are null. -/
theorem measure_height_eq (c : ℝ) : σ {y | height y = c} = 0 := by
  rcases lt_or_ge (-1) c with hc | hc
  · have h := sphereArea_ae_off_latitude pole pole hc
    rw [ae_iff] at h
    simpa [σ, height, siteCosine_eq_inner] using h
  · have h := sphereArea_ae_off_latitude pole (-pole) (show (-1 : ℝ) < -c by linarith)
    rw [ae_iff] at h
    have hset : {y : Point | height y = c} = {y | ¬ siteCosine (-pole) y ≠ -c} := by
      ext y
      simp only [mem_setOf_eq, not_not, siteCosine_eq_inner, height]
      rw [show ((-pole : Point) : Space) = -(pole : Space) from rfl, inner_neg_right]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact h

theorem measure_singleton (x : Point) : σ {x} = 0 :=
  measure_mono_null (fun y hy => by rw [mem_singleton_iff.mp hy]; rfl) (measure_height_eq (height x))

/-- A chordal ball of radius `r` has area at most `4π r²`. -/
theorem measureReal_closedBall_le (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    σ.real (closedBall x r) ≤ 4 * π * r ^ 2 := by
  rcases le_or_gt 1 r with h1 | h1
  · calc σ.real (closedBall x r) ≤ σ.real univ := measureReal_mono (subset_univ _)
      _ = 4 * π := sphereArea_total pole
      _ ≤ 4 * π * r ^ 2 := by
        have : 1 ≤ r ^ 2 := by nlinarith
        have := pi_pos
        nlinarith
  set p : Point := -x
  have hx : chartPoint p 0 = x := by rw [chartPoint_zero]; exact neg_neg x
  have hmeas : Measurable ((closedBall x r).indicator (1 : Point → ℝ)) :=
    measurable_one.indicator measurableSet_closedBall
  have hσ : σ = sphereArea p := sphereArea_eq pole p
  rw [← integral_indicator_one measurableSet_closedBall, hσ, integral_sphereArea p hmeas]
  have hball : ∀ z : ℂ, chartPoint p z ∈ closedBall x r → ‖z‖ ≤ r := by
    intro z hz
    rw [mem_closedBall, ← hx, chartPoint_dist] at hz
    have hs := chartScale_pos z
    have hs2 := chartScale_sq z
    have h0 : chartScale 0 = 1 := by simp [chartScale]
    rw [h0, mul_one, sub_zero, div_mul_eq_mul_div, div_le_iff₀ hs] at hz
    have hn := norm_nonneg z
    have hsq : (2 * ‖z‖) ^ 2 ≤ (r * chartScale z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz 2
    have he : (r * chartScale z) ^ 2 = r ^ 2 * (1 + ‖z‖ ^ 2) := by rw [mul_pow, hs2]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hrz : r ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hr2
    have h3 : 3 * ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith
    by_contra hlt
    push Not at hlt
    have := mul_self_lt_mul_self hr hlt
    nlinarith
  have hdens : ∀ z : ℂ, chartAreaDensity z ≤ 4 := by
    intro z
    unfold chartAreaDensity
    have h1 : 2 / (1 + ‖z‖ ^ 2) ≤ 2 := div_le_self (by norm_num) (by nlinarith [norm_nonneg z])
    have h2 : 0 ≤ 2 / (1 + ‖z‖ ^ 2) := by positivity
    nlinarith
  have hint : Integrable ((closedBall (0 : ℂ) r).indicator (fun _ => (4 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (by
        rw [Complex.volume_closedBall]
        exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne))
  calc (∫ z, chartAreaDensity z * (closedBall x r).indicator 1 (chartPoint p z))
      ≤ ∫ z, (closedBall (0 : ℂ) r).indicator (fun _ => (4 : ℝ)) z := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) hint
          (Filter.Eventually.of_forall fun z => ?_)
        · simp only [Pi.zero_apply]
          exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
        · dsimp only
          by_cases hz : chartPoint p z ∈ closedBall x r
          · have hz0 : z ∈ closedBall (0 : ℂ) r := by
              rw [mem_closedBall, dist_zero_right]; exact hball z hz
            rw [indicator_of_mem hz, indicator_of_mem hz0, Pi.one_apply, mul_one]
            exact hdens z
          · rw [indicator_of_notMem hz, mul_zero]
            exact indicator_nonneg (fun _ _ => by norm_num) _
    _ = 4 * π * r ^ 2 := by
        rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def,
          Complex.volume_closedBall, smul_eq_mul]
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
        simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
        ring

/-- A set of chordal diameter `≤ r` has area at most `4π r²`. -/
theorem measureReal_le_of_diam_le (S : Set Point) {r : ℝ} (hr : 0 ≤ r) (hS : diam S ≤ r) :
    σ.real S ≤ 4 * π * r ^ 2 := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measureReal_empty]; have := pi_pos; positivity
  · refine (measureReal_mono fun y hy => ?_).trans (measureReal_closedBall_le x hr)
    rw [mem_closedBall]
    exact (dist_le_diam_of_mem (isBounded_point S) hy hx).trans hS

end Paper3.SqrtUpper.F
