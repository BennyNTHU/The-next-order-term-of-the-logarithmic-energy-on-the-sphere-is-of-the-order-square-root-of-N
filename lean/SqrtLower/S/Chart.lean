import SqrtLower.S.Hull
import SphericalChartDifferentiation

/-!
# Node S, part 2: the stereographic chart around `y₀`

Chandler's chart `chartPoint p : ℂ → S²` (`0 ↦ −p`, `∞ ↦ p`). Circles `|z| = const` are the circles
`d(p, ·) = const`, rays `arg z = const` are meridians.

* `inner_chartPoint_pole`: `⟪chart z, p⟫ = 1 − 2/(1 + |z|²)` (depends on `|z|` only).
* `dir_close`: for `a ≤ |z|, |w| ≤ 1/a`, `|z/|z| − w/|w|| ≤ (2/a)·|chart z − chart w|`.
* `ei_close`: `|e^{iα} − e^{iβ}| ≤ ε` puts `α` within `πε/2` of `β + 2πk`, `k ∈ {−1, 0, 1}`.
* `area_cone`: the chart image of a measurable cone `K` has area `2·|{θ ∈ (−π,π) : e^{iθ} ∈ K}|`.
* `off_annulus`: off the annulus `a ≤ |z| ≤ 1/a`, chart points lie in the chord balls of
  radius `2a` around `±p`.
-/

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open SphericalLogEnergy (chartPoint chartScale chartPoint_dist chartPoint_dist_pole chartPoint_zero
  chartPoint_ne_pole exists_chartPoint chartScale_pos chartScale_sq coordinateExtension
  coordinateExtension_chartPoint coordinateExtension_measurable integral_sphereArea sphereArea_eq
  chartAreaDensity sphereArea)
open NodeGAux (ei integral_cone radF_eq)

/-! ## 1. Radius -/

theorem norm_sub_sq_point (x y : Point) :
    ‖(x : Space) - y‖ ^ 2 = 2 - 2 * ⟪(x : Space), y⟫ := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]; ring

theorem inner_chartPoint_pole (p : Point) (z : ℂ) :
    ⟪(chartPoint p z : Space), p⟫ = 1 - 2 / (1 + ‖z‖ ^ 2) := by
  have h := chartPoint_dist_pole p z
  rw [Subtype.dist_eq, dist_eq_norm] at h
  have h2 := norm_sub_sq_point (chartPoint p z) p
  rw [show ‖((chartPoint p z : Point) : Space) - (p : Space)‖ = 2 / chartScale z from h, div_pow,
    chartScale_sq] at h2
  have hn : 0 < 1 + ‖z‖ ^ 2 := by positivity
  field_simp at h2 ⊢
  linarith

/-! ## 2. Directions -/

/-- `‖u/|u| − w/|w|‖ ≤ 2‖u − w‖/|u|`. -/
theorem norm_normalize_sub {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    ‖(‖u‖⁻¹ : ℝ) • u - (‖w‖⁻¹ : ℝ) • w‖ ≤ 2 * ‖u - w‖ / ‖u‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have e : (‖u‖⁻¹ : ℝ) • u - (‖w‖⁻¹ : ℝ) • w =
      (‖u‖⁻¹ : ℝ) • (u - w) + ((‖u‖⁻¹ - ‖w‖⁻¹ : ℝ)) • w := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0)]
  have h1 : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ := by
    rw [inv_sub_inv hu0.ne' hw0.ne', abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hw0]
    field_simp
  rw [h1]
  have h2 : |‖w‖ - ‖u‖| ≤ ‖u - w‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le u w
  rw [inv_mul_eq_div]
  have := div_le_div_of_nonneg_right h2 hu0.le
  have e2 : 2 * ‖u - w‖ / ‖u‖ = ‖u - w‖ / ‖u‖ + ‖u - w‖ / ‖u‖ := by ring
  linarith

theorem chartScale_mul_le {z w : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    chartScale z * chartScale w ≤ 1 + M ^ 2 := by
  have h0 : 0 ≤ M := (norm_nonneg z).trans hz
  have hz' : chartScale z ≤ √(1 + M ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  have hw' : chartScale w ≤ √(1 + M ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
  calc chartScale z * chartScale w ≤ √(1 + M ^ 2) * √(1 + M ^ 2) :=
        mul_le_mul hz' hw' (chartScale_pos w).le (Real.sqrt_nonneg _)
    _ = 1 + M ^ 2 := Real.mul_self_sqrt (by positivity)

/-- The general step: with `M` the larger of `|z|, |w|`. -/
theorem dir_close_aux {a : ℝ} (ha : 0 < a) (p : Point) {z w : ℂ} {M : ℝ}
    (hMz : ‖z‖ ≤ M) (hMw : ‖w‖ ≤ M) (hM : M = ‖z‖ ∨ M = ‖w‖) (haM : a ≤ M) (hM1 : M ≤ 1 / a) :
    ‖(‖z‖⁻¹ : ℝ) • z - (‖w‖⁻¹ : ℝ) • w‖ ≤
      2 / a * ‖(chartPoint p z : Space) - chartPoint p w‖ := by
  have hM0 : 0 < M := ha.trans_le haM
  have hd := chartPoint_dist p z w
  rw [Subtype.dist_eq, dist_eq_norm] at hd
  rw [hd]
  by_cases hzw : z = w
  · subst hzw; simp
  have hsc := chartScale_mul_le hMz hMw
  have hpos := mul_pos (chartScale_pos z) (chartScale_pos w)
  -- `‖dz − dw‖ ≤ 2‖z − w‖/M`
  have key : ‖(‖z‖⁻¹ : ℝ) • z - (‖w‖⁻¹ : ℝ) • w‖ ≤ 2 * ‖z - w‖ / M := by
    rcases hM with rfl | rfl
    · have hz0 : z ≠ 0 := norm_pos_iff.mp hM0
      by_cases hw0 : w = 0
      · subst hw0; simp only [norm_zero, inv_zero, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm]
        rw [inv_mul_cancel₀ hM0.ne']
        rw [le_div_iff₀ hM0]; linarith
      exact norm_normalize_sub hz0 hw0
    · have hw0 : w ≠ 0 := norm_pos_iff.mp hM0
      by_cases hz0 : z = 0
      · subst hz0; simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_norm]
        rw [inv_mul_cancel₀ hM0.ne']
        rw [le_div_iff₀ hM0]; linarith
      rw [norm_sub_rev, norm_sub_rev z w]
      exact norm_normalize_sub hw0 hz0
  refine key.trans ?_
  -- `2‖z − w‖/M ≤ (2/a)·(2/(s_z s_w))‖z − w‖`, as `s_z s_w ≤ 1 + M² ≤ 2M/a`
  have hM2 : 1 + M ^ 2 ≤ 2 * M / a := by
    rw [le_div_iff₀ ha]
    have : M * a ≤ 1 := by rwa [le_div_iff₀ ha] at hM1
    nlinarith
  have hnz := norm_nonneg (z - w)
  rw [div_le_iff₀ hM0]
  have h3 : chartScale z * chartScale w ≤ 2 * M / a := hsc.trans hM2
  have h4 : 2 / a * (2 / (chartScale z * chartScale w) * ‖z - w‖) * M =
      (4 * M / a) / (chartScale z * chartScale w) * ‖z - w‖ := by
    field_simp; ring
  rw [h4]
  refine mul_le_mul_of_nonneg_right ?_ hnz
  rw [le_div_iff₀ hpos]
  have : 4 * M / a = 2 * (2 * M / a) := by ring
  linarith

theorem dir_close {a : ℝ} (ha : 0 < a) (p : Point) {z w : ℂ}
    (hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / a) (hw : a ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / a) :
    ‖(‖z‖⁻¹ : ℝ) • z - (‖w‖⁻¹ : ℝ) • w‖ ≤
      2 / a * ‖(chartPoint p z : Space) - chartPoint p w‖ := by
  rcases le_total ‖z‖ ‖w‖ with h | h
  · exact dir_close_aux ha p h le_rfl (Or.inr rfl) hw.1 hw.2
  · exact dir_close_aux ha p le_rfl h (Or.inl rfl) hz.1 hz.2

/-! ## 3. Angles on the unit circle -/

theorem norm_ei_sub_sq (α β : ℝ) : ‖ei α - ei β‖ ^ 2 = 2 - 2 * Real.cos (α - β) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [ei, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]

theorem norm_ei (θ : ℝ) : ‖ei θ‖ = 1 := by
  have h : ‖ei θ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ei, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem ei_arg {u : ℂ} (hu : ‖u‖ = 1) : ei (Complex.arg u) = u := by
  have h := Complex.norm_mul_cos_add_sin_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  rw [ei, Complex.ofReal_cos, Complex.ofReal_sin]; exact h

/-- Jordan: `2x²/π² ≤ 1 − cos x` for `|x| ≤ π`. -/
theorem one_sub_cos_ge {x : ℝ} (hx : |x| ≤ π) : 2 * x ^ 2 / π ^ 2 ≤ 1 - Real.cos x := by
  have hc : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    have e : Real.cos x = Real.cos (2 * (|x| / 2)) := by
      rw [← Real.cos_abs x]; congr 1; ring
    rw [e, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (|x| / 2)]
  have hj := Real.mul_le_sin (x := |x| / 2) (by positivity) (by linarith)
  have hp := pi_pos
  have h1 : |x| / π ≤ Real.sin (|x| / 2) := by
    have : 2 / π * (|x| / 2) = |x| / π := by field_simp
    linarith
  have h2 : (|x| / π) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [hc, div_pow, sq_abs] at *
  have : 2 * x ^ 2 / π ^ 2 = 2 * (x ^ 2 / π ^ 2) := by ring
  linarith

/-- The three intervals of directions within `πε/2` of `β` on the circle. -/
def arcSet (β ε : ℝ) : Set ℝ :=
  Set.Icc (β - π * ε / 2) (β + π * ε / 2) ∪ Set.Icc (β + 2 * π - π * ε / 2) (β + 2 * π + π * ε / 2) ∪
    Set.Icc (β - 2 * π - π * ε / 2) (β - 2 * π + π * ε / 2)

theorem ei_close {α β ε : ℝ} (hα : α ∈ Set.Ioc (-π) π) (hβ : β ∈ Set.Ioc (-π) π)
    (h : ‖ei α - ei β‖ ≤ ε) : α ∈ arcSet β ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  have hsq := norm_ei_sub_sq α β
  have h2 : ‖ei α - ei β‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hp := pi_pos
  -- the reduced difference
  have key : ∀ d : ℝ, |d| ≤ π → Real.cos d = Real.cos (α - β) → |d| ≤ π * ε / 2 := by
    intro d hd hcd
    have := one_sub_cos_ge hd
    have hd2 : d ^ 2 ≤ (π * ε / 2) ^ 2 := by
      have e : (π * ε / 2) ^ 2 = π ^ 2 * (ε ^ 2 / 4) := by ring
      rw [e]
      have : d ^ 2 / π ^ 2 ≤ ε ^ 2 / 4 := by
        have : 2 * d ^ 2 / π ^ 2 = 2 * (d ^ 2 / π ^ 2) := by ring
        linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    exact abs_le_of_sq_le_sq hd2 (by positivity)
  obtain ⟨ha1, ha2⟩ := hα
  obtain ⟨hb1, hb2⟩ := hβ
  rcases le_or_gt (α - β) π with h1 | h1
  · rcases le_or_gt (-π) (α - β) with h3 | h3
    · have := abs_le.mp (key (α - β) (abs_le.mpr ⟨h3, h1⟩) rfl)
      exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · have hc : Real.cos (α - β + 2 * π) = Real.cos (α - β) := Real.cos_add_two_pi _
      have := abs_le.mp (key (α - β + 2 * π) (abs_le.mpr ⟨by linarith, by linarith⟩) hc)
      exact Or.inr ⟨by linarith, by linarith⟩
  · have hc : Real.cos (α - β - 2 * π) = Real.cos (α - β) := Real.cos_sub_two_pi _
    have := abs_le.mp (key (α - β - 2 * π) (abs_le.mpr ⟨by linarith, by linarith⟩) hc)
    exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)

theorem volume_arcSet_le (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : volume.real (arcSet β ε) ≤ 3 * (π * ε) := by
  have hp := pi_pos
  have h := fun c : ℝ => Real.volume_real_Icc_of_le (a := c - π * ε / 2) (b := c + π * ε / 2)
    (by nlinarith)
  have e1 := h β
  have e2 := h (β + 2 * π)
  have e3 := h (β - 2 * π)
  unfold arcSet
  have u1 := measureReal_union_le (μ := volume)
    (Set.Icc (β - π * ε / 2) (β + π * ε / 2) ∪ Set.Icc (β + 2 * π - π * ε / 2) (β + 2 * π + π * ε / 2))
    (Set.Icc (β - 2 * π - π * ε / 2) (β - 2 * π + π * ε / 2))
  have u2 := measureReal_union_le (μ := volume) (Set.Icc (β - π * ε / 2) (β + π * ε / 2))
    (Set.Icc (β + 2 * π - π * ε / 2) (β + 2 * π + π * ε / 2))
  rw [e1, e2, e3] at *; linarith

/-- The directions `θ ∈ (−π, π)` with `e^{iθ}` within `ε` of a unit `u`. -/
theorem volume_dirBall_le {u : ℂ} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real ({θ : ℝ | ‖ei θ - u‖ ≤ ε} ∩ Set.Ioo (-π) π) ≤ 3 * (π * ε) := by
  refine le_trans (measureReal_mono ?_ ?_) (volume_arcSet_le (Complex.arg u) hε)
  · rintro θ ⟨hθ, h1, h2⟩
    rw [Set.mem_setOf_eq, ← ei_arg hu] at hθ
    exact ei_close ⟨h1, h2.le⟩ ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩ hθ
  · unfold arcSet
    exact measure_union_ne_top (measure_union_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
      measure_Icc_lt_top.ne

/-! ## 4. Areas -/

/-- The chart image of a measurable cone, as a measurable subset of `S²`. -/
def coneP (p : Point) (K : Set ℂ) : Set Point := {x | x ≠ p ∧ coordinateExtension p x ∈ K}

theorem measurableSet_coneP (p : Point) {K : Set ℂ} (hK : MeasurableSet K) :
    MeasurableSet (coneP p K) :=
  (measurableSet_singleton p).compl.inter
    (hK.preimage ((coordinateExtension_measurable p).comp measurable_subtype_coe))

theorem mem_coneP (p : Point) (K : Set ℂ) (z : ℂ) : chartPoint p z ∈ coneP p K ↔ z ∈ K := by
  simp only [coneP, Set.mem_setOf_eq, coordinateExtension_chartPoint, chartPoint_ne_pole, ne_eq,
    not_false_eq_true, true_and]

theorem area_coneP (p : Point) {K : Set ℂ} (hK : MeasurableSet K)
    (hcone : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ((r : ℂ) * ei θ ∈ K ↔ ei θ ∈ K)) :
    areaS.real (coneP p K) = 2 * volume.real ({θ | ei θ ∈ K} ∩ Set.Ioo (-π) π) := by
  have hE := measurableSet_coneP p hK
  rw [← radF_eq, ← integral_cone hK hcone, ← integral_indicator_one hE, areaS, sphereArea_eq pole p,
    integral_sphereArea p (f := (coneP p K).indicator 1) (measurable_one.indicator hE)]
  congr 1; funext z
  congr 1
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem ((mem_coneP p K z).mpr hz), Set.indicator_of_mem hz]; rfl
  · rw [Set.indicator_of_notMem (fun h => hz ((mem_coneP p K z).mp h)), Set.indicator_of_notMem hz]

/-- Off the annulus `a ≤ |z| ≤ 1/a` the chart points are within chord `2a` of `±p`. -/
theorem off_annulus {a : ℝ} (ha : 0 < a) (p x : Point) :
    (∃ z, a ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / a ∧ chartPoint p z = x) ∨
      x ∈ Metric.ball p (2 * a) ∪ Metric.ball (-p) (2 * a) := by
  by_cases hxp : x = p
  · subst hxp; right; left; simp [ha]
  obtain ⟨z, rfl⟩ := exists_chartPoint p x hxp
  by_cases h1 : a ≤ ‖z‖
  · by_cases h2 : ‖z‖ ≤ 1 / a
    · exact Or.inl ⟨z, h1, h2, rfl⟩
    · right; left
      rw [Metric.mem_ball, chartPoint_dist_pole]
      push Not at h2
      have hs : ‖z‖ < chartScale z := by
        rw [chartScale]
        exact Real.lt_sqrt_of_sq_lt (by linarith)
      have hz0 : 0 < ‖z‖ := lt_trans (by positivity) h2
      rw [div_lt_iff₀ (chartScale_pos z)]
      have : 1 < a * ‖z‖ := by rwa [div_lt_iff₀ ha, mul_comm] at h2
      nlinarith
  · right; right
    push Not at h1
    rw [Metric.mem_ball, ← chartPoint_zero p, chartPoint_dist]
    have hs0 : chartScale 0 = 1 := by simp [chartScale]
    have hs : 1 ≤ chartScale z := by
      rw [chartScale]; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg z])
    rw [hs0, mul_one, sub_zero]
    have : 2 / chartScale z ≤ 2 := by rw [div_le_iff₀ (chartScale_pos z)]; linarith
    nlinarith [norm_nonneg z]

end SphericalLogEnergy.Strain.SqrtLower
