import SqrtLimit.P.Moll

/-!
# Distance of the orientation field to its mollifications

Steps (1)–(3) of the telescoping, for an `OField Λ κ₀ R`, a disk `ball z (8L) ⊆ ball 0 R`, `L ≥ 1`, with
`E = e(ball z (8L))`:

* `base_L2` : `∫_{B_L} ‖W − W_s‖² ≤ C E` for `1/4 ≤ s ≤ 1/2` (from `osc`);
* `step_L1`, `step_L2` : `W_s − W_{2s}` in `L¹(B_L)` and `L²(B_L)`;
* `dist_moll` : for `1/2 ≤ s ≤ L`, `∫_{B_L} ‖W − W_s‖ ≤ C (L (1 + log L) √E + s E)` and
  `∫_{B_L} ‖W − W_s‖² ≤ C (1 + log L)² (E + E²)`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.P

/-! ## Integrals over disks -/

lemma area_ball (z : ℂ) {L : ℝ} (hL : 0 ≤ L) : volume.real (ball z L) = π * L ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL,
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- Bounded measurable functions are in `L²` of a disk. -/
lemma memLp_ball {f : ℂ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (z : ℂ) (L : ℝ) :
    MemLp f 2 (volume.restrict (ball z L)) := by
  haveI : IsFiniteMeasure (volume.restrict (ball z L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)

/-- Bounded measurable functions are integrable on a disk. -/
lemma integrableOn_ball {f : ℂ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (z : ℂ) (L : ℝ) :
    IntegrableOn f (ball z L) :=
  Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne hf.aestronglyMeasurable (ae_of_all _ hM)

/-- Cauchy–Schwarz on a disk: `∫_{B_L} f ≤ (π L²)^{1/2} (∫_{B_L} f²)^{1/2}`. -/
lemma integral_ball_le_sqrt {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (z : ℂ)
    {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in ball z L, f x ≤ √(π * L ^ 2) * √(∫ x in ball z L, f x ^ 2) := by
  have := integral_mul_le_sqrt (μ := volume.restrict (ball z L)) (f := fun _ => 1) (g := f)
    (fun _ => zero_le_one) hf0 (memLp_ball measurable_const (M := 1) (by simp) z L) (memLp_ball hf hM z L)
  simpa [area_ball z hL] using this

lemma measurable_mm (e : Measure ℂ) [IsFiniteMeasure e] (r : ℝ) : Measurable (mm e r) :=
  (measurable_ballMass_real e r).sqrt.add (measurable_ballMass_real e r)

lemma mm_le (e : Measure ℂ) [IsFiniteMeasure e] {r : ℝ} {x : ℂ} {T : Set ℂ} (h : ball x r ⊆ T) :
    mm e r x ≤ √(e.real T) + e.real T := by
  have : e.real (ball x r) ≤ e.real T := measureReal_mono h
  unfold mm; gcongr

lemma abs_mm_le (e : Measure ℂ) [IsFiniteMeasure e] (r : ℝ) (x : ℂ) : |mm e r x| ≤ √(e.real univ) + e.real univ := by
  rw [abs_of_nonneg (mm_nonneg _ _ _)]; exact mm_le e (subset_univ _)

/-- `L¹` norm of `√μ + μ` on a disk. -/
lemma integral_mm_le (e : Measure ℂ) [IsFiniteMeasure e] {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) {z : ℂ} {T : Set ℂ}
    (hT : ∀ x ∈ ball z L, ball x r ⊆ T) :
    ∫ x in ball z L, mm e r x ≤ π * (L * r * √(e.real T) + r ^ 2 * e.real T) := by
  have hb := measurable_ballMass_real e r
  have hb1 : ∀ x, |e.real (ball x r)| ≤ e.real univ := fun x => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)
  have hb2 : ∀ x, |√(e.real (ball x r))| ≤ √(e.real univ) := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (measureReal_mono (subset_univ _))
  have h1 := integral_ballMass_le e hr hT
  have h2 := integral_ball_le_sqrt hb.sqrt (fun _ => Real.sqrt_nonneg _) hb2 z hL
  simp only [Real.sq_sqrt (measureReal_nonneg (μ := e))] at h2
  have h3 : √(π * L ^ 2) * √(∫ x in ball z L, e.real (ball x r)) ≤ π * (L * r * √(e.real T)) := by
    calc _ ≤ √(π * L ^ 2) * √(π * r ^ 2 * e.real T) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul pi_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_mul pi_nonneg, Real.sqrt_sq hL,
          Real.sqrt_sq hr]
        linear_combination (L * r * √(e.real T)) * Real.mul_self_sqrt pi_nonneg
  unfold mm
  rw [integral_add (integrableOn_ball hb.sqrt hb2 z L) (integrableOn_ball hb hb1 z L)]
  linarith

/-- `L²` norm of `√μ + μ` on a disk. -/
lemma integral_mm_sq_le (e : Measure ℂ) [IsFiniteMeasure e] {r L : ℝ} (hr : 0 ≤ r) {z : ℂ} {T : Set ℂ}
    (hT : ∀ x ∈ ball z L, ball x r ⊆ T) :
    ∫ x in ball z L, mm e r x ^ 2 ≤ 2 * π * r ^ 2 * (e.real T + e.real T ^ 2) := by
  have h1 := integral_ballMass_le e hr hT
  calc ∫ x in ball z L, mm e r x ^ 2 ≤ ∫ x in ball z L, 2 * (1 + e.real T) * e.real (ball x r) := by
        refine setIntegral_mono_on ?_ ((integrableOn_ballMass e r measure_ball_lt_top.ne).const_mul _)
          measurableSet_ball fun x hx => ?_
        · refine integrableOn_ball ((measurable_mm e r).pow_const 2) (M := (√(e.real univ) + e.real univ) ^ 2)
            (fun x => ?_) z L
          rw [abs_pow]; gcongr; exact abs_mm_le e r x
        · have h2 : e.real (ball x r) ≤ e.real T := measureReal_mono (hT x hx)
          have h3 : 0 ≤ e.real (ball x r) := measureReal_nonneg
          have h4 := Real.sq_sqrt h3
          unfold mm
          nlinarith [sq_nonneg (√(e.real (ball x r)) - e.real (ball x r))]
    _ = 2 * (1 + e.real T) * ∫ x in ball z L, e.real (ball x r) := integral_const_mul _ _
    _ ≤ 2 * (1 + e.real T) * (π * r ^ 2 * e.real T) := by
        have : 0 ≤ e.real T := measureReal_nonneg
        gcongr
    _ = _ := by ring

/-! ## From local to global by averaging -/

lemma lintegral_ballMass_ge (ν : Measure ℂ) [SFinite ν] {r : ℝ} (hr : 0 ≤ r) {S U : Set ℂ} (hS : MeasurableSet S)
    (hSU : ∀ x ∈ S, ball x r ⊆ U) :
    ENNReal.ofReal (π * r ^ 2) * ν S ≤ ∫⁻ u in U, ν (ball u r) := by
  have hs : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h1 : ∫⁻ x in U, ν (ball x r) = ((volume.restrict U).prod ν) {p : ℂ × ℂ | dist p.2 p.1 < r} := by
    rw [Measure.prod_apply hs]; rfl
  rw [h1, Measure.prod_apply_symm hs, ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hS fun y hy => ?_) (setLIntegral_le_lintegral S _)
  have hpre : (fun x => (x, y)) ⁻¹' {p : ℂ × ℂ | dist p.2 p.1 < r} = ball y r := by
    ext x; simp [dist_comm]
  rw [hpre, Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left (hSU y hy), Complex.volume_ball,
    mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]
  gcongr
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- If `∫_{B_r(u)} f ≤ K e(B_ϱ(u))` for all `u ∈ U`, and `U` contains the `r`-neighbourhood of `S`, `T` the
`ϱ`-neighbourhood of `U`, then `r² ∫_S f ≤ K ϱ² e(T)`. -/
lemma integral_le_of_local (e : Measure ℂ) [IsFiniteMeasure e] {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) {r ϱ K : ℝ} (hr : 0 ≤ r) (hϱ : 0 ≤ ϱ) (hK : 0 ≤ K) {z : ℂ} {L : ℝ} {U T : Set ℂ}
    (hU : MeasurableSet U) (hSU : ∀ x ∈ ball z L, ball x r ⊆ U) (hUT : ∀ u ∈ U, ball u ϱ ⊆ T)
    (hloc : ∀ u ∈ U, ∫ x in ball u r, f x ≤ K * e.real (ball u ϱ)) :
    r ^ 2 * ∫ x in ball z L, f x ≤ K * (ϱ ^ 2 * e.real T) := by
  set ν : Measure ℂ := volume.withDensity fun x => ENNReal.ofReal (f x) with hν
  have hνb : ∀ u ρ, ν (ball u ρ) = ENNReal.ofReal (∫ x in ball u ρ, f x) := by
    intro u ρ
    rw [hν, withDensity_apply _ measurableSet_ball,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_ball hf hM u ρ) (ae_of_all _ hf0)]
  have h1 := lintegral_ballMass_ge ν hr (measurableSet_ball (x := z) (ε := L)) hSU
  have h2 : ∫⁻ u in U, ν (ball u r) ≤ ENNReal.ofReal K * (ENNReal.ofReal (π * ϱ ^ 2) * e T) := by
    calc ∫⁻ u in U, ν (ball u r) ≤ ∫⁻ u in U, ENNReal.ofReal K * e (ball u ϱ) := by
          refine setLIntegral_mono' hU fun u hu => ?_
          rw [hνb]
          refine (ENNReal.ofReal_le_ofReal (hloc u hu)).trans ?_
          rw [ENNReal.ofReal_mul hK, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal K * ∫⁻ u in U, e (ball u ϱ) := lintegral_const_mul _ (measurable_ballMass e ϱ)
      _ ≤ _ := by gcongr; exact lintegral_ballMass_le e hϱ hUT
  have h3 := h1.trans h2
  rw [hνb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (measure_ne_top e T),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : π * (r ^ 2 * ∫ x in ball z L, f x) ≤ π * (K * (ϱ ^ 2 * e.real T)) := by
    unfold Measure.real; linarith
  exact le_of_mul_le_mul_left h4 pi_pos

/-! ## The steps -/

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {R : ℝ}

lemma measurable_diff (O : OField Λ κ₀ R) {s : ℝ} (hs : 0 < s) : Measurable fun x => ‖O.W x - moll O.W s x‖ :=
  (O.measurable_W.sub (measurable_moll O.measurable_W O.norm_W hs)).norm

lemma abs_diff_le (O : OField Λ κ₀ R) {s : ℝ} (hs : 0 < s) (x : ℂ) : |‖O.W x - moll O.W s x‖| ≤ 2 * Λ := by
  rw [abs_norm]
  exact (norm_sub_le _ _).trans (by linarith [O.norm_W x, norm_moll_le O.norm_W hs x])

lemma measurable_diff2 (O : OField Λ κ₀ R) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Measurable fun x => ‖moll O.W s x - moll O.W t x‖ :=
  ((measurable_moll O.measurable_W O.norm_W hs).sub (measurable_moll O.measurable_W O.norm_W ht)).norm

lemma abs_diff2_le (O : OField Λ κ₀ R) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℂ) :
    |‖moll O.W s x - moll O.W t x‖| ≤ 2 * Λ := by
  rw [abs_norm]
  exact (norm_sub_le _ _).trans (by linarith [norm_moll_le O.norm_W ht x, norm_moll_le O.norm_W hs x])

/-- The constant of `base_L2`. -/
def Cbase (Λ : ℝ) : ℝ := 2 ^ 20 * Meta ^ 2 * Λ

/-- One disk of step (1). -/
lemma base_local (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 1 / 4 ≤ s) (hs' : s ≤ 1 / 2) {u : ℂ}
    (hu : ball u 4 ⊆ ball 0 R) :
    ∫ x in ball u (1 / 2), ‖O.W x - moll O.W s x‖ ^ 2 ≤ 2 ^ 13 * Meta ^ 2 * Λ * O.e.real (ball u 4) := by
  have hs0 : 0 < s := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hM := one_le_Meta
  obtain ⟨c, hc⟩ := O.osc u hu
  set q := Λ * O.e.real (ball u 4) with hq
  have hq0 : 0 ≤ q := mul_nonneg hΛ0 measureReal_nonneg
  have hgm : Measurable fun y => ‖O.W y - c‖ := (O.measurable_W.sub_const c).norm
  have hgb : ∀ y, |‖O.W y - c‖| ≤ Λ + ‖c‖ := fun y => by
    rw [abs_norm]; exact (norm_sub_le _ _).trans (by linarith [O.norm_W y])
  have h1 : ∫ y in ball u 1, ‖O.W y - c‖ ≤ 2 * √q := by
    refine (integral_ball_le_sqrt hgm (fun _ => norm_nonneg _) hgb u zero_le_one).trans ?_
    have : √(π * 1 ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    gcongr
  have hpt : ∀ x ∈ ball u (1 / 2), ‖O.W x - moll O.W s x‖ ^ 2 ≤ 2 * ‖O.W x - c‖ ^ 2 + 2 ^ 11 * Meta ^ 2 * q := by
    intro x hx
    have hi : Integrable fun y => ((etaT s x y : ℝ) : ℂ) * c := (etaT_integrable (x := x) hs0).ofReal.mul_const c
    have h2 : moll O.W s x - c = ∫ y, ((etaT s x y : ℝ) : ℂ) * (O.W y - c) := by
      simp only [mul_sub]
      rw [integral_sub (integrable_etaT_mul O.measurable_W O.norm_W hs0 x) hi,
        integral_mul_const, integral_complex_ofReal, etaT_integral hs0]
      simp [moll]
    have h3 : ‖moll O.W s x - c‖ ≤ 32 * Meta * √q := by
      rw [h2]
      calc _ ≤ ∫ y, (ball u 1).indicator (fun y => 16 * Meta * ‖O.W y - c‖) y := by
            refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2
              ((integrableOn_ball hgm hgb u 1).const_mul _)) (ae_of_all _ fun y => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases hy : y ∈ ball u 1
            · rw [indicator_of_mem hy]
              gcongr
              refine (etaT_le hs0 y).trans ?_
              rw [div_le_iff₀ (by positivity)]
              have : (1 : ℝ) ≤ 16 * s ^ 2 := by nlinarith
              nlinarith
            · rw [indicator_of_notMem hy]
              have : etaT s x y = 0 := by
                by_contra h
                have h4 := mem_closedBall.1 (etaT_supp hs0 h)
                have h5 := mem_ball.1 hx
                exact hy (mem_ball.2 (by linarith [dist_triangle y x u]))
              simp [this]
        _ = 16 * Meta * ∫ y in ball u 1, ‖O.W y - c‖ := by
            rw [integral_indicator measurableSet_ball, integral_const_mul]
        _ ≤ 16 * Meta * (2 * √q) := by gcongr
        _ = _ := by ring
    have h4 : ‖moll O.W s x - c‖ ^ 2 ≤ 2 ^ 10 * Meta ^ 2 * q := by
      calc _ ≤ (32 * Meta * √q) ^ 2 := by gcongr
        _ = 2 ^ 10 * Meta ^ 2 * √q ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hq0]
    have h5 : ‖O.W x - moll O.W s x‖ ≤ ‖O.W x - c‖ + ‖moll O.W s x - c‖ := by
      have := norm_sub_le (O.W x - c) (moll O.W s x - c)
      rwa [sub_sub_sub_cancel_right] at this
    have h6 : ‖O.W x - moll O.W s x‖ ^ 2 ≤ (‖O.W x - c‖ + ‖moll O.W s x - c‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖O.W x - c‖ - ‖moll O.W s x - c‖)]
  have hg2 : ∀ L, IntegrableOn (fun y => ‖O.W y - c‖ ^ 2) (ball u L) := fun L =>
    integrableOn_ball (hgm.pow_const 2) (M := (Λ + ‖c‖) ^ 2) (fun y => by rw [abs_pow]; gcongr; exact hgb y) u L
  calc _ ≤ ∫ x in ball u (1 / 2), (2 * ‖O.W x - c‖ ^ 2 + 2 ^ 11 * Meta ^ 2 * q) := by
        refine setIntegral_mono_on (integrableOn_ball ((measurable_diff O hs0).pow_const 2) (M := (2 * Λ) ^ 2)
          (fun y => by rw [abs_pow]; gcongr; exact abs_diff_le O hs0 y) u _)
          (((hg2 _).const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) measurableSet_ball hpt
    _ = 2 * (∫ x in ball u (1 / 2), ‖O.W x - c‖ ^ 2) + π * (1 / 2) ^ 2 * (2 ^ 11 * Meta ^ 2 * q) := by
        rw [integral_add ((hg2 _).const_mul 2) (integrableOn_const measure_ball_lt_top.ne), integral_const_mul,
          setIntegral_const, area_ball u (by norm_num), smul_eq_mul]
    _ ≤ 2 * q + 1 * (2 ^ 11 * Meta ^ 2 * q) := by
        have h7 : ∫ x in ball u (1 / 2), ‖O.W x - c‖ ^ 2 ≤ q :=
          (setIntegral_mono_set (hg2 1) (ae_of_all _ fun _ => by positivity)
            (ball_subset_ball (by norm_num)).eventuallyLE).trans hc
        have h8 : π * (1 / 2) ^ 2 ≤ 1 := by linarith [Real.pi_lt_four]
        gcongr
    _ ≤ 2 ^ 13 * Meta ^ 2 * q := by nlinarith [mul_nonneg hq0 (show 0 ≤ Meta ^ 2 - 1 by nlinarith)]
    _ = _ := by rw [hq]; ring

/-- **Step (1)**: `∫_{B_L} ‖W − W_s‖² ≤ C E` for `1/4 ≤ s ≤ 1/2`. -/
theorem base_L2 (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 1 / 4 ≤ s) (hs' : s ≤ 1 / 2) {z : ℂ} {L : ℝ}
    (hL : 1 ≤ L) (hR : ball z (8 * L) ⊆ ball 0 R) :
    ∫ x in ball z L, ‖O.W x - moll O.W s x‖ ^ 2 ≤ Cbase Λ * O.e.real (ball z (8 * L)) := by
  haveI := O.finite_e
  have hs0 : 0 < s := by linarith
  have hM := Meta_nonneg
  have hUT : ∀ u ∈ ball z (L + 1 / 2), ball u 4 ⊆ ball z (8 * L) := fun u hu =>
    ball_subset_ball' (by have := mem_ball.1 hu; linarith)
  have := integral_le_of_local O.e ((measurable_diff O hs0).pow_const 2) (fun _ => by positivity) (M := (2 * Λ) ^ 2)
    (fun y => by rw [abs_pow]; gcongr; exact abs_diff_le O hs0 y) (r := 1 / 2) (ϱ := 4)
    (K := 2 ^ 13 * Meta ^ 2 * Λ) (by norm_num) (by norm_num) (by positivity) (z := z) (L := L)
    (U := ball z (L + 1 / 2)) (T := ball z (8 * L)) measurableSet_ball
    (fun x hx => ball_subset_ball' (by have := mem_ball.1 hx; linarith)) hUT
    (fun u hu => base_local O hΛ hs hs' ((hUT u hu).trans hR))
  have h0 : 0 ≤ Meta ^ 2 * Λ * O.e.real (ball z (8 * L)) := mul_nonneg (by positivity) measureReal_nonneg
  unfold Cbase
  nlinarith

/-- **Step (2) in `L¹`**: `∫_{B_L} ‖W_s − W_{2s}‖ ≤ C (L √E + s E)`, `1/4 ≤ s ≤ L/2`. -/
theorem step_L1 (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hs : 1 / 4 ≤ s)
    (hsL : 2 * s ≤ L) (hR : ball z (8 * L) ⊆ ball 0 R) :
    ∫ x in ball z L, ‖moll O.W s x - moll O.W (2 * s) x‖ ≤
      484 * π * Cmoll Λ * (L * √(O.e.real (ball z (8 * L))) + s * O.e.real (ball z (8 * L))) := by
  haveI := O.finite_e
  have hs0 : 0 < s := by linarith
  have hC := Cmoll_nonneg hΛ
  have hT : ∀ x ∈ ball z L, ball x (2 * s + 5) ⊆ ball z (8 * L) := fun x hx =>
    ball_subset_ball' (by have := mem_ball.1 hx; linarith)
  set E := O.e.real (ball z (8 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  calc _ ≤ ∫ x in ball z L, Cmoll Λ / s * mm O.e (2 * s + 5) x := by
        refine setIntegral_mono_on (integrableOn_ball (measurable_diff2 O hs0 (by positivity))
          (abs_diff2_le O hs0 (by positivity)) z L)
          ((integrableOn_ball (measurable_mm _ _) (abs_mm_le _ _) z L).const_mul _) measurableSet_ball
          fun x hx => moll_sub_le O hΛ hs ((hT x hx).trans hR)
    _ = Cmoll Λ / s * ∫ x in ball z L, mm O.e (2 * s + 5) x := integral_const_mul _ _
    _ ≤ Cmoll Λ / s * (π * (L * (2 * s + 5) * √E + (2 * s + 5) ^ 2 * E)) := by
        gcongr; exact integral_mm_le O.e (by positivity) (by linarith) hT
    _ ≤ Cmoll Λ / s * (π * (L * (484 * s) * √E + (22 * s) ^ 2 * E)) := by
        gcongr <;> linarith
    _ = _ := by field_simp; ring

/-- **Step (2) in `L²`**: `∫_{B_L} ‖W_s − W_{2s}‖² ≤ C (E + E²)`, `1/4 ≤ s ≤ L/2`. -/
theorem step_L2 (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hs : 1 / 4 ≤ s)
    (hsL : 2 * s ≤ L) (hR : ball z (8 * L) ⊆ ball 0 R) :
    ∫ x in ball z L, ‖moll O.W s x - moll O.W (2 * s) x‖ ^ 2 ≤
      968 * π * Cmoll Λ ^ 2 * (O.e.real (ball z (8 * L)) + O.e.real (ball z (8 * L)) ^ 2) := by
  haveI := O.finite_e
  have hs0 : 0 < s := by linarith
  have hC := Cmoll_nonneg hΛ
  have hT : ∀ x ∈ ball z L, ball x (2 * s + 5) ⊆ ball z (8 * L) := fun x hx =>
    ball_subset_ball' (by have := mem_ball.1 hx; linarith)
  set E := O.e.real (ball z (8 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  calc _ ≤ ∫ x in ball z L, (Cmoll Λ / s) ^ 2 * mm O.e (2 * s + 5) x ^ 2 := by
        refine setIntegral_mono_on (integrableOn_ball ((measurable_diff2 O hs0 (by positivity)).pow_const 2)
          (M := (2 * Λ) ^ 2) (fun x => by rw [abs_pow]; gcongr; exact abs_diff2_le O hs0 (by positivity) x) z L)
          ((integrableOn_ball ((measurable_mm _ _).pow_const 2) (M := (√(O.e.real univ) + O.e.real univ) ^ 2)
            (fun x => by rw [abs_pow]; gcongr; exact abs_mm_le _ _ x) z L).const_mul _) measurableSet_ball
          fun x hx => ?_
        rw [← mul_pow]
        gcongr
        exact moll_sub_le O hΛ hs ((hT x hx).trans hR)
    _ = (Cmoll Λ / s) ^ 2 * ∫ x in ball z L, mm O.e (2 * s + 5) x ^ 2 := integral_const_mul _ _
    _ ≤ (Cmoll Λ / s) ^ 2 * (2 * π * (2 * s + 5) ^ 2 * (E + E ^ 2)) := by
        gcongr; exact integral_mm_sq_le O.e (by positivity) hT
    _ ≤ (Cmoll Λ / s) ^ 2 * (2 * π * (22 * s) ^ 2 * (E + E ^ 2)) := by
        gcongr; linarith
    _ = _ := by field_simp; ring

/-- Dyadic scales: every `s ∈ [1/2, L]` is `2^k s₀` with `s₀ ∈ [1/4, 1/2]` and `k ≤ 2 (1 + log L)`. -/
lemma exists_scale {s L : ℝ} (hL : 1 ≤ L) (hs : 1 / 2 ≤ s) (hsL : s ≤ L) :
    ∃ (k : ℕ) (s₀ : ℝ), 1 / 4 ≤ s₀ ∧ s₀ ≤ 1 / 2 ∧ s = 2 ^ k * s₀ ∧ (k : ℝ) ≤ 2 * (1 + log L) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ 2 * s by linarith) (one_lt_two (α := ℝ))
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨n + 1, s / 2 ^ (n + 1), ?_, ?_, by field_simp, ?_⟩
  · rw [le_div_iff₀ (by positivity), pow_succ]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have h3 : (n : ℝ) * log 2 ≤ log 2 + log L := by
      rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hp (by linarith)
    have h4 := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h5 : 0 ≤ log L := Real.log_nonneg hL
    push_cast
    nlinarith

/-- The constant of `dist_moll`. -/
def Cdist (Λ : ℝ) : ℝ := 2 * √(Cbase Λ) + 968 * π * Cmoll Λ + 3 * (Cbase Λ + 1936 * π * Cmoll Λ ^ 2)

lemma Cbase_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ Cbase Λ := by unfold Cbase; positivity

lemma Cdist_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ Cdist Λ := by
  have := Cmoll_nonneg hΛ; have := Cbase_nonneg hΛ; unfold Cdist; positivity

/-- **Distance of `W` to `W_s`** (steps (1)–(3) of the telescoping): for `1/2 ≤ s ≤ L`, `E = e(ball z (8L))`,
`∫_{B_L} ‖W − W_s‖ ≤ C (L (1 + log L) √E + s E)` and `∫_{B_L} ‖W − W_s‖² ≤ C (1 + log L)² (E + E²)`. -/
theorem dist_moll (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hs : 1 / 2 ≤ s)
    (hsL : s ≤ L) (hR : ball z (8 * L) ⊆ ball 0 R) :
    ∫ x in ball z L, ‖O.W x - moll O.W s x‖ ≤
        Cdist Λ * (L * (1 + log L) * √(O.e.real (ball z (8 * L))) + s * O.e.real (ball z (8 * L))) ∧
      ∫ x in ball z L, ‖O.W x - moll O.W s x‖ ^ 2 ≤
        Cdist Λ * (1 + log L) ^ 2 * (O.e.real (ball z (8 * L)) + O.e.real (ball z (8 * L)) ^ 2) := by
  obtain ⟨k, s₀, hs₀, hs₀', rfl, hk⟩ := exists_scale hL hs hsL
  have hC := Cmoll_nonneg hΛ
  have hB := Cbase_nonneg hΛ
  have h0 : 0 < s₀ := by linarith
  have hj0 : ∀ j : ℕ, 0 < 2 ^ j * s₀ := fun j => by positivity
  have hℓ : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  set ℓ := 1 + log L with hℓd
  set E := O.e.real (ball z (8 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  -- the telescoping sum
  set a : ℂ → ℝ := fun x => ‖O.W x - moll O.W s₀ x‖ with ha
  set b : ℕ → ℂ → ℝ := fun j x => ‖moll O.W (2 ^ j * s₀) x - moll O.W (2 * (2 ^ j * s₀)) x‖ with hb
  have hsum : ∀ x, ‖O.W x - moll O.W (2 ^ k * s₀) x‖ ≤ a x + ∑ j ∈ Finset.range k, b j x := by
    intro x
    have h1 : O.W x - moll O.W (2 ^ k * s₀) x = (O.W x - moll O.W s₀ x) +
        ∑ j ∈ Finset.range k, (moll O.W (2 ^ j * s₀) x - moll O.W (2 * (2 ^ j * s₀)) x) := by
      have h2 := Finset.sum_range_sub' (fun j => moll O.W (2 ^ j * s₀) x) k
      simp only [pow_succ', mul_assoc, pow_zero, one_mul] at h2
      rw [h2]; ring
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have ham : Measurable a := measurable_diff O h0
  have hab : ∀ x, |a x| ≤ 2 * Λ := abs_diff_le O h0
  have hbm : ∀ j, Measurable (b j) := fun j => measurable_diff2 O (hj0 j) (by have := hj0 j; positivity)
  have hbb : ∀ j x, |b j x| ≤ 2 * Λ := fun j => abs_diff2_le O (hj0 j) (by have := hj0 j; positivity)
  have hsq : ∀ {f : ℂ → ℝ}, Measurable f → (∀ x, |f x| ≤ 2 * Λ) → IntegrableOn (fun x => f x ^ 2) (ball z L) :=
    fun hf hf' => integrableOn_ball (hf.pow_const 2) (M := (2 * Λ) ^ 2)
      (fun x => by rw [abs_pow]; gcongr; exact hf' x) z L
  -- the scales
  have hscale : ∀ j ∈ Finset.range k, 1 / 4 ≤ 2 ^ j * s₀ ∧ 2 * (2 ^ j * s₀) ≤ L := by
    intro j hj
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj)
    constructor
    · nlinarith
    · calc 2 * (2 ^ j * s₀) = 2 ^ (j + 1) * s₀ := by ring
        _ ≤ 2 ^ k * s₀ := by gcongr
        _ ≤ L := hsL
  have hgeo : ∑ j ∈ Finset.range k, 2 ^ j * s₀ ≤ 2 ^ k * s₀ := by
    rw [← Finset.sum_mul]
    gcongr
    rw [geom_sum_eq (by norm_num)]; norm_num
  have hbase := base_L2 O hΛ hs₀ hs₀' hL hR
  constructor
  · -- L¹
    have h1 : ∫ x in ball z L, a x ≤ 2 * √(Cbase Λ) * (L * √E) := by
      refine (integral_ball_le_sqrt ham (fun _ => norm_nonneg _) hab z (by linarith)).trans ?_
      calc √(π * L ^ 2) * √(∫ x in ball z L, a x ^ 2) ≤ (2 * L) * √(Cbase Λ * E) := by
            gcongr
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [Real.pi_lt_four, sq_nonneg L]
        _ = _ := by rw [Real.sqrt_mul hB]; ring
    calc _ ≤ ∫ x in ball z L, (a x + ∑ j ∈ Finset.range k, b j x) :=
          setIntegral_mono_on (integrableOn_ball (measurable_diff O (hj0 k)) (abs_diff_le O (hj0 k)) z L)
            ((integrableOn_ball ham hab z L).add (integrable_finsetSum _ fun j _ =>
              integrableOn_ball (hbm j) (hbb j) z L)) measurableSet_ball fun x _ => hsum x
      _ = (∫ x in ball z L, a x) + ∑ j ∈ Finset.range k, ∫ x in ball z L, b j x := by
          rw [integral_add (integrableOn_ball ham hab z L) (integrable_finsetSum _ fun j _ =>
              integrableOn_ball (hbm j) (hbb j) z L),
            integral_finsetSum _ fun j _ => integrableOn_ball (hbm j) (hbb j) z L]
      _ ≤ 2 * √(Cbase Λ) * (L * √E) +
            ∑ j ∈ Finset.range k, 484 * π * Cmoll Λ * (L * √E + 2 ^ j * s₀ * E) := by
          refine add_le_add h1 (Finset.sum_le_sum fun j hj => ?_)
          exact step_L1 O hΛ hL (hscale j hj).1 (hscale j hj).2 hR
      _ = 2 * √(Cbase Λ) * (L * √E) +
            484 * π * Cmoll Λ * (k * (L * √E) + (∑ j ∈ Finset.range k, 2 ^ j * s₀) * E) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]; simp
      _ ≤ 2 * √(Cbase Λ) * (ℓ * (L * √E)) +
            484 * π * Cmoll Λ * (2 * ℓ * (L * √E) + 2 ^ k * s₀ * E) := by
          have : L * √E ≤ ℓ * (L * √E) := le_mul_of_one_le_left (by positivity) hℓ
          gcongr
      _ ≤ 2 * √(Cbase Λ) * (ℓ * (L * √E) + 2 ^ k * s₀ * E) +
            484 * π * Cmoll Λ * (2 * (ℓ * (L * √E) + 2 ^ k * s₀ * E)) := by
          have : 0 ≤ 2 ^ k * s₀ * E := by positivity
          gcongr <;> linarith
      _ = (2 * √(Cbase Λ) + 968 * π * Cmoll Λ) * (L * ℓ * √E + 2 ^ k * s₀ * E) := by ring
      _ ≤ _ := by
          have : 2 * √(Cbase Λ) + 968 * π * Cmoll Λ ≤ Cdist Λ := le_add_of_nonneg_right (by positivity)
          gcongr
  · -- L²
    have hF : 0 ≤ E + E ^ 2 := by positivity
    have hpt : ∀ x, ‖O.W x - moll O.W (2 ^ k * s₀) x‖ ^ 2 ≤
        (k + 1) * (a x ^ 2 + ∑ j ∈ Finset.range k, b j x ^ 2) := by
      intro x
      have ha0 : 0 ≤ a x := norm_nonneg _
      have hS : 0 ≤ ∑ j ∈ Finset.range k, b j x := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1 : (∑ j ∈ Finset.range k, b j x) ^ 2 ≤ k * ∑ j ∈ Finset.range k, b j x ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun j => b j x)
      have h2 : ‖O.W x - moll O.W (2 ^ k * s₀) x‖ ^ 2 ≤ (a x + ∑ j ∈ Finset.range k, b j x) ^ 2 := by
        gcongr; exact hsum x
      refine h2.trans ?_
      set S := ∑ j ∈ Finset.range k, b j x with hSd
      set Q := ∑ j ∈ Finset.range k, b j x ^ 2 with hQd
      by_cases hk0 : k = 0
      · subst hk0; simp [hSd, hQd]
      · have hk1 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have h3 : 2 * a x * S ≤ k * a x ^ 2 + S ^ 2 / k := by
          have : 0 ≤ (k * a x - S) ^ 2 / k := by positivity
          have e : (k * a x - S) ^ 2 / k = k * a x ^ 2 - 2 * a x * S + S ^ 2 / k := by field_simp; ring
          linarith
        have h4 : S ^ 2 / k ≤ Q := by rw [div_le_iff₀ hk1]; linarith
        nlinarith
    have hsi : IntegrableOn (fun x => ∑ j ∈ Finset.range k, b j x ^ 2) (ball z L) :=
      integrable_finsetSum _ fun j _ => hsq (hbm j) (hbb j)
    have hsi' : IntegrableOn (fun x => (k + 1) * (a x ^ 2 + ∑ j ∈ Finset.range k, b j x ^ 2)) (ball z L) :=
      ((hsq ham hab).add hsi).const_mul ((k : ℝ) + 1)
    calc _ ≤ ∫ x in ball z L, (k + 1) * (a x ^ 2 + ∑ j ∈ Finset.range k, b j x ^ 2) :=
          setIntegral_mono_on (hsq (measurable_diff O (hj0 k)) (abs_diff_le O (hj0 k)))
            hsi' measurableSet_ball fun x _ => hpt x
      _ = (k + 1) * ((∫ x in ball z L, a x ^ 2) + ∑ j ∈ Finset.range k, ∫ x in ball z L, b j x ^ 2) := by
          rw [integral_const_mul, integral_add (hsq ham hab) hsi,
            integral_finsetSum _ fun j _ => hsq (hbm j) (hbb j)]
      _ ≤ (k + 1) * (Cbase Λ * E + ∑ _j ∈ Finset.range k, 968 * π * Cmoll Λ ^ 2 * (E + E ^ 2)) := by
          gcongr with j hj
          exact step_L2 O hΛ hL (hscale j hj).1 (hscale j hj).2 hR
      _ = (k + 1) * (Cbase Λ * E + k * (968 * π * Cmoll Λ ^ 2 * (E + E ^ 2))) := by simp
      _ ≤ (3 * ℓ) * (Cbase Λ * (ℓ * (E + E ^ 2)) + 2 * ℓ * (968 * π * Cmoll Λ ^ 2 * (E + E ^ 2))) := by
          have h5 : E ≤ ℓ * (E + E ^ 2) := by nlinarith [sq_nonneg E]
          gcongr
          linarith
      _ = 3 * (Cbase Λ + 1936 * π * Cmoll Λ ^ 2) * ℓ ^ 2 * (E + E ^ 2) := by ring
      _ ≤ _ := by
          have : 3 * (Cbase Λ + 1936 * π * Cmoll Λ ^ 2) ≤ Cdist Λ := le_add_of_nonneg_left (by positivity)
          gcongr

/-- **Step (4)**: `‖W_s(x) − W_s(z)‖ ≤ C (√E + E) L / s²` for `x ∈ B_L(z)`, `1/4 ≤ s ≤ L`. -/
theorem moll_sub_center (O : OField Λ κ₀ R) (hΛ : 1 ≤ Λ) {s : ℝ} {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hs : 1 / 4 ≤ s)
    (hsL : s ≤ L) (hR : ball z (8 * L) ⊆ ball 0 R) {x : ℂ} (hx : x ∈ ball z L) :
    ‖moll O.W s x - moll O.W s z‖ ≤
      2 * (Cmoll Λ / s ^ 2 * (√(O.e.real (ball z (8 * L))) + O.e.real (ball z (8 * L)))) * L := by
  haveI := O.finite_e
  have hC := Cmoll_nonneg hΛ
  refine moll_sub_center_le O.measurable_W O.norm_W (by linarith) (fun y hy i => ?_) hx
  have hT : ball y (s + 5) ⊆ ball z (8 * L) := ball_subset_ball' (by have := mem_ball.1 hy; linarith)
  exact (pd_moll_le O hΛ hs (hT.trans hR) i).trans (by gcongr; exact mm_le O.e hT)

end Paper3.SqrtLimit.P
