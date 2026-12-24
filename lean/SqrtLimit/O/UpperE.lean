import SqrtLimit.O.Field

/-!
# Node O, part 7: `e` is bounded by the excess measure

Pointwise `dens w ≤ C (μ(B(Ψ w, 12ρ)) + θ⁴)` (`dens_le`, from `good_mass` and `bad_mass`); integrating over a disk and
exchanging the order of integration gives `e_upper`. No counting of faces is needed.
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)
open Paper3.SqrtLimit.Excess

variable {N : ℕ}

theorem chartPt_lip (hN : 0 < N) (F : Frame) (w w' : ℂ) :
    ‖chartPt N F w - chartPt N F w'‖ ≤ rhoN N * ‖w - w'‖ := by
  have hρ : 0 < rhoN N := by rw [rhoN_eq]; exact rho0_pos hN
  refine (SqrtUpper.A3.Defect.gnomF_lip F _ _).trans (le_of_eq ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]

theorem excessBall_mono {X : Configuration N} {R : ℝ} (c : Ctx X R) {y y' : Space} {r r' : ℝ}
    (h : ‖y - y'‖ + r ≤ r') : excessBall X y r ≤ excessBall X y' r' := by
  haveI := excessMeasure_isFinite c.hN c.hs
  refine measureReal_mono fun x hx => ?_
  have := norm_sub_le_norm_sub_add_norm_sub (x : Space) y y'
  simp only [Set.mem_setOf_eq] at hx ⊢
  linarith

theorem dens_le {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    dens X F R w ≤ (3 * cE + 1 / cB) * excessBall X (chartPt N F w) (12 * rhoN N) +
      (3 * errB3c + 1) * th N R ^ 4 := by
  rw [mem_ball_zero_iff] at hw
  have hρ := c.ρpos
  have hρ' := rho0_pos c.hN
  have hE := excessBall_nonneg X (chartPt N F w) (12 * rhoN N)
  have hB := cB_pos
  have h4 : rho0 N ^ 4 ≤ th N R ^ 4 := by
    refine pow_le_pow_left₀ hρ'.le ?_ 4
    unfold th
    have := c.hR
    exact le_mul_of_one_le_right hρ'.le (by linarith)
  have h1 : faceFn X (chartPt N F w) (fun t => triSq (Zc X) t) 0 ≤
      3 * cE * excessBall X (chartPt N F w) (12 * rhoN N) + 3 * errB3c * th N R ^ 4 := by
    have herr := errB3c_nonneg
    have hc := cE_pos
    rcases faceFn_cases' X (chartPt N F w) with ⟨t, ht, hg, hK, he⟩ | ⟨-, he⟩
    · rw [he]
      refine (good_mass c.hρ c.hN c.hs c.hZ ht hg hK (r := 12 * rhoN N) (by rw [rhoN_eq]; linarith)).trans ?_
      gcongr
    · rw [he]
      have : 0 ≤ th N R ^ 4 := (by positivity : 0 ≤ rho0 N ^ 4).trans h4
      positivity
  have h2 : (nbS X F).indicator (1 : ℂ → ℝ) w ≤ 1 / cB * excessBall X (chartPt N F w) (12 * rhoN N) := by
    by_cases h : w ∈ nbS X F
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨htT, hb⟩ := mem_filter.mp ht
      obtain ⟨y, hy, hwy⟩ := mem_thickening_iff.mp hwt
      rw [dist_eq_norm] at hwy
      have hy1 : ‖y‖ ≤ R + 2 := by
        calc ‖y‖ = ‖w - (w - y)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖w - y‖ := norm_sub_le _ _
          _ ≤ R + 2 := by linarith
      have h3 := bad_mass c.hρ c.hN c.hs c.hZ c.herr F (z := y)
        ((c.scale hy1 (by norm_num)).1.trans (by norm_num)) htT hb hy (r := 8 * rhoN N) (by rw [rhoN_eq])
      have h5 : excessBall X (chartPt N F y) (8 * rhoN N) ≤ excessBall X (chartPt N F w) (12 * rhoN N) := by
        refine excessBall_mono c ?_
        have := chartPt_lip c.hN F y w
        rw [norm_sub_rev y w] at this
        nlinarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hB]; linarith
    · rw [Set.indicator_of_notMem h]; positivity
  unfold dens
  linarith

/-- **`e` against the excess measure.** -/
theorem e_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {X : Configuration N} {R : ℝ}, Ctx X R → ∀ (F : Frame) (z : ℂ) (s : ℝ),
    1 ≤ s → ball z s ⊆ ball (0 : ℂ) R →
    (eM X F R).real (ball z s) ≤
      C * (excessBall X (chartPt N F z) (rhoN N * (2 * s + 12)) + (rhoN N * R) ^ 4 * s ^ 2) := by
  have hB := cB_pos
  have hc := cE_pos
  have herr := errB3c_nonneg
  set C₁ := 3 * cE + 1 / cB with hC1
  set C₂ := (3 * errB3c + 1) * 11 ^ 4 with hC2
  have hC1p : 0 ≤ C₁ := by positivity
  have hC2p : 0 ≤ C₂ := by positivity
  refine ⟨C₁ * (625 * π) + C₂ * π, by positivity, ?_⟩
  intro N X R c F z s hs hsub
  haveI := excessMeasure_isFinite c.hN c.hs
  have hρ := c.ρpos
  set μ := excessMeasure X with hμ
  set r := 12 * rhoN N with hr
  -- the incidence set
  set E : Set (ℂ × Point) := {q | q.1 ∈ ball z s ∧ ‖(q.2 : Space) - chartPt N F q.1‖ ≤ r} with hEdef
  have hcont : Continuous fun q : ℂ × Point => ‖(q.2 : Space) - chartPt N F q.1‖ := by
    have : Continuous fun q : ℂ × Point => ((gP N F q.1 : Point) : Space) :=
      continuous_subtype_val.comp ((gP_continuous F).comp continuous_fst)
    exact ((continuous_subtype_val.comp continuous_snd).sub this).norm
  have hEm : MeasurableSet E :=
    (isOpen_ball.preimage continuous_fst).measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
  have hz1 : ‖z‖ ≤ R := by
    have := hsub (mem_ball_self (by linarith : 0 < s))
    rw [mem_ball_zero_iff] at this; exact this.le
  -- sections over `x`
  have hsec : ∀ x : Point, volume ((fun w => (w, x)) ⁻¹' E) ≤
      ({x : Point | ‖(x : Space) - chartPt N F z‖ ≤ rhoN N * (2 * s + 12)}.indicator
        (fun _ => ENNReal.ofReal (625 * π)) x) := by
    intro x
    by_cases hne : ((fun w => (w, x)) ⁻¹' E).Nonempty
    · obtain ⟨w₀, hw0, hx0⟩ := hne
      simp only at hw0 hx0
      have hxm : x ∈ {x : Point | ‖(x : Space) - chartPt N F z‖ ≤ rhoN N * (2 * s + 12)} := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (x : Space) (chartPt N F w₀) (chartPt N F z)
        have h2 := chartPt_lip c.hN F w₀ z
        rw [mem_ball, dist_eq_norm] at hw0
        have h3 : rhoN N * ‖w₀ - z‖ ≤ rhoN N * s := by gcongr
        have h4 : 0 ≤ rhoN N * s := by positivity
        simp only [Set.mem_setOf_eq]
        rw [hr] at hx0
        nlinarith
      rw [Set.indicator_of_mem hxm]
      have hsubset : (fun w => (w, x)) ⁻¹' E ⊆ ball w₀ 25 := by
        rintro w ⟨hw, hx⟩
        simp only at hw hx
        rw [mem_ball, dist_eq_norm]
        have b0 := (mem_ball_zero_iff.mp (hsub hw0)).le
        have b1 := (mem_ball_zero_iff.mp (hsub hw)).le
        have s0 := (c.scale (s := 0) (by linarith) (by norm_num) : ‖(rhoN N : ℂ) * w₀‖ ≤ 1 / 20 ∧ _).1
        have s1 := (c.scale (s := 0) (by linarith) (by norm_num) : ‖(rhoN N : ℂ) * w‖ ≤ 1 / 20 ∧ _).1
        obtain ⟨-, d⟩ := gnom_distort F s0 s1 (by norm_num)
        change |‖chartPt N F w - chartPt N F w₀‖ ^ 2 - _| ≤ _ at d
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at d
        have h5 : ‖chartPt N F w - chartPt N F w₀‖ ≤ 24 * rhoN N := by
          have := norm_sub_le_norm_sub_add_norm_sub (chartPt N F w) (x : Space) (chartPt N F w₀)
          rw [norm_sub_rev (chartPt N F w) (x : Space)] at this
          linarith
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        have h7 := (abs_le.mp d).1
        have h8 : (rhoN N * ‖w - w₀‖) ^ 2 ≤ (rhoN N * 24.5) ^ 2 := by nlinarith [sq_nonneg (rhoN N * ‖w - w₀‖)]
        have h9 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h8
        have h10 := le_of_mul_le_mul_left h9 hρ
        linarith
      refine (measure_mono hsubset).trans (le_of_eq ?_)
      rw [Complex.volume_ball, ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
      congr 1
      · norm_num
      · rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Fubini
  have hfub : ∫⁻ w in ball z s, μ {x : Point | ‖(x : Space) - chartPt N F w‖ ≤ r} ≤
      ENNReal.ofReal (625 * π) * μ {x : Point | ‖(x : Space) - chartPt N F z‖ ≤ rhoN N * (2 * s + 12)} := by
    have h1 : (volume.prod μ) E = ∫⁻ w in ball z s, μ {x : Point | ‖(x : Space) - chartPt N F w‖ ≤ r} := by
      rw [Measure.prod_apply hEm, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ ball z s
      · rw [Set.indicator_of_mem hw]
        congr 1; ext x; simp only [hEdef, Set.mem_preimage, Set.mem_setOf_eq, hw, true_and]
      · rw [Set.indicator_of_notMem hw]
        have : Prod.mk w ⁻¹' E = ∅ := by
          ext x; simp only [hEdef, Set.mem_preimage, Set.mem_setOf_eq, hw, false_and, Set.mem_empty_iff_false]
        rw [this, measure_empty]
    rw [← h1, Measure.prod_apply_symm hEm]
    refine (lintegral_mono hsec).trans (le_of_eq ?_)
    rw [lintegral_indicator (measurableSet_cball _ _), setLIntegral_const]
  -- real form
  have hmeas : Measurable fun w => μ {x : Point | ‖(x : Space) - chartPt N F w‖ ≤ r} := by
    have hE' : MeasurableSet {q : ℂ × Point | ‖(q.2 : Space) - chartPt N F q.1‖ ≤ r} :=
      (isClosed_le hcont continuous_const).measurableSet
    exact measurable_measure_prodMk_left hE'
  have hfin : ∀ w, μ {x : Point | ‖(x : Space) - chartPt N F w‖ ≤ r} < ⊤ := fun w => measure_lt_top _ _
  have hreal : ∫ w in ball z s, excessBall X (chartPt N F w) r ≤
      625 * π * excessBall X (chartPt N F z) (rhoN N * (2 * s + 12)) := by
    unfold excessBall
    simp only [measureReal_def]
    rw [integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall hfin),
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 625 * π), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hfub
  have hint : IntegrableOn (fun w => excessBall X (chartPt N F w) r) (ball z s) := by
    refine Measure.integrableOn_of_bounded (M := μ.real Set.univ) measure_ball_lt_top.ne
      hmeas.ennreal_toReal.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (excessBall_nonneg _ _ _)]
    exact measureReal_mono (Set.subset_univ _)
  rw [eM_real c F hsub measurableSet_ball]
  have hvol : volume.real (ball z s) = π * s ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow (by linarith),
      ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  have hθ : th N R ^ 4 ≤ 11 ^ 4 * (rhoN N * R) ^ 4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ c.th_nonneg ?_ 4
    unfold th; rw [← rhoN_eq]
    have := c.hR
    nlinarith
  calc ∫ w in ball z s, dens X F R w
      ≤ ∫ w in ball z s, (C₁ * excessBall X (chartPt N F w) r + (3 * errB3c + 1) * th N R ^ 4) := by
        refine setIntegral_mono_on (dens_integrableOn c F hsub)
          ((hint.const_mul C₁).add (integrableOn_const measure_ball_lt_top.ne)) measurableSet_ball ?_
        exact fun w hw => dens_le c F (hsub hw)
    _ = C₁ * (∫ w in ball z s, excessBall X (chartPt N F w) r) + π * s ^ 2 * ((3 * errB3c + 1) * th N R ^ 4) := by
        rw [integral_add (hint.const_mul C₁) (integrableOn_const measure_ball_lt_top.ne), integral_const_mul,
          setIntegral_const, hvol, smul_eq_mul]
    _ ≤ C₁ * (625 * π * excessBall X (chartPt N F z) (rhoN N * (2 * s + 12))) +
          π * s ^ 2 * ((3 * errB3c + 1) * (11 ^ 4 * (rhoN N * R) ^ 4)) := by gcongr
    _ ≤ _ := by
        have e0 := excessBall_nonneg X (chartPt N F z) (rhoN N * (2 * s + 12))
        have e1 : 0 ≤ C₂ * π * excessBall X (chartPt N F z) (rhoN N * (2 * s + 12)) := by positivity
        have e2 : 0 ≤ C₁ * (625 * π) * ((rhoN N * R) ^ 4 * s ^ 2) := by positivity
        rw [hC2] at *
        linarith

end Paper3.SqrtLimit.O
