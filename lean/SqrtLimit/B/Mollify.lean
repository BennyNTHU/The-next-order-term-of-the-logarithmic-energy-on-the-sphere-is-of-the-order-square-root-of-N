import SqrtLimit.B.Cone

/-!
# Node B, step 6: the mollified function

`approx`: for every `δ` there are `ε₁`, `n₀` such that a function as in Node B is `δ`-close in `L¹` to a function with
increments `δ`-close to the rays of a real-linear map of norm one.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

/-- The mollified function. -/
def moll (φ : ℂ → ℝ) (l : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ := ∫ h in closedBall (0 : ℂ) l, (φ h : ℂ) * u (z - h)

lemma sub_mem_unitQ {l : ℝ} {z h : ℂ} (hz : z ∈ sq l) (hh : ‖h‖ ≤ l) : z - h ∈ unitQ := by
  rw [sq, mem_rect] at hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm h).trans hh)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm h).trans hh)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.sub_im] <;>
    linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, h1.1, h1.2, h2.1, h2.2]

section
variable {φ : ℂ → ℝ} {l : ℝ} (hl : 0 < l) (hφ : ContDiff ℝ 1 φ) (h0 : ∀ z, 0 ≤ φ z)
  (hs : ∀ z, l ≤ ‖z‖ → φ z = 0) (h1 : ∫ z, φ z = 1)

include hs in
lemma setIntegral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (hf : ∀ z, φ z = 0 → f z = 0) : ∫ z in closedBall (0 : ℂ) l, f z = ∫ z, f z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hf z (hs z (by
    rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le))

include hs in
/-- Averages of `f` near `w`, as integrals over the unit square. -/
lemma average_eq (f : ℂ → ℂ) {w : ℂ} (hw : w ∈ sq l) :
    ∫ h in closedBall (0 : ℂ) l, (φ h : ℂ) * f (w - h) = ∫ z in unitQ, (φ (w - z) : ℂ) * f z := by
  rw [setIntegral_ball hs _ fun z hz => by simp [hz]]
  have e := integral_sub_left_eq_self (fun z => (φ (w - z) : ℂ) * f z) volume w
  simp only [sub_sub_cancel] at e
  rw [e]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [hs (w - z), Complex.ofReal_zero, zero_mul]
  by_contra hlt
  exact hz (by simpa using sub_mem_unitQ hw (not_le.1 hlt).le)

include h0 h1 hs hφ in
lemma norm_moll_le {u : ℂ → ℂ} {T : ℝ} (hT : ∀ z ∈ unitQ, ‖u z‖ ≤ T) {z : ℂ} (hz : z ∈ sq l) :
    ‖moll φ l u z‖ ≤ T := by
  have hcφ := hφ.continuous
  calc ‖moll φ l u z‖ ≤ ∫ h in closedBall (0 : ℂ) l, φ h * T := by
        refine norm_integral_le_of_norm_le
          ((by fun_prop : Continuous fun h => φ h * T).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun h hh => ?_))
        rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (h0 h)]
        exact mul_le_mul_of_nonneg_left (hT _ (sub_mem_unitQ hz (by simpa using hh))) (h0 h)
    _ = T := by
        rw [integral_mul_const, setIntegral_ball hs _ fun z hz => hz, h1, one_mul]

include h0 h1 hs hφ in
/-- The mollified function is close to `u`. -/
lemma moll_close {u : ℂ → ℂ} (hu : Continuous u) {B : ℝ}
    (hB : ∀ h : ℂ, ‖h‖ < l → ∫ z in sq l, ‖u (z - h) - u z‖ ≤ B) :
    ∫ z in sq l, ‖moll φ l u z - u z‖ ≤ B := by
  have hcφ := hφ.continuous
  have hcb := isCompact_closedBall (0 : ℂ) l
  have hcs : IsCompact (sq l) := isCompact_rect _ _ _ _
  have e : ∀ z, moll φ l u z - u z = ∫ h in closedBall (0 : ℂ) l, (φ h : ℂ) * (u (z - h) - u z) := by
    intro z
    have e1 : (1 : ℂ) = ∫ h in closedBall (0 : ℂ) l, (φ h : ℂ) := by
      rw [integral_complex_ofReal, setIntegral_ball hs _ fun z hz => hz, h1]; simp
    have e2 : u z = ∫ h in closedBall (0 : ℂ) l, (φ h : ℂ) * u z := by
      rw [integral_mul_const, ← e1, one_mul]
    conv_lhs => rw [e2]
    rw [moll, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp only; ring
    · exact (by fun_prop : Continuous fun h => (φ h : ℂ) * u (z - h)).continuousOn.integrableOn_compact hcb
    · exact (by fun_prop : Continuous fun h => (φ h : ℂ) * u z).continuousOn.integrableOn_compact hcb
  let F : ℂ → ℂ → ℝ := fun z h => φ h * ‖u (z - h) - u z‖
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry; fun_prop
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (sq l)).prod (volume.restrict (closedBall (0 : ℂ) l))) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (hcs.prod hcb)
  have hle : ∀ z, ‖moll φ l u z - u z‖ ≤ ∫ h in closedBall (0 : ℂ) l, F z h := by
    intro z
    rw [e]
    refine norm_integral_le_of_norm_le
      ((by unfold F; fun_prop : Continuous (F z)).continuousOn.integrableOn_compact hcb)
      (Eventually.of_forall fun h => ?_)
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (h0 h)]
  calc ∫ z in sq l, ‖moll φ l u z - u z‖ ≤ ∫ z in sq l, ∫ h in closedBall (0 : ℂ) l, F z h :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hFi.integral_prod_left
          (Eventually.of_forall hle)
    _ = ∫ h in closedBall (0 : ℂ) l, ∫ z in sq l, F z h := integral_integral_swap hFi
    _ ≤ ∫ h in closedBall (0 : ℂ) l, φ h * B := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun h => integral_nonneg fun z => mul_nonneg (h0 h) (norm_nonneg _))
          ((by fun_prop : Continuous fun h => φ h * B).continuousOn.integrableOn_compact hcb)
          (Eventually.of_forall fun h => ?_)
        simp only [F, integral_const_mul]
        by_cases hh : ‖h‖ < l
        · exact mul_le_mul_of_nonneg_left (hB h hh) (h0 h)
        · simp [hs h (not_lt.1 hh)]
    _ = B := by rw [integral_mul_const, setIntegral_ball hs _ fun z hz => hz, h1, one_mul]

include hl hs hφ in
/-- Increments of the mollified function. -/
lemma moll_increment {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) {P : Fin 2 → ℂ} {M : ℂ → ℝ} (hM : Continuous M)
    (hM0 : ∀ w, 0 ≤ M w) {ε : ℝ}
    (hP : ∀ w ∈ sq l, ∀ i, ‖(∫ z in unitQ, (φ (w - z) : ℂ) * pd i u z) - M w * P i‖ ≤ ε) {x y : ℂ}
    (hx : x ∈ sq l) (hy : y ∈ sq l) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖moll φ l u y - moll φ l u x - t * lin (P 0) (P 1) (y - x)‖ ≤ 2 * ε := by
  have hcφ := hφ.continuous
  have hcu := hu.continuous
  have hcb := isCompact_closedBall (0 : ℂ) l
  set v := y - x with hv
  let w : ℝ → ℂ := fun t => x + t * v
  have hw : Continuous w := by unfold w; fun_prop
  have hwm : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ sq l := by
    intro t ht
    rw [sq, mem_rect] at hx hy ⊢
    have e1 : (w t).re = (1 - t) * x.re + t * y.re := by simp [w, hv]; ring
    have e2 : (w t).im = (1 - t) * x.im + t * y.im := by simp [w, hv]; ring
    rw [e1, e2]
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.1), mul_nonneg ht.1 (sub_nonneg.2 hy.1),
        mul_nonneg h1 (sub_nonneg.2 hx.2.1), mul_nonneg ht.1 (sub_nonneg.2 hy.2.1),
        mul_nonneg h1 (sub_nonneg.2 hx.2.2.1), mul_nonneg ht.1 (sub_nonneg.2 hy.2.2.1),
        mul_nonneg h1 (sub_nonneg.2 hx.2.2.2), mul_nonneg ht.1 (sub_nonneg.2 hy.2.2.2)]
  have hvb : |v.re| ≤ 1 ∧ |v.im| ≤ 1 := by
    rw [sq, mem_rect] at hx hy
    have e1 : v.re = y.re - x.re := rfl
    have e2 : v.im = y.im - x.im := rfl
    rw [e1, e2, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  let F : ℝ → ℂ → ℂ := fun t h => (φ h : ℂ) * fderiv ℝ u (w t - h) v
  have hF : Continuous (Function.uncurry F) := by
    have : Continuous fun p : ℝ × ℂ => fderiv ℝ u (w p.1 - p.2) v :=
      ((hu.continuous_fderiv one_ne_zero).comp ((hw.comp continuous_fst).sub continuous_snd)).clm_apply
        continuous_const
    exact ((Complex.continuous_ofReal.comp (hcφ.comp continuous_snd))).mul this
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (closedBall (0 : ℂ) l))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hcb)).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  let J : ℝ → ℂ := fun t => ∫ h in closedBall (0 : ℂ) l, F t h
  have hJi : IntervalIntegrable J volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hFi.integral_prod_left
  -- the increment as an integral over the segment
  have e1 : moll φ l u y - moll φ l u x = ∫ t in (0 : ℝ)..1, J t := by
    have hi : ∀ z, IntegrableOn (fun h => (φ h : ℂ) * u (z - h)) (closedBall (0 : ℂ) l) := fun z =>
      (by fun_prop : Continuous fun h => (φ h : ℂ) * u (z - h)).continuousOn.integrableOn_compact hcb
    rw [intervalIntegral.integral_of_le zero_le_one, integral_integral_swap hFi, moll, moll,
      ← integral_sub (hi y) (hi x)]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [F]
    rw [integral_const_mul, ← mul_sub, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (w t - h)) (fderiv ℝ u (w t - h) v) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => w t - h) v t := by
        have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) t := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
        simpa [w] using (h3.const_add x).sub_const h
      exact ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
    · simp [w, hv]
    · refine Continuous.intervalIntegrable ?_ _ _
      exact ((hu.continuous_fderiv one_ne_zero).comp (hw.sub continuous_const)).clm_apply continuous_const
  have e2 : ∀ t ∈ Icc (0 : ℝ) 1, J t = (v.re : ℂ) * (∫ z in unitQ, (φ (w t - z) : ℂ) * pd 0 u z) +
      (v.im : ℂ) * ∫ z in unitQ, (φ (w t - z) : ℂ) * pd 1 u z := by
    intro t ht
    rw [← average_eq hs (pd 0 u) (hwm t ht), ← average_eq hs (pd 1 u) (hwm t ht), ← integral_const_mul,
      ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      have e3 : v = (v.re : ℝ) • dirV 0 + (v.im : ℝ) • dirV 1 := by
        apply Complex.ext <;> simp [dirV]
      have : fderiv ℝ u (w t - h) v = (v.re : ℂ) * pd 0 u (w t - h) + (v.im : ℂ) * pd 1 u (w t - h) := by
        conv_lhs => rw [e3]
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
        rfl
      simp only [F, this]; ring
    · have := continuous_pd hu 0
      exact (by fun_prop : Continuous fun h => (v.re : ℂ) * ((φ h : ℂ) * pd 0 u (w t - h))).continuousOn.integrableOn_compact hcb
    · have := continuous_pd hu 1
      exact (by fun_prop : Continuous fun h => (v.im : ℂ) * ((φ h : ℂ) * pd 1 u (w t - h))).continuousOn.integrableOn_compact hcb
  have hMi : Continuous fun t : ℝ => ((M (w t) : ℝ) : ℂ) := by fun_prop
  refine ⟨∫ t in (0 : ℝ)..1, M (w t), intervalIntegral.integral_nonneg zero_le_one fun t _ => hM0 _, ?_⟩
  have e5 : (∫ t in (0 : ℝ)..1, (J t - (M (w t) : ℂ) * lin (P 0) (P 1) v)) =
      (∫ t in (0 : ℝ)..1, J t) - ∫ t in (0 : ℝ)..1, (M (w t) : ℂ) * lin (P 0) (P 1) v :=
    intervalIntegral.integral_sub hJi ((hMi.mul continuous_const).intervalIntegrable _ _)
  rw [e1, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const, ← e5]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ε) fun t ht => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have ht' := Ioc_subset_Icc_self ht
  have b0 := hP _ (hwm t ht') 0
  have b1 := hP _ (hwm t ht') 1
  rw [e2 t ht']
  set I₀ := ∫ z in unitQ, (φ (w t - z) : ℂ) * pd 0 u z
  set I₁ := ∫ z in unitQ, (φ (w t - z) : ℂ) * pd 1 u z
  have e4 : (v.re : ℂ) * I₀ + v.im * I₁ - M (w t) * lin (P 0) (P 1) v =
      v.re * (I₀ - M (w t) * P 0) + v.im * (I₁ - M (w t) * P 1) := by unfold lin; ring
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs]
  nlinarith [mul_le_mul hvb.1 b0 (norm_nonneg _) zero_le_one, mul_le_mul hvb.2 b1 (norm_nonneg _) zero_le_one]

end

/-- **Approximation.** -/
theorem approx (T : ℝ) (hT1 : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) : ∃ (ε₁ : ℝ) (n₀ : ℕ), 0 < ε₁ ∧ 1 ≤ n₀ ∧
    ∀ (ε : ℝ) (n : ℕ), 0 ≤ ε → ε ≤ ε₁ → n₀ ≤ n → ∀ u : ℂ → ℂ, ContDiff ℝ 1 u → (∀ z ∈ unitQ, ‖u z‖ ≤ T) →
    ∑ a : Fin n, ∑ b : Fin n, gradNorm u (cellQ n a b) ≤ gradNorm u unitQ + ε →
    (∃ c : Fin n → Fin n → ℂ,
      ∑ a : Fin n, ∑ b : Fin n, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) ≤ T) →
    ∃ (p q : ℂ) (A : ℂ → ℂ), ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 ∧ Measurable A ∧ (∀ z, ‖A z‖ ≤ T) ∧
      ∫ z in unitQ, ‖u z - A z‖ ≤ δ ∧ ∀ x ∈ sq δ, ∀ y ∈ sq δ, ∃ t : ℝ, 0 ≤ t ∧
        ‖A y - A x - t * lin p q (y - x)‖ ≤ δ := by
  have hT0 : 0 < T := by linarith
  -- the scale of the mollification
  obtain ⟨l, hl, hl2, hlδ⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 / 2 ∧ 5 * l * T ≤ δ / 2 :=
    ⟨min (1 / 2) (δ / (10 * T)), by positivity, min_le_left _ _, by
      have : min (1 / 2) (δ / (10 * T)) ≤ δ / (10 * T) := min_le_right _ _
      calc 5 * min (1 / 2) (δ / (10 * T)) * T ≤ 5 * (δ / (10 * T)) * T := by gcongr
        _ = δ / 2 := by field_simp; norm_num⟩
  have hlδ' : l ≤ δ := by nlinarith
  obtain ⟨φ, C₀, C₁, hφ, hC₀, hC₁, h0, hb, hd, hs, h1⟩ := exists_kernel hl
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (4 * T / δ) (8 * C₁ * T / δ))
  refine ⟨min 1 ((δ / (4 * C₀)) ^ 2 / (10 * T)), max n₀ 1, by positivity, le_max_right _ _, ?_⟩
  intro ε n hε0 hε hn u hu huT hh1 ⟨c, hc⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have q1 : 4 * T / n ≤ δ := by
    have := (le_max_left _ _).trans (hn₀.trans hnn)
    rw [div_le_iff₀ hδ] at this; rw [div_le_iff₀ hn']; linarith
  have q2 : 8 * C₁ * T / n ≤ δ := by
    have := (le_max_right _ _).trans (hn₀.trans hnn)
    rw [div_le_iff₀ hδ] at this; rw [div_le_iff₀ hn']; linarith
  obtain ⟨P, m, hP, hm, hPm⟩ := cells_aligned hn1 hu hT0.le huT hh1
  set ρ := √(2 * (4 * T + ε) * ε) with hρ
  have hρ' : ρ ≤ δ / (4 * C₀) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : ε ≤ 1 := hε.trans (min_le_left _ _)
    have e2 := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at e2
    nlinarith
  have hcφ := hφ.continuous
  let M : ℂ → ℝ := fun w => ∑ a, ∑ b, φ (w - corner n a b) * m a b
  have hM : Continuous M := by unfold M; fun_prop
  have hM0 : ∀ w, 0 ≤ M w := fun w => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (h0 _) (hm a b)
  -- the averaged gradient
  have hav : ∀ w ∈ sq l, ∀ i, ‖(∫ z in unitQ, (φ (w - z) : ℂ) * pd i u z) - M w * P i‖ ≤ δ / 2 := by
    intro w _ i
    let ψ : ℂ → ℝ := fun z => φ (w - z)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
    have hψd : ∀ z, ‖fderiv ℝ ψ z‖ ≤ C₁ := by
      intro z
      have h2 : HasFDerivAt ψ ((fderiv ℝ φ (w - z)).comp (-ContinuousLinearMap.id ℝ ℂ)) z :=
        ((hφ.differentiable one_ne_zero) (w - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub w)
      have : fderiv ℝ ψ z = -fderiv ℝ φ (w - z) := by rw [h2.fderiv]; ext; simp
      rw [this, norm_neg]; exact hd _
    have hint : IntegrableOn (fun z => (φ (w - z) : ℂ) * pd i u z) unitQ := by
      have := continuous_pd hu i
      exact (by fun_prop : Continuous fun z => (φ (w - z) : ℂ) * pd i u z).continuousOn.integrableOn_compact
        isCompact_unitQ
    have e : (∫ z in unitQ, (φ (w - z) : ℂ) * pd i u z) - M w * P i =
        ∑ a, ∑ b, (((∫ z in cellQ n a b, (ψ z : ℂ) * pd i u z) - ψ (corner n a b) * ∫ z in cellQ n a b, pd i u z) +
          ψ (corner n a b) * ((∫ z in cellQ n a b, pd i u z) - m a b * P i)) := by
      rw [sum_cells hn1 hint]
      simp only [M]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [ψ]; ring
    rw [e]
    calc _ ≤ ∑ a, ∑ b, (2 * C₁ / n * (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) +
          C₀ * ‖(∫ z in cellQ n a b, pd i u z) - m a b * P i‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun b _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)))
          · exact cell_ibp hn1 hψ hψd hu a b (c a b) i
          · rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (h0 _)]
            exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
      _ = 2 * C₁ / n * (∑ a, ∑ b, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖)) +
          C₀ * ∑ a, ∑ b, ‖(∫ z in cellQ n a b, pd i u z) - m a b * P i‖ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ 2 * C₁ / n * T + C₀ * (δ / (4 * C₀)) := by
          gcongr
          exact (hPm i).trans hρ'
      _ = (8 * C₁ * T / n) / 4 + δ / 4 := by field_simp; ring
      _ ≤ δ / 2 := by linarith
  have hsm : MeasurableSet (sq l) := measurable_rect _ _ _ _
  have hmeas : Measurable (moll φ l u) := by
    have hcu := hu.continuous
    have : StronglyMeasurable (Function.uncurry fun z h : ℂ => (φ h : ℂ) * u (z - h)) :=
      Continuous.stronglyMeasurable (by unfold Function.uncurry; fun_prop)
    exact (this.integral_prod_right (ν := volume.restrict (closedBall (0 : ℂ) l))).measurable
  have hsub : sq l ⊆ unitQ := fun z hz => by simpa using sub_mem_unitQ (h := 0) hz (by simpa using hl.le)
  have hQm : MeasurableSet unitQ := isCompact_unitQ.isClosed.measurableSet
  have hAT : ∀ z, ‖(sq l).indicator (moll φ l u) z‖ ≤ T := by
    intro z
    by_cases hz : z ∈ sq l
    · rw [indicator_of_mem hz]; exact norm_moll_le hφ h0 hs h1 huT hz
    · rw [indicator_of_notMem hz, norm_zero]; exact hT0.le
  refine ⟨P 0, P 1, (sq l).indicator (moll φ l u), hP, hmeas.indicator hsm, hAT, ?_, fun x hx y hy => ?_⟩
  · have hint : IntegrableOn (fun z => ‖u z - (sq l).indicator (moll φ l u) z‖) unitQ := by
      refine (((hu.continuous).continuousOn.integrableOn_compact isCompact_unitQ).sub ?_).norm
      exact Measure.integrableOn_of_bounded isCompact_unitQ.measure_lt_top.ne
        (hmeas.indicator hsm).aestronglyMeasurable (Eventually.of_forall hAT)
    rw [← union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_right (hQm.diff hsm) (hint.mono_set hsub)
      (hint.mono_set sdiff_subset)]
    have p1 : ∫ z in sq l, ‖u z - (sq l).indicator (moll φ l u) z‖ ≤ 2 * T / n + T * l := by
      refine le_trans (le_of_eq (setIntegral_congr_fun hsm fun z hz => ?_))
        (moll_close hφ h0 hs h1 hu.continuous fun h hh => translate_bound hn1 hu.continuous hc hh)
      simp only [indicator_of_mem hz]; exact norm_sub_rev _ _
    have p2 : ∫ z in unitQ \ sq l, ‖u z - (sq l).indicator (moll φ l u) z‖ ≤ T * (4 * l) := by
      have hvol : volume.real (unitQ \ sq l) ≤ 4 * l := by
        rw [measureReal_sdiff hsub hsm (isCompact_unitQ.measure_lt_top.ne), unitQ_eq, sq, volume_rect zero_le_one zero_le_one,
          volume_rect (by linarith) (by linarith)]
        nlinarith [sq_nonneg l]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitQ \ sq l) (C := T)
        (f := fun z => ‖u z - (sq l).indicator (moll φ l u) z‖)
        ((measure_mono sdiff_subset).trans_lt isCompact_unitQ.measure_lt_top) (fun z hz => by
          rw [norm_norm, indicator_of_notMem hz.2, sub_zero]; exact huT z hz.1)
      refine (le_abs_self _).trans (this.trans ?_)
      gcongr
    have e : 2 * T / n = (4 * T / n) / 2 := by ring
    rw [e] at p1
    linarith
  · have hsd : sq δ ⊆ sq l := by
      intro z hz
      rw [sq, mem_rect] at hz ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    obtain ⟨t, ht, ht'⟩ := moll_increment hl hφ hs hu hM hM0 hav (hsd hx) (hsd hy)
    refine ⟨t, ht, ?_⟩
    rw [indicator_of_mem (hsd hx), indicator_of_mem (hsd hy)]
    linarith

end Paper3.SqrtLimit.B
