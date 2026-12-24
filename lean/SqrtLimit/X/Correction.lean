import SqrtLimit.X.Finish
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Node X, sub-node X5: `div V = f` on a rectangle

For bounded `f` with mean `0` on `(x₀,x₁) × (y₀,y₁)`: `F(y)` = mean of `f(·, y)`,
`V₁(x, y) = ∫_{x₀}^x (f(s, y) − F(y)) ds`, `V₂(x, y) = ∫_{y₀}^y F`. The normal component vanishes on the boundary, so
`∫ ⟨V, ∇φ⟩ = −∫ f φ` by Fubini and one integration by parts in each variable.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X

variable {x₀ x₁ y₀ y₁ : ℝ}

/-- Fubini for functions that vanish off a rectangle. -/
theorem integral_box (hx : x₀ < x₁) (hy : y₀ < y₁) {H : ℂ → ℝ} (hi : Integrable H)
    (hoff : ∀ w, w ∉ boxC x₀ x₁ y₀ y₁ → H w = 0) :
    (∫ w, H w = ∫ y in y₀..y₁, ∫ x in x₀..x₁, H ⟨x, y⟩) ∧ (∫ w, H w = ∫ x in x₀..x₁, ∫ y in y₀..y₁, H ⟨x, y⟩) := by
  have hp := Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have e : ∫ p : ℝ × ℝ, H ⟨p.1, p.2⟩ = ∫ w, H w := hp.integral_comp hemb H
  have hi' : Integrable (fun p : ℝ × ℝ => H ⟨p.1, p.2⟩) (volume.prod volume) := (hp.integrable_comp_emb hemb).2 hi
  have hX : ∀ y, ∫ x, H ⟨x, y⟩ = ∫ x in x₀..x₁, H ⟨x, y⟩ := fun y => by
    rw [intervalIntegral.integral_of_le hx.le]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => by
      exact hoff ⟨x, y⟩ fun hb => h ⟨hb.1, hb.2.1.le⟩).symm
  have hY : ∀ x, ∫ y, H ⟨x, y⟩ = ∫ y in y₀..y₁, H ⟨x, y⟩ := fun x => by
    rw [intervalIntegral.integral_of_le hy.le]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y h => by
      exact hoff ⟨x, y⟩ fun hb => h ⟨hb.2.2.1, hb.2.2.2.le⟩).symm
  constructor
  · rw [← e]
    change ∫ p, H ⟨p.1, p.2⟩ ∂(volume.prod volume) = _
    rw [integral_prod_symm _ hi']
    simp only [hX]
    rw [intervalIntegral.integral_of_le hy.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y h => ?_).symm
    simp only [fun x : ℝ => hoff ⟨x, y⟩ fun hb => h ⟨hb.2.2.1, hb.2.2.2.le⟩, intervalIntegral.integral_zero]
  · rw [← e]
    change ∫ p, H ⟨p.1, p.2⟩ ∂(volume.prod volume) = _
    rw [integral_prod _ hi']
    simp only [hY]
    rw [intervalIntegral.integral_of_le hx.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => ?_).symm
    simp only [fun y : ℝ => hoff ⟨x, y⟩ fun hb => h ⟨hb.1, hb.2.1.le⟩, intervalIntegral.integral_zero]

/-- Integration by parts against a primitive that vanishes at both ends. -/
theorem integral_primitive_mul {a b : ℝ} {g u u' : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (h0 : ∫ s in a..b, g s = 0) (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') :
    ∫ x in a..b, (∫ s in a..x, g s) * u' x = -∫ x in a..b, g x * u x := by
  have hd : deriv u = u' := funext fun x => (hu x).deriv
  have hc : ContDiff ℝ 1 u := contDiff_one_iff_deriv.2 ⟨fun x => (hu x).differentiableAt, hd ▸ hu'⟩
  have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
    (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) (hc.contDiffOn.absolutelyContinuousOnInterval)
  rw [hd, h0, intervalIntegral.integral_same] at h
  rw [h, zero_mul, zero_mul, sub_zero, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxm
  rw [(hx (uIoc_subset_uIcc hxm) a left_mem_uIcc).deriv]

/-- Cauchy–Schwarz on an interval. -/
theorem sq_integral_abs_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : IntervalIntegrable (fun x => |g x|) volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (∫ x in a..b, |g x|) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  set I := ∫ x in a..b, |g x|
  set c := I / (b - a)
  have hw : 0 < b - a := sub_pos.2 hab
  have h1 : 0 ≤ ∫ x in a..b, (g x ^ 2 - 2 * c * |g x| + c ^ 2) :=
    intervalIntegral.integral_nonneg hab.le fun x _ => by nlinarith [sq_nonneg (|g x| - c), sq_abs (g x)]
  rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : c * (b - a) = I := by simp only [c]; field_simp
  change 0 ≤ (∫ x in a..b, g x ^ 2) - 2 * c * I + (b - a) * c ^ 2 at h1
  nlinarith

/-- A bounded measurable function is integrable on an interval. -/
theorem ii_of_bounded {g : ℝ → ℝ} {M : ℝ} (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hg.aestronglyMeasurable
    (Eventually.of_forall hM)

theorem abs_integral_le {g : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b) (hM : ∀ x, |g x| ≤ M) :
    |∫ x in a..b, g x| ≤ M * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := g)
    fun x _ => by rw [Real.norm_eq_abs]; exact hM x
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h

theorem measurable_mk : Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.measurableEquivRealProd.symm.measurable

/-- A primitive of a jointly measurable function is jointly measurable. -/
theorem measurable_primitive {g : ℝ → ℝ → ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2) (a : ℝ) :
    Measurable fun w : ℂ => ∫ s, if a < s ∧ s ≤ w.re then g s w.im else 0 := by
  have h : StronglyMeasurable fun p : ℂ × ℝ => if a < p.2 ∧ p.2 ≤ p.1.re then g p.2 p.1.im else 0 := by
    refine (Measurable.ite ?_ ?_ measurable_const).stronglyMeasurable
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (Complex.measurable_re.comp measurable_fst))
    · exact hg.comp (measurable_snd.prodMk (Complex.measurable_im.comp measurable_fst))
  exact h.integral_prod_right'.measurable

theorem primitive_eq {g : ℝ → ℝ} {a x : ℝ} (hx : a ≤ x) :
    (∫ s, if a < s ∧ s ≤ x then g s else 0) = ∫ s in a..x, g s := by
  rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [indicator_apply, mem_Ioc]

theorem inner_gradient (V : ℂ) {φ : ℂ → ℝ} (w : ℂ) :
    ⟪V, gradient φ w⟫_ℝ = V.re * fderiv ℝ φ w 1 + V.im * fderiv ℝ φ w Complex.I := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [show V = V.re • (1 : ℂ) + V.im • Complex.I by
    apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **X5.** -/
theorem correctionStatement : CorrectionStatement := by
  intro x₀ x₁ y₀ y₁ M f hx hy hfm hfM hoff hf0
  have hw : 0 < x₁ - x₀ := sub_pos.2 hx
  have hh : 0 < y₁ - y₀ := sub_pos.2 hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hfp : Measurable fun p : ℝ × ℝ => f ⟨p.1, p.2⟩ := hfm.comp measurable_mk
  have hfx (y : ℝ) : Measurable fun x : ℝ => f ⟨x, y⟩ := hfp.comp (measurable_id.prodMk measurable_const)
  have hbd : Bornology.IsBounded (boxC x₀ x₁ y₀ y₁) := (isBounded_recC _ _ _ _).subset (boxC_subset_recC _ _ _ _)
  have hbm : MeasurableSet (boxC x₀ x₁ y₀ y₁) := (isOpen_boxC _ _ _ _).measurableSet
  -- the mean over the rows
  set F : ℝ → ℝ := fun y => (∫ s in x₀..x₁, f ⟨s, y⟩) / (x₁ - x₀) with hF
  have hFm : Measurable F := by
    refine Measurable.div_const ?_ _
    simp only [intervalIntegral.integral_of_le hx.le]
    exact (hfp.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc x₀ x₁))).measurable
  have hFM : ∀ y, |F y| ≤ M := fun y => by
    rw [hF, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact abs_integral_le hx.le fun s => hfM _
  have hrow : ∀ y, ∫ s in x₀..x₁, (f ⟨s, y⟩ - F y) = 0 := fun y => by
    rw [intervalIntegral.integral_sub (ii_of_bounded (hfx y) (fun s => hfM _) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hF]
    field_simp; ring
  have hfi : Integrable f := integrable_of_off hbd hfm hoff fun w _ => hfM w
  have hF0 : ∫ y in y₀..y₁, F y = 0 := by
    have h := (integral_box hx hy hfi hoff).1
    rw [hf0] at h
    rw [hF, intervalIntegral.integral_div, ← h, zero_div]
  -- the two components
  set A : ℂ → ℝ := fun w => ∫ s, if x₀ < s ∧ s ≤ w.re then f ⟨s, w.im⟩ - F w.im else 0 with hA
  set B : ℂ → ℝ := fun w => ∫ t in y₀..w.im, F t with hB
  have hAm : Measurable A := measurable_primitive (g := fun s y => f ⟨s, y⟩ - F y)
    (hfp.sub (hFm.comp measurable_snd)) x₀
  have hBm : Measurable B := ((intervalIntegral.continuous_primitive (fun a b => ii_of_bounded hFm hFM a b) y₀).comp
    Complex.continuous_im).measurable
  have hAe : ∀ {x : ℝ} (y : ℝ), x₀ ≤ x → A ⟨x, y⟩ = ∫ s in x₀..x, (f ⟨s, y⟩ - F y) := fun y h => primitive_eq h
  have hd : ∀ y s, |f ⟨s, y⟩ - F y| ≤ 2 * M := fun y s =>
    (abs_sub _ _).trans (by linarith [hfM ⟨s, y⟩, hFM y])
  have hdm (y : ℝ) : Measurable fun s : ℝ => f ⟨s, y⟩ - F y := (hfx y).sub measurable_const
  have hAM : ∀ w ∈ boxC x₀ x₁ y₀ y₁, |A w| ≤ 2 * M * (x₁ - x₀) := fun w hwb => by
    have h1 : A w = _ := hAe w.im hwb.1.le
    rw [h1]
    refine (abs_integral_le hwb.1.le (hd _)).trans ?_
    have := hwb.2.1
    gcongr
  have hBM : ∀ w ∈ boxC x₀ x₁ y₀ y₁, |B w| ≤ M * (y₁ - y₀) := fun w hwb => by
    refine (abs_integral_le hwb.2.2.1.le hFM).trans ?_
    have := hwb.2.2.2
    gcongr
  classical
  set V : ℂ → ℂ := fun w => if w ∈ boxC x₀ x₁ y₀ y₁ then ⟨A w, B w⟩ else 0 with hV
  have hVon : ∀ w ∈ boxC x₀ x₁ y₀ y₁, V w = ⟨A w, B w⟩ := fun w h => if_pos h
  have hVoff : ∀ w, w ∉ boxC x₀ x₁ y₀ y₁ → V w = 0 := fun w h => if_neg h
  have hVm : Measurable V := Measurable.ite hbm (measurable_mk.comp (hAm.prodMk hBm)) measurable_const
  refine ⟨V, hVm, ⟨2 * M * (x₁ - x₀) + M * (y₁ - y₀), fun w => ?_⟩, hVoff, ?_, ?_⟩
  · by_cases h : w ∈ boxC x₀ x₁ y₀ y₁
    · rw [hVon w h]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hAM w h) (hBM w h))
    · rw [hVoff w h, norm_zero]; positivity
  · -- the weak identity
    intro φ hφ
    have hdφ (w) : HasFDerivAt φ (fderiv ℝ φ w) w := (hφ.differentiable one_ne_zero w).hasFDerivAt
    have hcφ := hφ.continuous_fderiv one_ne_zero
    set φx : ℂ → ℝ := fun w => fderiv ℝ φ w 1
    set φy : ℂ → ℝ := fun w => fderiv ℝ φ w Complex.I
    have hφx : Continuous φx := hcφ.clm_apply continuous_const
    have hφy : Continuous φy := hcφ.clm_apply continuous_const
    have hbdd {u : ℂ → ℝ} (hu : Continuous u) : ∃ C, ∀ w ∈ boxC x₀ x₁ y₀ y₁, |u w| ≤ C := by
      obtain ⟨C, hC⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn hu.continuousOn
      exact ⟨C, fun w hw => hC w (subset_closure hw)⟩
    have hmul {a u : ℂ → ℝ} {Ca : ℝ} (ha : Measurable a) (hCa : ∀ w ∈ boxC x₀ x₁ y₀ y₁, |a w| ≤ Ca)
        (hu : Continuous u) : Integrable ((boxC x₀ x₁ y₀ y₁).indicator fun w => a w * u w) := by
      obtain ⟨C, hC⟩ := hbdd hu
      refine integrable_of_off hbd ((ha.mul hu.measurable).indicator hbm) (fun w hw => indicator_of_notMem hw _)
        (M := Ca * C) fun w hw => ?_
      rw [indicator_of_mem hw, abs_mul]
      exact mul_le_mul (hCa w hw) (hC w hw) (abs_nonneg _) ((abs_nonneg _).trans (hCa w hw))
    set G₁ := (boxC x₀ x₁ y₀ y₁).indicator fun w => A w * φx w
    set G₂ := (boxC x₀ x₁ y₀ y₁).indicator fun w => B w * φy w
    set G₃ := (boxC x₀ x₁ y₀ y₁).indicator fun w => f w * φ w
    set G₄ := (boxC x₀ x₁ y₀ y₁).indicator fun w => F w.im * φ w
    have i₁ : Integrable G₁ := hmul hAm hAM hφx
    have i₂ : Integrable G₂ := hmul hBm hBM hφy
    have i₃ : Integrable G₃ := hmul hfm (fun w _ => hfM w) hφ.continuous
    have i₄ : Integrable G₄ := hmul (hFm.comp Complex.measurable_im) (fun w _ => hFM _) hφ.continuous
    have o (u : ℂ → ℝ) : ∀ w, w ∉ boxC x₀ x₁ y₀ y₁ → (boxC x₀ x₁ y₀ y₁).indicator u w = 0 :=
      fun w hw => indicator_of_notMem hw _
    have e0 : ∫ w, ⟪V w, gradient φ w⟫_ℝ = (∫ w, G₁ w) + ∫ w, G₂ w := by
      rw [← integral_add i₁ i₂]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases h : w ∈ boxC x₀ x₁ y₀ y₁
      · simp only [G₁, G₂, indicator_of_mem h, hVon w h, inner_gradient]; rfl
      · simp only [G₁, G₂, indicator_of_notMem h, hVoff w h, inner_zero_left, add_zero]
    have e3 : ∫ w, f w * φ w = ∫ w, G₃ w := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases h : w ∈ boxC x₀ x₁ y₀ y₁
      · simp only [G₃, indicator_of_mem h]
      · simp only [G₃, indicator_of_notMem h, hoff w h, zero_mul]
    have in_box {x y : ℝ} (h1 : x ∈ Ioo x₀ x₁) (h2 : y ∈ Ioo y₀ y₁) : (⟨x, y⟩ : ℂ) ∈ boxC x₀ x₁ y₀ y₁ :=
      ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hdx (y x : ℝ) : HasDerivAt (fun x : ℝ => φ ⟨x, y⟩) (φx ⟨x, y⟩) x := by
      have h1 : HasDerivAt (fun x : ℝ => (⟨x, y⟩ : ℂ)) 1 x := by
        have := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)
        refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        apply Complex.ext <;> simp
      exact (hdφ ⟨x, y⟩).comp_hasDerivAt x h1
    have hdy (x y : ℝ) : HasDerivAt (fun y : ℝ => φ ⟨x, y⟩) (φy ⟨x, y⟩) y := by
      have h1 : HasDerivAt (fun y : ℝ => (⟨x, y⟩ : ℂ)) Complex.I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
        refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        apply Complex.ext <;> simp
      exact (hdφ ⟨x, y⟩).comp_hasDerivAt y h1
    have hmkx (y : ℝ) : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
      continuous_iff_continuousAt.2 fun x => by
        have : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + y * Complex.I := by
          funext x; apply Complex.ext <;> simp
        rw [this]; fun_prop
    have hmky (x : ℝ) : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) :=
      continuous_iff_continuousAt.2 fun y => by
        have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := by
          funext y; apply Complex.ext <;> simp
        rw [this]; fun_prop
    -- the first component
    have e1 : ∫ w, G₁ w = (∫ w, G₄ w) - ∫ w, G₃ w := by
      rw [← integral_sub' i₄ i₃, (integral_box hx hy i₁ (o _)).1,
        (integral_box hx hy (i₄.sub i₃) fun w h => by simp only [Pi.sub_apply, G₃, G₄, o _ w h, sub_zero]).1]
      refine intervalIntegral.integral_congr_Ioo_of_le hy.le fun y hyy => ?_
      have h1 : ∫ x in x₀..x₁, G₁ ⟨x, y⟩ = ∫ x in x₀..x₁, (∫ s in x₀..x, (f ⟨s, y⟩ - F y)) * φx ⟨x, y⟩ := by
        refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun x hxx => ?_
        simp only [G₁, indicator_of_mem (in_box hxx hyy)]
        rw [hAe y hxx.1.le]
      have h2 : ∫ x in x₀..x₁, (G₄ - G₃) ⟨x, y⟩ = ∫ x in x₀..x₁, -((f ⟨x, y⟩ - F y) * φ ⟨x, y⟩) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun x hxx => ?_
        simp only [Pi.sub_apply, G₃, G₄, indicator_of_mem (in_box hxx hyy)]
        ring
      rw [h1, h2, intervalIntegral.integral_neg]
      exact integral_primitive_mul (ii_of_bounded (hdm y) (hd y) _ _) (hrow y) (hdx y) (hφx.comp (hmkx y))
    -- the second component
    have e2 : ∫ w, G₂ w = -∫ w, G₄ w := by
      rw [← integral_neg', (integral_box hx hy i₂ (o _)).2,
        (integral_box hx hy i₄.neg fun w h => by simp only [Pi.neg_apply, G₄, o _ w h, neg_zero]).2]
      refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun x hxx => ?_
      have h1 : ∫ y in y₀..y₁, G₂ ⟨x, y⟩ = ∫ y in y₀..y₁, (∫ t in y₀..y, F t) * φy ⟨x, y⟩ := by
        refine intervalIntegral.integral_congr_Ioo_of_le hy.le fun y hyy => ?_
        simp only [G₂, indicator_of_mem (in_box hxx hyy)]; rfl
      have h2 : ∫ y in y₀..y₁, (-G₄) ⟨x, y⟩ = ∫ y in y₀..y₁, -(F y * φ ⟨x, y⟩) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hy.le fun y hyy => ?_
        simp only [Pi.neg_apply, G₄, indicator_of_mem (in_box hxx hyy)]
      rw [h1, h2, intervalIntegral.integral_neg]
      exact integral_primitive_mul (ii_of_bounded hFm hFM _ _) hF0 (hdy x) (hφy.comp (hmky x))
    rw [e0, e1, e2, e3]; ring
  · -- the bound
    have hf2 : Measurable fun w => f w ^ 2 := hfm.pow_const 2
    have hf2i : Integrable fun w => f w ^ 2 := integrable_of_off hbd hf2 (fun w h => by simp [hoff w h])
      (M := M ^ 2) fun w _ => by
        rw [abs_of_nonneg (by positivity), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM w) 2
    set q : ℝ → ℝ := fun y => ∫ s in x₀..x₁, f ⟨s, y⟩ ^ 2 with hq
    set Q := ∫ w, f w ^ 2 with hQ
    have hq0 : ∀ y, 0 ≤ q y := fun y => intervalIntegral.integral_nonneg hx.le fun _ _ => sq_nonneg _
    have hQq : Q = ∫ y in y₀..y₁, q y := (integral_box hx hy hf2i fun w h => by simp [hoff w h]).1
    have hqm : Measurable q := by
      simp only [hq, intervalIntegral.integral_of_le hx.le]
      exact ((hfp.pow_const 2).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc x₀ x₁))).measurable
    have hf2M : ∀ w, |f w ^ 2| ≤ M ^ 2 := fun w => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM w) 2
    have hqM : ∀ y, |q y| ≤ M ^ 2 * (x₁ - x₀) := fun y => abs_integral_le hx.le fun s => hf2M _
    have hCS : ∀ y, (∫ s in x₀..x₁, |f ⟨s, y⟩|) ^ 2 ≤ (x₁ - x₀) * q y := fun y =>
      sq_integral_abs_le hx (ii_of_bounded (hfx y).norm (fun s => by rw [Real.norm_eq_abs, abs_abs]; exact hfM _) _ _)
        (ii_of_bounded ((hfx y).pow_const 2) (fun s => hf2M _) _ _)
    have hFq : ∀ y, F y ^ 2 ≤ q y / (x₁ - x₀) := fun y => by
      have h1 : |∫ s in x₀..x₁, f ⟨s, y⟩| ≤ ∫ s in x₀..x₁, |f ⟨s, y⟩| :=
        intervalIntegral.abs_integral_le_integral_abs hx.le
      have h2 : (∫ s in x₀..x₁, f ⟨s, y⟩) ^ 2 ≤ (x₁ - x₀) * q y := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hCS y)
      rw [hF, div_pow, div_le_div_iff₀ (by positivity) hw]
      nlinarith
    have hA2 : ∀ w ∈ boxC x₀ x₁ y₀ y₁, A w ^ 2 ≤ 4 * (x₁ - x₀) * q w.im := fun w hwb => by
      have h1 : A w = _ := hAe w.im hwb.1.le
      have i1 (a b : ℝ) : IntervalIntegrable (fun s : ℝ => |f ⟨s, w.im⟩ - F w.im|) volume a b :=
        ii_of_bounded (hdm w.im).norm (fun s => by rw [Real.norm_eq_abs, abs_abs]; exact hd _ _) _ _
      have i2 : IntervalIntegrable (fun s : ℝ => |f ⟨s, w.im⟩|) volume x₀ x₁ :=
        ii_of_bounded (hfx w.im).norm (fun s => by rw [Real.norm_eq_abs, abs_abs]; exact hfM _) _ _
      have h2 : |A w| ≤ 2 * ∫ s in x₀..x₁, |f ⟨s, w.im⟩| := by
        rw [h1]
        calc |∫ s in x₀..w.re, (f ⟨s, w.im⟩ - F w.im)| ≤ ∫ s in x₀..w.re, |f ⟨s, w.im⟩ - F w.im| :=
              intervalIntegral.abs_integral_le_integral_abs hwb.1.le
          _ ≤ ∫ s in x₀..x₁, |f ⟨s, w.im⟩ - F w.im| :=
              intervalIntegral.integral_mono_interval le_rfl hwb.1.le hwb.2.1.le
                (Eventually.of_forall fun _ => abs_nonneg _) (i1 _ _)
          _ ≤ ∫ s in x₀..x₁, (|f ⟨s, w.im⟩| + |F w.im|) :=
              intervalIntegral.integral_mono_on hx.le (i1 _ _) (i2.add intervalIntegrable_const) fun s _ => abs_sub _ _
          _ = (∫ s in x₀..x₁, |f ⟨s, w.im⟩|) + (x₁ - x₀) * |F w.im| := by
              rw [intervalIntegral.integral_add i2 intervalIntegrable_const, intervalIntegral.integral_const,
                smul_eq_mul]
          _ ≤ _ := by
              have h3 : (x₁ - x₀) * |F w.im| ≤ ∫ s in x₀..x₁, |f ⟨s, w.im⟩| := by
                rw [hF, abs_div, abs_of_pos hw, mul_div_cancel₀ _ hw.ne']
                exact intervalIntegral.abs_integral_le_integral_abs hx.le
              linarith
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h4
      nlinarith [hCS w.im]
    have hB2 : ∀ w ∈ boxC x₀ x₁ y₀ y₁, B w ^ 2 ≤ (y₁ - y₀) / (x₁ - x₀) * Q := fun w hwb => by
      have i1 (a b : ℝ) : IntervalIntegrable (fun t => |F t|) volume a b :=
        ii_of_bounded hFm.norm (fun s => by rw [Real.norm_eq_abs, abs_abs]; exact hFM _) _ _
      have hF2 : IntervalIntegrable (fun t => F t ^ 2) volume y₀ y₁ :=
        ii_of_bounded (hFm.pow_const 2) (M := M ^ 2) (fun t => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hFM t) 2) _ _
      have h1 : |B w| ≤ ∫ t in y₀..y₁, |F t| :=
        (intervalIntegral.abs_integral_le_integral_abs hwb.2.2.1.le).trans
          (intervalIntegral.integral_mono_interval le_rfl hwb.2.2.1.le hwb.2.2.2.le
            (Eventually.of_forall fun _ => abs_nonneg _) (i1 _ _))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      have h3 : ∫ t in y₀..y₁, F t ^ 2 ≤ Q / (x₁ - x₀) := by
        rw [hQq, ← intervalIntegral.integral_div]
        exact intervalIntegral.integral_mono_on hy.le hF2
          ((ii_of_bounded hqm hqM _ _).div_const _) fun t _ => hFq t
      calc B w ^ 2 ≤ _ := h2
        _ ≤ (y₁ - y₀) * ∫ t in y₀..y₁, F t ^ 2 := sq_integral_abs_le hy (i1 _ _) hF2
        _ ≤ (y₁ - y₀) * (Q / (x₁ - x₀)) := by gcongr
        _ = _ := by ring
    have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
    set U : ℂ → ℝ := (boxC x₀ x₁ y₀ y₁).indicator
      fun w => 4 * (x₁ - x₀) * q w.im + (y₁ - y₀) / (x₁ - x₀) * Q with hU
    have hUi : Integrable U := by
      refine integrable_of_off hbd (Measurable.indicator (((hqm.comp Complex.measurable_im).const_mul _).add_const _)
        hbm) (fun w h => indicator_of_notMem h _)
        (M := 4 * (x₁ - x₀) * (M ^ 2 * (x₁ - x₀)) + (y₁ - y₀) / (x₁ - x₀) * Q) fun w h => ?_
      rw [hU, indicator_of_mem h, abs_of_nonneg (by have := hq0 w.im; positivity)]
      have := (le_abs_self _).trans (hqM w.im)
      gcongr
    have hle : ∀ w, ‖V w‖ ^ 2 ≤ U w := fun w => by
      by_cases h : w ∈ boxC x₀ x₁ y₀ y₁
      · rw [hVon w h, hU, indicator_of_mem h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 := hA2 w h
        have h2 := hB2 w h
        simp only
        nlinarith
      · rw [hVoff w h, hU, indicator_of_notMem h]; simp
    have hVi : Integrable fun w => ‖V w‖ ^ 2 := by
      refine hUi.mono' (hVm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle w
    have hUint : ∫ w, U w = 4 * (x₁ - x₀) ^ 2 * Q + (y₁ - y₀) ^ 2 * Q := by
      rw [(integral_box hx hy hUi fun w h => indicator_of_notMem h _).1]
      have h1 : ∫ y in y₀..y₁, ∫ x in x₀..x₁, U ⟨x, y⟩ =
          ∫ y in y₀..y₁, (4 * (x₁ - x₀) ^ 2 * q y + (y₁ - y₀) * Q) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hy.le fun y hyy => ?_
        have h2 : ∫ x in x₀..x₁, U ⟨x, y⟩ =
            ∫ x in x₀..x₁, (4 * (x₁ - x₀) * q y + (y₁ - y₀) / (x₁ - x₀) * Q) := by
          refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun x hxx => ?_
          have hm : (⟨x, y⟩ : ℂ) ∈ boxC x₀ x₁ y₀ y₁ := ⟨hxx.1, hxx.2, hyy.1, hyy.2⟩
          simp only [hU, indicator_of_mem hm]
        rw [h2, intervalIntegral.integral_const, smul_eq_mul]
        field_simp
      rw [h1, intervalIntegral.integral_add ((ii_of_bounded hqm hqM _ _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, ← hQq]
      ring
    calc ∫ w, ‖V w‖ ^ 2 ≤ ∫ w, U w := integral_mono hVi hUi hle
      _ = _ := hUint
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (y₁ - y₀)) hQ0]

end Paper3.SqrtLimit.X
