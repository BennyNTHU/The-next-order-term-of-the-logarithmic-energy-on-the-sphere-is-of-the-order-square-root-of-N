import SqrtLimit.S.Defs
import SqrtLimit.U.CubeMis

/-!
# Node S: calculus of `hRS`, of integrals over sides, and measurability
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom gnomF centre sqBox transport)
open Paper3.SqrtLimit.U.CubeMis (misor_nonneg misor_lt_one measurable_misor misor_le_add misor_le misor_exists misor_neg
  misor_le_abs misor_zero misor_add_period misor_sub_le misor_le_pi)

/-! ## The function `h` -/

theorem hRS_zero : hRS 0 = 0 := by simp [hRS]

theorem hRS_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ hRS t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [hRS_zero]
  have : 0 ≤ log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  unfold hRS; nlinarith

theorem hRS_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ hRS t := h0.trans (hRS_ge h0 h1)

theorem hRS_le_one {t : ℝ} (h0 : 0 ≤ t) : hRS t ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [hRS_zero]; norm_num
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
  have h2 : t * (1 / t) = 1 := by field_simp
  unfold hRS; nlinarith

theorem hRS_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : hRS (x + y) ≤ hRS x + hRS y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hRS_zero]
  rcases hy.eq_or_lt with rfl | hy
  · simp [hRS_zero]
  have h1 : log (1 / (x + y)) ≤ log (1 / x) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx (by linarith))
  have h2 : log (1 / (x + y)) ≤ log (1 / y) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy (by linarith))
  unfold hRS; nlinarith

theorem measurable_hRS : Measurable hRS := by unfold hRS; fun_prop

theorem hRS_misor (t : ℝ) : 0 ≤ hRS (misor t) ∧ hRS (misor t) ≤ 1 :=
  ⟨hRS_nonneg (misor_nonneg t) (misor_lt_one t).le, hRS_le_one (misor_nonneg t)⟩

/-- `h` is increasing on `[0,1]`. -/
theorem hRS_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : hRS x ≤ hRS y := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [hRS_zero]; exact hRS_nonneg hxy hy
  have hy0 : 0 < y := hx.trans_le hxy
  have h1 : log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have e : log (1 / x) = log (y / x) + log (1 / y) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have h2 : 0 ≤ log (1 / y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
  have h3 : x * (y / x) = y := by field_simp
  unfold hRS; rw [e]
  nlinarith

/-- For `m ≤ t`: `h(t) ≤ t · l(m)`. -/
theorem hRS_le_lg {m t : ℝ} (hm : 0 < m) (h : m ≤ t) : hRS t ≤ t * lg m := by
  have ht : 0 < t := hm.trans_le h
  have : log (1 / t) ≤ log (1 / m) := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hm h)
  unfold hRS lg; nlinarith

theorem one_le_lg {m : ℝ} (hm : 0 < m) (h1 : m ≤ 1) : 1 ≤ lg m := by
  have := Real.log_nonneg (show 1 ≤ 1 / m by rw [le_div_iff₀ hm]; linarith)
  unfold lg; linarith

/-- `h(misor t) ≤ (|t| + m) l(m)`-type bound: `misor t ≤ x`, `m ≤ x` give `h(misor t) ≤ x l(m)`. -/
theorem hRS_misor_le {m t x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hx : m ≤ x) (h : misor t ≤ x) :
    hRS (misor t) ≤ x * lg m := by
  have hl := one_le_lg hm hm1
  rcases le_or_gt x 1 with h1 | h1
  · exact (hRS_mono (misor_nonneg _) h h1).trans (hRS_le_lg hm hx)
  · refine (hRS_misor t).2.trans ?_; nlinarith

theorem misor_add_le (s t : ℝ) : misor (s + t) ≤ misor s + misor t := by
  obtain ⟨k, hk⟩ := misor_exists t
  have h1 := misor_add_period s k
  have h2 := misor_le_add (s + t) (s + π / 3 * k)
  rw [h1] at h2
  rwa [show s + t - (s + π / 3 * k) = t - π / 3 * k by ring, ← hk] at h2

/-! ## Measurability -/

theorem continuous_gnom (f : Fin 6) : Continuous (gnom f) := by
  unfold gnom gnomF
  have h : ∀ p : ℂ, √(1 + ‖p‖ ^ 2) ≠ 0 := fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : Continuous fun p : ℂ => (√(1 + ‖p‖ ^ 2))⁻¹ := Continuous.inv₀ (by fun_prop) h
  exact ((h1.smul continuous_const).add ((h1.mul Complex.continuous_re).smul continuous_const)).add
    ((h1.mul Complex.continuous_im).smul continuous_const)

variable {J : ℕ}

theorem continuous_sPt (q : Sq J) (k : Fin 4) : Continuous (sPt q k) := by
  refine (continuous_gnom _).comp (continuous_const.add (continuous_const.mul ?_))
  have e : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous fun t => (⟨f t, g t⟩ : ℂ) :=
    fun f g hf hg => Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  fin_cases k
  · exact e _ _ continuous_const continuous_id
  · exact e _ _ continuous_const continuous_id
  · exact e _ _ continuous_id continuous_const
  · exact e _ _ continuous_id continuous_const

theorem isCompact_sqBox (q : Sq J) : IsCompact (sqBox q) := by
  refine (isCompact_closedBall (centre q) (2 * (1 / 2 ^ J))).of_isClosed_subset ?_ ?_
  · have h1 : Continuous fun z : ℂ => |z.re - (centre q).re| := by fun_prop
    have h2 : Continuous fun z : ℂ => |z.im - (centre q).im| := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  · intro z hz
    rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]; linarith [hz.1, hz.2]

theorem isClosed_cellS (q : Sq J) : IsClosed (cellS q) := by
  have e : cellS q = gnom q.1 '' sqBox q := by ext x; simp [cellS]
  rw [e]; exact ((isCompact_sqBox q).image (continuous_gnom _)).isClosed

theorem sPt_mem (q : Sq J) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : sPt q k t ∈ cellS q := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have e : (1 : ℝ) / 2 ^ J = (1 / 2) ^ J := by rw [div_pow, one_pow]
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  refine ⟨_, ?_, rfl⟩
  have key : ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 1 →
      centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * w ∈ sqBox q := by
    intro w h1 h2
    constructor
    · rw [Complex.add_re, Complex.re_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos h0, e]
      exact mul_le_of_le_one_right h0.le h1
    · rw [Complex.add_im, Complex.im_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos h0, e]
      exact mul_le_of_le_one_right h0.le h2
  fin_cases k <;> apply key <;> simp [ht']

theorem measurable_ang (b : Bi) : Measurable b.ang := by
  unfold Bi.ang
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const

theorem measurable_fan {q : Sq J} (Φ : Fan q) : Measurable Φ.ang := by
  classical
  have h : Measurable Φ.idx := by
    have e : Φ.idx = fun x => ∑ i ∈ Finset.range Φ.k, if 0 ≤ ⟪x, (Φ.E i).v⟫_ℝ then 1 else 0 := by
      funext x; simp only [Fan.idx, Finset.card_filter]
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const
  exact measurable_from_top.comp h

/-! ## Integrals over sides -/

/-- Bounded nonnegative Borel functions. -/
def Nice (f : Space → ℝ) : Prop := Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∃ B, ∀ x, f x ≤ B

theorem Nice.add {f g : Space → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun x => f x + g x := by
  obtain ⟨h1, h2, B, h3⟩ := hf
  obtain ⟨h1', h2', B', h3'⟩ := hg
  exact ⟨h1.add h1', fun x => add_nonneg (h2 x) (h2' x), B + B', fun x => add_le_add (h3 x) (h3' x)⟩

theorem Nice.mul {f : Space → ℝ} (hf : Nice f) {c : ℝ} (hc : 0 ≤ c) : Nice fun x => c * f x := by
  obtain ⟨h1, h2, B, h3⟩ := hf
  exact ⟨h1.const_mul c, fun x => mul_nonneg hc (h2 x), c * B, fun x => mul_le_mul_of_nonneg_left (h3 x) hc⟩

theorem nice_misor {f : Space → ℝ} (hf : Measurable f) : Nice fun x => misor (f x) :=
  ⟨measurable_misor.comp hf, fun _ => misor_nonneg _, 1, fun _ => (misor_lt_one _).le⟩

theorem nice_hRS {f : Space → ℝ} (hf : Measurable f) : Nice fun x => hRS (misor (f x)) :=
  ⟨measurable_hRS.comp (measurable_misor.comp hf), fun _ => (hRS_misor _).1, 1, fun _ => (hRS_misor _).2⟩

theorem nice_indicator {A : Set Space} (hA : MeasurableSet A) : Nice (A.indicator 1) :=
  ⟨measurable_one.indicator hA, fun x => indicator_nonneg (fun _ _ => zero_le_one) x, 1,
    fun x => indicator_le_self' (fun _ _ => zero_le_one) x⟩

theorem ii_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hB x

theorem Nice.ii {f : Space → ℝ} (hf : Nice f) (q : Sq J) (k : Fin 4) :
    IntervalIntegrable (fun t => f (sPt q k t)) volume (-1) 1 := by
  obtain ⟨h1, h2, B, h3⟩ := hf
  exact ii_of_bounded (h1.comp (continuous_sPt q k).measurable) (fun _ => h2 _) (fun _ => h3 _) _ _

open Classical in
theorem Nice.iiP {f : Space → ℝ} (hf : Nice f) (q q' : Sq J) (k : Fin 4) :
    IntervalIntegrable (fun t => if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) volume (-1) 1 := by
  obtain ⟨h1, h2, B, h3⟩ := hf
  have hB : 0 ≤ B := (h2 0).trans (h3 0)
  refine ii_of_bounded (B := B) (Measurable.ite ((isClosed_cellS q').measurableSet.preimage
    (continuous_sPt q k).measurable) (h1.comp (continuous_sPt q k).measurable) measurable_const) ?_ ?_ _ _
  · intro t; split_ifs; exacts [h2 _, le_rfl]
  · intro t; split_ifs; exacts [h3 _, hB]

theorem bdI_mono {q : Sq J} {f g : Space → ℝ} (hf : Nice f) (hg : Nice g) (h : ∀ x, f x ≤ g x) : bdI q f ≤ bdI q g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono (by norm_num) (hf.ii q k) (hg.ii q k) fun _ => h _) (by positivity)

theorem bdP_mono {q q' : Sq J} {f g : Space → ℝ} (hf : Nice f) (hg : Nice g) (h : ∀ x, f x ≤ g x) :
    bdP q q' f ≤ bdP q q' g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono (by norm_num) (hf.iiP q q' k) (hg.iiP q q' k) fun _ => by
      dsimp only; split_ifs; exacts [h _, le_rfl]) (by positivity)

theorem bdI_add {q : Sq J} {f g : Space → ℝ} (hf : Nice f) (hg : Nice g) :
    bdI q (fun x => f x + g x) = bdI q f + bdI q g := by
  unfold bdI
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_add (hf.ii q k) (hg.ii q k), mul_add]

theorem bdP_add {q q' : Sq J} {f g : Space → ℝ} (hf : Nice f) (hg : Nice g) :
    bdP q q' (fun x => f x + g x) = bdP q q' f + bdP q q' g := by
  unfold bdP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← intervalIntegral.integral_add (hf.iiP q q' k) (hg.iiP q q' k)]
  congr 2; funext t; split_ifs <;> simp

theorem bdI_mul (q : Sq J) (c : ℝ) (f : Space → ℝ) : bdI q (fun x => c * f x) = c * bdI q f := by
  unfold bdI
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]; ring

theorem bdI_nonneg {q : Sq J} {f : Space → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ bdI q f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => h _)

theorem bdP_le_bdI {q q' : Sq J} {f : Space → ℝ} (hf : Nice f) : bdP q q' f ≤ bdI q f :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono (by norm_num) (hf.iiP q q' k) (hf.ii q k) fun _ => by
      dsimp only; split_ifs; exacts [le_rfl, hf.2.1 _]) (by positivity)

theorem bdP_eq_zero {q q' : Sq J} (h : ¬(cellS q ∩ cellS q').Nonempty) (f : Space → ℝ) : bdP q q' f = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le (by norm_num)] at ht
    exact if_neg fun h' => h ⟨_, sPt_mem q k ht, h'⟩

theorem bdI_const (q : Sq J) (c : ℝ) : bdI q (fun _ => c) = 8 * c * (1 / 2) ^ J := by
  simp only [bdI, intervalIntegral.integral_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

theorem bdM_nonneg (q : Sq J) (A : Set Space) : 0 ≤ bdM q A :=
  bdI_nonneg fun x => indicator_nonneg (fun _ _ => zero_le_one) x

end Paper3.SqrtLimit.S
