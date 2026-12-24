import Mathlib

/-!
# Milestone W5: primitive of a closed 1-form on a rectangle

For `P, Q` of class `C¹` on the open rectangle `(a, b) × (c, d) ⊂ ℂ` with `∂_Y P = ∂_x Q`,
the function
`S(u) = ∫_{u₀.im}^{u.im} Q(u₀.re, t) dt + ∫_{u₀.re}^{u.re} P(s, u.im) ds`
satisfies `DS = P dx + Q dY`.

Proof: the divergence theorem on boxes (`integral2_divergence_prod_of_hasFDerivAt`) applied to
`(Q, −P)` gives the rectangle identity
`∫_{x₀}^{x₁} [P(s, y₁) − P(s, y₀)] ds = ∫_{y₀}^{y₁} [Q(x₁, t) − Q(x₀, t)] dt`,
whence `S(v) − S(u) = ∫_{u.im}^{v.im} Q(u.re, t) dt + ∫_{u.re}^{v.re} P(s, v.im) ds`;
continuity of `P, Q` at `u` then gives the derivative.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace Paper3.SqrtUpper.W

/-- The open rectangle `(a, b) × (c, d)` in `ℂ` (`x = re`, `Y = im`). -/
def openRect (a b c d : ℝ) : Set ℂ := {u | a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d}

theorem isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

section Helpers

variable {a b c d : ℝ}

lemma mk_mem_openRect {x y : ℝ} :
    (⟨x, y⟩ : ℂ) ∈ openRect a b c d ↔ x ∈ Ioo a b ∧ y ∈ Ioo c d :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

lemma re_mem_of_mem_openRect {u : ℂ} (hu : u ∈ openRect a b c d) : u.re ∈ Ioo a b :=
  ⟨hu.1, hu.2.1⟩

lemma im_mem_of_mem_openRect {u : ℂ} (hu : u ∈ openRect a b c d) : u.im ∈ Ioo c d :=
  ⟨hu.2.2.1, hu.2.2.2⟩

lemma continuous_mk_prod : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => Complex.equivRealProdCLM.symm p := by
    funext p; apply Complex.ext <;> simp
  rw [this]; exact Complex.equivRealProdCLM.symm.continuous

lemma intervalIntegrable_horiz {f : ℂ → ℝ} (hf : ContinuousOn f (openRect a b c d))
    {x₀ x₁ y : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx₁ : x₁ ∈ Ioo a b) (hy : y ∈ Ioo c d) :
    IntervalIntegrable (fun s => f ⟨s, y⟩) volume x₀ x₁ := by
  apply ContinuousOn.intervalIntegrable
  refine hf.comp (continuous_mk_prod.comp
    (continuous_id.prodMk continuous_const)).continuousOn ?_
  intro s hs
  exact mk_mem_openRect.2 ⟨ordConnected_Ioo.uIcc_subset hx₀ hx₁ hs, hy⟩

lemma intervalIntegrable_vert {f : ℂ → ℝ} (hf : ContinuousOn f (openRect a b c d))
    {x y₀ y₁ : ℝ} (hx : x ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d) (hy₁ : y₁ ∈ Ioo c d) :
    IntervalIntegrable (fun t => f ⟨x, t⟩) volume y₀ y₁ := by
  apply ContinuousOn.intervalIntegrable
  refine hf.comp (continuous_mk_prod.comp
    (continuous_const.prodMk continuous_id)).continuousOn ?_
  intro t ht
  exact mk_mem_openRect.2 ⟨hx, ordConnected_Ioo.uIcc_subset hy₀ hy₁ ht⟩

lemma dist_mk_le (x y : ℝ) (u : ℂ) :
    dist (⟨x, y⟩ : ℂ) u ≤ |x - u.re| + |y - u.im| := by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq (by simp))

/-- **Rectangle identity** (Green's theorem for a closed pair on a sub-rectangle). -/
theorem rect_identity {P Q : ℂ → ℝ}
    (hP : ContDiffOn ℝ 1 P (openRect a b c d)) (hQ : ContDiffOn ℝ 1 Q (openRect a b c d))
    (hclosed : ∀ u ∈ openRect a b c d, fderiv ℝ P u Complex.I = fderiv ℝ Q u 1)
    {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx₁ : x₁ ∈ Ioo a b)
    (hy₀ : y₀ ∈ Ioo c d) (hy₁ : y₁ ∈ Ioo c d) :
    (∫ x in x₀..x₁, P ⟨x, y₁⟩) - (∫ x in x₀..x₁, P ⟨x, y₀⟩) =
      (∫ y in y₀..y₁, Q ⟨x₁, y⟩) - ∫ y in y₀..y₁, Q ⟨x₀, y⟩ := by
  set e : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with he_def
  have he : ∀ p : ℝ × ℝ, e p = ⟨p.1, p.2⟩ := fun p =>
    Complex.ext (by simp [e]) (by simp [e])
  have he1 : e (1, 0) = 1 := Complex.ext (by simp [e]) (by simp [e])
  have heI : e (0, 1) = Complex.I := Complex.ext (by simp [e]) (by simp [e])
  have hO := isOpen_openRect a b c d
  have hbox : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], e p ∈ openRect a b c d := by
    rintro p ⟨h1, h2⟩
    rw [he]
    exact mk_mem_openRect.2
      ⟨ordConnected_Ioo.uIcc_subset hx₀ hx₁ h1, ordConnected_Ioo.uIcc_subset hy₀ hy₁ h2⟩
  have hint : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]] := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hdiff : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ 1 F (openRect a b c d) →
      ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        HasFDerivAt (fun q => F (e q)) ((fderiv ℝ F (e p)).comp e) p := by
    intro F hF p hp
    have hd : DifferentiableAt ℝ F (e p) :=
      (hF.differentiableOn one_ne_zero (e p) (hbox p hp)).differentiableAt
        (hO.mem_nhds (hbox p hp))
    exact hd.hasFDerivAt.comp p e.hasFDerivAt
  have hzero : ∀ x ∈ [[x₀, x₁]], ∀ y ∈ [[y₀, y₁]],
      ((fderiv ℝ Q (e (x, y))).comp e) (1, 0) + (-(fderiv ℝ P (e (x, y))).comp e) (0, 1)
        = 0 := by
    intro x hx y hy
    have := hclosed _ (hbox (x, y) ⟨hx, hy⟩)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, he1, heI]
    linarith
  have key := integral2_divergence_prod_of_hasFDerivAt (fun p => Q (e p)) (fun p => -P (e p))
    (fun p => (fderiv ℝ Q (e p)).comp e) (fun p => -(fderiv ℝ P (e p)).comp e) x₀ y₀ x₁ y₁
    (hQ.continuousOn.comp e.continuous.continuousOn hbox)
    (hP.continuousOn.comp e.continuous.continuousOn hbox).neg
    (fun p hp => hdiff hQ p (hint p hp)) (fun p hp => (hdiff hP p (hint p hp)).neg) ?_
  · have hL : (∫ x in x₀..x₁, ∫ y in y₀..y₁,
        ((fderiv ℝ Q (e (x, y))).comp e) (1, 0) + (-(fderiv ℝ P (e (x, y))).comp e) (0, 1))
          = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      intro x hx
      simp only
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      intro y hy
      exact hzero x hx y hy
    rw [hL] at key
    simp only [he, intervalIntegral.integral_neg] at key
    linarith
  · refine (integrableOn_zero (μ := volume)).congr_fun ?_
      (measurableSet_uIcc.prod measurableSet_uIcc)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact (hzero x hx y hy).symm

end Helpers

/-- **Primitive of a closed pair.** -/
theorem exists_primitive_openRect {a b c d : ℝ} {P Q : ℂ → ℝ} {u₀ : ℂ}
    (hu₀ : u₀ ∈ openRect a b c d)
    (hP : ContDiffOn ℝ 1 P (openRect a b c d)) (hQ : ContDiffOn ℝ 1 Q (openRect a b c d))
    (hclosed : ∀ u ∈ openRect a b c d, fderiv ℝ P u Complex.I = fderiv ℝ Q u 1) :
    ∃ S : ℂ → ℝ, (∀ t ∈ Ioo c d, S ⟨u₀.re, t⟩ = ∫ s in u₀.im..t, Q ⟨u₀.re, s⟩) ∧
      ∀ u ∈ openRect a b c d,
        HasFDerivAt S (P u • Complex.reCLM + Q u • Complex.imCLM) u := by
  let S : ℂ → ℝ := fun u =>
    (∫ t in u₀.im..u.im, Q ⟨u₀.re, t⟩) + ∫ s in u₀.re..u.re, P ⟨s, u.im⟩
  refine ⟨S, fun t _ => by simp [S], fun u hu => ?_⟩
  have hO := isOpen_openRect a b c d
  have hPc := hP.continuousOn
  have hQc := hQ.continuousOn
  have hu₀r := re_mem_of_mem_openRect hu₀
  have hu₀i := im_mem_of_mem_openRect hu₀
  have hur := re_mem_of_mem_openRect hu
  have hui := im_mem_of_mem_openRect hu
  -- the increment formula
  have hinc : ∀ v ∈ openRect a b c d, S v - S u =
      (∫ t in u.im..v.im, Q ⟨u.re, t⟩) + ∫ s in u.re..v.re, P ⟨s, v.im⟩ := by
    intro v hv
    have hvr := re_mem_of_mem_openRect hv
    have hvi := im_mem_of_mem_openRect hv
    have R := rect_identity hP hQ hclosed hu₀r hur hui hvi
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vert hQc hu₀r hu₀i hui) (intervalIntegrable_vert hQc hu₀r hui hvi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_horiz hPc hu₀r hur hvi) (intervalIntegrable_horiz hPc hur hvr hvi)
    simp only [S]
    linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hP'⟩ := Metric.continuousAt_iff.1
    (hPc.continuousAt (hO.mem_nhds hu)) (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hQ'⟩ := Metric.continuousAt_iff.1
    (hQc.continuousAt (hO.mem_nhds hu)) (ε / 2) (by positivity)
  obtain ⟨δ₃, hδ₃, hball⟩ := Metric.isOpen_iff.1 hO u hu
  set δ := min (min δ₁ δ₂) δ₃ / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hδ1 : 2 * δ ≤ δ₁ := by
    have := min_le_left (min δ₁ δ₂) δ₃; have := min_le_left δ₁ δ₂; linarith
  have hδ2 : 2 * δ ≤ δ₂ := by
    have := min_le_left (min δ₁ δ₂) δ₃; have := min_le_right δ₁ δ₂; linarith
  have hδ3 : δ ≤ δ₃ := by
    have := min_le_right (min δ₁ δ₂) δ₃; linarith
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  have hvu : ‖v - u‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have hvO : v ∈ openRect a b c d := hball (Metric.ball_subset_ball hδ3 hv)
  have hre : |v.re - u.re| ≤ ‖v - u‖ := by
    simpa using Complex.abs_re_le_norm (v - u)
  have him : |v.im - u.im| ≤ ‖v - u‖ := by
    simpa using Complex.abs_im_le_norm (v - u)
  rw [hinc v hvO]
  simp only [add_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im]
  have hIQ := intervalIntegrable_vert hQc hur hui (im_mem_of_mem_openRect hvO)
  have hIP := intervalIntegrable_horiz hPc hur (re_mem_of_mem_openRect hvO)
    (im_mem_of_mem_openRect hvO)
  have e1 : (∫ t in u.im..v.im, Q ⟨u.re, t⟩) =
      (∫ t in u.im..v.im, (Q ⟨u.re, t⟩ - Q u)) + (v.im - u.im) * Q u := by
    rw [intervalIntegral.integral_sub hIQ intervalIntegrable_const]
    simp
  have e2 : (∫ s in u.re..v.re, P ⟨s, v.im⟩) =
      (∫ s in u.re..v.re, (P ⟨s, v.im⟩ - P u)) + (v.re - u.re) * P u := by
    rw [intervalIntegral.integral_sub hIP intervalIntegrable_const]
    simp
  have b1 : ‖∫ t in u.im..v.im, (Q ⟨u.re, t⟩ - Q u)‖ ≤ ε / 2 * |v.im - u.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
    have hd : dist (⟨u.re, t⟩ : ℂ) u < δ₂ := by
      refine lt_of_le_of_lt (dist_mk_le _ _ _) ?_
      simp only [sub_self, abs_zero, zero_add]
      linarith
    exact (hQ' hd).le
  have b2 : ‖∫ s in u.re..v.re, (P ⟨s, v.im⟩ - P u)‖ ≤ ε / 2 * |v.re - u.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs' := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
    have hd : dist (⟨s, v.im⟩ : ℂ) u < δ₁ := by
      refine lt_of_le_of_lt (dist_mk_le _ _ _) ?_
      linarith
    exact (hP' hd).le
  rw [e1, e2]
  have hsplit : (∫ t in u.im..v.im, (Q ⟨u.re, t⟩ - Q u)) + (v.im - u.im) * Q u +
      ((∫ s in u.re..v.re, (P ⟨s, v.im⟩ - P u)) + (v.re - u.re) * P u) -
      (P u * (v.re - u.re) + Q u * (v.im - u.im)) =
      (∫ t in u.im..v.im, (Q ⟨u.re, t⟩ - Q u)) + ∫ s in u.re..v.re, (P ⟨s, v.im⟩ - P u) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left him (by positivity : (0:ℝ) ≤ ε / 2)
  have := mul_le_mul_of_nonneg_left hre (by positivity : (0:ℝ) ≤ ε / 2)
  linarith

end Paper3.SqrtUpper.W
