import SqrtLimit.G.Partition

/-!
# Node G, part 3: the weak equation of an `OField` tested with a `C¹` function

* `H_le`: `∫ |H_ij| g ≤ α Λ e(S) + α⁻¹ ∫ g²`.
* `TW_le_one` (scale `1`, no condition) and `TW_le_tau` (scale `τ`, where the excess is small).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {R : ℝ}

lemma integrable_sq {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) : Integrable (fun z => g z ^ 2) := by
  have h : HasCompactSupport fun z => g z ^ 2 := hgc.mono' fun z hz => by
    refine subset_tsupport _ fun h => hz ?_
    simp [h]
  exact (hg.pow 2).integrable_of_hasCompactSupport h

lemma H_le (O : OField Λ κ₀ R) {S : Set ℂ} (hS : S ⊆ ball 0 R) (hSm : MeasurableSet S) {g : ℂ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) (hgS : ∀ z, z ∉ S → g z = 0) {α : ℝ}
    (hα : 0 < α) (i j : Fin 2) :
    ∫ z, ‖O.H i j z‖ * g z ≤ α * (Λ * O.e.real S) + α⁻¹ * ∫ z, g z ^ 2 := by
  have hSf : volume S < ⊤ := (measure_mono hS).trans_lt measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSf⟩
  have hHi : ∀ i j, Integrable (fun z => ‖O.H i j z‖ ^ 2) (volume.restrict S) := fun i j =>
    Integrable.of_bound ((O.measurable_H i j).norm.pow_const 2).aestronglyMeasurable (Λ ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (O.norm_H i j z) 2)
  have hsum : Integrable (fun z => ∑ i, ∑ j, ‖O.H i j z‖ ^ 2) (volume.restrict S) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hHi i j
  have hg2 : Integrable (fun z => g z ^ 2) := integrable_sq hg hgc
  have h1 : ∫ z, ‖O.H i j z‖ * g z = ∫ z in S, ‖O.H i j z‖ * g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hgS z hz, mul_zero]).symm
  have h2 : ∫ z, g z ^ 2 = ∫ z in S, g z ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hgS z hz]; simp).symm
  have hint : Integrable (fun z => ‖O.H i j z‖ * g z) (volume.restrict S) := by
    refine Integrable.bdd_mul (c := Λ) (hg.integrable_of_hasCompactSupport hgc).integrableOn
      (O.measurable_H i j).norm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_norm]; exact O.norm_H i j z
  calc ∫ z, ‖O.H i j z‖ * g z = ∫ z in S, ‖O.H i j z‖ * g z := h1
    _ ≤ ∫ z in S, (α * ∑ i, ∑ j, ‖O.H i j z‖ ^ 2 + α⁻¹ * g z ^ 2) := by
        refine integral_mono hint ((hsum.const_mul α).add (hg2.integrableOn.const_mul α⁻¹)) fun z => ?_
        have h3 : ‖O.H i j z‖ ^ 2 ≤ ∑ i, ∑ j, ‖O.H i j z‖ ^ 2 :=
          (Finset.single_le_sum (f := fun j => ‖O.H i j z‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun i => ∑ j, ‖O.H i j z‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
        have h4 : ‖O.H i j z‖ * g z ≤ α * ‖O.H i j z‖ ^ 2 + α⁻¹ * g z ^ 2 := by
          have h5 : 0 ≤ α⁻¹ * (α * ‖O.H i j z‖ - g z) ^ 2 := by positivity
          have h6 : α⁻¹ * (α * ‖O.H i j z‖ - g z) ^ 2 =
              α * ‖O.H i j z‖ ^ 2 + α⁻¹ * g z ^ 2 - 2 * (‖O.H i j z‖ * g z) := by field_simp; ring
          have h7 : 0 ≤ ‖O.H i j z‖ * g z := mul_nonneg (norm_nonneg _) (hg0 z)
          linarith
        have := mul_le_mul_of_nonneg_left h3 hα.le
        simp only; linarith
    _ = α * (∫ z in S, ∑ i, ∑ j, ‖O.H i j z‖ ^ 2) + α⁻¹ * ∫ z in S, g z ^ 2 := by
        rw [integral_add (hsum.const_mul α) (hg2.integrableOn.const_mul α⁻¹), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        rw [h2]
        have := mul_le_mul_of_nonneg_left (O.sq_H S hS hSm) hα.le
        linarith

/-- The constant of `defect_bound`. -/
def C₀ : ℝ := defect_bound.choose

lemma C₀_nonneg : 0 ≤ C₀ := defect_bound.choose_spec.1

/-- The weak equation at scale `1`. -/
lemma TW_le_one (O : OField Λ κ₀ R) (hΛ : 0 ≤ Λ) {S : Set ℂ} (hS : S ⊆ ball 0 R) (hSm : MeasurableSet S) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {a b : ℝ} (ha : ∀ z, |φ z| ≤ a)
    (hb : ∀ z, ‖fderiv ℝ φ z‖ ≤ b) (hsupp : ∀ y ∈ tsupport φ, ball y 8 ⊆ S) (i : Fin 2) :
    ‖TW O.W i φ‖ ≤ C₀ * Λ * (a + b) * O.e.real S + ∑ j, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ φ z‖ := by
  haveI := O.finite_e
  refine (norm_TW_le_defect O.measurable_W O.measurable_H O.norm_W O.norm_H i hφ hφc).trans ?_
  have := defect_bound.choose_spec.2 O.measurable_W O.measurable_H O.norm_W O.norm_H O.e S hSm 1 Λ a b one_pos hΛ i φ
    hφ hφc ha hb (by
      rintro x ⟨y, hy, hxy⟩
      have h1 : ball x (4 * 1) ⊆ S := (ball_subset_ball' (by rw [dist_comm]; linarith)).trans (hsupp y hy)
      refine ⟨h1, fun ψ hψ hψs ℓ hℓ => ?_⟩
      rw [mul_one] at h1 ⊢
      exact O.weak1 x (h1.trans hS) ψ hψ hψs ℓ hℓ i)
  rw [div_one] at this
  exact add_le_add this le_rfl

/-- The weak equation at scale `τ`: the support of `φ` consists of good points. -/
lemma TW_le_tau (O : OField Λ κ₀ R) (hΛ : 0 ≤ Λ) {τ : ℝ} (hτ : 1 ≤ τ) {S : Set ℂ} (hS : S ⊆ ball 0 R)
    (hSm : MeasurableSet S) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {a b : ℝ}
    (ha : ∀ z, |φ z| ≤ a) (hb : ∀ z, ‖fderiv ℝ φ z‖ ≤ b)
    (hsupp : ∀ y ∈ tsupport φ, ball y (8 * τ) ⊆ S ∧ O.e.real (ball y (8 * τ)) ≤ κ₀ τ) (i : Fin 2) :
    ‖TW O.W i φ‖ ≤ C₀ * (Λ * (1 + log τ) ^ 2) * (a / τ + b) * O.e.real S +
      ∑ j, ∫ z, ‖O.H i j z‖ * ‖fderiv ℝ φ z‖ := by
  haveI := O.finite_e
  refine (norm_TW_le_defect O.measurable_W O.measurable_H O.norm_W O.norm_H i hφ hφc).trans ?_
  have := defect_bound.choose_spec.2 O.measurable_W O.measurable_H O.norm_W O.norm_H O.e S hSm τ (Λ * (1 + log τ) ^ 2)
    a b (by linarith) (by positivity) i φ hφ hφc ha hb (by
      rintro x ⟨y, hy, hxy⟩
      have h1 : ball x (4 * τ) ⊆ ball y (8 * τ) := ball_subset_ball' (by rw [dist_comm]; linarith)
      have h2 := h1.trans (hsupp y hy).1
      refine ⟨h2, fun ψ hψ hψs ℓ hℓ => ?_⟩
      exact O.weakτ τ hτ x (h2.trans hS) ((measureReal_mono h1).trans (hsupp y hy).2) ψ hψ hψs ℓ hℓ i)
  exact add_le_add this le_rfl

end Paper3.SqrtLimit.G
