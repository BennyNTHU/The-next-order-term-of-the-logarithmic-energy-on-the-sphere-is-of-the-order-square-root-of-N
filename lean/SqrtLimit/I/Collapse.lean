import Mathlib

/-!
# Node I, part 4: the collapse `ψ`

`J` is the union of the intervals `[c − ρ, c + ρ]`, `c ∈ S`, and `ψ(t) = |[0,t] ∖ J|` (signed). Then
`ψ(0) = 0`, `ψ` is 1-Lipschitz, `|ψ(t) − t| ≤ |J| ≤ 2ρ #S` and `ψ` is constant on each interval of `J`.
-/

noncomputable section

open MeasureTheory Set

namespace Paper3.SqrtLimit.I

lemma exists_collapse (S : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧
    (∀ a b, |ψ a - ψ b| ≤ |a - b|) ∧ (∀ t, |ψ t - t| ≤ 2 * ρ * S.card) ∧
    ∀ c ∈ S, ∀ t, |t - c| ≤ ρ → ψ t = ψ c := by
  set J : Set ℝ := ⋃ c ∈ S, Icc (c - ρ) (c + ρ) with hJ
  have hJm : MeasurableSet J := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hJv : volume J ≤ ENNReal.ofReal (2 * ρ * S.card) := by
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    simp only [Real.volume_Icc, show ∀ x : ℝ, x + ρ - (x - ρ) = 2 * ρ from fun x => by ring, Finset.sum_const,
      nsmul_eq_mul]
    rw [show ((S.card : ENNReal)) = ENNReal.ofReal (S.card : ℝ) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  set g : ℝ → ℝ := Jᶜ.indicator fun _ => 1 with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => indicator_nonneg (fun _ _ => zero_le_one) t
  have hg1 : ∀ t, g t ≤ 1 := fun t => indicator_le_self' (fun _ _ => zero_le_one) t
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp) (by simp)).indicator hJm.compl
  have hsub : ∀ a b, (∫ t in (0 : ℝ)..a, g t) - ∫ t in (0 : ℝ)..b, g t = ∫ t in b..a, g t :=
    fun a b => intervalIntegral.integral_interval_sub_left (hgi _ _) (hgi _ _)
  refine ⟨fun t => ∫ u in (0 : ℝ)..t, g u, by simp, fun a b => ?_, fun t => ?_, fun c hc t ht => ?_⟩
  · simp only [hsub]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (f := g) (C := 1)
      fun t _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t)]; exact hg1 t
    simpa using this
  · have e : (∫ u in (0 : ℝ)..t, g u) - t = ∫ u in (0 : ℝ)..t, (g u - 1) := by
      rw [intervalIntegral.integral_sub (hgi _ _) intervalIntegrable_const]; simp
    have e2 : ∀ u, ‖g u - 1‖ = J.indicator (fun _ => (1 : ℝ)) u := fun u => by
      by_cases h : u ∈ J <;> simp [hg, h]
    simp only [e]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    simp only [e2]
    rw [integral_indicator hJm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hJv)
    rw [Measure.restrict_apply hJm]
    exact measure_mono inter_subset_left
  · rw [← sub_eq_zero]
    simp only [hsub]
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro u hu
    have hu' : u ∈ J := by
      refine mem_biUnion hc ?_
      obtain ⟨h1, h2⟩ := abs_le.mp ht
      rcases le_total c t with h | h
      · rw [uIcc_of_le h] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [uIcc_of_ge h] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp [hg, hu']

end Paper3.SqrtLimit.I
