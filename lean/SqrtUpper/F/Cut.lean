/-
Node F, step 1: cutting a set of measure `K A` into `K` pieces of measure `A`, in the order of a
function `g` without atoms (the intermediate value theorem for `t ↦ μ(P ∩ {a < g ≤ t})`).
-/
import Mathlib

noncomputable section
open MeasureTheory Set

namespace Paper3.SqrtUpper.F

variable {α : Type*} [MeasurableSpace α]

/-- `P ∩ {a < g ≤ t}` has a measure continuous in `t` when `g` has no atoms. -/
theorem continuousOn_measureReal_cut (μ : Measure α) [IsFiniteMeasure μ] {P : Set α}
    {g : α → ℝ} (hg : Measurable g) (hatom : ∀ t, μ (g ⁻¹' {t}) = 0) (a b : ℝ) :
    ContinuousOn (fun t => μ.real (P ∩ g ⁻¹' Ioc a t)) (Icc a b) := by
  set ν : Measure ℝ := (μ.restrict P).map g
  haveI : NullSingletonClass ν := ⟨fun t => by
    rw [Measure.map_apply hg (measurableSet_singleton t)]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (hatom t).le)⟩
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) ν := integrableOn_const (by simp)
  refine (intervalIntegral.continuousOn_primitive hint).congr fun t _ => ?_
  simp only [setIntegral_const, smul_eq_mul, mul_one, ν]
  rw [measureReal_def, measureReal_def, Measure.map_apply hg measurableSet_Ioc,
    Measure.restrict_apply (hg measurableSet_Ioc), inter_comm]

/-- **Ordered cut.** A measurable set `P` of measure `K A`, on which `a < g ≤ b`, contains `K`
disjoint measurable pieces of measure `A`, each a slab `P ∩ {t_k < g ≤ t_{k+1}}`, in increasing
order of `g`. -/
theorem exists_ordered_cut (μ : Measure α) [IsFiniteMeasure μ] {P : Set α} (hP : MeasurableSet P)
    {g : α → ℝ} (hg : Measurable g) (hatom : ∀ t, μ (g ⁻¹' {t}) = 0) {a b : ℝ} (hab : a ≤ b)
    (hgab : ∀ x ∈ P, a < g x ∧ g x ≤ b) {K : ℕ} {A : ℝ} (hA : 0 < A) (hPK : μ.real P = K * A) :
    ∃ E : Fin K → Set α, (∀ k, MeasurableSet (E k) ∧ E k ⊆ P ∧ μ.real (E k) = A) ∧
      (∀ k l, k ≠ l → Disjoint (E k) (E l)) ∧
      (∀ k l : Fin K, k < l → ∀ x ∈ E k, ∀ y ∈ E l, g x < g y) := by
  set F : ℝ → ℝ := fun t => μ.real (P ∩ g ⁻¹' Ioc a t) with hF
  have hcont := continuousOn_measureReal_cut μ (P := P) hg hatom a b
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = K * A := by
    rw [← hPK]
    change μ.real (P ∩ g ⁻¹' Ioc a b) = μ.real P
    rw [inter_eq_left.mpr (show P ⊆ g ⁻¹' Ioc a b from fun x hx => hgab x hx)]
  have hmono : ∀ s t, s ≤ t → F s ≤ F t := fun s t hst =>
    measureReal_mono (inter_subset_inter_right _ (preimage_mono (Ioc_subset_Ioc_right hst)))
  have hex : ∀ m : ℕ, ∃ t ∈ Icc a b, m ≤ K → F t = m * A := by
    intro m
    by_cases hm : m ≤ K
    · have hmem : (m : ℝ) * A ∈ Icc (F a) (F b) := by
        rw [hFa, hFb]
        exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hA.le⟩
      obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hab hcont hmem
      exact ⟨t, ht, fun _ => hFt⟩
    · exact ⟨a, left_mem_Icc.mpr hab, fun h => absurd h hm⟩
  choose t htab htF using hex
  have hlt : ∀ m m', m < m' → m' ≤ K → t m < t m' := by
    intro m m' hmm' hm'
    by_contra hle
    have h1 := hmono _ _ (not_lt.mp hle)
    rw [htF m' hm', htF m (hmm'.le.trans hm')] at h1
    have : (m : ℝ) < m' := by exact_mod_cast hmm'
    nlinarith
  refine ⟨fun k => P ∩ g ⁻¹' Ioc (t k) (t (k + 1)), fun k => ⟨hP.inter (hg measurableSet_Ioc),
    inter_subset_left, ?_⟩, ?_, ?_⟩
  · have hk : (k : ℕ) < K := k.2
    have hsub : P ∩ g ⁻¹' Ioc a (t k) ⊆ P ∩ g ⁻¹' Ioc a (t (k + 1)) :=
      inter_subset_inter_right _ (preimage_mono (Ioc_subset_Ioc_right
        (hlt _ _ (Nat.lt_succ_self _) hk).le))
    have heq : P ∩ g ⁻¹' Ioc (t k) (t (k + 1)) =
        (P ∩ g ⁻¹' Ioc a (t (k + 1))) \ (P ∩ g ⁻¹' Ioc a (t k)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_sdiff, not_and, not_le]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨⟨hx, (htab k).1.trans_lt h1, h2⟩, fun _ _ => h1⟩
      · rintro ⟨⟨hx, h1, h2⟩, h3⟩
        exact ⟨hx, h3 hx h1, h2⟩
    change μ.real (P ∩ g ⁻¹' Ioc (t k) (t (k + 1))) = A
    rw [heq, measureReal_sdiff hsub (hP.inter (hg measurableSet_Ioc))]
    change F (t (k + 1)) - F (t k) = A
    rw [htF _ hk, htF _ hk.le]
    push_cast
    ring
  · have hord : ∀ k l : Fin K, k < l → ∀ x ∈ P ∩ g ⁻¹' Ioc (t k) (t (k + 1)),
        ∀ y ∈ P ∩ g ⁻¹' Ioc (t l) (t (l + 1)), g x < g y := by
      intro k l hkl x hx y hy
      have hkl' : (k : ℕ) + 1 ≤ l := hkl
      have h1 : t (k + 1) ≤ t l := by
        rcases hkl'.lt_or_eq with h | h
        · exact (hlt _ _ h l.2.le).le
        · rw [h]
      exact hx.2.2.trans_lt (h1.trans_lt hy.2.1)
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hxk hxl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact lt_irrefl _ (hord k l h x hxk x hxl)
    · exact lt_irrefl _ (hord l k h x hxl x hxk)
  · intro k l hkl x hx y hy
    have hkl' : (k : ℕ) + 1 ≤ l := hkl
    have h1 : t (k + 1) ≤ t l := by
      rcases hkl'.lt_or_eq with h | h
      · exact (hlt _ _ h l.2.le).le
      · rw [h]
    exact hx.2.2.trans_lt (h1.trans_lt hy.2.1)

end Paper3.SqrtUpper.F
