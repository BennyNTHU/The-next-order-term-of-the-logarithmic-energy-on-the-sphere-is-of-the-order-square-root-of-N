import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.OrderClosed

/-!
# `GlueProp`, part 4: intervals

Two families of `Q` pairwise disjoint intervals have at most `2Q` intersecting pairs (`card_pairs`): every
intersection starts where one of the two intervals starts. Ends of a bounded interval: `ends_mem`.
-/

noncomputable section

open Set

namespace Paper3.SqrtLimit.U.GlueAux

theorem card_pairs {Q : ℕ} (A B : Fin Q → Set ℝ) (hA : ∀ q, OrdConnected (A q)) (hB : ∀ q, OrdConnected (B q))
    (hAd : ∀ q q', q ≠ q' → Disjoint (A q) (A q')) (hBd : ∀ q q', q ≠ q' → Disjoint (B q) (B q')) :
    Nat.card {p : Fin Q × Fin Q // (A p.1 ∩ B p.2).Nonempty} ≤ 2 * Q := by
  classical
  -- uniqueness of the partner at the start
  have uniq : ∀ (C D D' : Set ℝ), Disjoint D D' → ∀ x ∈ C ∩ D, (∀ y ∈ C, y < x → y ∈ D) →
      ∀ x' ∈ C ∩ D', (∀ y ∈ C, y < x' → y ∈ D') → False := by
    intro C D D' hd x hx hx1 x' hx' hx1'
    rcases lt_trichotomy x x' with h | h | h
    · exact Set.disjoint_left.mp hd hx.2 (hx1' x hx.1 h)
    · subst h; exact Set.disjoint_left.mp hd hx.2 hx'.2
    · exact Set.disjoint_left.mp hd (hx1 x' hx'.1 h) hx'.2
  let S := {p : Fin Q × Fin Q // (A p.1 ∩ B p.2).Nonempty}
  let P : S → Prop := fun p => ∃ x ∈ A p.1.1 ∩ B p.1.2, ∀ y ∈ A p.1.1, y < x → y ∈ B p.1.2
  have hnot : ∀ p : S, ¬ P p → ∃ x ∈ B p.1.2 ∩ A p.1.1, ∀ z ∈ B p.1.2, z < x → z ∈ A p.1.1 := by
    intro p hp
    obtain ⟨x, hx⟩ := p.2
    refine ⟨x, ⟨hx.2, hx.1⟩, fun z hz hzx => ?_⟩
    simp only [P, not_exists, not_and, not_forall] at hp
    obtain ⟨y, hyA, hyx, hyB⟩ := hp x hx
    by_cases h : y ≤ z
    · exact (hA _).out hyA hx.1 ⟨h, hzx.le⟩
    · exact absurd ((hB _).out hz hx.2 ⟨(not_le.mp h).le, hyx.le⟩) hyB
  let f : S → Fin Q ⊕ Fin Q := fun p => if P p then Sum.inl p.1.1 else Sum.inr p.1.2
  have hf : Function.Injective f := by
    intro p p' h
    by_cases hp : P p <;> by_cases hp' : P p' <;> simp only [f, hp, hp', if_true, if_false, reduceCtorEq] at h
    · have h1 : p.1.1 = p'.1.1 := Sum.inl.inj h
      apply Subtype.ext; refine Prod.ext h1 ?_
      by_contra hne
      obtain ⟨x, hx, hx1⟩ := hp
      obtain ⟨x', hx', hx1'⟩ := hp'
      rw [← h1] at hx' hx1'
      exact uniq _ _ _ (hBd _ _ hne) x hx hx1 x' hx' hx1'
    · have h1 : p.1.2 = p'.1.2 := Sum.inr.inj h
      apply Subtype.ext; refine Prod.ext ?_ h1
      by_contra hne
      obtain ⟨x, hx, hx1⟩ := hnot p hp
      obtain ⟨x', hx', hx1'⟩ := hnot p' hp'
      rw [← h1] at hx' hx1'
      exact uniq _ _ _ (hAd _ _ hne) x hx hx1 x' hx' hx1'
  calc Nat.card S ≤ Nat.card (Fin Q ⊕ Fin Q) := Nat.card_le_card_of_injective f hf
    _ = 2 * Q := by simp; ring

theorem ends_mem {S : Set ℝ} (hS : OrdConnected S) (hne : S.Nonempty) {a b : ℝ} (hab : S ⊆ Icc a b) :
    a ≤ sInf S ∧ sInf S ≤ sSup S ∧ sSup S ≤ b ∧ S ⊆ Icc (sInf S) (sSup S) ∧ Ioo (sInf S) (sSup S) ⊆ S ∧
      Icc (sInf S) (sSup S) ⊆ closure S := by
  have h1 : BddBelow S := ⟨a, fun x hx => (hab hx).1⟩
  have h2 : BddAbove S := ⟨b, fun x hx => (hab hx).2⟩
  have h3 : Ioo (sInf S) (sSup S) ⊆ S := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht.1
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht.2
    exact hS.out hx hy ⟨hxt.le, hty.le⟩
  have hle : sInf S ≤ sSup S := csInf_le_csSup hne h1 h2
  refine ⟨le_csInf hne fun x hx => (hab hx).1, hle, csSup_le hne fun x hx => (hab hx).2,
    fun x hx => ⟨csInf_le h1 hx, le_csSup h2 hx⟩, h3, ?_⟩
  rintro t ⟨ht1, ht2⟩
  rcases ht1.eq_or_lt with h | h
  · rw [← h]; exact csInf_mem_closure hne h1
  · rcases ht2.eq_or_lt with h' | h'
    · rw [h']; exact csSup_mem_closure hne h2
    · exact subset_closure (h3 ⟨h, h'⟩)

end Paper3.SqrtLimit.U.GlueAux
