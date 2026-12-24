/-
Node F, step 2: two combinatorial facts about the order of the cut.

* `digit_le_of_key_le`: for digit strings in base `R`, `Σ Rⁱ fᵢ ≤ Σ Rⁱ f'ᵢ` and agreement above
  position `k` give `f_k ≤ f'_k` (the key is lexicographic, most significant digit last).
* `card_bad_le`: if pieces are ordered along `g` and the level sets of `φ` are `g`-convex, the
  number of pieces on which `φ` is not constant is at most the number of values of `φ`.
-/
import Mathlib

noncomputable section
open Finset

namespace Paper3.SqrtUpper.F

/-- Lexicographic comparison of base-`R` keys. -/
theorem digit_le_of_key_le {R : ℤ} {n k : ℕ} (hk : k < n) {f f' : ℕ → ℤ}
    (hf : ∀ i, 0 ≤ f i ∧ f i < R) (hf' : ∀ i, 0 ≤ f' i ∧ f' i < R)
    (hagree : ∀ i, k < i → i < n → f i = f' i)
    (hkey : ∑ i ∈ range n, R ^ i * f i ≤ ∑ i ∈ range n, R ^ i * f' i) : f k ≤ f' k := by
  by_contra hlt
  push Not at hlt
  have hR : 0 < R := (hf 0).1.trans_lt (hf 0).2
  have hsplit : ∀ u : ℕ → ℤ, ∑ i ∈ range n, R ^ i * u i =
      ∑ i ∈ range k, R ^ i * u i + R ^ k * u k + ∑ i ∈ Ico (k + 1) n, R ^ i * u i := by
    intro u
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), sum_range_succ]
  have htop : ∑ i ∈ Ico (k + 1) n, R ^ i * f i = ∑ i ∈ Ico (k + 1) n, R ^ i * f' i := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [hagree i (by omega) hi.2]
  have hlow : ∑ i ∈ range k, R ^ i * f' i - ∑ i ∈ range k, R ^ i * f i ≤ R ^ k - 1 := by
    rw [← sum_sub_distrib, ← geom_sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    have hRi : 0 ≤ R ^ i := pow_nonneg hR.le i
    have h1 := (hf i).1
    have h2 := (hf' i).2
    exact mul_le_mul_of_nonneg_left (by linarith) hRi
  have hkk : R ^ k ≤ R ^ k * (f k - f' k) := by
    have : (1 : ℤ) ≤ f k - f' k := by linarith
    have hRk : 0 ≤ R ^ k := pow_nonneg hR.le k
    nlinarith
  rw [hsplit f, hsplit f', htop] at hkey
  nlinarith

open Classical in
/-- **Counting the pieces that see two values of `φ`.** -/
theorem card_bad_le {α β : Type*} {K : ℕ} (E : Fin K → Set α) (g : α → ℝ)
    (φ : α → β) (P : Set α) (hEP : ∀ k, E k ⊆ P)
    (hord : ∀ k l : Fin K, k < l → ∀ x ∈ E k, ∀ y ∈ E l, g x < g y)
    (hconv : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, φ x = φ y → g x ≤ g z → g z ≤ g y → φ z = φ x)
    (Z : Finset β) (hZ : ∀ x ∈ P, φ x ∈ Z) :
    (univ.filter fun k => ∃ x ∈ E k, ∃ y ∈ E k, φ x ≠ φ y).card ≤ Z.card := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : (univ.filter fun k => ∃ x ∈ E k, ∃ y ∈ E k, φ x ≠ φ y) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨x, -⟩; exact hα.elim x
    rw [this]; exact Nat.zero_le _
  have hex : ∀ k : Fin K, ∃ x : α, (∃ x ∈ E k, ∃ y ∈ E k, φ x ≠ φ y) →
      x ∈ E k ∧ ∃ y ∈ E k, φ x ≠ φ y ∧ g x < g y := by
    intro k
    by_cases hb : ∃ x ∈ E k, ∃ y ∈ E k, φ x ≠ φ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hb
      rcases lt_trichotomy (g x) (g y) with h | h | h
      · exact ⟨x, fun _ => ⟨hx, y, hy, hxy, h⟩⟩
      · exact absurd (hconv x (hEP k hx) x (hEP k hx) y (hEP k hy) rfl h.le h.ge).symm hxy
      · exact ⟨y, fun _ => ⟨hy, x, hx, Ne.symm hxy, h⟩⟩
    · exact ⟨Classical.arbitrary α, fun h => absurd h hb⟩
  choose x hx using hex
  refine card_le_card_of_injOn (fun k => φ (x k)) (fun k hk => ?_) ?_
  · rw [coe_filter] at hk
    exact hZ _ (hEP k (hx k hk.2).1)
  · have key : ∀ k l : Fin K, k < l → (∃ x ∈ E k, ∃ y ∈ E k, φ x ≠ φ y) →
        (∃ x ∈ E l, ∃ y ∈ E l, φ x ≠ φ y) → φ (x k) ≠ φ (x l) := by
      intro k l hkl hk hl heq
      obtain ⟨hxk, y, hy, hne, hgy⟩ := hx k hk
      have hxl := (hx l hl).1
      have h2 : g y < g (x l) := hord k l hkl y hy (x l) hxl
      exact hne (hconv (x k) (hEP k hxk) (x l) (hEP l hxl) y (hEP k hy) heq hgy.le h2.le).symm
    intro k hk l hl heq
    rw [coe_filter] at hk hl
    rcases lt_trichotomy k l with h | h | h
    · exact absurd heq (key k l h hk.2 hl.2)
    · exact h
    · exact absurd heq.symm (key l k h hl.2 hk.2)

end Paper3.SqrtUpper.F
