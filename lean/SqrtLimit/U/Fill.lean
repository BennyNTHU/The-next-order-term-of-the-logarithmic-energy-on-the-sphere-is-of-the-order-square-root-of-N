import SqrtLimit.U.Defs
import SqrtUpper.NodeF

/-!
# Node U, sub-prop (F): the filling lemma with the bound `C Σ n_i`

Copy of the proof of `Paper3.SqrtUpper.nodeF` (`SqrtUpper/NodeF.lean`, see its header for the idea); only the last
estimate differs: the weights `(i + 1)` of `NodeF` are not used there, and here they are not introduced.
-/

noncomputable section
open MeasureTheory Set Metric Real Finset

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.F

private theorem cellArea_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cellArea N := by
  unfold cellArea
  have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have := pi_pos
  positivity

private theorem rhoN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < rhoN N := by
  unfold rhoN rhoOf
  have := cellArea_pos hN
  positivity

open Classical in
/-- **(F) Sharp filling.** -/
theorem fillSharp : FillSharp := by
  intro c₀ hc₀
  set Q : ℝ := ((2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1 : ℕ) : ℝ) ^ 3 with hQ
  set Ca : ℝ := 8 * π * c₀ ^ 2 / √3 with hCa
  have hQ0 : 0 ≤ Q := by positivity
  have hCa0 : 0 ≤ Ca := by have := pi_pos; positivity
  refine ⟨Ca + Q, by positivity, ?_⟩
  intro N hN P hP K hPK I hI n hcov
  set ρ := rhoN N with hρdef
  set A := cellArea N with hAdef
  have hρ : 0 < ρ := rhoN_pos hN
  have hA : 0 < A := cellArea_pos hN
  -- the covering numbers are nonnegative
  have hn0 : ∀ j ≤ I, 0 ≤ n j := by
    intro j hj
    obtain ⟨kc, -, -, -, hkn⟩ := hcov j hj
    exact (Nat.cast_nonneg kc).trans hkn
  -- `K ≤ Ca n₀`
  have hK : (K : ℝ) ≤ Ca * n 0 := by
    obtain ⟨kc, S, hPS, hSd, hkn⟩ := hcov 0 (Nat.zero_le _)
    have h1 : (K : ℝ) * A ≤ kc * (4 * π * (c₀ * 2 ^ 0 * ρ) ^ 2) := by
      rw [← hPK]
      calc σ.real P ≤ σ.real (⋃ m, S m) := measureReal_mono hPS
        _ ≤ ∑ m, σ.real (S m) := measureReal_iUnion_fintype_le S
        _ ≤ ∑ _m : Fin kc, 4 * π * (c₀ * 2 ^ 0 * ρ) ^ 2 :=
          sum_le_sum fun m _ => measureReal_le_of_diam_le (S m) (by positivity) (hSd m)
        _ = kc * (4 * π * (c₀ * 2 ^ 0 * ρ) ^ 2) := by simp
    have h2 : (kc : ℝ) * (4 * π * (c₀ * 2 ^ 0 * ρ) ^ 2) = kc * Ca * A := by
      rw [pow_zero, mul_one, mul_pow, rhoN_sq N hN, hCa]
      field_simp
      ring
    rw [h2] at h1
    have h3 : (K : ℝ) ≤ kc * Ca := le_of_mul_le_mul_right (by linarith) hA
    calc (K : ℝ) ≤ kc * Ca := h3
      _ ≤ n 0 * Ca := mul_le_mul_of_nonneg_right hkn hCa0
      _ = Ca * n 0 := mul_comm _ _
  -- the cut along the sweep
  obtain ⟨E, hE, hdisj, hord⟩ := exists_ordered_cut σ hP (measurable_sweep ρ I)
    (measure_sweep_eq ρ I) (a := -2)
    (b := 3 * ((2 * bnd ρ + 1 : ℤ) : ℝ) ^ (3 * (I + 1)) + 1)
    (by have := sweep_bounds hρ I pole; linarith) (fun x _ => sweep_bounds hρ I x) hA hPK
  refine ⟨E, hE, fun k l hkl => by rw [(hdisj k l hkl).inter_eq, measure_empty],
    hK.trans ?_, ?_⟩
  · have := mul_nonneg hQ0 (hn0 0 (Nat.zero_le _))
    rw [add_mul]; linarith
  -- the cost of one piece
  have hdpos : ∀ k, 0 < diam (E k) := by
    intro k
    rcases (diam_nonneg (s := E k)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hne : (E k).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have := (hE k).2.2
        rw [hemp, measureReal_empty] at this
        linarith
      obtain ⟨x, hx⟩ := hne
      have hsub : E k ⊆ {x} := fun y hy =>
        dist_le_zero.mp ((dist_le_diam_of_mem (isBounded_point _) hy hx).trans h.ge)
      have h0 : σ.real (E k) = 0 := by
        rw [measureReal_def, measure_mono_null hsub (F.measure_singleton x), ENNReal.toReal_zero]
      linarith [(hE k).2.2]
  have hcost : ∀ k, log (diam (E k)) - log ρ ≤ (((range (I + 1)).filter fun j =>
      ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card : ℝ) + 1 := by
    intro k
    set b := ((range (I + 1)).filter fun j => ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card
    have h1 := diam_le_pow_bad hρ hI (E k)
    have h2 : log (diam (E k)) ≤ log (2 ^ (b + 1) * ρ) := log_le_log (hdpos k) h1
    rw [log_mul (by positivity) hρ.ne', log_pow] at h2
    have hl2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have : ((b + 1 : ℕ) : ℝ) * log 2 ≤ (b + 1 : ℕ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hl2
    push_cast at this h2
    linarith
  -- the pieces split by one grid
  have hbad : ∀ j ∈ range (I + 1), (((univ : Finset (Fin K)).filter fun k =>
      ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card : ℝ) ≤ Q * n j := by
    intro j hj
    have hjI : j ≤ I := by rw [Finset.mem_range] at hj; omega
    obtain ⟨Z, hZ, hZc⟩ := exists_cubes_of_coveredBy hρ (hcov j hjI)
    have := card_bad_le E (sweep ρ I) (cube ρ j) P (fun k => (hE k).2.1) hord
      (fun x _ y _ z _ hxy hxz hzy => cube_eq_of_sweep_between hρ hjI hxy hxz hzy) Z hZ
    exact (Nat.cast_le.mpr this).trans hZc
  -- exchange of the sums
  have hswap : ∑ k : Fin K, ((range (I + 1)).filter fun j =>
        ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card =
      ∑ j ∈ range (I + 1), ((univ : Finset (Fin K)).filter fun k =>
        ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have hsum1 : ∑ k, (log (diam (E k)) - log ρ) ≤ ∑ j ∈ range (I + 1), Q * n j + K := by
    calc ∑ k, (log (diam (E k)) - log ρ)
        ≤ ∑ k : Fin K, ((((range (I + 1)).filter fun j =>
          ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card : ℝ) + 1) :=
          sum_le_sum fun k _ => hcost k
      _ = ∑ j ∈ range (I + 1), (((univ : Finset (Fin K)).filter fun k =>
          ∃ x ∈ E k, ∃ y ∈ E k, cube ρ j x ≠ cube ρ j y).card : ℝ) + K := by
          rw [sum_add_distrib, ← Nat.cast_sum, hswap, Nat.cast_sum]
          simp
      _ ≤ ∑ j ∈ range (I + 1), Q * n j + K := by
          gcongr with j hj
          exact hbad j hj
  have hS0 : n 0 ≤ ∑ i ∈ range (I + 1), n i :=
    single_le_sum (f := n) (fun i hi => hn0 i (by rw [Finset.mem_range] at hi; omega))
      (Finset.mem_range.mpr (Nat.succ_pos I))
  calc ∑ k, (log (diam (E k)) - log ρ) ≤ ∑ j ∈ range (I + 1), Q * n j + K := hsum1
    _ ≤ Q * ∑ i ∈ range (I + 1), n i + Ca * ∑ i ∈ range (I + 1), n i := by
      rw [← mul_sum]
      gcongr
      exact hK.trans (mul_le_mul_of_nonneg_left hS0 hCa0)
    _ = (Ca + Q) * ∑ i ∈ range (I + 1), n i := by ring

end Paper3.SqrtLimit.U
