import SqrtLimit.U.Glue.Build
import SqrtUpper.Assembly

/-!
# `GlueProp`, part 10: choice of the rotations and of the constants

`exists_rot`: for every region a rotation such that all adjacent arcs run in the rotated pure parts, up to length `λ/2`.
`exists_kappa`, `exists_small`: all smallness conditions on `ρ_N`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoOf rhoN cellArea)
open Paper3.SqrtUpper.P1 (Frame)

theorem pos_lb {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j, 0 < f j) : ∃ e : ℝ, 0 < e ∧ ∀ j, e ≤ f j := by
  have h0 : 0 ≤ ∑ j, (f j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hf j)).le
  refine ⟨(1 + ∑ j, (f j)⁻¹)⁻¹, by positivity, fun j => ?_⟩
  rw [inv_le_comm₀ (by positivity) (hf j)]
  have := Finset.single_le_sum (f := fun j => (f j)⁻¹) (fun j _ => (inv_pos.mpr (hf j)).le) (Finset.mem_univ j)
  linarith

theorem ub {n : ℕ} (f : Fin n → ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ j, f j ≤ K :=
  ⟨∑ j, |f j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩

theorem tendsto_rho : Tendsto rhoN atTop (𝓝 0) := by
  have h1 : Continuous rhoOf := by unfold rhoOf; fun_prop
  have h2 := (h1.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (4 * π))
  rwa [show rhoOf 0 = 0 by simp [rhoOf]] at h2

theorem tendsto_rhoLg : Tendsto (fun N => rhoN N * Lg (rhoN N)) atTop (𝓝 0) := by
  have h : Continuous fun x : ℝ => x - x * log x := continuous_id.sub Real.continuous_mul_log
  have h2 := (h.tendsto 0).comp tendsto_rho
  simp only [zero_mul, sub_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply, Lg, one_div, log_inv]; ring

variable {sk : Skeleton}

/-- The size of the errors of the patch. -/
theorem exists_kappa {q η₀ lam δ κ X nB nR : ℝ} (hq0 : 0 < q) (hη₀ : 0 < η₀) (hl : 0 < lam) (hδ0 : 0 < δ) (hκ : 0 < κ)
    (hX0 : 0 ≤ X) (hnB : 0 ≤ nB) (hnR : 0 ≤ nR) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ q / 100 ∧ κ' ≤ η₀ ∧ nR * κ' ≤ κ / 5 ∧
      2 * nB * κ' ≤ lam / 2 * δ ^ 2 ∧ 2 * nB * κ' * X ≤ κ / 10 := by
  refine ⟨min (min (q / 100) η₀) (min (κ / (5 * (nR + 1)))
    (min (lam * δ ^ 2 / (4 * (nB + 1))) (κ / (20 * (nB + 1) * (X + 1))))), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hnR).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 < lam * δ ^ 2 := by positivity
    linarith
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)) hX0).trans ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : nB * X ≤ (nB + 1) * (X + 1) := by nlinarith
    nlinarith

/-- The four conditions on `ρ_N`. -/
theorem exists_small {η₀ w₀ wm X κ : ℝ} (hη₀ : 0 < η₀) (hw₀ : 0 < w₀) (hwm : 0 ≤ wm) (hX : 0 ≤ X) (hκ : 0 < κ)
    (N₁ : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N₁ ≤ N ∧ 2 ≤ N ∧ rhoN N < η₀ ∧ rhoN N ≤ 1 / 40 ∧
      wm * rhoN N + 4 * rhoN N < w₀ ∧ wm * rhoN N + 4 * rhoN N ≤ 1 / 8 ∧
      X * (rhoN N * Lg (rhoN N)) ≤ κ / 10 := by
  have ev : ∀ᶠ N : ℕ in atTop, rhoN N < min η₀ (min (1 / 40) (min (w₀ / (wm + 5)) (1 / (8 * (wm + 4))))) :=
    tendsto_rho.eventually (gt_mem_nhds (by positivity))
  have ev2 : ∀ᶠ N : ℕ in atTop, rhoN N * Lg (rhoN N) < κ / (10 * (X + 1)) :=
    tendsto_rhoLg.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (ev.and (ev2.and ((eventually_ge_atTop N₁).and (eventually_ge_atTop 2))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hN₀ N hN
  have r3 : rhoN N < w₀ / (wm + 5) :=
    lt_of_lt_of_le e1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r4 : rhoN N < 1 / (8 * (wm + 4)) :=
    lt_of_lt_of_le e1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ : 0 < rhoN N := SqrtUpper.rhoN_pos e4
  rw [lt_div_iff₀ (by positivity)] at r3 r4 e2
  have hLg : 0 ≤ rhoN N * Lg (rhoN N) := by
    have r2 : rhoN N ≤ 1 / 40 := (lt_of_lt_of_le e1 ((min_le_right _ _).trans (min_le_left _ _))).le
    exact mul_nonneg hρ.le (by linarith [Lg_ge hρ (by linarith)])
  exact ⟨e3, e4, lt_of_lt_of_le e1 (min_le_left _ _),
    (lt_of_lt_of_le e1 ((min_le_right _ _).trans (min_le_left _ _))).le, by linarith, by linarith, by linarith⟩

/-- Block arcs force `J` to be large. -/
theorem J_large {J : ℕ} {m₁ C : ℝ} (hC : 0 ≤ C) (hsk : sk.Good J m₁ (10000 + 200 * C)) (h : 0 < sk.nB) :
    3 / 2 * (1 / 2 : ℝ) ^ J ≤ 1 / 50 := by
  have h1 := hsk.m_ge ⟨0, h⟩
  have h2 := (sk.blk ⟨0, h⟩).m_le
  have h3 : (1 / 4 : ℝ) ^ J = ((1 / 2 : ℝ) ^ J) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h0 : 0 ≤ C * (1 / 4 : ℝ) ^ J := by positivity
  have h4 : ((1 / 2 : ℝ) ^ J) ^ 2 ≤ (1 / 100) ^ 2 := by rw [← h3]; linarith
  have h5 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp h4
  linarith

/-- One rotation for one region. -/
theorem exists_rot {J : ℕ} {m₁ Λ : ℝ} (hsk : sk.Good J m₁ Λ) (hJ : 0 < sk.nB → 3 / 2 * (1 / 2 : ℝ) ^ J ≤ 1 / 50)
    (H₀ : Frame) {B : Set Point} (hB : MeasurableSet B) {δ lam κ' : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 50)
    (hσ : σ.real B ≤ κ') (hlam : 2 * sk.nB * κ' ≤ lam * δ ^ 2) (i : Fin sk.nR) :
    ∃ H₀' : Frame, ‖H₀'.u - H₀.u‖ ≤ 4 * δ ∧ ‖H₀'.v - H₀.v‖ ≤ 4 * δ ∧ ‖H₀'.w - H₀.w‖ ≤ 4 * δ ∧
      ∀ j, (sk.l j = i ∨ sk.r j = i) →
        volume {t ∈ Icc (sk.a j) (sk.b j) | (rotTo H₀' (sk.H i)).pt.symm (arcP (sk.F j) t) ∈ B} ≤
          ENNReal.ofReal lam := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := exists_good (sk.H i) H₀ hδ0 hδ hB (ι := Fin sk.nB) (fun j => arcP (sk.F j))
    (fun j => continuous_arcP _) (fun j => if sk.l j = i ∨ sk.r j = i then Icc (sk.a j) (sk.b j) else ∅)
    (fun j => by split_ifs <;> simp) (fun j => by
      split_ifs
      · exact Icc_subset_Icc (hsk.ab j).1 (hsk.ab j).2.2
      · exact empty_subset _)
    (fun j t ht => by
      split_ifs at ht with hj
      · have h1 := arc_near hsk j ht.1 ht.2
        have h2 := hJ j.pos
        rcases hj with rfl | rfl
        · exact h1.1.trans h2
        · exact h1.2.trans h2
      · exact absurd ht (notMem_empty _)) (lam := lam) (by
        rw [Fintype.card_fin]
        have h0 : 0 ≤ σ.real B := measureReal_nonneg
        have : (sk.nB : ℝ) * σ.real B ≤ sk.nB * κ' := by gcongr
        have : 0 ≤ (sk.nB : ℝ) * κ' := mul_nonneg (Nat.cast_nonneg _) (h0.trans hσ)
        linarith)
  obtain ⟨n1, n2, n3⟩ := pertF_near H₀ ha hb
  refine ⟨pertF H₀ a b, n1, n2, n3, fun j hj => ?_⟩
  have := h j
  rw [if_pos hj] at this
  exact this

end Paper3.SqrtLimit.U.GlueAux
