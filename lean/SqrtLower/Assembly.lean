import SqrtLower.TheoremL
import LowerBound.S3MainK40
import PerBoxGainProof.Final
import Proof.Bridge

/-!
# Paper 3, lower bound: assembly

`Paper3.lowerTarget_of_nodes : NodeG → NodeD → NodeS → NodeQ → NodeX → NodeR → NodeK → LowerTarget`.

* For `N ≥ 2²¹` a minimiser is a hull configuration (`hull_of_minimizer`: covering radius
  `2ρ_N < 1` by `cov_explicit`, then `pos_of_cover`).
* Paper 2's energy bound with `K = 40` (`energyBound_K40 perBoxGain_40`) and `S̃ ≤ 2(S̃_s + η²N_diag)`
  give `S̃ ≤ 160 D_N + 19802` for a minimiser (`stilde_le_D`).
* Theorem L gives `S̃ ≥ c/ρ₀ − C` once `ρ₀ ≤ ρ₁`, and `1/ρ₀ ≥ √N/4`.
* For `2 ≤ N < N₀`, `D_N ≥ −2N` (`Vstar_sub_AN_ge`, `|C_BHS| ≤ 2`).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Real

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl

/-- `2ρ_N < 1` for `N ≥ 2²¹` (`ρ_N⁴ = 32 log N / N` and `log N ≤ 2√N`). -/
theorem two_rhoN_lt_one {N : ℕ} (hN : 2 ^ 21 ≤ N) : 2 * RouteA.rhoN N < 1 := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have h4 := RouteASphere.rhoN_pow_four hN2
  have hρ := RouteASphere.rhoN_pos hN2
  have hNr : (2 : ℝ) ^ 21 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set r := √(N : ℝ) with hr
  have hr2 : r ^ 2 = N := Real.sq_sqrt hN0.le
  have hr1 : 1024 < r := by
    rw [hr, Real.lt_sqrt (by norm_num)]; linarith
  have hlog : Real.log N ≤ 2 * r := by
    have h := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hpow : (2 * RouteA.rhoN N) ^ 4 * N = 512 * Real.log N := by
    rw [mul_pow, h4]; field_simp; ring
  have hlt : (2 * RouteA.rhoN N) ^ 4 < 1 := by
    by_contra hc
    push Not at hc
    have : (N : ℝ) ≤ 512 * Real.log N := by nlinarith
    nlinarith
  by_contra hc
  push Not at hc
  have : (1 : ℝ) ≤ (2 * RouteA.rhoN N) ^ 4 := one_le_pow₀ hc
  linarith

/-- `log N > 8/5` for `N ≥ 8`. -/
theorem log_gt {N : ℕ} (hN : 8 ≤ N) : (8 / 5 : ℝ) < Real.log N := by
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h1 : Real.exp (8 / 5) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos 1
  nlinarith

/-- For `N ≥ 2²¹` every minimiser is a hull configuration. -/
theorem hull_of_minimizer {N : ℕ} (hN : 2 ^ 21 ≤ N) (X : Configuration N) (hX : IsMinimizer X) :
    HullConfig (fun i => (X i : Space)) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hN4 : 4 ≤ N := le_trans (by norm_num) hN
  have hrc1 := two_rhoN_lt_one hN
  have hlog := log_gt (le_trans (by norm_num) hN)
  obtain ⟨hadm, hV⟩ := RouteAFinal.adm_min_of_isMinimizer hX
  have hc := cov_explicit (m := 2) (by norm_num) hN2 hrc1.le (by nlinarith) _ hadm hV
  have hpos := RouteAGL.pos_of_cover hadm.1 hc hrc1
  exact ⟨hN4, hadm.1, hadm.2, hpos⟩

/-- For a minimiser, `S̃ ≤ 160 (D_N + 124)` (paper 2's energy bound with `K = 40`). -/
theorem stilde_le_D {N : ℕ} (hN4 : 4 ≤ N) (X : Configuration N) (hX : IsMinimizer X)
    (hZc : HullConfig (fun i => (X i : Space))) :
    Stilde (fun i => (X i : Space)) ≤ 160 * (Smale7.Vstar N - RouteA.AN N + 124) := by
  have h1 := stilde_le_edge hZc
  have h2 := energyBound_K40 QuadGain.perBoxGain_40 N hN4 X hX
  rw [minimumEnergy_sub_baseline] at h2
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have h94 : 94 / (N : ℝ) ≤ 94 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  linarith

/-- `ρ₀ √N ≤ 4`. -/
theorem rho0_mul_sqrt_le {N : ℕ} (hN : 0 < N) : rho0 N * √(N : ℝ) ≤ 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := rho0_sq N
  have ha := a_bounds.2
  have e : (rho0 N * √(N : ℝ)) ^ 2 = 8 * π / √3 := by
    rw [mul_pow, h, Real.sq_sqrt hNr.le]; field_simp
  have h16 : (rho0 N * √(N : ℝ)) ^ 2 ≤ 4 ^ 2 := by rw [e]; linarith
  exact abs_le_of_sq_le_sq' h16 (by norm_num) |>.2

/-- `ρ₀ ≤ ρ₁` once `N ≥ 16/ρ₁²`. -/
theorem rho0_le_of {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {N : ℕ} (hN : 16 / ρ₁ ^ 2 ≤ N) : rho0 N ≤ ρ₁ := by
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have h := rho0_mul_sqrt_le hN0
  have hs : 4 / ρ₁ ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (by positivity) hNr.le, div_pow]
    linarith
  have hρ := rho0_pos hN0
  have : rho0 N * (4 / ρ₁) ≤ 4 := (mul_le_mul_of_nonneg_left hs hρ.le).trans h
  rw [mul_div_assoc', div_le_iff₀ hρ₁] at this
  linarith

end SphericalLogEnergy.Strain.SqrtLower

namespace Paper3

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl

/-- **Lower half of Theorem 1 from the nodes**: `D_N ≥ c√N − C` for all
`N ≥ 2`. -/
theorem lowerTarget_of_nodes (hG : NodeG) (hD : NodeD) (hS : NodeS) (hQ : NodeQ) (hX : NodeX)
    (hR : NodeR) (hK : NodeK) : LowerTarget := by
  obtain ⟨c, C, ρ₁, hc, hC, hρ₁, hL⟩ := theoremL hG hD hS hQ hX hR hK
  set N₀ : ℕ := max (2 ^ 21) ⌈16 / ρ₁ ^ 2⌉₊ with hN₀
  set c' := c / 640 with hc'
  refine ⟨c', C / 160 + 124 + c' * √(N₀ : ℝ) + 2 * N₀, by positivity, by positivity,
    fun N hN2 => ?_⟩
  have hsN : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hN0r : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  by_cases hbig : N₀ ≤ N
  · have h21 : 2 ^ 21 ≤ N := le_trans (le_max_left _ _) hbig
    have hN4 : 4 ≤ N := le_trans (by norm_num) h21
    have hN0 : 0 < N := by omega
    have hρ : rho0 N ≤ ρ₁ := by
      apply rho0_le_of hρ₁
      have h1 : 16 / ρ₁ ^ 2 ≤ (⌈16 / ρ₁ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈16 / ρ₁ ^ 2⌉₊ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hbig
      linarith
    obtain ⟨X, hXm⟩ := exists_minimizer N
    have hZc := hull_of_minimizer h21 X hXm
    have h1 := hL N _ hZc hρ
    have h2 := stilde_le_D hN4 X hXm hZc
    have hρ0 := rho0_pos hN0
    have h3 : c * √(N : ℝ) / 4 ≤ c / rho0 N := by
      rw [div_le_div_iff₀ (by norm_num) hρ0]
      have := rho0_mul_sqrt_le hN0
      nlinarith
    have : 0 ≤ c' * √(N₀ : ℝ) + 2 * N₀ := by positivity
    have e : c' * √(N : ℝ) = c * √(N : ℝ) / 4 / 160 := by rw [hc']; ring
    linarith
  · push Not at hbig
    have hNr : (N : ℝ) ≤ N₀ := by exact_mod_cast hbig.le
    have h1 := RBCov.Vstar_sub_AN_ge (by omega : 1 ≤ N)
    have h2 := abs_CBHS_le
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h3 : -(2 * (N₀ : ℝ)) ≤ Smale7.Vstar N - RouteA.AN N := by nlinarith
    have h4 : c' * √(N : ℝ) ≤ c' * √(N₀ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNr) (by positivity)
    have : 0 ≤ C / 160 + 124 := by positivity
    linarith

end Paper3
