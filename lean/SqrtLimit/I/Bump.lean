import Mathlib

/-!
# Node I, part 1: the rescaled bump `ζ_{s,z}`

Copied from `SqrtLower/X/Bump.lean` with `ℂ` instead of `ℝ³`. One fixed smooth bump `φ` on `ℂ` with `φ = 1` on `|y| ≤ 7/2`
and `φ = 0` near `|y| ≥ 4` (radii `7/2`, `15/4`), rescaled: `ζ_{s,z}(y) = φ((y − z)/s)`.
-/

noncomputable section

open Metric Set Function

namespace Paper3.SqrtLimit.I


/-- The fixed bump: `1` on the closed ball of radius `7/2`, support the open ball of radius `15/4`. -/
def bumpData : ContDiffBump (0 : ℂ) := ⟨7 / 2, 15 / 4, by norm_num, by norm_num⟩

/-- The base bump `φ`. -/
def phi : ℂ → ℝ := ⇑bumpData

/-- The rescaled bump `ζ_{s,z}(y) = φ(s⁻¹ (y − z))`. -/
def zeta (s : ℝ) (z : ℂ) (y : ℂ) : ℝ := phi (s⁻¹ • (y - z))

lemma phi_contDiff : ContDiff ℝ 2 phi := bumpData.contDiff

lemma zeta_contDiff (s : ℝ) (z : ℂ) : ContDiff ℝ 2 (zeta s z) :=
  phi_contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

lemma zeta_nonneg (s : ℝ) (z y : ℂ) : 0 ≤ zeta s z y := bumpData.nonneg

lemma zeta_le_one (s : ℝ) (z y : ℂ) : zeta s z y ≤ 1 := bumpData.le_one

lemma norm_smul_sub {s : ℝ} (hs : 0 < s) (y z : ℂ) : ‖s⁻¹ • (y - z)‖ = ‖y - z‖ / s := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div]

/-- `ζ_{s,z} = 1` on the closed ball of radius `7s/2`. -/
lemma zeta_eq_one {s : ℝ} (hs : 0 < s) {z y : ℂ} (h : ‖y - z‖ ≤ 7 / 2 * s) : zeta s z y = 1 := by
  apply bumpData.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul_sub hs, div_le_iff₀ hs]
  exact h

/-- `ζ_{s,z} = 1` near `x` if `|x − z| < 7s/2`. -/
lemma zeta_eventually_one {s : ℝ} (hs : 0 < s) {z x : ℂ} (h : ‖x - z‖ < 7 / 2 * s) :
    ∀ᶠ y in nhds x, zeta s z y = 1 := by
  have : IsOpen {y : ℂ | ‖y - z‖ < 7 / 2 * s} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [this.mem_nhds h] with y hy
  exact zeta_eq_one hs (le_of_lt hy)

/-- `ζ_{s,z} = 0` near `x` if `|x − z| ≥ 4s`. -/
lemma zeta_eventually_zero {s : ℝ} (hs : 0 < s) {z x : ℂ} (h : 4 * s ≤ ‖x - z‖) :
    ∀ᶠ y in nhds x, zeta s z y = 0 := by
  have : IsOpen {y : ℂ | 15 / 4 * s < ‖y - z‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [this.mem_nhds (by simp only [mem_setOf_eq]; linarith)] with y hy
  apply bumpData.zero_of_le_dist
  rw [dist_zero_right, norm_smul_sub hs, le_div_iff₀ hs]
  exact le_of_lt (by simpa [bumpData] using hy)

lemma zeta_eq_zero {s : ℝ} (hs : 0 < s) {z x : ℂ} (h : 4 * s ≤ ‖x - z‖) : zeta s z x = 0 :=
  (zeta_eventually_zero hs h).self_of_nhds

/-- Bound of the iterated derivatives of the base bump. -/
lemma exists_bound_phi (n : ℕ) : ∃ C, ∀ y, ‖iteratedFDeriv ℝ n phi y‖ ≤ C := by
  have hc : ContDiff ℝ n phi := bumpData.contDiff
  exact (hc.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (bumpData.hasCompactSupport.iteratedFDeriv n)

/-- Rescaling: `|Dⁿζ_{s,z}(y)| ≤ s⁻ⁿ |Dⁿφ(s⁻¹(y − z))|`. -/
lemma norm_iteratedFDeriv_zeta_le {s : ℝ} (hs : 0 < s) (z y : ℂ) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (zeta s z) y‖ ≤
      ‖iteratedFDeriv ℝ n phi (s⁻¹ • (y - z))‖ * s⁻¹ ^ n := by
  set A : ℂ →L[ℝ] ℂ := s⁻¹ • ContinuousLinearMap.id ℝ ℂ with hA
  have hz : zeta s z = fun y => (phi ∘ A) (y - z) := by
    funext y; simp [zeta, hA]
  rw [hz, iteratedFDeriv_comp_sub' n z]
  simp only
  rw [A.iteratedFDeriv_comp_right phi_contDiff (y - z) (by exact_mod_cast hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hAn : ‖A‖ ≤ s⁻¹ := by
    rw [hA]
    refine (norm_smul_le s⁻¹ (ContinuousLinearMap.id ℝ ℂ)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hAx : A (y - z) = s⁻¹ • (y - z) := by simp [hA]
  rw [hAx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr

/-- **The bump bound.** One constant `B ≥ 1` with `|Dⁿζ_{s,z}| ≤ B s⁻ⁿ` for `n ≤ 2`. -/
lemma exists_bump_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ (s : ℝ), 0 < s → ∀ (z y : ℂ) (n : ℕ), n ≤ 2 →
    ‖iteratedFDeriv ℝ n (zeta s z) y‖ ≤ B * s⁻¹ ^ n := by
  obtain ⟨C0, h0⟩ := exists_bound_phi 0
  obtain ⟨C1, h1⟩ := exists_bound_phi 1
  obtain ⟨C2, h2⟩ := exists_bound_phi 2
  refine ⟨max 1 (max C0 (max C1 C2)), le_max_left _ _, fun s hs z y n hn => ?_⟩
  refine (norm_iteratedFDeriv_zeta_le hs z y hn).trans ?_
  gcongr
  interval_cases n
  · exact (h0 _).trans (by simp)
  · exact (h1 _).trans (by simp)
  · exact (h2 _).trans (by simp)

end Paper3.SqrtLimit.I
