import Mathlib
import SphericalAreaAtlas

/-!
# Node G, part 1: wedges in the stereographic plane

For the conformal area density `ρ(z) = (2/(1+|z|²))²` on `ℂ` (Chandler's `chartAreaDensity`), the
wedge `K(a, b) = {z : 0 < ⟪a, z⟫ ∧ 0 < ⟪b, z⟫}` (`a, b ≠ 0`) has `∫_K ρ = 2(π − ∠(a, b))`.
Proof: polar coordinates (`Complex.integral_comp_polarCoord_symm`), the radial factor is `2`
because `∫ρ = 4π`, and after a rotation `a = 1` the angular set is an interval of length `π − |arg b|`.
-/

noncomputable section

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (chartAreaDensity chart_total_area)

/-- The unit complex number `cos θ + i sin θ`. -/
def ei (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

lemma continuous_ei : Continuous ei := by unfold ei; fun_prop

/-- The radial factor `∫_0^∞ r ρ(r) dr`. -/
def radF : ℝ := ∫ r in Ioi (0 : ℝ), r * (2 / (1 + r ^ 2)) ^ 2

lemma chartAreaDensity_eq (z : ℂ) : chartAreaDensity z = (2 / (1 + ‖z‖ ^ 2)) ^ 2 := rfl

/-- **Polar coordinates for cones.** -/
lemma integral_cone {K : Set ℂ} (hK : MeasurableSet K)
    (hcone : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ((r : ℂ) * ei θ ∈ K ↔ ei θ ∈ K)) :
    ∫ z, chartAreaDensity z * K.indicator 1 z =
      radF * volume.real ({θ | ei θ ∈ K} ∩ Ioo (-π) π) := by
  have hΘ : MeasurableSet {θ : ℝ | ei θ ∈ K} := hK.preimage continuous_ei.measurable
  rw [← Complex.integral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • (chartAreaDensity (Complex.polarCoord.symm p) *
        K.indicator 1 (Complex.polarCoord.symm p)) =
      (p.1 * (2 / (1 + p.1 ^ 2)) ^ 2) * ({θ | ei θ ∈ K}.indicator 1 p.2 : ℝ) := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    have hs : Complex.polarCoord.symm p = (p.1 : ℂ) * ei p.2 := by
      rw [Complex.polarCoord_symm_apply]; rfl
    rw [hs, chartAreaDensity_eq, smul_eq_mul]
    have hn : ‖(p.1 : ℂ) * ei p.2‖ = p.1 := by
      rw [← hs, Complex.norm_polarCoord_symm, abs_of_pos hp1]
    rw [hn]
    by_cases h : ei p.2 ∈ K
    · rw [indicator_of_mem ((hcone _ hp1 _).mpr h), indicator_of_mem (show p.2 ∈ {θ | ei θ ∈ K} from h)]
      simp
    · rw [indicator_of_notMem (fun h' => h ((hcone _ hp1 _).mp h')),
        indicator_of_notMem (show p.2 ∉ {θ | ei θ ∈ K} from h)]
      simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    polarCoord_target, Measure.volume_eq_prod]
  refine (setIntegral_prod_mul (μ := volume) (ν := volume) (fun r : ℝ => r * (2 / (1 + r ^ 2)) ^ 2)
    (fun θ => {θ | ei θ ∈ K}.indicator (1 : ℝ → ℝ) θ) (Ioi 0) (Ioo (-π) π)).trans ?_
  congr 1
  rw [integral_indicator_one hΘ, measureReal_restrict_apply hΘ]

lemma radF_eq : radF = 2 := by
  have h := integral_cone (K := univ) MeasurableSet.univ (fun _ _ _ => by simp)
  simp only [indicator_univ, Pi.one_apply, mul_one, mem_univ, setOf_true, univ_inter] at h
  rw [chart_total_area, volume_real_Ioo_of_le (by linarith [pi_pos])] at h
  have := pi_pos
  nlinarith

/-- The wedge `{z : 0 < ⟪a, z⟫, 0 < ⟪b, z⟫}`. -/
def wedge (a b : ℂ) : Set ℂ := {z | 0 < ⟪a, z⟫ ∧ 0 < ⟪b, z⟫}

lemma inner_eq_re (w z : ℂ) : ⟪w, z⟫ = w.re * z.re + w.im * z.im := by
  simp [Complex.inner]; ring

lemma measurableSet_wedge (a b : ℂ) : MeasurableSet (wedge a b) := by
  have h1 : IsOpen {z : ℂ | 0 < ⟪a, z⟫} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {z : ℂ | 0 < ⟪b, z⟫} := isOpen_lt continuous_const (by fun_prop)
  exact (h1.inter h2).measurableSet

lemma inner_ei (w : ℂ) (θ : ℝ) : ⟪w, ei θ⟫ = w.re * Real.cos θ + w.im * Real.sin θ := by
  simp only [inner_eq_re, ei, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

lemma inner_ofReal_mul (w z : ℂ) (r : ℝ) : ⟪w, (r : ℂ) * z⟫ = r * ⟪w, z⟫ := by
  simp only [inner_eq_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- `cos u > 0` on `(−3π/2, 3π/2)` exactly on `(−π/2, π/2)`. -/
lemma cos_pos_iff {u : ℝ} (h1 : -(π + π / 2) < u) (h2 : u < π + π / 2) :
    0 < Real.cos u ↔ -(π / 2) < u ∧ u < π / 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hc
      have := cos_nonpos_of_pi_div_two_le_of_le (x := -u) (by linarith) (by linarith)
      rw [Real.cos_neg] at this; linarith
    · by_contra hc
      have := cos_nonpos_of_pi_div_two_le_of_le (x := u) (by linarith) (by linarith)
      linarith
  · intro h; exact cos_pos_of_mem_Ioo ⟨h.1, h.2⟩

/-- The wedge with `a = 1`. -/
lemma wedge_one {w : ℂ} (hw : w ≠ 0) :
    ∫ z, chartAreaDensity z * (wedge 1 w).indicator 1 z =
      2 * (π - InnerProductGeometry.angle (1 : ℂ) w) := by
  have hcone : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ((r : ℂ) * ei θ ∈ wedge 1 w ↔ ei θ ∈ wedge 1 w) := by
    intro r hr θ
    simp only [wedge, mem_setOf_eq, inner_ofReal_mul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hr.le, pos_of_mul_pos_right h2 hr.le⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hr h1, mul_pos hr h2⟩
  rw [integral_cone (measurableSet_wedge 1 w) hcone, radF_eq]
  set δ := Complex.arg w with hδ
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hre : w.re = ‖w‖ * Real.cos δ := by rw [hδ, Complex.cos_arg hw]; field_simp
  have him : w.im = ‖w‖ * Real.sin δ := by rw [hδ, Complex.sin_arg]; field_simp
  have hδ1 : -π < δ := Complex.neg_pi_lt_arg w
  have hδ2 : δ ≤ π := Complex.arg_le_pi w
  -- the angular set
  have hset : {θ | ei θ ∈ wedge 1 w} ∩ Ioo (-π) π =
      Ioo (max (-(π / 2)) (δ - π / 2)) (min (π / 2) (δ + π / 2)) := by
    ext θ
    simp only [wedge, mem_inter_iff, mem_setOf_eq, mem_Ioo, inner_ei, Complex.one_re,
      Complex.one_im, max_lt_iff, lt_min_iff]
    have e : w.re * Real.cos θ + w.im * Real.sin θ = ‖w‖ * Real.cos (θ - δ) := by
      rw [hre, him, Real.cos_sub]; ring
    rw [e, one_mul, zero_mul, add_zero, mul_pos_iff_of_pos_left hnw]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have k1 := (cos_pos_iff (by linarith) (by linarith)).mp h1
      have k2 := (cos_pos_iff (u := θ - δ) (by linarith) (by linarith)).mp h2
      exact ⟨⟨k1.1, by linarith⟩, k1.2, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨cos_pos_of_mem_Ioo ⟨h1, h3⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩,
        by linarith, by linarith⟩
  have hang : InnerProductGeometry.angle (1 : ℂ) w = |δ| := by
    unfold InnerProductGeometry.angle
    rw [inner_eq_re, norm_one, one_mul, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero,
      ← Complex.cos_arg hw, ← hδ, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _)
      (abs_le.mpr ⟨by linarith, hδ2⟩)]
  rw [hset, hang]
  rcases le_total 0 δ with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith), min_eq_left (by linarith),
      volume_real_Ioo_of_le (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith), min_eq_right (by linarith),
      volume_real_Ioo_of_le (by linarith)]
    ring

/-- **Wedges.** `∫_{K(a,b)} ρ = 2(π − ∠(a, b))` for `a, b ≠ 0`. -/
lemma wedge_integral {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ z, chartAreaDensity z * (wedge a b).indicator 1 z =
      2 * (π - InnerProductGeometry.angle a b) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u : Circle := { val := (starRingEnd ℂ a) / ‖a‖, property := mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hna,
      div_self hna.ne']) } with hu
  set R := rotation u with hR
  have hRa : R a = ((‖a‖ : ℝ) : ℂ) := by
    rw [hR, rotation_apply, hu]
    change (starRingEnd ℂ) a / ‖a‖ * a = _
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
    field_simp
    push_cast; ring
  have hinner : ∀ x y : ℂ, ⟪R x, R y⟫ = ⟪x, y⟫ := fun x y => R.inner_map_map x y
  have hρ : ∀ z, chartAreaDensity (R z) = chartAreaDensity z := fun z => by
    rw [chartAreaDensity_eq, chartAreaDensity_eq, R.norm_map]
  -- change of variables
  have hcv : ∫ z, chartAreaDensity z * (wedge a b).indicator 1 z =
      ∫ z, chartAreaDensity z * (wedge (R a) (R b)).indicator 1 z := by
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun z => chartAreaDensity z * (wedge (R a) (R b)).indicator 1 z)]
    congr 1; ext z
    rw [hρ]
    congr 1
    simp only [indicator, wedge, mem_setOf_eq, hinner, Pi.one_apply]
  have hw1 : wedge (R a) (R b) = wedge 1 (R b) := by
    ext z
    simp only [wedge, mem_setOf_eq, hRa]
    have : ⟪((‖a‖ : ℝ) : ℂ), z⟫ = ‖a‖ * ⟪(1 : ℂ), z⟫ := by
      simp only [inner_eq_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    rw [this, mul_pos_iff_of_pos_left hna]
  have hRb : R b ≠ 0 := by rw [ne_eq, R.map_eq_zero_iff]; exact hb
  rw [hcv, hw1, wedge_one hRb]
  congr 2
  have h1 : InnerProductGeometry.angle (R a) (R b) = InnerProductGeometry.angle a b :=
    R.toLinearIsometry.angle_map a b
  rw [← h1, hRa]
  have : ((‖a‖ : ℝ) : ℂ) = (‖a‖ : ℝ) • (1 : ℂ) := by simp
  rw [this, InnerProductGeometry.angle_smul_left_of_pos _ _ hna]

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
