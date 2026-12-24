import SqrtLimit.X.Piece.GnomChart
import SqrtUpper.C.CellBasic

/-!
# X1, part 6: a nearly isometric change of variables

`NI φ D p ε`: `φ` is an isometry up to `ε` at every point of the unit disk at `p`, and `φ w = D w (w − p) + O(ε)|w − p|`.
For a potential `F` with `F + log|·|` bounded and with bounded gradient, the corrected pull-back
`zt = F ∘ φ + χ log(|φ|/|w − p|)` has the exact singular part `−log|w − p|`, and the integrands of the action agree up to
`Cε/|w − p|` (`integrand_close`). The point is that the non-integrable terms `ε/|w − p|²` cancel.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open Paper3.SqrtUpper.C (cut cut' rIn rOut cut_eq_one cut_eq_zero cut_nonneg cut_le_one cut'_eq_zero_of_lt cut_hasDerivAt
  exists_cut'_bound clm_det_complex normSq_complex)

theorem inr_gt : 53 / 100 < SphericalLogEnergy.Sector.inradius ∧ SphericalLogEnergy.Sector.inradius < 54 / 100 := by
  have h : SphericalLogEnergy.Sector.inradius ^ 2 = 3 * SphericalLogEnergy.clipRadius ^ 2 / 4 := by
    rw [SphericalLogEnergy.Sector.inradius, SphericalLogEnergy.Triangular.spacing, div_pow, sq_sqrt (by positivity),
      SphericalLogEnergy.clipRadius_sq, SphericalLogEnergy.radiusSq]; ring
  have hd := Paper3.SqrtUpper.C.inradius_pos
  have h1 := clip_gt
  have h2 := SphericalLogEnergy.Sector.radius_enclosure
  constructor <;> nlinarith [h2.1, h2.2]

theorem rIn_gt : 13 / 100 < rIn := by unfold rIn; linarith [inr_gt.1]
theorem rOut_lt : rOut < 27 / 100 := by unfold rOut; linarith [inr_gt.2]

/-! ## Linear algebra -/

section Lin

variable {D : ℂ →L[ℝ] ℂ} {ε : ℝ}

theorem bil_close {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : ℂ →L[ℝ] E} (hD : ∀ h, |‖D h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2) (a b : ℂ) :
    |⟪D a, D b⟫_ℝ - ⟪a, b⟫_ℝ| ≤ ε * ‖a‖ * ‖b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have pa := norm_pos_iff.mpr ha
  have pb := norm_pos_iff.mpr hb
  -- scale to equal norms
  set s := ‖b‖ • a with hs
  set r := ‖a‖ • b with hr
  have ns : ‖s‖ = ‖a‖ * ‖b‖ := by rw [hs, norm_smul, norm_norm, mul_comm]
  have nr : ‖r‖ = ‖a‖ * ‖b‖ := by rw [hr, norm_smul, norm_norm]
  have h1 := hD (s + r)
  have h2 := hD (s - r)
  have e1 : ‖D (s + r)‖ ^ 2 - ‖D (s - r)‖ ^ 2 = 4 * ⟪D s, D r⟫_ℝ := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have e2 : ‖s + r‖ ^ 2 - ‖s - r‖ ^ 2 = 4 * ⟪s, r⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have e3 : ‖s + r‖ ^ 2 + ‖s - r‖ ^ 2 = 4 * (‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, ns, nr]; ring
  have e4 : ⟪D s, D r⟫_ℝ - ⟪s, r⟫_ℝ = ‖a‖ * ‖b‖ * (⟪D a, D b⟫_ℝ - ⟪a, b⟫_ℝ) := by
    rw [hs, hr, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]; ring
  have h3 : |‖a‖ * ‖b‖ * (⟪D a, D b⟫_ℝ - ⟪a, b⟫_ℝ)| ≤ ‖a‖ * ‖b‖ * (ε * ‖a‖ * ‖b‖) := by
    rw [← e4]
    have e5 : ε * ‖s + r‖ ^ 2 + ε * ‖s - r‖ ^ 2 = 4 * (‖a‖ * ‖b‖ * (ε * ‖a‖ * ‖b‖)) := by rw [← mul_add, e3]; ring
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul, abs_of_pos (by positivity : 0 < ‖a‖ * ‖b‖)] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem norm_D_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) (hD : ∀ h, |‖D h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2) (h : ℂ) :
    ‖D h‖ ≤ (1 + ε) * ‖h‖ ∧ (1 - ε) * ‖h‖ ≤ ‖D h‖ := by
  have h2 := abs_le.mp (hD h)
  have hs := sq_nonneg ‖h‖
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    nlinarith [mul_nonneg h0 hs, mul_nonneg (sq_nonneg ε) hs]
  · refine (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp ?_
    nlinarith [mul_nonneg h0 hs, mul_nonneg (sq_nonneg ε) hs, mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 hs)]

theorem adj_inner (D : ℂ →L[ℝ] ℂ) (R h : ℂ) : ⟪ContinuousLinearMap.adjoint D R, h⟫_ℝ = ⟪R, D h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left D h R

theorem adj_close (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) (hD : ∀ h, |‖D h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2) (R : ℂ) :
    ‖ContinuousLinearMap.adjoint D R‖ ≤ (1 + ε) * ‖R‖ ∧ (1 - ε) * ‖R‖ ≤ ‖ContinuousLinearMap.adjoint D R‖ := by
  set A := ContinuousLinearMap.adjoint D R with hA
  constructor
  · by_cases hz : ‖A‖ = 0
    · rw [hz]; positivity
    have hp : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have e : ‖A‖ * ‖A‖ ≤ ((1 + ε) * ‖R‖) * ‖A‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      conv_lhs => rw [hA]
      rw [adj_inner]
      refine (real_inner_le_norm _ _).trans ?_
      have := (norm_D_le h0 h1 hD A).1
      nlinarith [norm_nonneg R]
    exact le_of_mul_le_mul_right e hp
  · have hinj : Function.Injective (D : ℂ →ₗ[ℝ] ℂ) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have := (norm_D_le h0 h1 hD a).2
      rw [show D a = 0 from ha, norm_zero] at this
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg a))
    obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
    have hh' : D h = R := hh
    have h3 := (norm_D_le h0 h1 hD h).2
    rw [hh'] at h3
    have h4 : ‖R‖ * ‖R‖ ≤ ‖A‖ * ‖h‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      conv_lhs => rw [← hh', hh']
      nth_rewrite 2 [← hh']
      rw [← adj_inner]; exact real_inner_le_norm _ _
    by_cases hz : ‖R‖ = 0
    · rw [hz, mul_zero]; exact norm_nonneg _
    have hp : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine le_of_mul_le_mul_right ?_ hp
    have := mul_le_mul_of_nonneg_left h3 (norm_nonneg A)
    nlinarith [norm_nonneg A, norm_nonneg h]

theorem adj_sq_close (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) (hD : ∀ h, |‖D h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2) (R : ℂ) :
    |‖ContinuousLinearMap.adjoint D R‖ ^ 2 - ‖R‖ ^ 2| ≤ 3 * ε * ‖R‖ ^ 2 := by
  obtain ⟨a1, a2⟩ := adj_close h0 h1 hD R
  have k1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have k2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) a2 2
  have k4 := mul_nonneg h0 (sq_nonneg ‖R‖)
  have k5 := mul_le_mul_of_nonneg_right h1 k4
  have k6 := mul_nonneg h0 k4
  have e1 : ((1 + ε) * ‖R‖) ^ 2 = ‖R‖ ^ 2 + 2 * (ε * ‖R‖ ^ 2) + ε * (ε * ‖R‖ ^ 2) := by ring
  have e2 : ((1 - ε) * ‖R‖) ^ 2 = ‖R‖ ^ 2 - 2 * (ε * ‖R‖ ^ 2) + ε * (ε * ‖R‖ ^ 2) := by ring
  rw [e1] at k1
  rw [e2] at k2
  rw [abs_le]; constructor <;> linarith

theorem det_close (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) (hD : ∀ h, |‖D h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2) :
    |(|D.det|) - 1| ≤ 3 * ε := by
  have a1 := hD 1
  have a2 := hD Complex.I
  have a3 := bil_close hD 1 Complex.I
  have e3 : ⟪(1 : ℂ), Complex.I⟫_ℝ = 0 := by simp [Complex.inner]
  rw [e3] at a3
  simp only [norm_one, Complex.norm_I, one_pow, mul_one, sub_zero] at a1 a2 a3
  have key : |D.det| ^ 2 = ‖D 1‖ ^ 2 * ‖D Complex.I‖ ^ 2 - ⟪D 1, D Complex.I⟫_ℝ ^ 2 := by
    rw [sq_abs, clm_det_complex, normSq_complex, normSq_complex, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  set J := |D.det|
  have hJ : 0 ≤ J := abs_nonneg _
  have b3 : ⟪D 1, D Complex.I⟫_ℝ ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
  rw [abs_le] at a1 a2
  set X := ‖D 1‖ ^ 2
  set Y := ‖D Complex.I‖ ^ 2
  have u1 : X * Y ≤ (1 + ε) * (1 + ε) := mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by linarith)
  have u2 : (1 - ε) * (1 - ε) ≤ X * Y := mul_le_mul (by linarith) (by linarith) (by linarith) (sq_nonneg _)
  have h4 : |J ^ 2 - 1| ≤ 3 * ε := by
    have hb := sq_nonneg ⟪D 1, D Complex.I⟫_ℝ
    have : ε ^ 2 ≤ ε / 100 := by nlinarith
    rw [key, abs_le]; constructor <;> nlinarith
  have e : J ^ 2 - 1 = (J - 1) * (J + 1) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ J + 1)] at h4
  nlinarith [abs_nonneg (J - 1)]

end Lin

theorem polU_eq (p w : ℂ) : polU p w = (‖w - p‖ ^ 2)⁻¹ • (w - p) := by
  rw [polU, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl

/-! ## The data -/

/-- `φ` is nearly isometric on the unit disk at `p`. -/
structure NI (φ : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (p : ℂ) (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  e1 : ε ≤ 1 / 100
  der : ∀ w, ‖w - p‖ ≤ 1 → HasFDerivAt φ (D w) w
  iso : ∀ w, ‖w - p‖ ≤ 1 → ∀ h, |‖D w h‖ ^ 2 - ‖h‖ ^ 2| ≤ ε * ‖h‖ ^ 2
  tay : ∀ w, ‖w - p‖ ≤ 1 → ‖φ w - D w (w - p)‖ ≤ ε * ‖w - p‖

/-- `log(|φ|/|w − p|)`. -/
def kap (φ : ℂ → ℂ) (p w : ℂ) : ℝ := log ‖φ w‖ - log ‖w - p‖

/-- The corrected pull-back of `F`. -/
def zt (φ : ℂ → ℂ) (p : ℂ) (F : ℂ → ℝ) (w : ℂ) : ℝ := F (φ w) + cut ‖w - p‖ * kap φ p w

namespace NI

variable {φ : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} {p : ℂ} {ε : ℝ} (H : NI φ D p ε) {w : ℂ} (h0 : w ≠ p) (h1 : ‖w - p‖ ≤ 1)
include H h1

theorem norm_close : |‖φ w‖ - ‖w - p‖| ≤ 2 * ε * ‖w - p‖ := by
  have a := norm_D_le H.e0 H.e1 (H.iso w h1) (w - p)
  have b := (abs_norm_sub_norm_le (φ w) (D w (w - p))).trans (H.tay w h1)
  rw [abs_le] at *
  constructor <;> linarith [b.1, b.2, a.1, a.2]

theorem norm_bounds : 98 / 100 * ‖w - p‖ ≤ ‖φ w‖ ∧ ‖φ w‖ ≤ 102 / 100 * ‖w - p‖ := by
  have a := abs_le.mp (H.norm_close h1)
  have b := mul_le_mul_of_nonneg_right H.e1 (norm_nonneg (w - p))
  constructor <;> linarith [a.1, a.2]

theorem adj_φ : ‖ContinuousLinearMap.adjoint (D w) (φ w) - (w - p)‖ ≤ 3 * ε * ‖w - p‖ := by
  set v := w - p
  set m := ContinuousLinearMap.adjoint (D w) (φ w) - v with hm
  by_cases hz : ‖m‖ = 0
  · rw [hz]; have := H.e0; positivity
  have hp : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  refine le_of_mul_le_mul_right ?_ hp
  have e : ‖m‖ * ‖m‖ = ⟪φ w - D w v, D w m⟫_ℝ + (⟪D w v, D w m⟫_ℝ - ⟪v, m⟫_ℝ) := by
    have : ∀ z, ⟪m, z⟫_ℝ = ⟪φ w, D w z⟫_ℝ - ⟪v, z⟫_ℝ := fun z => by rw [hm, inner_sub_left, adj_inner]
    rw [← real_inner_self_eq_norm_mul_norm, this m, inner_sub_left (φ w) (D w v) (D w m)]; ring
  rw [e]
  have b1 : ⟪φ w - D w v, D w m⟫_ℝ ≤ (ε * ‖v‖) * ((1 + ε) * ‖m‖) := (real_inner_le_norm _ _).trans
    (mul_le_mul (H.tay w h1) (norm_D_le H.e0 H.e1 (H.iso w h1) m).1 (norm_nonneg _) (mul_nonneg H.e0 (norm_nonneg _)))
  have b2 := (abs_le.mp (bil_close (H.iso w h1) v m)).2
  have b3 : 0 ≤ ε * ‖v‖ * ‖m‖ := mul_nonneg (mul_nonneg H.e0 (norm_nonneg _)) (norm_nonneg _)
  have b4 := mul_le_mul_of_nonneg_right H.e1 b3
  linarith

include h0

theorem φ_ne : φ w ≠ 0 := by
  have := (H.norm_bounds h1).1
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  exact norm_pos_iff.mp (by linarith)

theorem kap_le : |kap φ p w| ≤ 4 * ε := by
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hn : 0 < ‖φ w‖ := norm_pos_iff.mpr (H.φ_ne h0 h1)
  have a := abs_le.mp (H.norm_close h1)
  have b := H.norm_bounds h1
  have c1 : ‖φ w‖ / ‖w - p‖ - 1 ≤ 2 * ε := by rw [div_sub_one hp.ne', div_le_iff₀ hp]; linarith [a.2]
  have c2 : ‖w - p‖ / ‖φ w‖ - 1 ≤ 4 * ε := by
    rw [div_sub_one hn.ne', div_le_iff₀ hn]
    have := mul_le_mul_of_nonneg_left b.1 H.e0
    have := mul_nonneg H.e0 hp.le
    linarith [a.1]
  have d1 := Real.log_le_sub_one_of_pos (div_pos hn hp)
  have d2 := Real.log_le_sub_one_of_pos (div_pos hp hn)
  rw [Real.log_div hn.ne' hp.ne'] at d1
  rw [Real.log_div hp.ne' hn.ne'] at d2
  have := H.e0
  unfold kap
  rw [abs_le]; constructor <;> linarith

/-- The gradient of `kap`. -/
def kg (φ : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (p w : ℂ) : ℂ :=
  (‖φ w‖ ^ 2)⁻¹ • ContinuousLinearMap.adjoint (D w) (φ w) - (‖w - p‖ ^ 2)⁻¹ • (w - p)

theorem kap_grad : HasGradientAt (kap φ p) (kg φ D p w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have a1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_log h0)
  have a2 := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_log (p := 0) (H.φ_ne h0 h1))).comp w (H.der w h1)
  simp only [sub_zero] at a2
  refine (a2.sub a1).congr_fderiv ?_
  ext h
  simp only [sub_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, kg, polU_eq, sub_zero,
    real_inner_smul_left]
  conv_rhs => rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, adj_inner]

theorem inv_sq_close : |(‖φ w‖ ^ 2)⁻¹ - (‖w - p‖ ^ 2)⁻¹| ≤ 5 * ε * (‖w - p‖ ^ 2)⁻¹ := by
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hn : 0 < ‖φ w‖ := norm_pos_iff.mpr (H.φ_ne h0 h1)
  have a := H.norm_close h1
  have b := H.norm_bounds h1
  set n := ‖φ w‖
  set r := ‖w - p‖
  have e : (n ^ 2)⁻¹ - (r ^ 2)⁻¹ = (r - n) * (r + n) * ((n ^ 2)⁻¹ * (r ^ 2)⁻¹) := by field_simp; ring
  rw [e, abs_mul, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < r + n), abs_of_pos (by positivity : 0 < (n ^ 2)⁻¹ * (r ^ 2)⁻¹)]
  have c1 : |n - r| * (r + n) ≤ (2 * ε * r) * (202 / 100 * r) := mul_le_mul a (by linarith) (by positivity) (by have := H.e0; positivity)
  have c2 : 96 / 100 * r ^ 2 ≤ n ^ 2 := by nlinarith [b.1]
  have c3 : |n - r| * (r + n) ≤ 5 * ε * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left c2 H.e0
    nlinarith [mul_nonneg H.e0 (sq_nonneg r)]
  calc _ ≤ 5 * ε * n ^ 2 * ((n ^ 2)⁻¹ * (r ^ 2)⁻¹) := mul_le_mul_of_nonneg_right c3 (by positivity)
    _ = _ := by field_simp

theorem kg_le : ‖kg φ D p w‖ ≤ 9 * ε * ‖w - p‖⁻¹ := by
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hn : 0 < ‖φ w‖ := norm_pos_iff.mpr (H.φ_ne h0 h1)
  have a := H.adj_φ h1
  have b := H.norm_bounds h1
  have c := H.inv_sq_close h0 h1
  set n := ‖φ w‖
  set r := ‖w - p‖
  have e : kg φ D p w = (n ^ 2)⁻¹ • (ContinuousLinearMap.adjoint (D w) (φ w) - (w - p)) + ((n ^ 2)⁻¹ - (r ^ 2)⁻¹) • (w - p) := by
    unfold kg; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n ^ 2)⁻¹)]
  have c2 : 96 / 100 * r ^ 2 ≤ n ^ 2 := by nlinarith [b.1]
  have c4 : (n ^ 2)⁻¹ ≤ 105 / 100 * (r ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 : ℝ) = (r ^ 2)⁻¹ * r ^ 2 := by field_simp
    nlinarith [inv_nonneg.mpr (sq_nonneg r), mul_le_mul_of_nonneg_left c2 (inv_nonneg.mpr (sq_nonneg r))]
  have d1 : (n ^ 2)⁻¹ * ‖ContinuousLinearMap.adjoint (D w) (φ w) - (w - p)‖ ≤ 105 / 100 * (r ^ 2)⁻¹ * (3 * ε * r) :=
    mul_le_mul c4 a (norm_nonneg _) (by positivity)
  have d2 : |(n ^ 2)⁻¹ - (r ^ 2)⁻¹| * r ≤ 5 * ε * (r ^ 2)⁻¹ * r := mul_le_mul_of_nonneg_right c hp.le
  have e1 : (r ^ 2)⁻¹ * r = r⁻¹ := by field_simp
  have := mul_nonneg H.e0 (inv_nonneg.mpr hp.le)
  calc _ ≤ 105 / 100 * (r ^ 2)⁻¹ * (3 * ε * r) + 5 * ε * (r ^ 2)⁻¹ * r := add_le_add d1 d2
    _ = (315 / 100 + 5) * (ε * ((r ^ 2)⁻¹ * r)) := by ring
    _ ≤ _ := by rw [e1]; linarith

end NI

/-! ## The integrand of the action -/

theorem cut_grad {p w : ℂ} (h0 : w ≠ p) :
    HasGradientAt (fun w => cut ‖w - p‖) ((cut' ‖w - p‖ * ‖w - p‖⁻¹) • (w - p)) w := by
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  rw [hasGradientAt_iff_hasFDerivAt]
  -- `‖w − p‖ = exp log ‖w − p‖`
  have a1 := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_log h0)).exp
  have a2 : HasFDerivAt (fun w : ℂ => ‖w - p‖) (exp (log ‖w - p‖) • (InnerProductSpace.toDual ℝ ℂ) (polU p w)) w := by
    refine a1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    rw [Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]
  refine ((cut_hasDerivAt ‖w - p‖).comp_hasFDerivAt w a2).congr_fderiv ?_
  rw [Real.exp_log hp, ← map_smul, ← map_smul, polU_eq, smul_smul, smul_smul]
  congr 2
  field_simp

/-- `f(r) = (1 − om r)/r²`. -/
def fom (r : ℝ) : ℝ := min (5 / r) ((r ^ 2)⁻¹)

theorem fom_eq {r : ℝ} (hr : 0 < r) : (1 - om r) / r ^ 2 = fom r := by
  have h := one_sub_om_div hr
  have e : (1 - om r) / r ^ 2 = min 5 (1 / r) * r⁻¹ := by rw [← h]; field_simp
  rw [e, min_mul_of_nonneg _ _ (inv_nonneg.mpr hr.le), fom]
  congr 1
  field_simp

theorem fom_close {r n ε : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (h : |n - r| ≤ 2 * ε * r) (hn : 98 / 100 * r ≤ n) (hn' : n ≤ 102 / 100 * r)
    (hi : |(n ^ 2)⁻¹ - (r ^ 2)⁻¹| ≤ 5 * ε * (r ^ 2)⁻¹) : |fom n - fom r| ≤ 60 * ε * r⁻¹ := by
  have hn0 : 0 < n := by linarith
  have a1 : |5 / n - 5 / r| ≤ 11 * ε * r⁻¹ := by
    have e : 5 / n - 5 / r = 5 * (r - n) * (n⁻¹ * r⁻¹) := by field_simp
    rw [e, abs_mul, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < n⁻¹ * r⁻¹), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have : 5 * |n - r| ≤ 11 * ε * n := by have := mul_le_mul_of_nonneg_left hn he; nlinarith [mul_nonneg he hr.le]
    calc _ ≤ 11 * ε * n * (n⁻¹ * r⁻¹) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  rcases le_total r (1 / 10) with h1 | h1
  · have e1 : fom r = 5 / r := min_eq_left (by rw [div_le_iff₀ hr, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, le_inv_comm₀ (by norm_num) hr]; linarith)
    have e2 : fom n = 5 / n := min_eq_left (by rw [div_le_iff₀ hn0, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one, le_inv_comm₀ (by norm_num) hn0]; linarith)
    rw [e1, e2]; refine a1.trans ?_
    have := mul_nonneg he (inv_nonneg.mpr hr.le); linarith
  · unfold fom
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (a1.trans ?_) (hi.trans ?_))
    · have := mul_nonneg he (inv_nonneg.mpr hr.le); linarith
    · have : (r ^ 2)⁻¹ ≤ 10 * r⁻¹ := by
        rw [sq, mul_inv]
        exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hr (by norm_num)).mpr (by linarith)) (by positivity)
      have := mul_le_mul_of_nonneg_left this he
      linarith [mul_nonneg he (inv_nonneg.mpr hr.le)]

/-- The remainder `(1 − χ)∇κ` etc. of the gradient of the corrected pull-back. -/
def mrem (φ : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (p w : ℂ) : ℂ :=
  (kap φ p w * (cut' ‖w - p‖ * ‖w - p‖⁻¹)) • (w - p) - (1 - cut ‖w - p‖) • NI.kg φ D p w

/-- A bound of `|χ'|`. -/
def Kc : ℝ := exists_cut'_bound.choose
theorem Kc_nonneg : 0 ≤ Kc := exists_cut'_bound.choose_spec.1
theorem cut'_le (r : ℝ) : |cut' r| ≤ Kc := exists_cut'_bound.choose_spec.2 r

/-- The constant of `mrem`. -/
def Mm : ℝ := 80 + 4 * Kc
theorem Mm_ge : 80 ≤ Mm := by unfold Mm; linarith [Kc_nonneg]

namespace NI

variable {φ : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} {p : ℂ} {ε : ℝ} (H : NI φ D p ε) {w : ℂ} (h0 : w ≠ p) (h1 : ‖w - p‖ ≤ 1)
include H h0 h1

theorem mrem_le : ‖mrem φ D p w‖ ≤ Mm * ε := by
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have he := H.e0
  unfold mrem Mm
  refine (norm_sub_le _ _).trans ?_
  have a1 : ‖(kap φ p w * (cut' ‖w - p‖ * ‖w - p‖⁻¹)) • (w - p)‖ ≤ 4 * ε * Kc := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc |kap φ p w| * (|cut' ‖w - p‖| * ‖w - p‖⁻¹) * ‖w - p‖ = |kap φ p w| * |cut' ‖w - p‖| := by field_simp
      _ ≤ _ := mul_le_mul (H.kap_le h0 h1) (cut'_le _) (abs_nonneg _) (by positivity)
  have a2 : ‖(1 - cut ‖w - p‖) • kg φ D p w‖ ≤ 80 * ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [cut_le_one ‖w - p‖])]
    by_cases hr : ‖w - p‖ ≤ rIn
    · rw [cut_eq_one hr, sub_self, zero_mul]; positivity
    · have h2 : ‖w - p‖⁻¹ ≤ 100 / 13 := by
        rw [inv_le_comm₀ hp (by norm_num)]; norm_num; linarith [rIn_gt]
      have h3 := (H.kg_le h0 h1).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : 1 - cut ‖w - p‖ ≤ 1 := by linarith [cut_nonneg ‖w - p‖]
      calc _ ≤ 1 * (9 * ε * (100 / 13)) := mul_le_mul h4 h3 (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
  linarith

/-- Gradient of the corrected pull-back: `−v/|v|² + D^T R + mrem`, `R = ∇F + g/|g|²`. -/
theorem zt_grad {F : ℂ → ℝ} {T : ℂ} (hF : HasGradientAt F T (φ w)) : HasGradientAt (zt φ p F)
    (ContinuousLinearMap.adjoint (D w) (T + (‖φ w‖ ^ 2)⁻¹ • φ w) + mrem φ D p w - (‖w - p‖ ^ 2)⁻¹ • (w - p)) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hF ⊢
  have a1 := hF.comp w (H.der w h1)
  have a2 := (hasGradientAt_iff_hasFDerivAt.mp (cut_grad h0)).mul (hasGradientAt_iff_hasFDerivAt.mp (H.kap_grad h0 h1))
  refine (a1.add a2).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul]
  unfold mrem kg
  simp only [inner_add_left, inner_sub_left (𝕜 := ℝ) (E := ℂ) (_ + _), real_inner_smul_left, map_add, map_smul, adj_inner]
  rw [inner_sub_left ((kap φ p w * (cut' ‖w - p‖ * ‖w - p‖⁻¹)) • (w - p)), real_inner_smul_left, real_inner_smul_left,
    inner_sub_left ((‖φ w‖ ^ 2)⁻¹ • ContinuousLinearMap.adjoint (D w) (φ w)), real_inner_smul_left, real_inner_smul_left, adj_inner]
  ring

end NI

/-- The constant of `integrand_close`. -/
def CI (B : ℝ) : ℝ := 104 + 29 * B + 6 * B ^ 2 + 2 * Mm + 3 * B * Mm + Mm ^ 2

theorem CI_ge {B : ℝ} (hB : 0 ≤ B) : 104 ≤ CI B := by
  have := Mm_ge; unfold CI; nlinarith [mul_nonneg hB (by linarith : 0 ≤ Mm), sq_nonneg B, sq_nonneg Mm]

/-- `|v/|v|² − q|²` with the weight: the poles cancel. -/
theorem expand_pole {v q : ℂ} (hv : v ≠ 0) : ‖q - (‖v‖ ^ 2)⁻¹ • v‖ ^ 2 - om ‖v‖ / ‖v‖ ^ 2 =
    fom ‖v‖ - 2 * (⟪q, v⟫_ℝ * (‖v‖ ^ 2)⁻¹) + ‖q‖ ^ 2 := by
  have hp := norm_pos_iff.mpr hv
  rw [← fom_eq hp, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (‖v‖ ^ 2)⁻¹)]
  field_simp
  ring

namespace NI

variable {φ : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} {p : ℂ} {ε : ℝ} (H : NI φ D p ε) {w : ℂ} (h0 : w ≠ p) (h1 : ‖w - p‖ ≤ 1)
include H h0 h1

set_option maxHeartbeats 1600000 in
theorem integrand_close {F : ℂ → ℝ} {T : ℂ} {B : ℝ} (hB : 1 ≤ B) (hV : |F (φ w) + log ‖φ w‖| ≤ B)
    (hR : ‖T + (‖φ w‖ ^ 2)⁻¹ • φ w‖ ≤ B) :
    let G := ContinuousLinearMap.adjoint (D w) (T + (‖φ w‖ ^ 2)⁻¹ • φ w) + mrem φ D p w - (‖w - p‖ ^ 2)⁻¹ • (w - p)
    let U := -2 * zt φ p F w - (‖G‖ ^ 2 - om ‖w - p‖ / ‖w - p‖ ^ 2) / (2 * π)
    |U - |(D w).det| * (-2 * F (φ w) - (‖T‖ ^ 2 - om ‖φ w‖ / ‖φ w‖ ^ 2) / (2 * π))| ≤ CI B * ε * ‖w - p‖⁻¹ ∧
      |U| ≤ 2 * CI B * ‖w - p‖⁻¹ := by
  intro G U
  have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hφ := H.φ_ne h0 h1
  have hn : 0 < ‖φ w‖ := norm_pos_iff.mpr hφ
  have he := H.e0
  have he1 := H.e1
  have hM := Mm_ge
  have hm := H.mrem_le h0 h1
  have hi := H.inv_sq_close h0 h1
  have hnb := H.norm_bounds h1
  have hfo := fom_close hp he (H.norm_close h1) hnb.1 hnb.2 hi
  have hkap := H.kap_le h0 h1
  have hdet := det_close he he1 (H.iso w h1)
  have hty := H.tay w h1
  set R := T + (‖φ w‖ ^ 2)⁻¹ • φ w with hRdef
  set a := ContinuousLinearMap.adjoint (D w) R with ha
  set m := mrem φ D p w with hmdef
  obtain ⟨a1, a2⟩ := adj_close he he1 (H.iso w h1) R
  set r := ‖w - p‖ with hr
  set n := ‖φ w‖ with hndef
  have hr1 : 1 ≤ r⁻¹ := (one_le_inv₀ hp).mpr h1
  have her : 0 ≤ ε * r⁻¹ := by positivity
  have her1 : ε ≤ ε * r⁻¹ := le_mul_of_one_le_right he hr1
  have hB0 : 0 ≤ B := by linarith
  have hM0 : 0 ≤ Mm := by linarith
  -- the two Dirichlet densities
  have E1 : ‖G‖ ^ 2 - om r / r ^ 2 = fom r - 2 * (⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹) + ‖a + m‖ ^ 2 :=
    expand_pole (sub_ne_zero.mpr h0)
  have E2 : ‖T‖ ^ 2 - om n / n ^ 2 = fom n - 2 * (⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹) + ‖R‖ ^ 2 := by
    have : T = R - (n ^ 2)⁻¹ • φ w := by rw [hRdef]; abel
    rw [this]; exact expand_pole hφ
  have E3 : ⟪a + m, w - p⟫_ℝ = ⟪R, φ w⟫_ℝ - ⟪R, φ w - D w (w - p)⟫_ℝ + ⟪m, w - p⟫_ℝ := by
    rw [inner_add_left, ha, adj_inner, inner_sub_right R]; ring
  have ha0 : ‖a‖ ≤ 101 / 100 * B := a1.trans (mul_le_mul (by linarith) hR (norm_nonneg _) (by norm_num))
  have b1 : |⟪R, φ w - D w (w - p)⟫_ℝ| ≤ B * (ε * r) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hR hty (norm_nonneg _) hB0)
  have b2 : |⟪m, w - p⟫_ℝ| ≤ Mm * ε * r := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hm hp.le)
  have b3 : |⟪R, φ w⟫_ℝ| ≤ B * (102 / 100 * r) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hR hnb.2 (norm_nonneg _) hB0)
  have b4 : |⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹| ≤ (7 * B + Mm) * (ε * r⁻¹) := by
    have e : ⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹ =
        (-⟪R, φ w - D w (w - p)⟫_ℝ + ⟪m, w - p⟫_ℝ) * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * ((n ^ 2)⁻¹ - (r ^ 2)⁻¹) := by rw [E3]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹)]
    have c1 : |-⟪R, φ w - D w (w - p)⟫_ℝ + ⟪m, w - p⟫_ℝ| ≤ B * (ε * r) + Mm * ε * r :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact b1) b2)
    have c2 := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ (r ^ 2)⁻¹)
    have c3 := mul_le_mul b3 hi (abs_nonneg _) (by positivity)
    have e1 : (B * (ε * r) + Mm * ε * r) * (r ^ 2)⁻¹ = (B + Mm) * (ε * r⁻¹) := by field_simp
    have e2 : B * (102 / 100 * r) * (5 * ε * (r ^ 2)⁻¹) = 51 / 10 * B * (ε * r⁻¹) := by field_simp; ring
    rw [e1] at c2
    rw [e2] at c3
    have := mul_nonneg hB0 her
    linarith
  have b5 : |‖a + m‖ ^ 2 - ‖R‖ ^ 2| ≤ (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2) * ε := by
    have e : ‖a + m‖ ^ 2 - ‖R‖ ^ 2 = (‖a‖ ^ 2 - ‖R‖ ^ 2) + 2 * ⟪a, m⟫_ℝ + ‖m‖ ^ 2 := by rw [norm_add_sq_real]; ring
    have c1 : |‖a‖ ^ 2 - ‖R‖ ^ 2| ≤ 3 * ε * B ^ 2 := by
      have hR2 : ‖R‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      exact (adj_sq_close he he1 (H.iso w h1) R).trans (mul_le_mul_of_nonneg_left hR2 (by positivity))
    have c2 : |2 * ⟪a, m⟫_ℝ| ≤ 3 * B * Mm * ε := by
      rw [abs_mul, abs_two]
      have := (abs_real_inner_le_norm a m).trans (mul_le_mul ha0 hm (norm_nonneg _) (by positivity))
      have h3 : 0 ≤ B * Mm * ε := by positivity
      linarith
    have c3 : ‖m‖ ^ 2 ≤ Mm ^ 2 * ε := by
      have := pow_le_pow_left₀ (norm_nonneg _) hm 2
      have h3 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left he (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Mm)
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖m‖)]
    have := abs_add_le (‖a‖ ^ 2 - ‖R‖ ^ 2) (2 * ⟪a, m⟫_ℝ)
    linarith
  set A1 := ‖G‖ ^ 2 - om r / r ^ 2 with hA1
  set A2 := ‖T‖ ^ 2 - om n / n ^ 2 with hA2
  have c1 : |A1 - A2| ≤ (60 + 2 * (7 * B + Mm) + (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2)) * (ε * r⁻¹) := by
    have e : A1 - A2 = -(fom n - fom r) - 2 * (⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹) +
        (‖a + m‖ ^ 2 - ‖R‖ ^ 2) := by rw [E1, E2]; ring
    rw [e]
    have k1 := abs_add_le (-(fom n - fom r) - 2 * (⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹)) (‖a + m‖ ^ 2 - ‖R‖ ^ 2)
    have k2 := abs_sub (-(fom n - fom r)) (2 * (⟪a + m, w - p⟫_ℝ * (r ^ 2)⁻¹ - ⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹))
    rw [abs_neg, abs_mul, abs_two] at k2
    have k3 : (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2) * ε ≤ (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2) * (ε * r⁻¹) :=
      mul_le_mul_of_nonneg_left her1 (by positivity)
    linarith
  have hrn : n⁻¹ ≤ 103 / 100 * r⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hn]
    have : r⁻¹ * r = 1 := inv_mul_cancel₀ hp.ne'
    nlinarith [mul_le_mul_of_nonneg_left hnb.1 (inv_nonneg.mpr hp.le)]
  have c2 : |A2| ≤ (6 + 3 * B + B ^ 2) * r⁻¹ := by
    have k1 : |fom n| ≤ 6 * r⁻¹ := by
      rw [abs_of_nonneg (le_min (by positivity) (by positivity))]
      refine (min_le_left _ _).trans ?_
      rw [div_eq_mul_inv]; linarith [inv_pos.mpr hp]
    have k2 : |2 * (⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹)| ≤ 3 * B * r⁻¹ := by
      rw [abs_mul, abs_two, abs_mul, abs_of_pos (by positivity : 0 < (n ^ 2)⁻¹)]
      have : |⟪R, φ w⟫_ℝ| ≤ B * n := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hR hn.le)
      have h3 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (n ^ 2)⁻¹)
      have e1 : B * n * (n ^ 2)⁻¹ = B * n⁻¹ := by field_simp
      rw [e1] at h3
      have := mul_le_mul_of_nonneg_left hrn hB0
      have := mul_nonneg hB0 (inv_nonneg.mpr hp.le)
      linarith
    have k3 : ‖R‖ ^ 2 ≤ B ^ 2 * r⁻¹ := (pow_le_pow_left₀ (norm_nonneg _) hR 2).trans (le_mul_of_one_le_right (sq_nonneg _) hr1)
    rw [E2]
    have k4 := abs_add_le (fom n - 2 * (⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹)) (‖R‖ ^ 2)
    have k5 := abs_sub (fom n) (2 * (⟪R, φ w⟫_ℝ * (n ^ 2)⁻¹))
    rw [abs_of_nonneg (sq_nonneg ‖R‖)] at k4
    linarith
  have c3 : |F (φ w)| ≤ (B + 3) * r⁻¹ := by
    have k1 := abs_log_le hn
    have k2 : |F (φ w)| ≤ |F (φ w) + log n| + |log n| := by
      have := abs_sub (F (φ w) + log n) (log n)
      rwa [add_sub_cancel_right] at this
    have k3 : B ≤ B * r⁻¹ := le_mul_of_one_le_right hB0 hr1
    have : n ≤ 102 / 100 := by linarith
    linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have hdiv : ∀ x : ℝ, |x / (2 * π)| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * π)]; exact div_le_self (abs_nonneg _) hπ
  set U2 := -2 * F (φ w) - A2 / (2 * π) with hU2
  have c4 : |U2| ≤ (12 + 5 * B + B ^ 2) * r⁻¹ := by
    have k1 := abs_sub (-2 * F (φ w)) (A2 / (2 * π))
    rw [abs_mul, abs_neg, abs_two] at k1
    have := hdiv A2
    linarith
  have c5 : |U - U2| ≤ (68 + 2 * (7 * B + Mm) + (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2)) * (ε * r⁻¹) := by
    have e : U - U2 = -(2 * (cut r * kap φ p w)) - (A1 - A2) / (2 * π) := by
      simp only [U, hU2, zt, ← hr]; ring
    have k1 : |2 * (cut r * kap φ p w)| ≤ 8 * ε := by
      rw [abs_mul, abs_two, abs_mul, abs_of_nonneg (cut_nonneg r)]
      have := mul_le_mul (cut_le_one r) hkap (abs_nonneg _) zero_le_one
      linarith
    rw [e]
    have k2 := abs_sub (-(2 * (cut r * kap φ p w))) ((A1 - A2) / (2 * π))
    rw [abs_neg] at k2
    have := hdiv (A1 - A2)
    linarith
  have hX : (68 + 2 * (7 * B + Mm) + (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2)) + 3 * (12 + 5 * B + B ^ 2) = CI B := by unfold CI; ring
  constructor
  · have e : U - |(D w).det| * U2 = (U - U2) - (|(D w).det| - 1) * U2 := by ring
    rw [e]
    have k1 := abs_sub (U - U2) ((|(D w).det| - 1) * U2)
    rw [abs_mul] at k1
    have k2 := mul_le_mul hdet c4 (abs_nonneg _) (by positivity)
    have : CI B * ε * r⁻¹ = CI B * (ε * r⁻¹) := by ring
    rw [this, ← hX]
    linarith
  · have k1 := abs_add_le (U - U2) U2
    rw [sub_add_cancel] at k1
    have k2 : ε * r⁻¹ ≤ 1 * r⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 68 + 2 * (7 * B + Mm) + (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2) by positivity)
    have k4 : (0 : ℝ) ≤ (12 + 5 * B + B ^ 2) * r⁻¹ := by positivity
    have k5 : (0 : ℝ) ≤ (68 + 2 * (7 * B + Mm) + (3 * B ^ 2 + 3 * B * Mm + Mm ^ 2)) * r⁻¹ := by positivity
    rw [← hX]
    linarith

end NI

end Paper3.SqrtLimit.X.PieceAux
