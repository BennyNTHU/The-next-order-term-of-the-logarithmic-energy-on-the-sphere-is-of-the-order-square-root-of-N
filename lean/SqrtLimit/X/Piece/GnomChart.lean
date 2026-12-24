import SqrtLimit.X.Piece.Chart

/-!
# X1, part 5: the gnomonic coordinate as a map of the plane

`gm F t x w`: gnomonic coordinate at `x = Ψ(tp)` of `Ψ(tw)`, in units `t`. For `|w − p| ≤ 1`:
* `gm_hasFDerivAt`, `gmD_iso` (isometry up to `2 im² + 100 t`), `gm_taylor`;
* `gm_pair`, `gm_normsq`: `⟨gm, Dgm h⟩` and `|gm|²` against the Gram form of `Ψ`, which is what the pole repair needs.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper.P1 (Frame rad rad' rad_sq rad_pos)

/-- `⟨Ψ(tw), x⟩`. -/
def cs (F : Frame) (t : ℝ) (x : Point) (w : ℂ) : ℝ := ⟪F.Ψ ((t : ℂ) * w), (x : Space)⟫_ℝ

/-- The gnomonic coordinate at `x` of `Ψ(tw)`. -/
def gm (F : Frame) (t : ℝ) (x : Point) (w : ℂ) : ℂ := (t⁻¹ / cs F t x w) • prj x (F.Ψ ((t : ℂ) * w))

/-- Its derivative. -/
def gmD (F : Frame) (t : ℝ) (x : Point) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (cs F t x w)⁻¹ • (prj x).comp (F.dΨ ((t : ℂ) * w)) -
    (cs F t x w ^ 2)⁻¹ • ((innerSL ℝ (x : Space)).comp (F.dΨ ((t : ℂ) * w))).smulRight (prj x (F.Ψ ((t : ℂ) * w)))

theorem gmD_apply (F : Frame) (t : ℝ) (x : Point) (w h : ℂ) :
    gmD F t x w h = (cs F t x w)⁻¹ • prj x (F.dΨ ((t : ℂ) * w) h) -
      ((cs F t x w ^ 2)⁻¹ * ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ) • prj x (F.Ψ ((t : ℂ) * w)) := by
  simp only [gmD, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]
  rw [real_inner_comm]

/-- Standing hypotheses: `x = Ψ(tp)` and `w` is close to `p`, in the strip. -/
structure Nr (F : Frame) (t : ℝ) (x : Point) (p w : ℂ) : Prop where
  t0 : 0 < t
  t1 : t ≤ 1 / 100
  hx : F.Ψ ((t : ℂ) * p) = x
  hp : |((t : ℂ) * p).im| ≤ 1 / 2
  hw : |((t : ℂ) * w).im| ≤ 1 / 2
  hr : ‖w - p‖ ≤ 1

variable {F : Frame} {t : ℝ} {x : Point} {p w : ℂ}

theorem norm_tmul (ht : 0 ≤ t) (z : ℂ) : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]

namespace Nr

variable (H : Nr F t x p w)
include H

theorem dnorm : ‖F.Ψ ((t : ℂ) * w) - x‖ ≤ 3 / 2 * (t * ‖w - p‖) := by
  rw [← H.hx, ← norm_tmul H.t0.le, mul_sub]
  exact F.lipschitz_Ψ H.hw H.hp

theorem nΨ : ‖F.Ψ ((t : ℂ) * w)‖ = 1 := F.norm_Ψ (by linarith [H.hw])

theorem cs_eq : cs F t x w = 1 - ‖F.Ψ ((t : ℂ) * w) - x‖ ^ 2 / 2 := by
  rw [cs, norm_sub_sq_real, H.nΨ, norm_eq_of_mem_sphere]; ring

theorem cs_bounds : 1 - 9 / 8 * t ^ 2 * ‖w - p‖ ^ 2 ≤ cs F t x w ∧ cs F t x w ≤ 1 ∧ 99 / 100 ≤ cs F t x w := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) H.dnorm 2
  have h2 : ‖w - p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) H.hr
  have h3 : t ^ 2 ≤ 1 / 10000 := by nlinarith [H.t0, H.t1]
  have h4 : (3 / 2 * (t * ‖w - p‖)) ^ 2 = 9 / 4 * (t ^ 2 * ‖w - p‖ ^ 2) := by ring
  have h5 : t ^ 2 * ‖w - p‖ ^ 2 ≤ 1 / 10000 * 1 := mul_le_mul h3 h2 (by positivity) (by norm_num)
  rw [H.cs_eq]
  refine ⟨by linarith, by linarith [sq_nonneg ‖F.Ψ ((t : ℂ) * w) - x‖], by linarith⟩

theorem cs_pos : 0 < cs F t x w := by linarith [H.cs_bounds.2.2]

theorem zeta (h : ℂ) : |⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ| ≤ 9 / 4 * t * ‖w - p‖ * ‖h‖ := by
  have e : ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ = -⟪F.dΨ ((t : ℂ) * w) h, F.Ψ ((t : ℂ) * w) - x⟫_ℝ := by
    rw [inner_sub_right, inner_dΨ_Ψ F (by linarith [H.hw])]; ring
  rw [e, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := mul_le_mul (norm_dΨ_apply_le F H.hw h) H.dnorm (norm_nonneg _) (by positivity)
  linarith

theorem prjΨ : ‖prj x (F.Ψ ((t : ℂ) * w))‖ ≤ 3 / 2 * (t * ‖w - p‖) := by
  have e : prj x (F.Ψ ((t : ℂ) * w)) = prj x (F.Ψ ((t : ℂ) * w) - x) := by rw [map_sub, prj_self, sub_zero]
  rw [e]; exact (norm_prj_le _ _).trans H.dnorm

theorem csinv : (cs F t x w)⁻¹ ≤ 1 + 2 * t ^ 2 * ‖w - p‖ ^ 2 ∧ 1 ≤ (cs F t x w)⁻¹ ∧ (cs F t x w)⁻¹ ≤ 102 / 100 := by
  obtain ⟨h1, h2, h3⟩ := H.cs_bounds
  have h0 := H.cs_pos
  have h5 : 0 ≤ t ^ 2 * ‖w - p‖ ^ 2 := by positivity
  refine ⟨?_, (one_le_inv₀ h0).mpr h2, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ h0]; nlinarith
  · rw [inv_le_iff_one_le_mul₀ h0]; linarith

theorem hasFDerivAt : HasFDerivAt (gm F t x) (gmD F t x w) w := by
  have h0 : HasFDerivAt (fun w : ℂ => (t : ℂ) * w) ((t : ℂ) • ContinuousLinearMap.id ℝ ℂ) w := by
    exact ((ContinuousLinearMap.mul ℝ ℂ (t : ℂ)).hasFDerivAt (x := w)).congr_fderiv (by ext; simp)
  have h1 : HasFDerivAt (fun w : ℂ => F.Ψ ((t : ℂ) * w)) (t • F.dΨ ((t : ℂ) * w)) w := by
    refine ((F.hasFDerivAt_Ψ (by linarith [H.hw])).comp w h0).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← map_smul]; simp
  have h2 : HasFDerivAt (cs F t x) (t • (innerSL ℝ (x : Space)).comp (F.dΨ ((t : ℂ) * w))) w := by
    have := ((innerSL ℝ (x : Space)).hasFDerivAt (x := F.Ψ ((t : ℂ) * w))).comp w h1
    refine (this.congr_fderiv (by rw [ContinuousLinearMap.comp_smul])).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply, innerSL_apply_apply, cs]; rw [real_inner_comm]
  have h3 : HasFDerivAt (fun w : ℂ => prj x (F.Ψ ((t : ℂ) * w))) (t • (prj x).comp (F.dΨ ((t : ℂ) * w))) w :=
    (((prj x).hasFDerivAt).comp w h1).congr_fderiv (by rw [ContinuousLinearMap.comp_smul])
  have h4 := ((hasFDerivAt_const t⁻¹ w).mul ((hasDerivAt_inv H.cs_pos.ne').comp_hasFDerivAt w h2)).smul h3
  refine h4.congr_fderiv ?_
  ext h
  have ht := H.t0.ne'
  simp only [gmD, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply, zero_apply, innerSL_apply_apply, Function.comp_apply, smul_eq_mul, mul_zero, add_zero,
    smul_smul, Pi.mul_apply]
  rw [show t⁻¹ * (cs F t x w)⁻¹ * t = (cs F t x w)⁻¹ by field_simp]
  rw [show t⁻¹ * (-(cs F t x w ^ 2)⁻¹ * t) * ⟪(x : Space), F.dΨ ((t : ℂ) * w) h⟫_ℝ =
    -((cs F t x w ^ 2)⁻¹ * ⟪(x : Space), F.dΨ ((t : ℂ) * w) h⟫_ℝ) by field_simp, neg_smul]
  abel

/-- `Dgm − prj ∘ dΨ` is small. -/
theorem gmD_close (h : ℂ) : ‖gmD F t x w h - prj x (F.dΨ ((t : ℂ) * w) h)‖ ≤ 7 * t ^ 2 * ‖h‖ := by
  obtain ⟨h1, h2, h3⟩ := H.csinv
  have hd := norm_dΨ_apply_le F H.hw h
  have hr1 := H.hr
  have hr0 := norm_nonneg (w - p)
  have ht := H.t0
  have e : gmD F t x w h - prj x (F.dΨ ((t : ℂ) * w) h) = ((cs F t x w)⁻¹ - 1) • prj x (F.dΨ ((t : ℂ) * w) h) -
      ((cs F t x w ^ 2)⁻¹ * ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ) • prj x (F.Ψ ((t : ℂ) * w)) := by
    rw [gmD_apply]; module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (cs F t x w ^ 2)⁻¹), ← inv_pow]
  have hr2 : ‖w - p‖ ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have a1 : ((cs F t x w)⁻¹ - 1) * ‖prj x (F.dΨ ((t : ℂ) * w) h)‖ ≤ (2 * t ^ 2) * (3 / 2 * ‖h‖) := by
    refine mul_le_mul ?_ ((norm_prj_le _ _).trans hd) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg t)]
  have a2 : (cs F t x w)⁻¹ ^ 2 ≤ 105 / 100 := by nlinarith
  have a3 : |⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ| ≤ 9 / 4 * t * ‖h‖ := by
    refine (H.zeta h).trans ?_
    have : t * ‖w - p‖ * ‖h‖ ≤ t * 1 * ‖h‖ := by gcongr
    linarith
  have a4 : ‖prj x (F.Ψ ((t : ℂ) * w))‖ ≤ 3 / 2 * t := by
    refine H.prjΨ.trans ?_
    nlinarith
  have a5 := mul_le_mul (mul_le_mul a2 a3 (abs_nonneg _) (by norm_num)) a4 (norm_nonneg _) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg h)]

/-- `Dgm` is an isometry up to `2 im² + 100 t²`. -/
theorem gmD_iso (h : ℂ) : |‖gmD F t x w h‖ ^ 2 - ‖h‖ ^ 2| ≤ (2 * ((t : ℂ) * w).im ^ 2 + 100 * t ^ 2) * ‖h‖ ^ 2 := by
  have h1 := H.gmD_close h
  set P := prj x (F.dΨ ((t : ℂ) * w) h) with hP
  set G := gmD F t x w h
  have hd := norm_dΨ_apply_le F H.hw h
  have h2 : ‖P‖ ^ 2 = ‖F.dΨ ((t : ℂ) * w) h‖ ^ 2 - ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ ^ 2 := norm_prj_sq _ _
  have hs := F.strain_Ψ (z := (t : ℂ) * w) (by rw [← sq_abs]; nlinarith [H.hw, abs_nonneg ((t : ℂ) * w).im]) h
  have ht := H.t0
  have hr0 := norm_nonneg (w - p)
  have a3 : |⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ| ≤ 9 / 4 * t * ‖h‖ := by
    refine (H.zeta h).trans ?_
    have : t * ‖w - p‖ * ‖h‖ ≤ t * 1 * ‖h‖ := by have := H.hr; gcongr
    linarith
  have a4 : ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ ^ 2 ≤ 6 * t ^ 2 * ‖h‖ ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) a3 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖h‖)]
  have hPn : ‖P‖ ≤ 3 / 2 * ‖h‖ := (norm_prj_le _ _).trans hd
  have a5 : |‖G‖ ^ 2 - ‖P‖ ^ 2| ≤ 25 * t ^ 2 * ‖h‖ ^ 2 := by
    have e : ‖G‖ ^ 2 - ‖P‖ ^ 2 = (‖G‖ - ‖P‖) * (‖G‖ + ‖P‖) := by ring
    have k1 : |‖G‖ - ‖P‖| ≤ 7 * t ^ 2 * ‖h‖ := (abs_norm_sub_norm_le _ _).trans h1
    have ht2 : t ^ 2 ≤ 1 / 10000 := by nlinarith [H.t1]
    have k2 : ‖G‖ + ‖P‖ ≤ 7 / 2 * ‖h‖ := by
      have := (abs_le.mp k1).2
      have := mul_le_mul_of_nonneg_right ht2 (norm_nonneg h)
      linarith [norm_nonneg h]
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖G‖ + ‖P‖)]
    calc _ ≤ (7 * t ^ 2 * ‖h‖) * (7 / 2 * ‖h‖) := mul_le_mul k1 k2 (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖h‖)]
  have hb := sq_nonneg ⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ
  have hh := mul_nonneg (sq_nonneg t) (sq_nonneg ‖h‖)
  rw [abs_le] at *
  constructor <;> linarith [hs.1, hs.2, a5.1, a5.2]

theorem dsplit : ∃ e : Space, F.Ψ ((t : ℂ) * w) - x = t • F.dΨ ((t : ℂ) * w) (w - p) + e ∧ ‖e‖ ≤ 11 * t ^ 2 * ‖w - p‖ ^ 2 := by
  refine ⟨_, (add_sub_cancel _ _).symm, ?_⟩
  have h := Ψ_taylor F H.hw H.hp
  have e : (t : ℂ) * p - (t : ℂ) * w = -((t : ℂ) * (w - p)) := by ring
  rw [e, norm_neg, norm_tmul H.t0.le, map_neg, H.hx] at h
  have e2 : F.dΨ ((t : ℂ) * w) ((t : ℂ) * (w - p)) = t • F.dΨ ((t : ℂ) * w) (w - p) := by
    rw [← map_smul]; simp
  rw [e2] at h
  rw [← norm_neg]
  calc _ = ‖(x : Space) - F.Ψ ((t : ℂ) * w) - -(t • F.dΨ ((t : ℂ) * w) (w - p))‖ := by congr 1; abel
    _ ≤ _ := h
    _ = _ := by ring

theorem taylor : ‖gm F t x w - gmD F t x w (w - p)‖ ≤ 15 * t * ‖w - p‖ ^ 2 := by
  obtain ⟨e, he, hen⟩ := H.dsplit
  have ht := H.t0
  have hr0 := norm_nonneg (w - p)
  have hr1 := H.hr
  obtain ⟨c1, c2, c3⟩ := H.csinv
  have e1 : prj x (F.Ψ ((t : ℂ) * w)) = t • prj x (F.dΨ ((t : ℂ) * w) (w - p)) + prj x e := by
    rw [← map_smul, ← map_add, ← he, map_sub, prj_self, sub_zero]
  have key : gm F t x w - gmD F t x w (w - p) = (t⁻¹ * (cs F t x w)⁻¹) • prj x e +
      ((cs F t x w ^ 2)⁻¹ * ⟪F.dΨ ((t : ℂ) * w) (w - p), (x : Space)⟫_ℝ) • prj x (F.Ψ ((t : ℂ) * w)) := by
    rw [gmD_apply, gm]
    conv_lhs => enter [1]; rw [e1]
    rw [smul_add, smul_smul, show t⁻¹ / cs F t x w * t = (cs F t x w)⁻¹ by field_simp, div_eq_mul_inv]
    module
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by have := H.cs_pos; positivity), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (cs F t x w ^ 2)⁻¹), ← inv_pow]
  have a1 : t⁻¹ * (cs F t x w)⁻¹ * ‖prj x e‖ ≤ t⁻¹ * (102 / 100) * (11 * t ^ 2 * ‖w - p‖ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left c3 (by positivity)) ((norm_prj_le _ _).trans hen) (norm_nonneg _) (by positivity)
  have a1' : t⁻¹ * (102 / 100) * (11 * t ^ 2 * ‖w - p‖ ^ 2) = 1122 / 100 * t * ‖w - p‖ ^ 2 := by field_simp; ring
  have a2 : (cs F t x w)⁻¹ ^ 2 ≤ 105 / 100 := by nlinarith
  have a3 : |⟪F.dΨ ((t : ℂ) * w) (w - p), (x : Space)⟫_ℝ| ≤ 9 / 4 * t * ‖w - p‖ ^ 2 := by
    refine (H.zeta _).trans (le_of_eq (by ring))
  have a4 : ‖prj x (F.Ψ ((t : ℂ) * w))‖ ≤ 1 := by
    refine H.prjΨ.trans ?_
    have : t * ‖w - p‖ ≤ 1 / 100 * 1 := mul_le_mul H.t1 hr1 hr0 (by norm_num)
    linarith
  have a5 := mul_le_mul (mul_le_mul a2 a3 (abs_nonneg _) (by norm_num)) a4 (norm_nonneg _) (by positivity)
  have : 0 ≤ t * ‖w - p‖ ^ 2 := by positivity
  linarith

/-- `|gm|² = (1 − c²)/(t c)²`. -/
theorem gm_normsq : ‖gm F t x w‖ ^ 2 = (1 - cs F t x w ^ 2) / (t ^ 2 * cs F t x w ^ 2) := by
  rw [gm, norm_smul, mul_pow, norm_prj_sq, H.nΨ, Real.norm_eq_abs, sq_abs]
  change _ * (1 ^ 2 - cs F t x w ^ 2) = _
  have := H.cs_pos; have := H.t0
  field_simp

/-- `⟨gm, Dgm h⟩ = −⟨dΨ h, x⟩/(t c³)`. -/
theorem gm_pair_eq (h : ℂ) : ⟪gm F t x w, gmD F t x w h⟫_ℝ =
    -⟪F.dΨ ((t : ℂ) * w) h, (x : Space)⟫_ℝ / (t * cs F t x w ^ 3) := by
  have hc := H.cs_pos; have ht := H.t0
  rw [gmD_apply, gm, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_prj, inner_prj, real_inner_comm (F.dΨ ((t : ℂ) * w) h), inner_dΨ_Ψ F (by linarith [H.hw]), real_inner_self_eq_norm_sq, H.nΨ]
  change t⁻¹ / cs F t x w * ((cs F t x w)⁻¹ * (0 - cs F t x w * _)) -
    t⁻¹ / cs F t x w * ((cs F t x w ^ 2)⁻¹ * _ * (1 ^ 2 - cs F t x w * cs F t x w)) = _
  field_simp
  ring

theorem gm_pair (h : ℂ) : |⟪gm F t x w, gmD F t x w h⟫_ℝ -
    ⟪F.dΨ ((t : ℂ) * w) (w - p), F.dΨ ((t : ℂ) * w) h⟫_ℝ| ≤ 20 * t * ‖w - p‖ ^ 2 * ‖h‖ := by
  obtain ⟨e, he, hen⟩ := H.dsplit
  have ht := H.t0
  have hr0 := norm_nonneg (w - p)
  have hr1 := H.hr
  obtain ⟨c1, c2, c3⟩ := H.csinv
  have hc := H.cs_pos
  set L := F.dΨ ((t : ℂ) * w)
  have hz : ⟪L h, (x : Space)⟫_ℝ = -(t * ⟪L (w - p), L h⟫_ℝ + ⟪e, L h⟫_ℝ) := by
    have e1 : ⟪L h, (x : Space)⟫_ℝ = -⟪F.Ψ ((t : ℂ) * w) - x, L h⟫_ℝ := by
      have e2 := inner_dΨ_Ψ F (show |((t : ℂ) * w).im| < 1 by linarith [H.hw]) h
      rw [real_inner_comm] at e2
      rw [inner_sub_left, e2, real_inner_comm]; ring
    rw [e1, he, inner_add_left, real_inner_smul_left]
  have c4 : (cs F t x w)⁻¹ ^ 3 ≤ 107 / 100 := by
    have : (cs F t x w)⁻¹ ^ 3 ≤ (102 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) c3 3
    linarith
  have c5 : (cs F t x w)⁻¹ ^ 3 - 1 ≤ 7 * t ^ 2 * ‖w - p‖ ^ 2 := by
    set a := (cs F t x w)⁻¹
    have : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by ring
    rw [this]
    have h1 : a ^ 2 + a + 1 ≤ 32 / 10 := by nlinarith
    calc _ ≤ (2 * t ^ 2 * ‖w - p‖ ^ 2) * (32 / 10) := mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ ≤ _ := by have : 0 ≤ t ^ 2 * ‖w - p‖ ^ 2 := by positivity
                  linarith
  have c6 : 1 ≤ (cs F t x w)⁻¹ ^ 3 := one_le_pow₀ c2
  have key : ⟪gm F t x w, gmD F t x w h⟫_ℝ - ⟪L (w - p), L h⟫_ℝ =
      ((cs F t x w)⁻¹ ^ 3 - 1) * ⟪L (w - p), L h⟫_ℝ + (cs F t x w)⁻¹ ^ 3 * t⁻¹ * ⟪e, L h⟫_ℝ := by
    rw [H.gm_pair_eq, hz]; field_simp; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (cs F t x w)⁻¹ ^ 3 - 1 by linarith),
    abs_of_nonneg (show 0 ≤ (cs F t x w)⁻¹ ^ 3 * t⁻¹ by positivity)]
  have b1 : |⟪L (w - p), L h⟫_ℝ| ≤ (3 / 2 * ‖w - p‖) * (3 / 2 * ‖h‖) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_dΨ_apply_le F H.hw _) (norm_dΨ_apply_le F H.hw _) (norm_nonneg _) (by positivity))
  have b2 : |⟪e, L h⟫_ℝ| ≤ (11 * t ^ 2 * ‖w - p‖ ^ 2) * (3 / 2 * ‖h‖) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hen (norm_dΨ_apply_le F H.hw _) (norm_nonneg _) (by positivity))
  have d1 := mul_le_mul c5 b1 (abs_nonneg _) (by positivity)
  have d2 := mul_le_mul (mul_le_mul_of_nonneg_right c4 (inv_nonneg.mpr ht.le)) b2 (abs_nonneg _) (by positivity)
  have e2 : 107 / 100 * t⁻¹ * ((11 * t ^ 2 * ‖w - p‖ ^ 2) * (3 / 2 * ‖h‖)) = 17655 / 1000 * (t * ‖w - p‖ ^ 2 * ‖h‖) := by
    field_simp; ring
  rw [e2] at d2
  have e3 : 7 * t ^ 2 * ‖w - p‖ ^ 2 * (3 / 2 * ‖w - p‖ * (3 / 2 * ‖h‖)) = 63 / 4 * (t * ‖w - p‖) * (t * ‖w - p‖ ^ 2 * ‖h‖) := by ring
  rw [e3] at d1
  have e4 : t * ‖w - p‖ ≤ 1 / 100 := by nlinarith [H.t1]
  have e5 : 0 ≤ t * ‖w - p‖ ^ 2 * ‖h‖ := by positivity
  have e6 := mul_le_mul_of_nonneg_right e4 e5
  linarith

theorem gm_normsq_close : |‖gm F t x w‖ ^ 2 - ‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2| ≤ 60 * t * ‖w - p‖ ^ 3 := by
  have ht := H.t0
  have hr0 := norm_nonneg (w - p)
  have hr1 := H.hr
  obtain ⟨c1, c2, c3⟩ := H.csinv
  have hc := H.cs_pos
  set r := ‖w - p‖ with hr
  set D := F.Ψ ((t : ℂ) * w) - x with hD
  have hT := Ψ_taylor F H.hp H.hw
  rw [H.hx, ← mul_sub, norm_tmul ht.le] at hT
  have e2 : F.dΨ ((t : ℂ) * p) ((t : ℂ) * (w - p)) = t • F.dΨ ((t : ℂ) * p) (w - p) := by
    rw [← map_smul]; simp
  rw [e2] at hT
  set M := ‖F.dΨ ((t : ℂ) * p) (w - p)‖ with hM
  have hM1 : M ≤ 3 / 2 * r := norm_dΨ_apply_le F H.hp _
  have hD1 : ‖D‖ ≤ 3 / 2 * (t * r) := H.dnorm
  have k1 : |‖D‖ - t * M| ≤ 11 * (t * r) ^ 2 := by
    have := (abs_norm_sub_norm_le D (t • F.dΨ ((t : ℂ) * p) (w - p))).trans hT
    rwa [norm_smul, Real.norm_of_nonneg ht.le] at this
  have k2 : |‖D‖ ^ 2 - t ^ 2 * M ^ 2| ≤ 33 * (t * r) ^ 3 := by
    have e : ‖D‖ ^ 2 - t ^ 2 * M ^ 2 = (‖D‖ - t * M) * (‖D‖ + t * M) := by ring
    have hM0 : 0 ≤ M := norm_nonneg _
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖D‖ + t * M)]
    calc _ ≤ (11 * (t * r) ^ 2) * (3 * (t * r)) := mul_le_mul k1 (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hcD : cs F t x w = 1 - ‖D‖ ^ 2 / 2 := H.cs_eq
  have key : ‖gm F t x w‖ ^ 2 = t⁻¹ ^ 2 * (‖D‖ ^ 2 * ((1 + cs F t x w) / 2 * (cs F t x w)⁻¹ ^ 2)) := by
    have hDc : ‖D‖ ^ 2 = 2 * (1 - cs F t x w) := by rw [hcD]; ring
    rw [H.gm_normsq, hDc]; field_simp; ring
  set q := (1 + cs F t x w) / 2 * (cs F t x w)⁻¹ ^ 2 with hq
  have q1 : 0 ≤ q - 1 ∧ q - 1 ≤ 5 * (t * r) ^ 2 := by
    set a := (cs F t x w)⁻¹ with ha
    have hac : cs F t x w = a⁻¹ := by rw [ha, inv_inv]
    have e : q - 1 = (a - 1) * (a + 2) / 2 := by
      rw [hq, hac]; have : a ≠ 0 := by positivity
      field_simp; ring
    have e1 : 2 * t ^ 2 * r ^ 2 = 2 * (t * r) ^ 2 := by ring
    rw [e1] at c1
    rw [e]
    refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num), ?_⟩
    rw [div_le_iff₀ (by norm_num)]
    calc (a - 1) * (a + 2) ≤ (2 * (t * r) ^ 2) * 4 := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (t * r)]
  have k3 : |‖D‖ ^ 2 * q - ‖D‖ ^ 2| ≤ (t * r) ^ 3 := by
    have e : ‖D‖ ^ 2 * q - ‖D‖ ^ 2 = ‖D‖ ^ 2 * (q - 1) := by ring
    rw [e, abs_of_nonneg (mul_nonneg (sq_nonneg _) q1.1)]
    have htr : t * r ≤ 1 / 100 := by nlinarith [H.t1]
    have htr0 : 0 ≤ t * r := by positivity
    calc _ ≤ (3 / 2 * (t * r)) ^ 2 * (5 * (t * r) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD1 2) q1.2 q1.1 (by positivity)
      _ = (45 / 4 * (t * r)) * (t * r) ^ 3 := by ring
      _ ≤ 1 * (t * r) ^ 3 := by gcongr; linarith
      _ = _ := one_mul _
  have e3 : ‖gm F t x w‖ ^ 2 - M ^ 2 = t⁻¹ ^ 2 * ((‖D‖ ^ 2 * q - ‖D‖ ^ 2) + (‖D‖ ^ 2 - t ^ 2 * M ^ 2)) := by
    rw [key]; field_simp; ring
  rw [e3, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ t⁻¹ ^ 2 * ((t * r) ^ 3 + 33 * (t * r) ^ 3) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k3 k2)) (by positivity)
    _ = 34 * t * r ^ 3 := by field_simp; ring
    _ ≤ _ := by have : 0 ≤ t * r ^ 3 := by positivity
                linarith

end Nr

end Paper3.SqrtLimit.X.PieceAux
