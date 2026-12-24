import SqrtLimit.X.Piece.Flat

/-!
# X1, part 3: the gnomonic coordinate at a point of the sphere

`prj x : ℝ³ → ℂ` is the orthogonal projection onto `x^⊥` in Chandler's coordinates; `flatCoordinate ρ x y = (ρ/⟨y,x⟩) prj x y`
(`flat_eq`). `gn` is the inverse map `ℂ → S²`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector

/-- Orthogonal projection onto `x^⊥ ≅ ℂ`. -/
def prj (x : Point) : Space →L[ℝ] ℂ :=
  ((tangentPlane (-x)).symm.toContinuousLinearEquiv : _ →L[ℝ] ℂ).comp ((ℝ ∙ ((-x : Point) : Space))ᗮ.orthogonalProjectionOnto)

theorem prj_apply (x : Point) (v : Space) :
    prj x v = (tangentPlane (-x)).symm ((ℝ ∙ ((-x : Point) : Space))ᗮ.orthogonalProjectionOnto v) := rfl

/-- The inverse of `prj x` on `x^⊥`. -/
def lft (x : Point) (g : ℂ) : Space := (tangentPlane (-x) g : Space)

theorem inner_self_pt (x : Point) : ⟪(x : Space), (x : Space)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

theorem proj_coe (x : Point) (v : Space) :
    (((ℝ ∙ ((-x : Point) : Space))ᗮ.orthogonalProjectionOnto v : _) : Space) = v - ⟪v, (x : Space)⟫_ℝ • (x : Space) := by
  have h := Submodule.starProjection_orthogonal_val (K := ℝ ∙ ((-x : Point) : Space)) v
  rw [Submodule.starProjection_apply] at h
  rw [h, Submodule.starProjection_singleton]
  simp only [coe_neg_sphere, inner_neg_left, norm_neg, norm_eq_of_mem_sphere, smul_neg, one_pow]
  rw [real_inner_comm]
  simp

theorem lft_prj (x : Point) (v : Space) : lft x (prj x v) = v - ⟪v, (x : Space)⟫_ℝ • (x : Space) := by
  rw [lft, prj_apply, LinearIsometryEquiv.apply_symm_apply, proj_coe]

theorem inner_prj (x : Point) (v w : Space) :
    ⟪prj x v, prj x w⟫_ℝ = ⟪v, w⟫_ℝ - ⟪v, (x : Space)⟫_ℝ * ⟪w, (x : Space)⟫_ℝ := by
  rw [prj_apply, prj_apply, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner, proj_coe, proj_coe]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_self_pt,
    real_inner_comm (x : Space)]
  ring

theorem norm_prj_sq (x : Point) (v : Space) : ‖prj x v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, (x : Space)⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_prj, real_inner_self_eq_norm_sq]; ring

theorem norm_prj_le (x : Point) (v : Space) : ‖prj x v‖ ≤ ‖v‖ := by
  have := norm_prj_sq x v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by nlinarith [sq_nonneg ⟪v, (x : Space)⟫_ℝ])

theorem prj_self (x : Point) : prj x x = 0 := by
  have := norm_prj_sq x x
  rw [inner_self_pt, norm_eq_of_mem_sphere] at this
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

theorem lft_inner (x : Point) (g : ℂ) : ⟪lft x g, (x : Space)⟫_ℝ = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (tangentPlane (-x) g).property
  have h2 : ⟪lft x g, -(x : Space)⟫_ℝ = 0 := h
  rwa [inner_neg_right, neg_eq_zero] at h2

theorem norm_lft (x : Point) (g : ℂ) : ‖lft x g‖ = ‖g‖ := by
  rw [lft, ← Submodule.coe_norm, LinearIsometryEquiv.norm_map]

theorem prj_lft (x : Point) (g : ℂ) : prj x (lft x g) = g := by
  rw [prj_apply, lft, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, LinearIsometryEquiv.symm_apply_apply]

/-- The gnomonic coordinate. -/
theorem flat_eq {ρ : ℝ} {x y : Point} (h : 0 < ⟪(y : Space), (x : Space)⟫_ℝ) :
    flatCoordinate ρ x y = (ρ / ⟪(y : Space), (x : Space)⟫_ℝ) • prj x y := by
  set c := ⟪(y : Space), (x : Space)⟫_ℝ with hc
  have e1 : centeredCoord x y = (1 / (1 + c)) • prj x y := by
    unfold centeredCoord coordinateExtension stereoToFun
    rw [prj_apply, map_smul, map_smul, smul_smul]
    congr 1
    rw [coe_neg_sphere, innerSL_apply_apply, inner_neg_left, real_inner_comm, ← hc]
    rw [sub_neg_eq_add]
    have : 1 + c ≠ 0 := by positivity
    field_simp
  have hn : ‖prj x y‖ ^ 2 = 1 - c ^ 2 := by rw [norm_prj_sq, norm_eq_of_mem_sphere]; ring
  have e2 : ‖centeredCoord x y‖ ^ 2 = (1 - c) / (1 + c) := by
    rw [e1, norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs]; field_simp; ring
  rw [flatCoordinate, gnomonic, e2, e1, smul_smul]
  congr 1
  have : 1 - (1 - c) / (1 + c) = 2 * c / (1 + c) := by field_simp; ring
  rw [this]; field_simp

/-- The inverse of the gnomonic coordinate, at scale `t = 1/ρ`. -/
def gnS (t : ℝ) (x : Point) (g : ℂ) : Space := (√(1 + t ^ 2 * ‖g‖ ^ 2))⁻¹ • ((x : Space) + t • lft x g)

theorem norm_num_sq (t : ℝ) (x : Point) (g : ℂ) : ‖(x : Space) + t • lft x g‖ ^ 2 = 1 + t ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, lft_inner, norm_smul, norm_lft, norm_eq_of_mem_sphere,
    mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem norm_gnS (t : ℝ) (x : Point) (g : ℂ) : ‖gnS t x g‖ = 1 := by
  have h : 0 < 1 + t ^ 2 * ‖g‖ ^ 2 := by positivity
  rw [gnS, norm_smul, show ‖(x : Space) + t • lft x g‖ = √(1 + t ^ 2 * ‖g‖ ^ 2) by
    rw [← norm_num_sq t x g, Real.sqrt_sq (norm_nonneg _)], Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

def gn (t : ℝ) (x : Point) (g : ℂ) : Point := ⟨gnS t x g, mem_sphere_zero_iff_norm.mpr (norm_gnS t x g)⟩

theorem gn_inner (t : ℝ) (x : Point) (g : ℂ) : ⟪(gn t x g : Space), (x : Space)⟫_ℝ = (√(1 + t ^ 2 * ‖g‖ ^ 2))⁻¹ := by
  change ⟪gnS t x g, _⟫_ℝ = _
  rw [gnS, real_inner_smul_left, inner_add_left, inner_self_pt, real_inner_smul_left, lft_inner]; ring

theorem gn_inner_pos (t : ℝ) (x : Point) (g : ℂ) : 0 < ⟪(gn t x g : Space), (x : Space)⟫_ℝ := by
  rw [gn_inner]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem flat_gn {t : ℝ} (ht : 0 < t) (x : Point) (g : ℂ) : flatCoordinate t⁻¹ x (gn t x g) = g := by
  rw [flat_eq (gn_inner_pos t x g), gn_inner]
  change _ • prj x (gnS t x g) = g
  have h : 0 < √(1 + t ^ 2 * ‖g‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [gnS, map_smul, map_add, prj_self, map_smul, prj_lft, zero_add, smul_smul, smul_smul]
  rw [show t⁻¹ / (√(1 + t ^ 2 * ‖g‖ ^ 2))⁻¹ * (√(1 + t ^ 2 * ‖g‖ ^ 2))⁻¹ * t = 1 by field_simp, one_smul]

theorem gn_flat {t : ℝ} (ht : 0 < t) {x y : Point} (h : 0 < ⟪(y : Space), (x : Space)⟫_ℝ) :
    gn t x (flatCoordinate t⁻¹ x y) = y := by
  apply Subtype.ext
  change gnS t x _ = _
  set c := ⟪(y : Space), (x : Space)⟫_ℝ with hc
  have hn : ‖prj x y‖ ^ 2 = 1 - c ^ 2 := by rw [norm_prj_sq, norm_eq_of_mem_sphere]; ring
  have e : 1 + t ^ 2 * ‖(t⁻¹ / c) • prj x y‖ ^ 2 = (c⁻¹) ^ 2 := by
    rw [norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs]; field_simp; ring
  have hl : lft x ((t⁻¹ / c) • prj x y) = (t⁻¹ / c) • lft x (prj x y) := by
    unfold lft; rw [map_smul]; rfl
  rw [flat_eq h, gnS, e, Real.sqrt_sq (by positivity), hl, lft_prj, inv_inv, smul_add, smul_smul, smul_smul, ← hc,
    show c * t * (t⁻¹ / c) = 1 by field_simp, one_smul]
  abel

theorem gnS_contDiff (t : ℝ) (x : Point) : ContDiff ℝ 1 (gnS t x) := by
  have h1 : ContDiff ℝ 1 (lft x) := (Submodule.subtypeL _).contDiff.comp (tangentPlane (-x)).toContinuousLinearEquiv.contDiff
  have h2 : ContDiff ℝ 1 fun g : ℂ => √(1 + t ^ 2 * ‖g‖ ^ 2) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt fun g => by positivity
  have h3 : ContDiff ℝ 1 fun g : ℂ => t • lft x g := h1.const_smul t
  exact (h2.inv fun g => (Real.sqrt_pos.mpr (by positivity)).ne').smul (contDiff_const.add h3)

theorem gn_continuous (t : ℝ) (x : Point) : Continuous (gn t x) := (gnS_contDiff t x).continuous.subtype_mk _

/-- In a clipped cell the trial potential is the ray profile of the gnomonic coordinate. -/
theorem trialPot_gn {N : ℕ} (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) {y : Point}
    (hy : y ∈ voronoiCell X i) (hc : y ∈ sphericalClip (X i) (densityScale N) clipRadius) :
    Excess.trialPot X y = Tfl (siteSet X i (densityScale N)) (flatCoordinate (densityScale N) (X i) y) := by
  rw [Excess.trialPot_eq hN, placedTrial_on_cell hN (Excess.injective_of_separated hN hs) hs hy, cellTrial, if_pos hc]
  rfl

end Paper3.SqrtLimit.X.PieceAux
