import SqrtLower.G.Sphere
import SqrtLower.G.TriAlg

/-!
# Node G, part 4: Girard's formula

For unit vectors `x₁, x₂, x₃` with `D = ⟪x₁ × x₂, x₃⟫ ≠ 0`, the closed spherical triangle
`Δ = {y : ⟪nᵢ, y⟫ ≥ 0}` has area `A₁ + A₂ + A₃ − π`. Proof: with the open
hemispheres `Uᵢ = {⟪nᵢ, y⟫ < 0}`, `Δ = (U₁ ∪ U₂ ∪ U₃)ᶜ`; `σ(Uᵢ) = 2π`, `Uᵢ ∩ Uⱼ` is the lune at the
common vertex, of area `2A`; `U₁ ∩ U₂ ∩ U₃ = −int Δ` has the area of `Δ` (antipodal invariance,
great circles null). Inclusion–exclusion gives `4π − σ(Δ) = 6π − 2ΣA + σ(Δ)`.
-/

noncomputable section

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (sphereArea sphereArea_total)
open SphericalLogEnergy.Strain (cr sphAngle sphAngle_eq_pi_sub)

lemma cont_inner (n : Space) : Continuous fun y : Point => ⟪n, (y : Space)⟫ :=
  continuous_const.inner continuous_subtype_val

/-- The vertex as a point of `S²`. -/
def pt (x : Space) (h : ‖x‖ = 1) : Point := ⟨x, mem_sphere_zero_iff_norm.2 h⟩

lemma neg_set (n : Space) :
    {y : Point | ⟪n, (y : Space)⟫ < 0} = {y : Point | 0 < ⟪-n, (y : Space)⟫} := by
  ext y; simp [inner_neg_left]

/-- **Girard's formula.** -/
theorem girard (q : Point) {x₁ x₂ x₃ : Space} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1)
    (hD : tripD x₁ x₂ x₃ ≠ 0) :
    (sphereArea q).real {y : Point |
        0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₂ x₃, (y : Space)⟫ ∧ 0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₃ x₁, (y : Space)⟫ ∧
        0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₁ x₂, (y : Space)⟫} =
      sphAngle x₂ x₁ x₃ + sphAngle x₁ x₂ x₃ + sphAngle x₁ x₃ x₂ - π := by
  set D := tripD x₁ x₂ x₃ with hDdef
  set c₁ := cr x₂ x₃
  set c₂ := cr x₃ x₁
  set c₃ := cr x₁ x₂
  set n₁ := D • c₁ with hn₁
  set n₂ := D • c₂ with hn₂
  set n₃ := D • c₃ with hn₃
  have hn : ∀ (c : Space) (y : Space), D * ⟪c, y⟫ = ⟪D • c, y⟫ := fun c y => by
    rw [real_inner_smul_left]
  simp only [hn]
  -- orthogonality and non-vanishing
  have o : ∀ (x c : Space), ⟪c, x⟫ = 0 → ⟪x, -(D • c)⟫ = 0 := fun x c h => by
    rw [inner_neg_right, inner_smul_right, real_inner_comm, h, mul_zero, neg_zero]
  have o21 : ⟪x₂, -n₁⟫ = 0 := o _ _ (inner_cr_left _ _)
  have o31 : ⟪x₃, -n₁⟫ = 0 := o _ _ (inner_cr_right _ _)
  have o32 : ⟪x₃, -n₂⟫ = 0 := o _ _ (inner_cr_left _ _)
  have o12 : ⟪x₁, -n₂⟫ = 0 := o _ _ (inner_cr_right _ _)
  have o13 : ⟪x₁, -n₃⟫ = 0 := o _ _ (inner_cr_left _ _)
  have o23 : ⟪x₂, -n₃⟫ = 0 := o _ _ (inner_cr_right _ _)
  have nz : ∀ (c x : Space), ⟪c, x⟫ = D → -(D • c) ≠ 0 := fun c x h h0 => by
    have : D • c = 0 := neg_eq_zero.mp h0
    have h' : ⟪D • c, x⟫ = D * D := by rw [real_inner_smul_left, h]
    rw [this, inner_zero_left] at h'
    exact hD (mul_self_eq_zero.mp h'.symm)
  have nz₁ : -n₁ ≠ 0 := nz _ _ (tripD_cyc₁ x₁ x₂ x₃)
  have nz₂ : -n₂ ≠ 0 := nz _ _ (tripD_cyc₂ x₁ x₂ x₃)
  have nz₃ : -n₃ ≠ 0 := nz _ x₃ rfl
  have ang : ∀ a b : Space, InnerProductGeometry.angle (-(D • a)) (-(D • b)) =
      InnerProductGeometry.angle a b := fun a b => by
    rw [InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_smul_smul hD]
  set P₁ := pt x₁ h₁
  set P₂ := pt x₂ h₂
  set P₃ := pt x₃ h₃
  -- the sets
  obtain ⟨U₁, hU₁⟩ : ∃ U, U = {y : Point | ⟪n₁, (y : Space)⟫ < 0} := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U, U = {y : Point | ⟪n₂, (y : Space)⟫ < 0} := ⟨_, rfl⟩
  obtain ⟨U₃, hU₃⟩ : ∃ U, U = {y : Point | ⟪n₃, (y : Space)⟫ < 0} := ⟨_, rfl⟩
  have mU : ∀ n : Space, MeasurableSet {y : Point | ⟪n, (y : Space)⟫ < 0} := fun n =>
    (isOpen_lt (cont_inner n) continuous_const).measurableSet
  set μ := sphereArea q
  -- hemispheres
  have a1 : μ.real U₁ = 2 * π := by rw [hU₁, neg_set]; exact hemi_area q P₂ o21 nz₁
  have a2 : μ.real U₂ = 2 * π := by rw [hU₂, neg_set]; exact hemi_area q P₃ o32 nz₂
  have a3 : μ.real U₃ = 2 * π := by rw [hU₃, neg_set]; exact hemi_area q P₁ o13 nz₃
  -- lunes
  have lu : ∀ a b : Space, {y : Point | ⟪a, (y : Space)⟫ < 0} ∩ {y : Point | ⟪b, (y : Space)⟫ < 0} =
      {y : Point | 0 < ⟪-a, (y : Space)⟫ ∧ 0 < ⟪-b, (y : Space)⟫} := fun a b => by
    ext y; simp [inner_neg_left]
  have l12 : μ.real (U₁ ∩ U₂) = 2 * sphAngle x₁ x₃ x₂ := by
    rw [hU₁, hU₂, lu, lune_area q P₃ o31 o32 nz₁ nz₂, ang, sphAngle_eq_pi_sub h₁ h₃ h₂]
  have l23 : μ.real (U₂ ∩ U₃) = 2 * sphAngle x₂ x₁ x₃ := by
    rw [hU₂, hU₃, lu, lune_area q P₁ o12 o13 nz₂ nz₃, ang, sphAngle_eq_pi_sub h₂ h₁ h₃]
  have l13 : μ.real (U₁ ∩ U₃) = 2 * sphAngle x₁ x₂ x₃ := by
    have e : sphAngle x₁ x₂ x₃ = sphAngle x₃ x₂ x₁ := by
      unfold sphAngle; exact InnerProductGeometry.angle_comm _ _
    rw [hU₁, hU₃, lu, lune_area q P₂ o21 o23 nz₁ nz₃, ang, e, sphAngle_eq_pi_sub h₃ h₂ h₁,
      InnerProductGeometry.angle_comm c₃ c₁]
  -- the triple intersection and the interior
  obtain ⟨A, hA⟩ : ∃ A : Set Space, A = {v | 0 < ⟪n₁, v⟫ ∧ 0 < ⟪n₂, v⟫ ∧ 0 < ⟪n₃, v⟫} := ⟨_, rfl⟩
  have mA : MeasurableSet A := by
    have h : ∀ n : Space, IsOpen {v : Space | 0 < ⟪n, v⟫} := fun n =>
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    rw [hA]
    exact ((h n₁).inter ((h n₂).inter (h n₃))).measurableSet
  have htrip : U₁ ∩ U₂ ∩ U₃ = {y : Point | -(y : Space) ∈ A} := by
    rw [hU₁, hU₂, hU₃, hA]; ext y; simp [inner_neg_right, and_assoc]
  have t123 : μ.real (U₁ ∩ U₂ ∩ U₃) = μ.real {y : Point | (y : Space) ∈ A} := by
    rw [htrip]; exact area_neg q mA
  obtain ⟨Δ, hΔ⟩ : ∃ S, S = {y : Point | 0 ≤ ⟪n₁, (y : Space)⟫ ∧ 0 ≤ ⟪n₂, (y : Space)⟫ ∧
      0 ≤ ⟪n₃, (y : Space)⟫} := ⟨_, rfl⟩
  rw [← hΔ]
  have hG : ∀ (p : Point) (n : Space), ⟪(p : Space), -n⟫ = 0 → -n ≠ 0 →
      μ {y : Point | ⟪n, (y : Space)⟫ = 0} = 0 := by
    intro p n h1 h2
    have := great_circle_null q p h1 h2
    have e : {y : Point | ⟪-n, (y : Space)⟫ = 0} = {y : Point | ⟪n, (y : Space)⟫ = 0} := by
      ext y; simp [inner_neg_left]
    rwa [e] at this
  have hΔA : μ.real Δ = μ.real {y : Point | (y : Space) ∈ A} := by
    apply measureReal_congr
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := {y : Point | ⟪n₁, (y : Space)⟫ = 0} ∪
        {y : Point | ⟪n₂, (y : Space)⟫ = 0} ∪ {y : Point | ⟪n₃, (y : Space)⟫ = 0}) ?_ ?_
      · intro y hy
        rw [hΔ, hA] at hy
        simp only [mem_sdiff, mem_setOf_eq, not_and_or, not_lt] at hy
        obtain ⟨⟨k1, k2, k3⟩, h⟩ := hy
        simp only [mem_union, mem_setOf_eq]
        rcases h with h | h | h
        · exact Or.inl (Or.inl (le_antisymm h k1))
        · exact Or.inl (Or.inr (le_antisymm h k2))
        · exact Or.inr (le_antisymm h k3)
      · exact measure_union_null (measure_union_null (hG P₂ n₁ o21 nz₁) (hG P₃ n₂ o32 nz₂))
          (hG P₁ n₃ o13 nz₃)
    · have e : {y : Point | (y : Space) ∈ A} \ Δ = ∅ := by
        ext y
        rw [hΔ, hA]
        simp only [mem_sdiff, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2, h3⟩, h⟩
        exact h ⟨h1.le, h2.le, h3.le⟩
      rw [e, measure_empty]
  -- the complement and inclusion–exclusion
  have hcomp : Δ = (U₁ ∪ U₂ ∪ U₃)ᶜ := by
    rw [hΔ, hU₁, hU₂, hU₃]; ext y; simp [not_lt, and_assoc]
  have mU₁ : MeasurableSet U₁ := hU₁ ▸ mU n₁
  have mU₂ : MeasurableSet U₂ := hU₂ ▸ mU n₂
  have mU₃ : MeasurableSet U₃ := hU₃ ▸ mU n₃
  have hc : μ.real Δ = 4 * π - μ.real (U₁ ∪ U₂ ∪ U₃) := by
    rw [hcomp, measureReal_compl ((mU₁.union mU₂).union mU₃), sphereArea_total]
  have ie1 := measureReal_union_add_inter (μ := μ) (s := U₁ ∪ U₂) mU₃
  have ie2 := measureReal_union_add_inter (μ := μ) (s := U₁) mU₂
  have ie3 := measureReal_union_add_inter (μ := μ) (s := U₁ ∩ U₃) (mU₂.inter mU₃)
  have e1 : (U₁ ∪ U₂) ∩ U₃ = U₁ ∩ U₃ ∪ U₂ ∩ U₃ := union_inter_distrib_right _ _ _
  have e2 : U₁ ∩ U₃ ∩ (U₂ ∩ U₃) = U₁ ∩ U₂ ∩ U₃ := by
    ext y; simp only [mem_inter_iff]; tauto
  rw [e1] at ie1
  rw [e2, t123, ← hΔA] at ie3
  linarith

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
