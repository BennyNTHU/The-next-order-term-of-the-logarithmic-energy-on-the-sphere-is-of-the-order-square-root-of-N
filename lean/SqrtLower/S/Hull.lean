import SqrtLower.K.G1
import SqrtLower.NodeG

/-!
# Node S, part 1: bad and good regions meet only near vertices of bad faces

The facts about `∂W`, in a form without boundaries or arc length.

* `shared_vertex`: two faces of `T` whose regions meet share a vertex (the facets of the generic
  rescaling are strictly exposed).
* `mixed_near`: a point of a good region and of a bad region is within chord `4ρ₀` of a vertex of
  the bad face (`g1`).
* `clopen_W`: a preconnected subset of `S²` that avoids the chord caps `K` of radius `4ρ₀` around the
  vertices of bad faces and meets `W` lies in `W` (`W` and the union of the good regions are closed,
  cover `S²` and meet only inside `K`).
-/

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

local notation "∠" => InnerProductGeometry.angle

/-! ## 1. Shared vertices -/

open Smale7.ErrorControl.RouteAGL (Bary OnTri genericRescale genericRescale_spec exists_goodRescale
  rescale rescale_inv onTri_of_rescale tri_normal hpos_rescale has4_fin mem_surfTri
  region_same_point inner_Bary) in
/-- **Two faces whose regions meet share a vertex.** -/
theorem shared_vertex {Z : Fin N → Space} (hZ : HullConfig Z) {t t' : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (ht' : t' ∈ T Z) {x : Space} (hx : x ∈ region Z t) (hx' : x ∈ region Z t') :
    ∃ w, MemT w t ∧ MemT w t' := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ1 hinj hpos)
  have hy0 := hy.1
  set Z' := rescale Z y with hZ'
  have hs := (mem_surfTri.mp ht).2.2
  have hs' := (mem_surfTri.mp ht').2.2
  rw [he] at hs hs'
  have hyi : ∀ i, 0 < (fun i => (y i)⁻¹) i := fun i => inv_pos.mpr (hy0 i)
  have back := rescale_inv (Z := Z) hy0
  have hpos' := hpos_rescale hy0 hpos
  obtain ⟨a, b, hp⟩ := hx
  obtain ⟨a', b', hp'⟩ := hx'
  rw [← back] at hp hp'
  obtain ⟨a₂, b₂, hp₂, -⟩ := onTri_of_rescale hyi hp
  obtain ⟨a₂', b₂', hp₂', -⟩ := onTri_of_rescale hyi hp'
  obtain ⟨u, -, hsu, h0, hju, hku, hlt⟩ := tri_normal hpos' (has4_fin hN) hs
  obtain ⟨u', -, hsu', h0', hju', hku', -⟩ := tri_normal hpos' (has4_fin hN) hs'
  have hB := region_same_point (Z := Z') ⟨u, hju, hku, h0, hsu⟩ ⟨u', hju', hku', h0', hsu'⟩ hp₂ hp₂'
  have e1 : ⟪u, Bary Z' t a₂ b₂⟫ = ⟪u, Z' t.1⟫ := by rw [inner_Bary, hju, hku]; ring
  rw [hB, inner_Bary] at e1
  by_contra hno
  push Not at hno
  have hv : ∀ m, MemT m t' → ⟪u, Z' m⟫ < ⟪u, Z' t.1⟫ := by
    intro m hm
    refine hlt m ?_ ?_ ?_
    · rintro rfl; exact hno _ (Or.inl rfl) hm
    · rintro rfl; exact hno _ (Or.inr (Or.inl rfl)) hm
    · rintro rfl; exact hno _ (Or.inr (Or.inr rfl)) hm
  have g1 := hv _ (Or.inl rfl)
  have g2 := hv _ (Or.inr (Or.inl rfl))
  have g3 := hv _ (Or.inr (Or.inr rfl))
  obtain ⟨ha, hb, hab, -⟩ := hp₂'
  set h := ⟪u, Z' t.1⟫
  set m := min (h - ⟪u, Z' t'.1⟫) (min (h - ⟪u, Z' t'.2.1⟫) (h - ⟪u, Z' t'.2.2⟫))
  have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have k1 : m ≤ h - ⟪u, Z' t'.1⟫ := min_le_left _ _
  have k2 : m ≤ h - ⟪u, Z' t'.2.1⟫ := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : m ≤ h - ⟪u, Z' t'.2.2⟫ := (min_le_right _ _).trans (min_le_right _ _)
  have l1 := mul_le_mul_of_nonneg_left k1 (by linarith : (0 : ℝ) ≤ 1 - a₂' - b₂')
  have l2 := mul_le_mul_of_nonneg_left k2 ha
  have l3 := mul_le_mul_of_nonneg_left k3 hb
  nlinarith

/-! ## 2. Mixed points -/

/-- Chord at most angle, for unit vectors. -/
theorem chord_le_angle {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ≤ ∠ x y := by
  have h := norm_sub_sq_unit hx hy
  have hc := one_sub_sq_div_two_le_cos (x := ∠ x y)
  have h0 := InnerProductGeometry.angle_nonneg x y
  nlinarith [norm_nonneg (x - y)]

/-- The vertices of the bad faces. -/
noncomputable def badVIdx (Z : Fin N → Space) : Finset (Fin N) :=
  (badTris Z).biUnion fun t => {t.1, t.2.1, t.2.2}

theorem card_badVIdx (Z : Fin N → Space) : (badVIdx Z).card ≤ 3 * (badTris Z).card := by
  unfold badVIdx
  refine (card_biUnion_le).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun t _ => card_le_three

theorem mem_badVIdx {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ badTris Z) {w : Fin N}
    (hw : MemT w t) : w ∈ badVIdx Z := by
  refine mem_biUnion.mpr ⟨t, ht, ?_⟩
  rcases hw with rfl | rfl | rfl <;> simp

/-- The caps `K`: points within chord `4ρ₀` of a vertex of a bad face. -/
def capK (Z : Fin N → Space) : Set Point :=
  {x | ∃ v ∈ badVIdx Z, ‖(x : Space) - Z v‖ ≤ 4 * rho0 N}

/-- `W` on `S²`. -/
def Wp (Z : Fin N → Space) : Set Point := Subtype.val ⁻¹' badSet Z

/-- The union of the good regions on `S²`. -/
def Gp (Z : Fin N → Space) : Set Point :=
  ⋃ t ∈ (T Z).filter (fun t => triSq Z t ≤ etaS ^ 2), regionP Z t

theorem isClosed_regionP {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) : IsClosed (regionP Z t) := by
  rw [NodeGAux.regionP_eq hZ ht]
  have h : ∀ c : Space, IsClosed {y : Point | 0 ≤ NodeGAux.DT Z t * ⟪c, (y : Space)⟫} := fun c =>
    isClosed_le continuous_const (continuous_const.mul (NodeGAux.cont_inner c))
  exact (h _).inter ((h _).inter (h _))

theorem isClosed_Wp {Z : Fin N → Space} (hZ : HullConfig Z) : IsClosed (Wp Z) := by
  have : Wp Z = ⋃ t ∈ badTris Z, regionP Z t := by
    ext x; simp [Wp, badSet, regionP]
  rw [this]
  exact isClosed_biUnion_finset fun _ ht => isClosed_regionP hZ (Finset.mem_filter.mp ht).1

theorem isClosed_Gp {Z : Fin N → Space} (hZ : HullConfig Z) : IsClosed (Gp Z) :=
  isClosed_biUnion_finset fun _ ht => isClosed_regionP hZ (Finset.mem_filter.mp ht).1

/-- Every point of `S²` is in `W` or in a good region. -/
theorem cover_WG {Z : Fin N → Space} (hZ : HullConfig Z) (x : Point) : x ∈ Wp Z ∨ x ∈ Gp Z := by
  obtain ⟨t, ht, hx⟩ := Smale7.ErrorControl.RouteAGL.surf_cover hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1
    (mem_sphere_zero_iff_norm.mp x.2)
  by_cases hg : triSq Z t ≤ etaS ^ 2
  · right; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨ht, hg⟩) hx
  · left
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, lt_of_not_ge hg⟩, hx⟩

/-- **Mixed points lie in `K`.** -/
theorem mixed_near {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {x : Point}
    (hW : x ∈ Wp Z) (hG : x ∈ Gp Z) : x ∈ capK Z := by
  obtain ⟨t', ht', hx'⟩ := Set.mem_iUnion₂.mp hW
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp hG
  have ht'T := (Finset.mem_filter.mp ht').1
  obtain ⟨htT, hg⟩ := Finset.mem_filter.mp ht
  obtain ⟨w, hwt, hwt'⟩ := shared_vertex hZ htT ht'T hx hx'
  refine ⟨w, mem_badVIdx ht' hwt', ?_⟩
  exact (chord_le_angle (mem_sphere_zero_iff_norm.mp x.2) (hZ.2.1 w)).trans (g1 N Z hZ hρ t htT hg _ hx w hwt)

/-- **`W` is clopen away from `K`.** -/
theorem clopen_W {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {P : Set Point}
    (hP : IsPreconnected P) (hK : ∀ x ∈ P, x ∉ capK Z) (hW : ∃ x ∈ P, x ∈ Wp Z) : P ⊆ Wp Z := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hP (Wp Z) (Gp Z) (isClosed_Wp hZ)
    (isClosed_Gp hZ) (fun x _ => cover_WG hZ x)
    (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxP, hxW, hxG⟩ =>
      hK x hxP (mixed_near hZ hρ hxW hxG)) with h | h
  · exact h
  · obtain ⟨x, hxP, hxW⟩ := hW
    exact absurd (mixed_near hZ hρ hxW (h hxP)) (hK x hxP)

end SphericalLogEnergy.Strain.SqrtLower
