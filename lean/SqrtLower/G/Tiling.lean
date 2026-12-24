import SqrtLower.G.Girard
import SqrtLower.AssemblyBasic

/-!
# Node G, part 5: the faces of the hull

For a hull configuration and a face `t ∈ T Z`: the face is non-degenerate (`tripD_T`), its region
is the closed spherical triangle cut out by three half-spaces (`regionP_eq`), hence measurable,
with area the spherical excess (`area_regionP`, Girard). The regions tile `S²` up to the null set
of the great circles through the edges (`tiling`).
-/

noncomputable section

open MeasureTheory Real Set Metric Finset
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (sphereArea)
open SphericalLogEnergy.Strain (cr sphAngle oppPair_fst)
open Smale7.ErrorControl.RouteAGL (region OnTri)

variable {N : ℕ} {Z : Fin N → Space}

/-- The triple product of a face. -/
abbrev DT (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) : ℝ := tripD (Z t.1) (Z t.2.1) (Z t.2.2)

/-- **Faces are non-degenerate.** -/
lemma tripD_T (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) : DT Z t ≠ 0 := by
  obtain ⟨u, hu2, hu3, hp, -⟩ :=
    Smale7.ErrorControl.RouteAGL.surfTri_weak hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 ht
  obtain ⟨n12, n23, n13⟩ := T_ne hZ ht
  exact tripD_ne_zero (hZ.2.1 _) (hZ.2.1 _) (hZ.2.1 _) n12 n13 n23 hu2 hu3 hp

/-- The closed spherical triangle as an intersection of three closed half-spaces. -/
def halfP (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) : Set Point :=
  {y | 0 ≤ DT Z t * ⟪cr (Z t.2.1) (Z t.2.2), (y : Space)⟫ ∧
    0 ≤ DT Z t * ⟪cr (Z t.2.2) (Z t.1), (y : Space)⟫ ∧ 0 ≤ DT Z t * ⟪cr (Z t.1) (Z t.2.1), (y : Space)⟫}

lemma regionP_eq (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    regionP Z t = halfP Z t := by
  ext y
  exact mem_region_iff (V := Z) (tripD_T hZ ht) (mem_sphere_zero_iff_norm.mp y.2)

lemma measurableSet_regionP (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    MeasurableSet (regionP Z t) := by
  rw [regionP_eq hZ ht]
  have h : ∀ c : Space, IsClosed {y : Point | 0 ≤ DT Z t * ⟪c, (y : Space)⟫} := fun c =>
    isClosed_le continuous_const (continuous_const.mul (cont_inner c))
  exact ((h _).inter ((h _).inter (h _))).measurableSet

/-- **Girard for a face:** `σ(t̂) = Σ_{v ∈ t} A_t(v) − π`. -/
lemma area_regionP (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    areaS.real (regionP Z t) = excess Z t := by
  rw [regionP_eq hZ ht, halfP, areaS, girard pole (hZ.2.1 _) (hZ.2.1 _) (hZ.2.1 _) (tripD_T hZ ht)]
  unfold excess vsum sphAngleAt
  rw [oppPair_fst, oppPair_snd' ht, oppPair_thd' ht]

/-- A great circle through a unit vector is null. -/
lemma ae_inner_ne (q : Point) {c x : Space} (hx : ‖x‖ = 1) (h : ⟪x, c⟫ = 0) (hc : c ≠ 0) :
    ∀ᵐ y : Point ∂(sphereArea q), ⟪c, (y : Space)⟫ ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using great_circle_null q (pt x hx) h hc

lemma ne_zero_of_inner {c x : Space} {D : ℝ} (hD : D ≠ 0) (h : ⟪c, x⟫ = D) : c ≠ 0 := by
  rintro rfl; rw [inner_zero_left] at h; exact hD h.symm

/-- Off the edge great circles, a point of a face region is interior to it. -/
lemma ae_off_edges (hZ : HullConfig Z) (q : Point) :
    ∀ᵐ y : Point ∂(sphereArea q), ∀ t ∈ T Z, ⟪cr (Z t.2.1) (Z t.2.2), (y : Space)⟫ ≠ 0 ∧
      ⟪cr (Z t.2.2) (Z t.1), (y : Space)⟫ ≠ 0 ∧ ⟪cr (Z t.1) (Z t.2.1), (y : Space)⟫ ≠ 0 := by
  rw [Filter.eventually_all_finset]
  intro t ht
  have hD := tripD_T hZ ht
  refine (ae_inner_ne q (hZ.2.1 t.2.1) ?_ ?_).and ((ae_inner_ne q (hZ.2.1 t.2.2) ?_ ?_).and
    (ae_inner_ne q (hZ.2.1 t.1) ?_ ?_))
  · rw [real_inner_comm]; exact inner_cr_left _ _
  · exact ne_zero_of_inner hD (tripD_cyc₁ _ _ _)
  · rw [real_inner_comm]; exact inner_cr_left _ _
  · exact ne_zero_of_inner hD (tripD_cyc₂ _ _ _)
  · rw [real_inner_comm]; exact inner_cr_left _ _
  · exact ne_zero_of_inner (x := Z t.2.2) hD rfl

/-- **The regions tile `S²`:** `Σ_t 1_{t̂} = 1` almost everywhere. -/
lemma ae_sum_indicator (hZ : HullConfig Z) (q : Point) (g : Point → ℝ) :
    ∀ᵐ y : Point ∂(sphereArea q), ∑ t ∈ T Z, (regionP Z t).indicator g y = g y := by
  filter_upwards [ae_off_edges hZ q] with y hy
  have hy1 : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  obtain ⟨t₀, ht₀, hr₀⟩ :=
    Smale7.ErrorControl.RouteAGL.surf_cover hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 hy1
  have hr₀' : y ∈ halfP Z t₀ := by rw [← regionP_eq hZ ht₀]; exact hr₀
  obtain ⟨k1, k2, k3⟩ := hr₀'
  obtain ⟨n1, n2, n3⟩ := hy t₀ ht₀
  have hD := tripD_T hZ ht₀
  have pos : ∀ {c : ℝ}, 0 ≤ DT Z t₀ * c → c ≠ 0 → 0 < DT Z t₀ * c := fun h h' =>
    h.lt_of_ne (mul_ne_zero hD h').symm
  obtain ⟨a, b, hab, hint⟩ := onTri_of_nonneg (V := Z) hD hy1 k1 k2 k3
  obtain ⟨ha, hb, hs⟩ := hint ⟨pos k1 n1, pos k2 n2, pos k3 n3⟩
  rw [Finset.sum_eq_single_of_mem t₀ ht₀]
  · exact indicator_of_mem (show y ∈ regionP Z t₀ from hr₀) g
  · intro t ht hne
    apply indicator_of_notMem
    rintro ⟨a', b', h'⟩
    exact hne (Smale7.ErrorControl.RouteAGL.surfTri_int hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 ht₀ t ht
      hab ha hb hs h')

/-- **Tiling:** `∫ g dσ = Σ_t ∫_{t̂} g dσ` for continuous `g`. -/
theorem tiling (hZ : HullConfig Z) (g : Point → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂areaS = ∑ t ∈ T Z, ∫ x in regionP Z t, g x ∂areaS := by
  have hint : Integrable g areaS :=
    integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
  calc ∫ x, g x ∂areaS = ∫ x, ∑ t ∈ T Z, (regionP Z t).indicator g x ∂areaS :=
        integral_congr_ae ((ae_sum_indicator hZ pole g).mono fun y h => h.symm)
    _ = ∑ t ∈ T Z, ∫ x, (regionP Z t).indicator g x ∂areaS :=
        integral_finsetSum _ fun t ht => hint.indicator (measurableSet_regionP hZ ht)
    _ = ∑ t ∈ T Z, ∫ x in regionP Z t, g x ∂areaS :=
        Finset.sum_congr rfl fun t ht => integral_indicator (measurableSet_regionP hZ ht)

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
