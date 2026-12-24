import SqrtLower.G.Tiling

/-!
# Node G, part 6: the number of faces

`#T = 2N − 4` for a hull configuration (Euler's formula, here from area): the regions tile `S²`, so
`Σ_t (Σ_{v∈t} A_t(v) − π) = 4π`, while `Σ_t Σ_{v∈t} A_t(v) = Σ_v Σ_{t∋v} A_t(v) = 2πN`.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (sphereArea_total)
open Smale7.ErrorControl.RouteAGL (triAt MemT)

variable {N : ℕ} {Z : Fin N → Space}

/-- Vertex–face double counting (as in `NodeD.sum_vertex_face`). -/
lemma sum_vertex_face' (Z : Fin N → Space) (g : Fin N → Fin N × Fin N × Fin N → ℝ) :
    ∑ v, ∑ t ∈ triAt Z v, g v t = ∑ t ∈ T Z, (g t.1 t + g t.2.1 t + g t.2.2 t) := by
  classical
  have h1 : ∀ v, ∑ t ∈ triAt Z v, g v t = ∑ t ∈ T Z, if MemT v t then g v t else 0 := by
    intro v
    unfold Smale7.ErrorControl.RouteAGL.triAt
    rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨ha, hb⟩ := mem_T_lt ht
  exact Smale7.ErrorControl.RouteAGL.sum_memT ha hb (fun v => g v t)

/-- The excesses of the faces sum to `4π`. -/
theorem sum_excess (hZ : HullConfig Z) : ∑ t ∈ T Z, excess Z t = 4 * π := by
  have h := tiling hZ (fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [areaS, sphereArea_total] at h
  rw [h]
  exact Finset.sum_congr rfl fun t ht => (area_regionP hZ ht).symm

/-- The angles of all faces sum to `2πN`. -/
theorem sum_vsum (hZ : HullConfig Z) : ∑ t ∈ T Z, vsum t (sphAngleAt Z t) = 2 * π * N := by
  have h := sum_vertex_face' Z (fun v t => sphAngleAt Z t v)
  simp only [Fan.sumSphAngle_holds N Z hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  unfold vsum
  rw [← h]; ring

/-- **`#T = 2N − 4`** (real form). -/
theorem card_T_real (hZ : HullConfig Z) : ((T Z).card : ℝ) = 2 * N - 4 := by
  have h1 := sum_excess hZ
  have h2 := sum_vsum hZ
  unfold excess at h1
  rw [Finset.sum_sub_distrib, h2, Finset.sum_const, nsmul_eq_mul] at h1
  have hπ := Real.pi_pos
  have : (π * (((T Z).card : ℝ) - (2 * N - 4))) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hπ.ne'
  linarith

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
