import SqrtLower.AssemblyBasic

/-!
# Paper 3, lower bound, Node R: the two apices at an edge lie on opposite sides

The proof of Node R writes `x_p = Xê + Zy + 𝒴n̂`, `x_{p'} = X'ê + Z'y − 𝒴'n̂` with
`𝒴, 𝒴' ≥ 0`: the apices `p`, `p'` of the two faces at the edge `{u, w}` lie on opposite sides of the
plane through `0`, `x_u`, `x_w`. This file proves it from the frozen hull structure only (no Node G).

* `opposite_sides` : there is `m` with `⟪m, x_u⟫ = ⟪m, x_w⟫ = 0`, `⟪m, x_p⟫ < 0 < ⟪m, x_{p'}⟫`.

Proof. The faces are strictly exposed triples of the generic rescaling `G = (y_i⁻¹ x_i)`, `y_i > 0`
(`surfTri`, `genericRescale_spec`). Let `n`, `n'` expose `t`, `t'` at heights `h, h' > 0`. Since `p'`
is not a vertex of `t`, `⟪n, G p'⟫ < h`, and likewise `⟪n', G p⟫ < h'`. Then `m = n' − (h'/h) n`
vanishes on `G u`, `G w`, and `⟪m, G p⟫ < 0 < ⟪m, G p'⟫`. Dividing by `y_i > 0` does not change
signs.

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (MemT third)

variable {N : ℕ}

/-- The apex `third u w t'` of `t'` is a vertex of `t'` different from `u`, `w`, and it is not a
vertex of another face `t` containing `u`, `w`. -/
theorem third_spec {t t' : Fin N × Fin N × Fin N} (h1 : t.1 < t.2.1) (h2 : t.2.1 < t.2.2)
    (h1' : t'.1 < t'.2.1) (h2' : t'.2.1 < t'.2.2) (hne : t ≠ t') {u w : Fin N} (huw : u ≠ w)
    (hu : MemT u t) (hw : MemT w t) (hu' : MemT u t') (hw' : MemT w t') :
    MemT (third u w t') t' ∧ third u w t' ≠ u ∧ third u w t' ≠ w ∧ ¬ MemT (third u w t') t := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  simp only at h1 h2 h1' h2'
  have hne' : ¬ (a = a' ∧ b = b' ∧ c = c') := fun ⟨e1, e2, e3⟩ => hne (by rw [e1, e2, e3])
  unfold MemT at hu hw hu' hw'
  simp only at hu hw hu' hw'
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at h1 h2 h1' h2' hne' huw
  unfold third MemT
  simp only [ne_eq, Fin.ext_iff]
  rcases hu' with hu' | hu' | hu' <;> rcases hw' with hw' | hw' | hw' <;>
    rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;>
    simp only [Fin.ext_iff] at hu' hw' hu hw <;>
    split_ifs <;> omega

/-- The exposing normal of a face of `T`, for the generic rescaling. -/
theorem face_normal {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) :
    ∃ (n : Space) (h : ℝ), 0 < h ∧
      (∀ v, MemT v t → ⟪n, Smale7.ErrorControl.RouteAGL.genericRescale Z v⟫ = h) ∧
      (∀ m, ¬ MemT m t → ⟪n, Smale7.ErrorControl.RouteAGL.genericRescale Z m⟫ < h) := by
  set G := Smale7.ErrorControl.RouteAGL.genericRescale Z
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨-, -, hposG, -, -⟩ := Smale7.ErrorControl.RouteAGL.generic_props hZ1 hinj hpos
  obtain ⟨-, -, -, -, -, n, e1, e2, hlt⟩ := Smale7.ErrorControl.RouteAGL.mem_surfTri.mp ht
  have hv : ∀ v, MemT v t → ⟪n, G v⟫ = ⟪n, G t.1⟫ := by
    intro v hv
    rcases memT_cases hv with rfl | rfl | rfl
    · rfl
    · exact e1.symm
    · exact e2.symm
  have hm : ∀ m, ¬ MemT m t → ⟪n, G m⟫ < ⟪n, G t.1⟫ := by
    intro m hm
    exact hlt m (fun h => hm (h ▸ memT_fst t)) (fun h => hm (h ▸ memT_snd t))
      (fun h => hm (h ▸ memT_thd t))
  refine ⟨n, ⟪n, G t.1⟫, ?_, hv, hm⟩
  obtain ⟨m₀, hm₀⟩ := Smale7.ErrorControl.RouteAGL.has4_fin hN t.1 t.2.1 t.2.2
  have hm₀' : ¬ MemT m₀ t := by
    intro h; rcases memT_cases h with h | h | h <;> simp_all
  have hn : n ≠ 0 := by
    rintro rfl
    have := hm m₀ hm₀'
    simp at this
  obtain ⟨k, hk⟩ := hposG n hn
  by_cases hkt : MemT k t
  · rw [hv k hkt] at hk; exact hk
  · exact hk.trans (hm k hkt)

/-- **Opposite sides.** Two distinct faces `t ≠ t'` of `T` through `u ≠ w`: there is a plane through
`0`, `x_u`, `x_w` with normal `m` that strictly separates the two apices. -/
theorem opposite_sides {Z : Fin N → Space} (hZ : HullConfig Z) {t t' : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (ht' : t' ∈ T Z) (hne : t ≠ t') {u w : Fin N} (huw : u ≠ w)
    (hu : MemT u t) (hw : MemT w t) (hu' : MemT u t') (hw' : MemT w t') :
    ∃ m : Space, ⟪m, Z u⟫ = 0 ∧ ⟪m, Z w⟫ = 0 ∧ ⟪m, Z (third u w t)⟫ < 0 ∧
      0 < ⟪m, Z (third u w t')⟫ := by
  set G := Smale7.ErrorControl.RouteAGL.genericRescale Z with hGdef
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  obtain ⟨h1', h2'⟩ := mem_T_lt ht'
  obtain ⟨hp't', -, -, hp't⟩ := third_spec h1 h2 h1' h2' hne huw hu hw hu' hw'
  obtain ⟨hpt, -, -, hpt'⟩ := third_spec h1' h2' h1 h2 (Ne.symm hne) huw hu' hw' hu hw
  set p := third u w t
  set p' := third u w t'
  obtain ⟨n, h, hh, hv, hlt⟩ := face_normal hZ ht
  obtain ⟨n', h', hh', hv', hlt'⟩ := face_normal hZ ht'
  -- the separating normal for `G`
  set m : Space := n' - (h' / h) • n with hm
  have hmv : ∀ v, MemT v t → MemT v t' → ⟪m, G v⟫ = 0 := by
    intro v hvt hvt'
    rw [hm, inner_sub_left, real_inner_smul_left, hv v hvt, hv' v hvt']
    field_simp; ring
  have hmp : ⟪m, G p⟫ < 0 := by
    rw [hm, inner_sub_left, real_inner_smul_left, hv p hpt]
    have := hlt' p hpt'
    field_simp
    linarith
  have hmp' : 0 < ⟪m, G p'⟫ := by
    rw [hm, inner_sub_left, real_inner_smul_left, hv' p' hp't']
    have := hlt p' hp't
    have hq : h' / h * ⟪n, G p'⟫ < h' / h * h := mul_lt_mul_of_pos_left this (by positivity)
    rw [div_mul_cancel₀ _ hh.ne'] at hq
    linarith
  -- back to `Z`
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨y, hy, he⟩ := Smale7.ErrorControl.RouteAGL.genericRescale_spec
    (Smale7.ErrorControl.RouteAGL.exists_goodRescale hZ1 hinj hpos)
  have hG : ∀ i, ⟪m, Z i⟫ = y i * ⟪m, G i⟫ := by
    intro i
    rw [hGdef, he, Smale7.ErrorControl.RouteAGL.inner_rescale, ← mul_assoc,
      mul_inv_cancel₀ (hy.1 i).ne', one_mul]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · rw [hG, hmv u hu hu', mul_zero]
  · rw [hG, hmv w hw hw', mul_zero]
  · rw [hG]; exact mul_neg_of_pos_of_neg (hy.1 p) hmp
  · rw [hG]; exact mul_pos (hy.1 p') hmp'

end SphericalLogEnergy.Strain.SqrtLower
