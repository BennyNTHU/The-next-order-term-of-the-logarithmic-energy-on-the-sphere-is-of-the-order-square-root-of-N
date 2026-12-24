import SqrtLower.AssemblyBasic

/-!
# Paper 3, lower bound: Node D (the identity)

For a hull configuration and any `ϕ`,
`(π/3) Σ_v ϕ_v q_v − Σ_t ϕ̄_t (Σ_v A_t(v) − π) = Σ_e ε̃_e (Hϕ)_e + Σ_t (r_t + r'_t)`.

Proof.
* Vertex side: `Σ_{t∋v} A_t(v) = 2π` (`Fan.sumSphAngle_holds`) and `deg v = #{t ∋ v}`
  (`deg_eq_card_triAt`), so `(π/3) Σ_v ϕ_v q_v = Σ_v Σ_{t∋v} ϕ_v (A_t(v) − π/3)
  = Σ_t Σ_{v∈t} ϕ_v (A_t(v) − π/3)` (`sum_vertex_face`).
* Face by face (`face_identity`): with `Σ_v α_t(v) = π`,
  `Σ_v ϕ_v (A_t(v) − π/3) − ϕ̄_t (Σ_v A_t(v) − π) = r_t + r'_t + Σ_v ϕ_v L_v(ε̃|_t)`.
* Edge side: the edges of a face `a < b < c` are `(a,b), (b,c), (a,c)` (`edgesOf_eq`), so
  `Σ_v ϕ_v L_v(ε̃|_t) = Σ_{e⊂t} ε̃_e (2ϕ_{p_t(e)} − ϕ_{e₁} − ϕ_{e₂})/√3` (`face_lin`), and
  `Σ_e Σ_{t∋e} = Σ_t Σ_{e⊂t}` (`sum_edges_trisAt`).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Finset Real

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT third)

variable {N : ℕ}

/-- Vertex–face double counting: `Σ_v Σ_{t∋v} g v t = Σ_t Σ_{v∈t} g v t`. -/
theorem sum_vertex_face (Z : Fin N → Space) (g : Fin N → Fin N × Fin N × Fin N → ℝ) :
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

/-- The edges of a face `a < b < c` are `(a,b)`, `(b,c)`, `(a,c)`. -/
theorem edgesOf_eq {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    edgesOf Z t = {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)} := by
  classical
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  apply Finset.Subset.antisymm
  · intro e he
    simp only [edgesOf, edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨hlt, -⟩, ha, hb⟩ := he
    obtain ⟨e1, e2⟩ := e
    simp only at ha hb hlt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases memT_cases ha with rfl | rfl | rfl <;> rcases memT_cases hb with rfl | rfl | rfl <;>
      simp only [Fin.lt_def] at hlt h1 h2 <;> first | (simp; done) | omega
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [edgesOf, edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl | rfl
    · exact ⟨⟨h1, t, ht, memT_fst t, memT_snd t⟩, memT_fst t, memT_snd t⟩
    · exact ⟨⟨h2, t, ht, memT_snd t, memT_thd t⟩, memT_snd t, memT_thd t⟩
    · exact ⟨⟨h1.trans h2, t, ht, memT_fst t, memT_thd t⟩, memT_fst t, memT_thd t⟩

/-- `Σ_v ϕ_v L_v(ε̃|_t)` regrouped by the edges of the face. -/
theorem face_lin {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) (ϕ : Fin N → ℝ) :
    ∑ e ∈ edgesOf Z t, epsC Z e.1 e.2 * ((1 / √3) * (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)) =
      vsum t fun v => ϕ v * linAt Z t v := by
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  have n12 : t.1 ≠ t.2.1 := h1.ne
  have n23 : t.2.1 ≠ t.2.2 := h2.ne
  have n13 : t.1 ≠ t.2.2 := (h1.trans h2).ne
  rw [edgesOf_eq ht]
  have d1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.1, t.2.2)} : Finset (Fin N × Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => n12 h.1, fun h => n23 h.2⟩
  have d2 : (t.2.1, t.2.2) ∉ ({(t.1, t.2.2)} : Finset (Fin N × Fin N)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    exact fun h => absurd h.symm n12
  rw [Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_singleton]
  have t3 : third t.1 t.2.1 t = t.2.2 := by unfold third; simp [n12.symm]
  have t1 : third t.2.1 t.2.2 t = t.1 := by unfold third; simp [n12, n13]
  have t2 : third t.1 t.2.2 t = t.2.1 := by unfold third; simp [n12.symm, n23]
  simp only [t1, t2, t3, vsum, linAt]
  rw [oppPair_fst, oppPair_snd' ht, oppPair_thd' ht]
  simp only [linA, epsC_comm Z t.2.1 t.1, epsC_comm Z t.2.2 t.1, epsC_comm Z t.2.2 t.2.1]
  ring

/-- The identity on one face. -/
theorem face_identity {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (ϕ : Fin N → ℝ) :
    vsum t (fun v => ϕ v * (sphAngleAt Z t v - π / 3)) - vmean ϕ t * excess Z t =
      remLin Z ϕ t + remCurv Z ϕ t + vsum t (fun v => ϕ v * linAt Z t v) := by
  have hC := sum_chordAngle hZ ht
  unfold vsum at hC
  simp only [vsum, vmean, excess, remLin, remCurv]
  linear_combination (-(ϕ t.1 + ϕ t.2.1 + ϕ t.2.2) / 3) * hC

/-- **Node D.** -/
theorem nodeD : NodeD := by
  intro N Z hZ ϕ
  -- vertex side
  have hv : π / 3 * ∑ v, ϕ v * charge Z v =
      ∑ v, ∑ t ∈ triAt Z v, ϕ v * (sphAngleAt Z t v - π / 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs := Fan.sumSphAngle_holds N Z hZ v
    have hd := deg_eq_card_triAt hZ v
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const, nsmul_eq_mul, hd]
    unfold charge
    ring
  rw [hv, sum_vertex_face Z (fun v t => ϕ v * (sphAngleAt Z t v - π / 3))]
  -- edge side
  have he : ∑ e ∈ edges Z, epsC Z e.1 e.2 * rhomb Z ϕ e =
      ∑ t ∈ T Z, vsum t (fun v => ϕ v * linAt Z t v) := by
    have h := sum_edges_trisAt Z
      (fun e t => epsC Z e.1 e.2 * ((1 / √3) * (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)))
    have e1 : ∑ e ∈ edges Z, epsC Z e.1 e.2 * rhomb Z ϕ e = ∑ e ∈ edges Z, ∑ t ∈ trisAt Z e,
        epsC Z e.1 e.2 * ((1 / √3) * (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold rhomb
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [e1, h]
    exact Finset.sum_congr rfl fun t ht => face_lin ht ϕ
  rw [he, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := face_identity hZ ht ϕ
  simp only [vsum] at this ⊢
  linarith

end SphericalLogEnergy.Strain.SqrtLower
