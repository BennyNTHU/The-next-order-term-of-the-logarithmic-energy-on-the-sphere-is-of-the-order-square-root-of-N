import SqrtLimit.O.Mass

/-!
# Node X2, part 3: the charge as a sum over faces

`charge_le`: `Σ_I (6 − deg) = (3/π) Σ_{i ∈ I} Σ_{t ∋ i} (A_t(i) − π/3)`; the faces inside `I` contribute at most `4π`
(Girard), so only the faces with a vertex in `I` and one outside count.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace Paper3.SqrtLimit.X.ChargeAux

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL

variable {N : ℕ}

/-- The angles of a nearly equilateral face. -/
theorem angle_le {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (hgood : triSq Z t ≤ etaS ^ 2) {v : Fin N} (hv : MemT v t) :
    sphAngleAt Z t v ≤ π / 3 + (2 * √(triSq Z t) + rho0 N ^ 2) := by
  have hρ0 : 0 < rho0 N := rho0_pos (by have := hZ.1; omega)
  have e := strainSq_at_eq_triSq ht hv
  have ha := abs_le.mp (angleGood_holds (rho0 N) hρ0 (Z (oppPair t v).1) (Z v) (Z (oppPair t v).2)
    (by rw [e]; exact hgood)).1
  rw [e] at ha
  have hu := (sphChordGood_holds N Z hZ hρ t ht hgood v hv).2
  have hc : chordAngleAt Z t v = EuclideanGeometry.angle (Z (oppPair t v).1) (Z v) (Z (oppPair t v).2) := rfl
  rw [← hc] at ha
  have := sq_nonneg (rho0 N)
  linarith [ha.2]

theorem excess_nonneg {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    0 ≤ excess Z t := by
  rw [← NodeGAux.area_regionP hZ ht]; exact MeasureTheory.measureReal_nonneg

theorem angle_le_pi (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) (v : Fin N) : sphAngleAt Z t v ≤ π :=
  InnerProductGeometry.angle_le_pi _ _

theorem charge_le {Z : Fin N → Space} (hZ : HullConfig Z) (I : Finset (Fin N)) (G R : Finset (Fin N × Fin N × Fin N))
    {η : ℝ} (hη : 0 ≤ η) (hG : ∀ t ∈ G, t ∈ T Z → ∀ i, MemT i t → sphAngleAt Z t i ≤ π / 3 + η)
    (hmix : ∀ t ∈ T Z, ∀ i j, MemT i t → MemT j t → i ∈ I → j ∉ I → t ∈ G ∨ t ∈ R) :
    ∑ i ∈ I, (6 - (deg Z i : ℝ)) ≤ 12 + 2 * η * G.card + 4 * R.card := by
  classical
  have hπ := pi_pos
  set f : Fin N → Fin N × Fin N × Fin N → ℝ := fun v t => if v ∈ I then sphAngleAt Z t v - π / 3 else 0 with hf
  -- the charge of one vertex
  have h1 : ∀ v, ∑ t ∈ triAt Z v, f v t = if v ∈ I then π / 3 * (6 - (deg Z v : ℝ)) else 0 := by
    intro v
    by_cases hv : v ∈ I
    · simp only [hf, if_pos hv]
      rw [sum_sub_distrib, Fan.sum_sphAngle hZ v, sum_const, nsmul_eq_mul, deg_eq_card_triAt hZ v]
      ring
    · simp only [hf, if_neg hv, sum_const_zero]
  have h2 := NodeGAux.sum_vertex_face' Z f
  simp only [h1] at h2
  rw [sum_ite_mem, univ_inter, ← mul_sum] at h2
  -- one face
  have h3 : ∀ t ∈ T Z, f t.1 t + f t.2.1 t + f t.2.2 t ≤
      excess Z t + (if t ∈ G then 2 * η else 0) + (if t ∈ R then 4 * π / 3 else 0) := by
    intro t ht
    have hex := excess_nonneg hZ ht
    have g0 : 0 ≤ (if t ∈ G then 2 * η else 0) := by split_ifs <;> positivity
    have r0 : 0 ≤ (if t ∈ R then 4 * π / 3 else 0) := by split_ifs <;> positivity
    by_cases hall : (t.1 ∈ I ↔ t.2.1 ∈ I) ∧ (t.2.1 ∈ I ↔ t.2.2 ∈ I)
    · by_cases h : t.1 ∈ I
      · have h' := hall.1.mp h
        have h'' := hall.2.mp h'
        simp only [hf, if_pos h, if_pos h', if_pos h'']
        have : excess Z t = sphAngleAt Z t t.1 + sphAngleAt Z t t.2.1 + sphAngleAt Z t t.2.2 - π := rfl
        linarith
      · have h' := fun x => h (hall.1.mpr x)
        have h'' := fun x => h' (hall.2.mpr x)
        simp only [hf, if_neg h, if_neg h', if_neg h'']
        linarith
    · -- a mixed face: at most two vertices in `I`
      have hij : ∃ i j, MemT i t ∧ MemT j t ∧ i ∈ I ∧ j ∉ I := by
        by_contra hc
        push Not at hc
        exact hall ⟨⟨fun h => hc _ _ (memT_fst t) (memT_snd t) h, fun h => hc _ _ (memT_snd t) (memT_fst t) h⟩,
          ⟨fun h => hc _ _ (memT_snd t) (memT_thd t) h, fun h => hc _ _ (memT_thd t) (memT_snd t) h⟩⟩
      obtain ⟨i, j, hi, hj, hiI, hjI⟩ := hij
      have two : ∀ K, 0 ≤ K → (∀ i, MemT i t → sphAngleAt Z t i ≤ π / 3 + K) →
          f t.1 t + f t.2.1 t + f t.2.2 t ≤ 2 * K := by
        intro K hK hb
        have b : ∀ v, MemT v t → f v t ≤ K := fun v hv => by
          simp only [hf]; split_ifs
          · linarith [hb v hv]
          · exact hK
        have z : f j t = 0 := by simp only [hf, if_neg hjI]
        have b1 := b _ (memT_fst t)
        have b2 := b _ (memT_snd t)
        have b3 := b _ (memT_thd t)
        rcases memT_cases hj with h | h | h <;> rw [h] at z <;> linarith
      rcases hmix t ht i j hi hj hiI hjI with h | h
      · have := two η hη (hG t h ht)
        rw [if_pos h] at g0 ⊢
        linarith
      · have := two (2 * π / 3) (by positivity) fun v _ => by linarith [angle_le_pi Z t v]
        rw [if_pos h] at r0 ⊢
        linarith
  have h4 := sum_le_sum h3
  rw [← h2, sum_add_distrib, sum_add_distrib, NodeGAux.sum_excess hZ, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h4
  have c1 : (((T Z).filter (· ∈ G)).card : ℝ) ≤ G.card := by
    exact_mod_cast card_le_card fun t h => (mem_filter.mp h).2
  have c2 : (((T Z).filter (· ∈ R)).card : ℝ) ≤ R.card := by
    exact_mod_cast card_le_card fun t h => (mem_filter.mp h).2
  have c3 := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ 2 * η)
  have c4 := mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ 4 * π / 3)
  have c5 : 0 ≤ 2 * η * (G.card : ℝ) := by positivity
  have c6 := mul_le_mul_of_nonneg_right (by linarith [pi_gt_three] : 1 ≤ π / 3) c5
  have h5 : π / 3 * ∑ i ∈ I, (6 - (deg Z i : ℝ)) ≤ π / 3 * (12 + 2 * η * G.card + 4 * R.card) := by
    refine h4.trans ?_
    linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

end Paper3.SqrtLimit.X.ChargeAux
