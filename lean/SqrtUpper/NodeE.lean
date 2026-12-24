import SqrtUpper.E.Energy
import Foundations.Sphere
import Foundations.ChandlerBridge

/-!
# Node E (energy criterion with random points)

`Paper3.SqrtUpper.nodeE : NodeE`. If `S²` is, up to null sets, the disjoint union of `m` regular
cells and `K` measurable lumps of area `A = 4π/N` (`m + K = N`), then
`2 V*_N ≤ κ N² + Σ W(D_p) + Σ_k log diam E_k`.

Proof (`SqrtUpper/E/`): the points of the lumps are chosen one at a time, each doing at least as
well as the mean (`Choice.choose_points`, Step 2, no product measures); Step 1 is
`Choice.sum_lk_eq`; Step 3 (`𝓔 ≤ Σ W`) is `Energy.step3` (Dirichlet principle with the weak
Neumann identity of the cells and Chandler's spherical Green identities).
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset

namespace Paper3.SqrtUpper

open SphericalLogEnergy E

/-- `Σ_{k,l < K} f k l = Σ_{k < K} (2 Σ_{l < k} f l k + f k k)` for symmetric `f`. -/
theorem nodeE_sum_range_sq_symm (f : ℕ → ℕ → ℝ) (hf : ∀ k l, f k l = f l k) (K : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range K, f k l = ∑ k ∈ range K, (2 * ∑ l ∈ range k, f l k + f k k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [sum_range_succ, sum_add_distrib] at *
    have h1 : ∑ x ∈ range K, f K x = ∑ x ∈ range K, f x K := sum_congr rfl fun x _ => hf K x
    rw [ih, h1]
    ring

theorem nodeE_two_V_eq {n : ℕ} (X : Fin n → Point) :
    2 * Smale7.V n (fun i => (X i : Smale7.R3)) = ∑ a, ∑ b, lk (X a) (X b) := by
  rw [← orderedEnergy_eq_sum_lk]
  unfold orderedEnergy Smale7.V
  rw [Smale7.ErrorControl.ChandlerSpec.sum_erase_eq_two_mul_sum_lt
    (fun i j => -Real.log (dist (X i) (X j))) (fun i j => by rw [dist_comm])]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Subtype.dist_eq, dist_eq_norm, one_div, Real.log_inv]

/-- **Node E** (the energy criterion). -/
theorem nodeE : NodeE := by
  intro N hN m K cell E hmK hdisjC hE hdisjE hdisjCE
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hA : 0 < cellArea N := by rw [cellArea]; positivity
  -- Step 3
  have h3 := step3 hA hdisjC
  -- Step 2: the points of the lumps
  let x : Fin m → Point := fun i => (cell i).x
  have hx : Function.Injective x := injective_x hdisjC
  let E' : ℕ → Set Point := fun k => if h : k < K then E ⟨k, h⟩ else ∅
  have hEE' : ∀ k : Fin K, E k = E' k := fun k => by simp [E', k.2]
  have hE' : ∀ k < K, MeasurableSet (E' k) ∧ σ.real (E' k) = cellArea N := fun k hk => by
    simpa [E', hk] using hE ⟨k, hk⟩
  let c : Fin m → Charge := fun i => (x i, (cell i).D)
  obtain ⟨y, hy, hsum⟩ := choose_points (cellArea N) hA c E' (Set.range x) (Set.finite_range x) K hE'
  -- the configuration
  subst hmK
  let X : Fin (m + K) → Point := Fin.append x (fun k : Fin K => y k)
  have hXinj : Function.Injective X := by
    refine Fin.append_injective_iff.mpr ⟨hx, fun k l hkl => ?_, fun i k h => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact (hy l l.2).2.2 k h hkl
      · exact (hy k k.2).2.2 l h hkl.symm
    · exact (hy k k.2).2.1 ⟨i, h⟩
  have hV : 2 * Smale7.Vstar (m + K) ≤ ∑ a, ∑ b, lk (X a) (X b) := by
    rw [← nodeE_two_V_eq]
    have hadm : Smale7.Adm (m + K) (fun i => (X i : Smale7.R3)) :=
      ⟨fun i => norm_eq_of_mem_sphere (X i), Subtype.val_injective.comp hXinj⟩
    linarith [Smale7.Geometry.Vstar_le_V hadm]
  -- Step 1
  let S : Fin (m + K) → Set Point := Fin.append (fun i => (cell i).D) E
  have hS : ∀ a, MeasurableSet (S a) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun k => ?_) a
    · simp [S, (cell i).measurableSet_D]
    · simp [S, (hE k).1]
  have hSa : ∀ a, σ.real (S a) = cellArea (m + K) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun k => ?_) a
    · simp [S, (cell i).area]
    · simp [S, (hE k).2]
  have hSd : ∀ a b, a ≠ b → σ (S a ∩ S b) = 0 := by
    intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => simpa [S] using hdisjC i j (fun h => hab (by rw [h]))
      | right l => simpa [S] using hdisjCE i l
    | right k =>
      induction b using Fin.addCases with
      | left j => simpa [S, Set.inter_comm] using hdisjCE j k
      | right l => simpa [S] using hdisjE k l (fun h => hab (by rw [h]))
  have hcard : (Fintype.card (Fin (m + K)) : ℝ) * cellArea (m + K) = 4 * π := by
    rw [Fintype.card_fin, cellArea]; field_simp
  have h1 := sum_lk_eq (cellArea (m + K)) hA.ne' X S hS hSd hSa hcard
  rw [Fintype.card_fin] at h1
  -- splitting the double sum
  have hsplit : ∑ a, ∑ b, B (cellArea (m + K)) (X a, S a) (X b, S b) =
      ∑ i, ∑ j, B (cellArea (m + K)) ((cell i).x, (cell i).D) ((cell j).x, (cell j).D) +
        ∑ k ∈ range K, (2 * ∑ i, B (cellArea (m + K)) (c i) ((y k, E' k)) +
          2 * ∑ l ∈ range k, B (cellArea (m + K)) ((y l, E' l)) ((y k, E' k)) + B (cellArea (m + K)) ((y k, E' k)) ((y k, E' k))) := by
    simp only [Fin.sum_univ_add, X, S, Fin.append_left, Fin.append_right]
    simp only [hEE']
    have hsym : ∑ k : Fin K, ∑ i : Fin m, B (cellArea (m + K)) ((y k, E' k)) (c i) = ∑ i, ∑ k : Fin K, B (cellArea (m + K)) (c i) ((y k, E' k)) := by
      rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => B_symm _ _ _
    have hcc : ∑ i : Fin m, ∑ k : Fin K, B (cellArea (m + K)) (c i) ((y k, E' k)) =
        ∑ k ∈ range K, ∑ i, B (cellArea (m + K)) (c i) ((y k, E' k)) := by
      rw [Finset.sum_comm]
      exact Fin.sum_univ_eq_sum_range (fun k => ∑ i, B (cellArea (m + K)) (c i) ((y k, E' k))) K
    have hll : ∑ k : Fin K, ∑ l : Fin K, B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l)) =
        ∑ k ∈ range K, ∑ l ∈ range K, B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l : Fin K, B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l))) K]
      exact sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (fun l => B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l))) K
    have hmix : ∑ i : Fin m, ∑ k : Fin K, B (cellArea (m + K)) ((cell i).x, (cell i).D) ((y k, E' k)) =
        ∑ i : Fin m, ∑ k : Fin K, B (cellArea (m + K)) (c i) ((y k, E' k)) := rfl
    have hmix' : ∑ k : Fin K, ∑ i : Fin m, B (cellArea (m + K)) ((y k, E' k)) ((cell i).x, (cell i).D) =
        ∑ k : Fin K, ∑ i : Fin m, B (cellArea (m + K)) ((y k, E' k)) (c i) := rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmix, hmix', hsym, hcc, hll,
      nodeE_sum_range_sq_symm (fun k l => B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l))) (fun k l => B_symm _ _ _),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [x, c, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- the self-interactions of the lumps
  have hdiam : ∑ k ∈ range K, (-(∫ v in E' k, sm (E' k) v ∂σ) / cellArea (m + K) ^ 2) ≤
      ∑ k : Fin K, log (diam (E k)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => -(∫ v in E' k, sm (E' k) v ∂σ) / cellArea (m + K) ^ 2) K]
    refine sum_le_sum fun k _ => ?_
    rw [← hEE' k]
    exact self_le_log_diam _ hA (E k) (hE k).1 (hE k).2
  rw [kappa_eq]
  have hcast : ((m + K : ℕ) : ℝ) = (m : ℝ) + K := by push_cast; ring
  rw [hsplit] at h1
  linarith

end Paper3.SqrtUpper
