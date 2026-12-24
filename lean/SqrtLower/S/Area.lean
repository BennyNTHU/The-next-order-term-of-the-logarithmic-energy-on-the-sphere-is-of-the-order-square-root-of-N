import SqrtLower.S.Hull

/-!
# Node S, part 3: if fewer than `N/2` faces are bad, `σ(S² ∖ W) ≥ 4`

The area count for the shadow lemma. Girard (`NodeGAux.area_regionP`,
`NodeGAux.sum_excess`), `#T = 2N − 4` (`NodeGAux.card_T_real`) and (G2): a good face has excess
`≥ 3 · 0.114 ρ₀²` (`sphChordGood_sharp`, chord angles summing to `π`). With `Nρ₀² = 8π/√3` the
`≥ N` good faces have area `≥ 4` in total, and `σ(S² ∖ W) ≥ Σ_{good} σ(t̂)`.
-/

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

/-- (G2): a good face has excess `≥ 0.342 ρ₀²`. -/
theorem excess_good {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) (hg : triSq Z t ≤ etaS ^ 2) :
    342 / 1000 * rho0 N ^ 2 ≤ excess Z t := by
  have h := sum_chordAngle hZ ht
  have h1 := (sphChordGood_sharp N Z hZ hρ t ht hg _ (Or.inl rfl)).1
  have h2 := (sphChordGood_sharp N Z hZ hρ t ht hg _ (Or.inr (Or.inl rfl))).1
  have h3 := (sphChordGood_sharp N Z hZ hρ t ht hg _ (Or.inr (Or.inr rfl))).1
  unfold excess
  unfold vsum at h ⊢
  linarith

theorem Wp_eq (Z : Fin N → Space) : Wp Z = ⋃ t ∈ badTris Z, regionP Z t := by
  ext x; simp [Wp, badSet, regionP]

/-- `N ≥ 8` and `N ρ₀² ≥ 13` when `ρ₀ ≤ 1/100`. -/
theorem N_facts {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) :
    (8 : ℝ) ≤ N ∧ 13 ≤ N * rho0 N ^ 2 := by
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast hZ.1
  have hs := rho0_sq N
  have h3 : √3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3' : 0 < √3 := by positivity
  have hp := pi_gt_three
  have hρ2 : rho0 N ^ 2 ≤ 1 / 10000 := by
    have := rho0_pos (N := N) (by have := hZ.1; omega)
    nlinarith
  have e : N * rho0 N ^ 2 = 8 * π / √3 := by
    rw [hs]; field_simp
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : 8 * π / √3 ≤ 8 / 10000 := by rw [← e]; nlinarith
    rw [div_le_iff₀ h3'] at this
    nlinarith
  · rw [e, le_div_iff₀ h3']; nlinarith

/-- **If `b < N/2` then `σ(S² ∖ W) ≥ 4`.** -/
theorem area_compl_W {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    (hb : ¬ (1 / 2 : ℝ) * N ≤ (badTris Z).card) : 4 ≤ areaS.real (Wp Z)ᶜ := by
  classical
  obtain ⟨hN8, hNρ⟩ := N_facts hZ hρ
  set good := (T Z).filter fun t => ¬ etaS ^ 2 < triSq Z t
  have hsplit := Finset.sum_filter_add_sum_filter_not (T Z) (fun t => etaS ^ 2 < triSq Z t)
    (excess Z)
  have hcard := Finset.card_filter_add_card_filter_not (s := T Z) (fun t => etaS ^ 2 < triSq Z t)
  have hT := NodeGAux.card_T_real hZ
  rw [NodeGAux.sum_excess hZ] at hsplit
  change ∑ t ∈ badTris Z, excess Z t + ∑ t ∈ good, excess Z t = 4 * π at hsplit
  change (badTris Z).card + good.card = (T Z).card at hcard
  -- area of `W`
  have hW : areaS.real (Wp Z) ≤ ∑ t ∈ badTris Z, excess Z t := by
    rw [Wp_eq]
    refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun t ht =>
      NodeGAux.area_regionP hZ (Finset.mem_filter.mp ht).1
  have hU : areaS.real (Set.univ : Set Point) ≤ areaS.real (Wp Z) + areaS.real (Wp Z)ᶜ := by
    rw [← Set.union_compl_self (Wp Z)]; exact measureReal_union_le _ _
  have hu : areaS.real (Set.univ : Set Point) = 4 * π := by unfold areaS; exact sphereArea_total pole
  rw [hu] at hU
  -- the good faces
  have hgood : (good.card : ℝ) * (342 / 1000 * rho0 N ^ 2) ≤ ∑ t ∈ good, excess Z t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t ht => by
      obtain ⟨htT, hg⟩ := Finset.mem_filter.mp ht
      exact excess_good hZ hρ htT (le_of_not_gt hg)
  have hcR : ((badTris Z).card : ℝ) + good.card = (T Z).card := by exact_mod_cast hcard
  push Not at hb
  have hgN : (N : ℝ) ≤ good.card := by linarith
  have : (N : ℝ) * (342 / 1000 * rho0 N ^ 2) ≤ good.card * (342 / 1000 * rho0 N ^ 2) :=
    mul_le_mul_of_nonneg_right hgN (by positivity)
  nlinarith

end SphericalLogEnergy.Strain.SqrtLower
