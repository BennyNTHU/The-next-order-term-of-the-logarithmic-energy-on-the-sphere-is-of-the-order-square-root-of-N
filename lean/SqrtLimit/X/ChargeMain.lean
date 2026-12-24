import SqrtLimit.X.Charge.Count

/-!
# Node X2: the charge of a rectangle between two excellent columns

`chargeStatement : ChargeStatement`. By `charge_le` only the faces with a vertex in the rectangle and one outside count;
they meet its boundary (`crosses`). Faces near a column are nearly equilateral (`angle_near`) and there are `≤ C (L + 1)`
of them (`card_near_le`). The others cross a horizontal side: `r y = 4 · #{faces crossing the row y}`, and `row_sum`
bounds `Σ_Y r`.
-/

noncomputable section

open Real MeasureTheory Metric Finset

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtLimit.O (Zc cE cE_pos)
open ChargeAux

theorem chargeStatement : ChargeStatement := by
  classical
  intro C₀ _ η hη
  have hα := alp_pos
  have hcE := cE_pos
  have hS : (0 : ℝ) < etaS ^ 2 := pow_pos etaS_pos 2
  set η' := η / 1008 with hη'
  have hη0 : 0 < η' := by positivity
  set τ := min (etaS ^ 2 / 3) (η' ^ 2 / 48) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : 3 * τ ≤ etaS ^ 2 := by have := min_le_left (etaS ^ 2 / 3) (η' ^ 2 / 48); rw [← hτ] at this; linarith
  have hτ2 : 2 * √(3 * τ) ≤ η' / 2 := by
    have h1 := min_le_right (etaS ^ 2 / 3) (η' ^ 2 / 48)
    rw [← hτ] at h1
    have : √(3 * τ) ≤ η' / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith [show (η' / 4) ^ 2 = 3 * (η' ^ 2 / 48) by ring]
    linarith
  set ε := min (alp / 4) (τ / (2 * cE)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : cE * ε ≤ τ / 2 := by
    calc cE * ε ≤ cE * (τ / (2 * cE)) := by gcongr; exact min_le_right _ _
      _ = τ / 2 := by field_simp
  set R₁ := max 40 (16 / alp) with hR₁
  have hR40 : 40 ≤ R₁ := le_max_left _ _
  have hαR : 16 ≤ alp * R₁ := by
    calc (16 : ℝ) = alp * (16 / alp) := by field_simp
      _ ≤ alp * R₁ := by gcongr; exact le_max_right _ _
  set ρ₁ := min (1 / 100) (min (η' / 2) (τ / 32)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨N₁, -, hflat⟩ := exists_flat
  have hK0 : 0 ≤ 240000 / alp := by positivity
  refine ⟨ε, R₁, 4 * (1000 + 240000 / alp) + 12 + η, max (max N₁ (2 ^ 21)) ⌈16 / ρ₁ ^ 2⌉₊, hε0, by linarith,
    by positivity, ?_⟩
  intro N hN X hX F δ A L hAd hδ D hfit xl xr hl hlr hr hcol
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ^ 21 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 16 / ρ₁ ^ 2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN2
  have hρ := rho0_le_of hρ₁0 hN3
  have hρ0 := rho0_pos hN0
  have hρ100 : rho0 N ≤ 1 / 100 := hρ.trans (min_le_left _ _)
  have hρη : rho0 N ≤ η' / 2 := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρτ : rho0 N ≤ τ / 32 := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hA0, hAL, hL1, hAL2⟩ := hAd
  have c : Ctx X F D :=
    { hN := hN0
      hs := KeptMargin.separated_of_minimizer (le_trans (by norm_num) hN2) hX
      hZ := hull_of_minimizer hN2 X hX
      hρ := hρ100
      fl := hflat N hN1 F L hL1 hAL2
      fit := hfit
      hAL := hAL
      hδ := hδ }
  have k : Cols D xl xr R₁ ε :=
    { hR := hR40
      hαR := hαR
      hε := min_le_left _ _
      hl := hl
      hlr := hlr
      hr := hr
      col := hcol }
  have herr : cE * ε + errB3c * rho0 N ^ 4 ≤ τ := by
    have h1 : errB3c ≤ 16 := by linarith [six_errB3c_le]
    have h2 : rho0 N ^ 4 ≤ rho0 N := by
      calc rho0 N ^ 4 ≤ rho0 N ^ 1 := pow_le_pow_of_le_one hρ0.le (by linarith) (by norm_num)
        _ = _ := pow_one _
    have h3 : errB3c * rho0 N ^ 4 ≤ 16 * (τ / 32) := by
      refine mul_le_mul h1 (h2.trans hρτ) (by positivity) (by norm_num)
    linarith
  have hang : 2 * √(3 * τ) + rho0 N ^ 2 ≤ η' := by
    have : rho0 N ^ 2 ≤ rho0 N := by nlinarith
    linarith
  have hnear := fun t ht z hm hn hz => angle_near c k herr hτ1 hτ0 hang (t := t) ht (z := z) hm hn hz
  have hcn := card_near_le (xl := xl) (xr := xr) (R₁ := R₁) c (by linarith) fun t ht z hm hn hz => (hnear t ht z hm hn hz).1
  have he0 : 0 ≤ D.e.real (recC (-A) A 0 L) := measureReal_nonneg
  have hWL : 0 ≤ (xr - xl) * L := mul_nonneg (by linarith) (by linarith)
  refine ⟨fun y => 4 * (rowF X F L xl xr R₁ y).card, fun y => by positivity, fun Y hY hH => ?_, ?_⟩
  · have h := row_sum c k hL1 hY hH
    rw [← mul_sum]
    have h1 : 0 ≤ (12 + η) * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1) := by positivity
    have e : (4 * (1000 + 240000 / alp) + 12 + η) * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1) =
      4 * ((1000 + 240000 / alp) * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1)) +
        (12 + η) * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1) := by ring
    rw [e]
    linarith
  intro y₀ y₁ hy₀ hy hy₁
  have hW : 0 < xr - xl := by linarith
  have hmid : ∀ z ∈ recC xl xr y₀ y₁, Mid L xl xr R₁ z := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have hsub : recC xl xr y₀ y₁ ⊆ recC (-A) A 0 L := fun z hz => (hmid z hz).rect k
  set I : Finset (Fin N) := univ.filter fun i => ∃ p ∈ D.P, p ∈ recC xl xr y₀ y₁ ∧ sph F N p = Zc X i with hI
  -- the charge as a sum over `I`
  have hq : ∑ p ∈ D.P, (recC xl xr y₀ y₁).indicator D.q p = ∑ i ∈ I, (6 - (deg (Zc X) i : ℝ)) := by
    have hex : ∀ p, p ∈ D.P → ∃ i, sph F N p = Zc X i := fun p hp => (hfit.points p (D.mem_P p hp)).1 hp
    choose g hg using hex
    have e : ∑ p ∈ D.P, (recC xl xr y₀ y₁).indicator D.q p = ∑ p ∈ D.P.filter (· ∈ recC xl xr y₀ y₁), D.q p := by
      rw [sum_filter]; exact sum_congr rfl fun p _ => by simp only [Set.indicator]
    rw [e]
    refine sum_bij (fun p hp => g p (mem_filter.mp hp).1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_univ _, p, h1, h2, hg p h1⟩
    · intro p hp p' hp' h
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      obtain ⟨h1', h2'⟩ := mem_filter.mp hp'
      exact sph_inj c.fl (mem_Bx hAL (hsub h2)) (mem_Bx hAL (hsub h2')) (by rw [hg p h1, hg p' h1', h])
    · intro i hi
      obtain ⟨-, p, h1, h2, h3⟩ := mem_filter.mp hi
      exact ⟨p, mem_filter.mpr ⟨h1, h2⟩, c.hZ.2.2.1 (by rw [← hg p h1, h3])⟩
    · intro p hp
      exact hfit.charge p (mem_filter.mp hp).1 _ (hg p (mem_filter.mp hp).1)
  rw [hq]
  have hch := charge_le c.hZ I (nearF X F L xl xr R₁) (rowF X F L xl xr R₁ y₀ ∪ rowF X F L xl xr R₁ y₁) hη0.le
    (by
      intro t ht htT i hi
      obtain ⟨-, z, hm, hn, hz⟩ := mem_filter.mp ht
      exact (hnear t htT z hm hn hz).2 i hi)
    (by
      intro t ht i j hi hj hiI hjI
      obtain ⟨-, p, h1, h2, h3⟩ := mem_filter.mp hiI
      obtain ⟨z, hz, hzr, hbd⟩ := crosses c hsub ht hi hj h2 h3 fun w hw h =>
        hjI (mem_filter.mpr ⟨mem_univ _, w, (hfit.points w (hsub hw)).2 ⟨j, h⟩, hw, h⟩)
      have hm := hmid z hz
      by_cases hn : Near xl xr z
      · exact Or.inl (mem_filter.mpr ⟨ht, z, hm, hn, hzr⟩)
      · refine Or.inr (mem_union.mpr ?_)
        rcases hbd with h | h | h | h
        · exact absurd (Or.inl (by rw [h]; norm_num)) hn
        · exact absurd (Or.inr (by rw [h]; norm_num)) hn
        · exact Or.inl (mem_filter.mpr ⟨ht, z, h, hm, hn, hzr⟩)
        · exact Or.inr (mem_filter.mpr ⟨ht, z, h, hm, hn, hzr⟩))
  have h1 : ((rowF X F L xl xr R₁ y₀ ∪ rowF X F L xl xr R₁ y₁).card : ℝ) ≤
      (rowF X F L xl xr R₁ y₀).card + (rowF X F L xl xr R₁ y₁).card := by exact_mod_cast card_union_le _ _
  have h2 : 2 * η' * (nearF X F L xl xr R₁).card ≤ η * L + η := by
    calc 2 * η' * (nearF X F L xl xr R₁).card ≤ 2 * η' * (504 * (L + 1)) := by gcongr
      _ = η * L + η := by rw [hη']; ring
  dsimp only
  linarith

end Paper3.SqrtLimit.X
