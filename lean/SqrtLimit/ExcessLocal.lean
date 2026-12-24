import SqrtLimit.Excess

/-!
# Node C1, part 3: locality of the trial field and of the sector margins

`R = clipRadius ≈ 0.6204`, `ρ = √(N/4π)`. The trial potential at `y` is `0` if `y` is in no clipped cell; on the clipped
cell of `x_i` (`dist y x_i ≤ R/ρ`) it is given by the effective sites `a` of `x_i`, and those with `‖a‖ > 2R` do not enter
the clipped cell, its facets or the ray profile. So only points within `3R/ρ < 6.7/√N` of `y` are used.

-/

noncomputable section

open Set Real Filter Finset Metric
open scoped Topology Classical InnerProductSpace

namespace Paper3.SqrtLimit.Excess

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.KeptMargin

/-! ## Planar cells: sites with `‖a‖ > 2R` do not matter -/

/-- The sites that can touch the clipped cell. -/
def nearSites (S : Finset ℂ) (R : ℝ) : Finset ℂ := S.filter fun a => ‖a‖ ≤ 2 * R

private theorem inner_far {z a : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (ha : ¬‖a‖ ≤ 2 * R) : 2 * ⟪z, a⟫_ℝ < ‖a‖ ^ 2 := by
  have h1 := real_inner_le_norm z a
  have h2 := mul_le_mul_of_nonneg_right hz (norm_nonneg a)
  push Not at ha
  nlinarith [norm_nonneg z]

theorem clippedPlanarCell_near (S : Finset ℂ) (R : ℝ) :
    clippedPlanarCell (↑(nearSites S R)) R = clippedPlanarCell (↑S) R := by
  ext z
  rw [clippedPlanarCell_mem, clippedPlanarCell_mem]
  refine and_congr_right fun hz => ⟨fun h a ha => ?_, fun h a ha => h a (Finset.mem_filter.mp ha).1⟩
  by_cases hn : ‖a‖ ≤ 2 * R
  · exact h a (Finset.mem_filter.mpr ⟨ha, hn⟩)
  · exact (inner_far hz hn).le

theorem facetPoints_near (S : Finset ℂ) (R : ℝ) (a : ℂ) :
    facetPoints (↑(nearSites S R)) R a = facetPoints (↑S) R a := by
  unfold facetPoints; rw [clippedPlanarCell_near]

theorem facetWidth_near (S : Finset ℂ) (R : ℝ) (a : ℂ) :
    facetWidth (↑(nearSites S R)) R a = facetWidth (↑S) R a := by
  unfold facetWidth facetLower facetUpper facetParameters; rw [facetPoints_near]

theorem cellExit_le (S : Finset ℂ) {R : ℝ} (hR : 0 < R) (u : ℂ) : cellExit S R u ≤ R := by
  have h := inv_anti₀ (one_div_pos.mpr hR) (clip_weight_le S R u)
  simpa [cellExit] using h

/-! ## The sphere -/

variable {N : ℕ}

theorem densityScale_pos (hN : 0 < N) : 0 < densityScale N := Strain.densityScale_pos hN

/-- A clipped cell lies within `R/ρ` of its point. -/
theorem dist_le_of_clip {x y : Point} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hy : y ∈ sphericalClip x ρ R) :
    dist y x ≤ R / ρ := by
  change 1 / √(1 + R ^ 2 / ρ ^ 2) ≤ 1 - dist y x ^ 2 / 2 at hy
  have hs : 0 < R / ρ := by positivity
  rw [← div_pow] at hy
  set s := R / ρ
  set t := √(1 + s ^ 2) with ht
  have ht2 : t ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by nlinarith)
  have h1 : 2 - 2 / t ≤ t ^ 2 - 1 := by
    have : 2 / t * t = 2 := by field_simp
    have h2 : 0 ≤ (t - 1) * (t ^ 2 + t - 2) := mul_nonneg (by linarith) (by nlinarith)
    have h3 : (2 - 2 / t) * t ≤ (t ^ 2 - 1) * t := by nlinarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have h2 : dist y x ^ 2 ≤ s ^ 2 := by
    have : 2 / t = 2 * (1 / t) := by ring
    linarith
  exact (sq_le_sq₀ dist_nonneg hs.le).mp h2

/-! ## The terms attached to a point -/

private theorem near_of_width_pos {S : Finset ℂ} {a : ℂ} (hw : 0 < facetWidth (↑S) clipRadius a) :
    ‖a‖ ≤ 2 * clipRadius := by
  by_contra hn
  have he : facetPoints (↑S) clipRadius a = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    exact (inner_far (clippedPlanarCell_mem.mp hz.1).1 hn).ne hz.2
  simp [facetWidth, facetLower, facetUpper, facetParameters, he] at hw

theorem physicalFacets_eq_near (X : Configuration N) (i : Fin N) :
    physicalFacets X i = (nearSites (siteSet X i (densityScale N)) clipRadius).filter
      fun a => 0 < facetWidth (↑(nearSites (siteSet X i (densityScale N)) clipRadius)) clipRadius a := by
  have hco : (↑(siteSet X i (densityScale N)) : Set ℂ) = effectiveSites X i (densityScale N) :=
    Set.Finite.coe_toFinset _
  ext a
  simp only [physicalFacets, Finset.mem_filter, facetWidth_near, hco]
  refine ⟨fun h => ⟨Finset.mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩, fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩⟩
  exact near_of_width_pos (S := siteSet X i (densityScale N)) (by rw [hco]; exact h.2)

end Paper3.SqrtLimit.Excess
