import LowerBound.KeptMarginTight3
import SqrtUpper.Statements

/-!
# Node C1, part 1: the energy bound with the field term kept

Plan of the node (files `ExcessField`, `ExcessLocal`, `Excess`):

1. (this file) Chandler's comparison for the placed trial potential `z_X` (`placed_trial_comparison`) is an
   *equality* with the term `dirichletIntegral p G`, where `G` is the tangential gradient of `z_X − h_X`. The kept-margin
   bound `configuration_geodesic_lower_tight3` starts from `placed_gnomonic_comparison`, which drops that term. Here the
   comparison is taken with the term (`placed_gnomonic_comparison_field`), and the radial part of the proof is repeated
   with its limit `D` as a parameter (`sector_sum_le_of_limit`). Result: `orderedEnergy_kept_field`.
2. (this file) `G` is existential in the library. `surfaceGradient f y` is *the* tangential gradient of `f` at `y`
   (unique, `IsSurfaceGradient.unique`; `0` if there is none). `trialField X = surfaceGradient (trialPot X)`, where
   `trialPot X` is the library's explicit cell-by-cell formula `placedTrial`, and `∇h_X = poleField X` is an explicit sum.
   The field term is `(1/2π) ∫ ‖poleField X − trialField X‖² dσ`.
3. (`Excess`) The three other terms are written as nonnegative local terms, all four are collected in one Borel measure
   `excessMeasure X`, and its total mass is at most `D_N + C`.
4. (`ExcessLocal`) `trialPot X` near `y`, hence `trialField X y`, depends only on the points of `X` within `7/√N` of `y`.

`sector_sum_le_of_limit` is a copy, up to the parameter `D`, of the body of `configuration_geodesic_lower_tight3`
(`LowerBound/MetricBudgetSector3.lean`), itself a copy of Chandler's `configuration_geodesic_lower`
(`SphericalCalibratedLower.lean`, Copyright (c) 2026 XTT, Apache 2.0). Everything else reuses the frozen lemmas.
-/

noncomputable section

open Set Real Filter MeasureTheory Finset
open scoped Topology Classical InnerProductSpace

namespace Paper3.SqrtLimit.Excess

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.MetricBudget
open SphericalLogEnergy.KeptMargin
open Paper3.SqrtUpper (σ pole)

/-! ## The tangential gradient at a point -/

/-- `u` is the tangential gradient of `f` at `y`: `u ⟂ y`, and `(f ∘ γ)' = ⟪γ', u⟫` for every differentiable
curve `γ` on the sphere through `y`. -/
def IsSurfaceGradient (f : Point → ℝ) (u : Space) (y : Point) : Prop :=
  ⟪u, (y : Space)⟫_ℝ = 0 ∧ IsCurveGradientAt f (fun _ => u) y

/-- The tangential gradient of `f` at `y`; `0` if `f` has none there. -/
def surfaceGradient (f : Point → ℝ) (y : Point) : Space :=
  if h : ∃ u, IsSurfaceGradient f u y then h.choose else 0

/-- Every tangent vector is the velocity of a curve on the sphere. -/
theorem exists_curve (y : Point) {v : Space} (hv : ⟪v, (y : Space)⟫_ℝ = 0) :
    ∃ γ : ℝ → Point, γ 0 = y ∧ ContinuousAt γ 0 ∧ HasDerivAt (fun t => (γ t : Space)) v 0 := by
  have hn (t : ℝ) : ‖(y : Space) + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, hv, norm_smul,
      norm_eq_of_mem_sphere, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hp (t : ℝ) : 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
  let c : ℝ → ℝ := fun t => (√(1 + t ^ 2 * ‖v‖ ^ 2))⁻¹
  let γ : ℝ → Point := fun t => ⟨c t • ((y : Space) + t • v), by
    have hs : ‖(y : Space) + t • v‖ = √(1 + t ^ 2 * ‖v‖ ^ 2) := by
      rw [← hn t, Real.sqrt_sq (norm_nonneg _)]
    rw [mem_sphere_zero_iff_norm, norm_smul, hs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp t)).ne']⟩
  have hc : HasDerivAt c 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).const_add 1
    have h2 := (h1.sqrt (hp 0).ne').inv (Real.sqrt_pos.mpr (hp 0)).ne'
    exact h2.congr_deriv (by simp)
  have hl : HasDerivAt (fun t : ℝ => (y : Space) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (y : Space)
  have hd : HasDerivAt (fun t => (γ t : Space)) v 0 := by
    exact (hc.smul hl).congr_deriv (by simp [c])
  exact ⟨γ, Subtype.ext (by simp [γ, c]), Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hd.continuousAt, hd⟩

theorem IsSurfaceGradient.unique {f : Point → ℝ} {u u' : Space} {y : Point}
    (h : IsSurfaceGradient f u y) (h' : IsSurfaceGradient f u' y) : u = u' := by
  obtain ⟨γ, h0, hc, hd⟩ := exists_curve y (v := u - u') (by rw [inner_sub_left, h.1, h'.1, sub_zero])
  have he := (h.2 h0 hc hd).unique (h'.2 h0 hc hd)
  rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero] at he
  exact sub_eq_zero.mp he

theorem IsSurfaceGradient.eq {f : Point → ℝ} {u : Space} {y : Point} (h : IsSurfaceGradient f u y) :
    surfaceGradient f y = u := by
  have hex : ∃ u, IsSurfaceGradient f u y := ⟨u, h⟩
  rw [surfaceGradient, dif_pos hex]
  exact hex.choose_spec.unique h

/-! ## The two fields -/

variable {N : ℕ}

/-- Chandler's trial potential `z_X`, cell by cell: on the clipped spherical Voronoi cell of `x_i` the ray profile
`clippedTrialRay` of its effective sites in gnomonic coordinates, `0` outside the clipped cells (library: `placedTrial`,
`cellTrial`). -/
def trialPot (X : Configuration N) (y : Point) : ℝ :=
  if hN : 0 < N then placedTrial hN X y else 0

/-- `G_X = ∇z_X`, the tangential gradient of the trial potential (it exists a.e., `trialField_spec`). -/
def trialField (X : Configuration N) (y : Point) : Space := surfaceGradient (trialPot X) y

/-- `∇h_X` for `h_X = −Σ_i log |· − x_i|`: the sum of the gradients of the poles. -/
def poleField (X : Configuration N) (y : Point) : Space := ∑ i, poleGradient (X i) y

/-- `∇h_X − G_X`. The poles cancel: it is bounded a.e.. -/
def mismatch (X : Configuration N) (y : Point) : Space := poleField X y - trialField X y

theorem trialPot_eq (hN : 0 < N) (X : Configuration N) : trialPot X = placedTrial hN X := by
  funext y; rw [trialPot, dif_pos hN]

theorem injective_of_separated (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    Function.Injective X := by
  have hsep : 0 < 2 / √(N : ℝ) := by positivity
  intro i j he
  by_contra hn
  have hh := hs i j hn
  rw [he, dist_self] at hh
  linarith

/-- A curve gradient `trialGradient X G` of the trial potential is `trialField`, and then `‖G‖ = ‖∇h − G_X‖`. -/
theorem norm_eq_mismatch (hN : 0 < N) {X : Configuration N} {G : Point → Space} {y : Point}
    (ht : ⟪trialGradient X G y, (y : Space)⟫_ℝ = 0)
    (hg : IsCurveGradientAt (placedTrial hN X) (trialGradient X G) y) :
    trialField X y = trialGradient X G y ∧ mismatch X y = -G y := by
  have h : trialField X y = trialGradient X G y := by
    rw [trialField, trialPot_eq hN]
    exact IsSurfaceGradient.eq ⟨ht, hg⟩
  exact ⟨h, by rw [mismatch, h, trialGradient, poleField]; abel⟩

/-! ## The comparison with the field term -/

/-- `placed_gnomonic_comparison` as an identity, with the field term `(1/2π) ∫ ‖∇h_X − G_X‖²`; also the facts on
`G_X` that hold a.e. -/
theorem placed_gnomonic_comparison_field (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    AEStronglyMeasurable (mismatch X) σ ∧ (∃ B : ℝ, ∀ᵐ y ∂σ, ‖mismatch X y‖ ≤ B) ∧
    (∀ᵐ y ∂σ, IsSurfaceGradient (trialPot X) (trialField X y) y) ∧
    ∃ D : ℝ, Tendsto (fun ε => gnomonicDirichletSum X (densityScale N * tan ε) - (N : ℝ) * log ε⁻¹) (𝓝[>] 0) (𝓝 D) ∧
      orderedEnergy X - background * (N : ℝ) ^ 2 =
        2 * N * (coreShift - log (densityScale N)) - placedMassSum X - D + (∫ y, ‖mismatch X y‖ ^ 2 ∂σ) / (2 * π) := by
  have hx := injective_of_separated hN hs
  obtain ⟨G, D, hm, hb, ht, hg, hl, heq, -⟩ := placed_trial_comparison pole hN hx hs
  have hae : ∀ᵐ y ∂σ, trialField X y = trialGradient X G y ∧ mismatch X y = -G y := by
    filter_upwards [hg] with y hy using norm_eq_mismatch hN (ht y) hy
  refine ⟨(hm.neg.aestronglyMeasurable (μ := σ)).congr (hae.mono fun y hy => hy.2.symm), ?_, ?_, D,
    hl.congr' (excised_gnomonic_integral pole hN hx hs hm hb ht hg), ?_⟩
  · obtain ⟨B, hB⟩ := hb
    exact ⟨B, hae.mono fun y hy => by rw [hy.2, norm_neg]; exact hB y⟩
  · filter_upwards [hae, hg] with y hy hgy
    refine ⟨by rw [hy.1]; exact ht y, ?_⟩
    intro γ r v he hc hd
    rw [trialPot_eq hN]
    simp only [hy.1]
    exact hgy he hc hd
  · have hi : (∫ y, ‖mismatch X y‖ ^ 2 ∂σ) = ∫ y, ‖G y‖ ^ 2 ∂sphereArea pole :=
      integral_congr_ae (hae.mono fun y hy => by dsimp only; rw [hy.2, norm_neg])
    rw [placed_gnomonic_mass pole hN hx hs] at heq
    rw [hi]
    exact heq

/-! ## The radial part, with the limit as a parameter -/

open private cutoff_tendsTo_ms3 meridian_action_ms3 from LowerBound.MetricBudgetSector3

/-- Copy of the proof of `configuration_geodesic_lower_tight3` for a given limit `D` of the excised radial integrals. -/
theorem sector_sum_le_of_limit (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {D : ℝ}
    (hD : Tendsto (fun ε => gnomonicDirichletSum X (densityScale N * tan ε) - (N : ℝ) * log ε⁻¹) (𝓝[>] 0) (𝓝 D)) :
    (∑ i, cellSectorAction (siteSet X i (densityScale N))) - N * log (densityScale N) -
      (N : ℝ) * (2 * π) * rayMetricCostTight3 N ≤
        2 * N * (coreShift - log (densityScale N)) - placedMassSum X - D := by
  have hx := injective_of_separated hN hs
  let p := pole
  let ρ := densityScale N
  let S (i : Fin N) := siteSet X i ρ
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  choose M hMp hM using angularField_uniform_apex hN hs
  let δ (ε : ℝ) := ρ*tan ε
  have hδ := cutoff_tendsTo_ms3 hρ
  have hδsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), δ ε∈Ioc 0 physicalInradius := by
    apply hδ.eventually
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds physicalInradius_pos)] with r hr hR
    exact ⟨hr,(show r<physicalInradius from hR).le⟩
  let U (ε : ℝ) := ∑ i, innerError coreShift (M i) (δ ε)
  have hU : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    unfold U δ
    simpa only [Finset.sum_const_zero,Function.comp_apply] using (tendsto_finsetSum Finset.univ (fun i _ => (innerError_tendsTo_zero coreShift (M i)).comp hδ))
  have hcost := innerMassCost_tendsTo_zero.comp hδ
  have hlog := radial_cutoff_log hρ
  have hmain := ((tendsto_const_nhds (x := -placedMassSum X)).sub hD).sub ((tendsto_const_nhds (x := (N:ℝ))).mul hlog)
  have hlim := ((hmain.add_const (2*(N:ℝ)*coreShift)).add ((tendsto_const_nhds (x := 2*π)).mul hU)).add
    ((tendsto_const_nhds (x := (N:ℝ)*(2*π))).mul hcost) |>.add_const ((N:ℝ)*(2*π)*rayMetricCostTight3 N)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∑ i,cellSectorAction (S i)) ≤ -placedMassSum X-(gnomonicDirichletSum X (δ ε)-(N:ℝ)*log ε⁻¹)-
        (N:ℝ)*(log (δ ε)-log ε)+2*(N:ℝ)*coreShift+(2*π)*U ε+
        ((N:ℝ)*(2*π))*innerMassCost (δ ε)+(N:ℝ)*(2*π)*rayMetricCostTight3 N := by
    filter_upwards [hδsmall,eventually_gnomonic_dirichlet_integrable p hN hx hs] with ε hcut hI
    let mass (i : Fin N) (θ : ℝ) := ∫ r in (0:ℝ)..angularExit (S i) θ, physicalMassDensity ρ r (angularField (S i) θ r)
    let dir (i : Fin N) (θ : ℝ) := ∫ r in δ ε..angularExit (S i) θ, gnomonicRayDirichlet ρ (S i) θ r
    have hiM (i : Fin N) : IntegrableOn (mass i) (Ioo (-π) π) := gnomonic_mass_integrable p hN hx hs i
    have hiD (i : Fin N) : IntegrableOn (dir i) (Ioo (-π) π) := hI i
    have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioo (-π) π) := integrableOn_const measure_Ioo_lt_top.ne
    have hconstInt (c : ℝ) : (∫ _ : ℝ in Ioo (-π) π, c)=2*π*c := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),intervalIntegral.integral_const]
      rw [smul_eq_mul]
      ring
    have hcomp (i : Fin N) : cellSectorAction (S i) ≤
        -(∫ t in Ioo (-π) π,mass i t)-(∫ t in Ioo (-π) π,dir i t)+log (δ ε)⁻¹+2*coreShift+
          (2*π)*(innerError coreShift (M i) (δ ε)+innerMassCost (δ ε)+rayMetricCostTight3 N) := by
      have hi₁ : IntegrableOn (fun t => -mass i t-dir i t) (Ioo (-π) π) := (hiM i).neg.sub (hiD i)
      have hi₂ : IntegrableOn (fun t => -mass i t-dir i t+log (δ ε)⁻¹/(2*π)) (Ioo (-π) π) := hi₁.add (hconst _)
      have hint : IntegrableOn (fun t => -mass i t-dir i t+log (δ ε)⁻¹/(2*π)+coreShift/π) (Ioo (-π) π) := hi₂.add (hconst _)
      have hf := cell_sector_action_lower_tight3 hN hs i hcut
        (fun t => hM i t (δ ε) hcut.1 (hcut.2.trans (min_le_left ..)))
        (by simp only [meridian_action_ms3]; exact hint)
      dsimp only at hf
      simp_rw [meridian_action_ms3] at hf
      change cellSectorAction (S i) ≤ (∫ θ in Ioo (-π) π, -mass i θ-dir i θ+log (δ ε)⁻¹/(2*π)+coreShift/π)+_ at hf
      rw [integral_add hi₂ (hconst (coreShift/π)),integral_add hi₁ (hconst (log (δ ε)⁻¹/(2*π))),
        integral_sub (f := fun t => -mass i t) (hiM i).neg (hiD i),integral_neg,hconstInt,hconstInt] at hf
      convert hf using 1; field_simp [pi_ne_zero]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcomp i)
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    change _ ≤ - (∑ i,∫ θ in Ioo (-π) π,mass i θ)-((∑ i,∫ θ in Ioo (-π) π,dir i θ)-_)-_+_+_+_+_
    dsimp only [U]
    simp only [Real.log_inv] at hh ⊢
    linarith only [hh]
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hlim he
  simp only [mul_zero, add_zero] at h
  change (∑ i,cellSectorAction (S i))-(N:ℝ)*log ρ-(N:ℝ)*(2*π)*rayMetricCostTight3 N ≤
    2*N*(coreShift-log ρ)-placedMassSum X-D
  linarith only [h]

/-! ## The kept form with the field term -/

/-- **Kept-margin bound with the field term** (`orderedEnergy_kept_lower_tight3` plus `(1/2π)∫‖∇h_X − G_X‖²`), for every
`2/√N`-separated configuration; no certificate is used. -/
theorem orderedEnergy_kept_field (hN : 3 ≤ N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    baseline N - 246.345 + (∫ y, ‖mismatch X y‖ ^ 2 ∂σ) / (2 * π) + marginSum X
      + (-facetCoefficient) * lostFacets X + (-edgePressure) * areaDefect X ≤ orderedEnergy X := by
  have hN₀ : 0 < N := by omega
  obtain ⟨-, -, -, D, hD, heq⟩ := placed_gnomonic_comparison_field hN₀ hs
  have he := sector_sum_le_of_limit hN₀ hs hD
  have hc := configuration_sector_identity hN₀ hs
  have hcost := all_ray_metric_cost_tight3 hN₀
  have hbase := scaled_constant hN₀
  obtain ⟨-, -, hγ⟩ := coefficient_bounds
  unfold baseline
  linarith only [hc, he, heq, hcost, hbase, hγ]

end Paper3.SqrtLimit.Excess
