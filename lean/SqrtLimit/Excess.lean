import SqrtLimit.ExcessField
import LowerBound.S3Main
import PerBoxGainProof.Final
import Proof.Bridge

/-!
# Node C1: the local excess measure and its total mass

Only the inequality `mass ≤ D_N + C` is proved, which is what is used. Plan of the node: header of
`ExcessField`. For a configuration `X` of `N` points, `excessMeasure X` is the Borel measure on `S²`

  `μ_X(Ω) = (1/4π) ∫_Ω ‖∇h_X − G_X‖² dσ + Σ_{x_i ∈ Ω} ½[Σ_{a facet of cell i} f_a + |γ| (deg_T(i) − k_i)]
              + ½ |α| (N/4π) σ(Ω ∖ ∪_i clipped cells)`     (`excessMeasure_real`)

* `∇h_X = poleField X`, `G_X = trialField X` (gradient of the explicit cell-by-cell trial potential `trialPot X`);
* `f_a = KeptMargin.sectorMargin X i a ≥ 0` over `physicalFacets X i`, `k_i` their number, `deg_T` the degree in the
  triangulation `T` of paper 2 (`Strain.deg`); `γ = facetCoefficient < 0`, `α = edgePressure ≤ 0`;
* `uncovered X` is the set of points in no clipped cell.

Main results: `excessMeasure_real` (the formula; all terms nonnegative), `excessMeasure_univ_le` (every separated
configuration), `excess_le` (minimisers: `μ_X(S²) ≤ D_N + 123.466`).
-/

noncomputable section

open Set Real Filter MeasureTheory Finset
open scoped Topology Classical InnerProductSpace

namespace Paper3.SqrtLimit.Excess

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.KeptMargin
open Paper3.SqrtUpper (σ pole)

variable {N : ℕ}

/-! ## Terms attached to the points -/

/-- `deg_T(i) − k_i`: edges of the triangulation at `x_i` that are not physical facets of its clipped cell. -/
def lostAt (X : Configuration N) (i : Fin N) : ℝ :=
  (Strain.deg (fun k => (X k : Space)) i : ℝ) - (physicalFacets X i).card

/-- The part of the excess attached to `x_i`: `½[Σ_a f_a + |γ| (deg_T(i) − k_i)]`. -/
def pointExcess (X : Configuration N) (i : Fin N) : ℝ :=
  (cellMargin X i + (-facetCoefficient) * lostAt X i) / 2

theorem sectorMargin_nonneg (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N)
    {a : ℂ} (ha : a ∈ physicalFacets X i) : 0 ≤ sectorMargin X i a := by
  refine le_trans ?_ (QuadGain.sectorMargin_gainQ QuadGain.perBoxGain_40 (by norm_num) hN hs i ha)
  unfold QuadGain.facetGainQ QuadGain.gainQ
  split_ifs <;> positivity

theorem cellMargin_nonneg (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    0 ≤ cellMargin X i := Finset.sum_nonneg fun _ ha => sectorMargin_nonneg hN hs i ha

/-- `k_i ≤ ` strict Delaunay degree (Chandler's `physical_facet_strictly_exposed`, paper 2's `facetNbr`). -/
theorem card_facets_le (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    (physicalFacets X i).card ≤ RouteAExt.delaunayDeg (fun k => (X k : Space)) i := by
  have hx := injective_of_separated hN hs
  refine Finset.card_le_card_of_injOn (Strain.facetNbr X i) (fun a ha => ?_) (Strain.facetNbr_injOn hN hx hs i)
  simpa using (Strain.facetNbr_spec hN hx hs i ha).2.1

theorem delaunayDeg_le_deg {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z) (i : Fin N) :
    RouteAExt.delaunayDeg Z i ≤ Strain.deg Z i := by
  unfold Strain.deg Smale7.ErrorControl.RouteAGL.surfDeg
  split_ifs with hpos
  · refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Strain.strict_generic hZ hinj hpos hj
  · exact le_of_eq (by unfold RouteAExt.delaunayDeg; congr 1)

theorem sum_deg_le (hN : 3 ≤ N) (Z : Fin N → Space) : (∑ i, (Strain.deg Z i : ℝ)) ≤ 6 * N - 12 := by
  have key : ∀ Y : Fin N → Space,
      (∑ i, (Smale7.ErrorControl.ChandlerSpec.delaunayDeg Y i : ℝ)) ≤ 6 * N - 12 := by
    intro Y
    have h' : ((∑ i, RouteAExt.delaunayDeg Y i : ℕ) : ℝ) ≤ ((6 * N - 12 : ℕ) : ℝ) := by
      exact_mod_cast RouteAExt.delaunay_euler hN Y
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sum] at h'
    push_cast at h'
    exact h'
  unfold Strain.deg Smale7.ErrorControl.RouteAGL.surfDeg
  split_ifs
  · exact key _
  · exact key _

theorem lostAt_nonneg (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    0 ≤ lostAt X i := by
  have h1 := card_facets_le hN hs i
  have h2 := delaunayDeg_le_deg (Z := fun k => (X k : Space)) (fun i => norm_eq_of_mem_sphere (X i))
    (fun i j h => injective_of_separated hN hs (Subtype.ext h)) i
  have h3 : ((physicalFacets X i).card : ℝ) ≤ Strain.deg (fun k => (X k : Space)) i := by
    exact_mod_cast h1.trans h2
  unfold lostAt; linarith

theorem sum_lostAt_le (hN : 3 ≤ N) (X : Configuration N) : ∑ i, lostAt X i ≤ lostFacets X := by
  have h := sum_deg_le hN (fun k => (X k : Space))
  unfold lostAt lostFacets
  rw [Finset.sum_sub_distrib]
  linarith

theorem facetCoefficient_neg : 0 < -facetCoefficient := by
  have := coefficient_bounds.2.2; linarith

theorem pointExcess_nonneg (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    0 ≤ pointExcess X i := by
  have h1 := cellMargin_nonneg hN hs i
  have h2 := mul_nonneg facetCoefficient_neg.le (lostAt_nonneg hN hs i)
  unfold pointExcess; linarith

theorem sum_pointExcess_le (hN : 3 ≤ N) (X : Configuration N) :
    ∑ i, pointExcess X i ≤ (marginSum X + (-facetCoefficient) * lostFacets X) / 2 := by
  have h := mul_le_mul_of_nonneg_left (sum_lostAt_le hN X) facetCoefficient_neg.le
  unfold pointExcess marginSum
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-! ## The uncovered area -/

/-- The points of the sphere in no clipped cell: at geodesic distance more than `arctan(clipRadius/ρ)` from every
point of `X`, `ρ = √(N/4π)`. -/
def uncovered (X : Configuration N) : Set Point :=
  {y | ∀ i, y ∉ sphericalClip (X i) (densityScale N) clipRadius}

theorem uncovered_measurable (X : Configuration N) : MeasurableSet (uncovered X) := by
  have h : uncovered X = ⋂ i, (sphericalClip (X i) (densityScale N) clipRadius)ᶜ := by
    ext y; simp [uncovered]
  rw [h]
  exact MeasurableSet.iInter fun i => (sphericalClip_closed ..).measurableSet.compl

/-- On the Voronoi cell of `x_i`, uncovered means outside the clip of `x_i`. -/
theorem uncovered_iff {X : Configuration N} {i : Fin N} {y : Point} (hy : y ∈ voronoiCell X i) :
    y ∈ uncovered X ↔ y ∉ sphericalClip (X i) (densityScale N) clipRadius := by
  refine ⟨fun h => h i, fun h j hj => h ?_⟩
  have hd := hy j
  have hsq : dist y (X i) ^ 2 ≤ dist y (X j) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  change _ ≤ siteCosine (X i) y
  change _ ≤ siteCosine (X j) y at hj
  unfold siteCosine at hj ⊢
  linarith

open private physical_area_integral raw_area_bound radialAreaDensity radialAreaDensity_continuous
  from SphericalFlatArea

/-- `physical_flat_area_bound` with the uncovered area kept:
`(N/4π) σ(uncovered) ≤ N − Σ_i A_i + 11.73`. The proof follows Chandler's (`SphericalFlatArea.lean`, Copyright (c) 2026
XTT, Apache 2.0) and keeps the clipped cells instead of enlarging them to the Voronoi cells. -/
theorem uncovered_area_le (hN : 3 ≤ N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    N / (4 * π) * σ.real (uncovered X) ≤ areaDefect X + 11.73 := by
  let ρ := densityScale N
  let H := ρ^2*(gnomonicFactor ρ clipRadius)^3
  have hN₀ : 0<N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hx := injective_of_separated hN₀ hs
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hH : 0≤H := by unfold H gnomonicFactor; positivity
  have hr := radialAreaDensity_continuous hρ
  let f : Point → ℝ := (uncovered X)ᶜ.indicator 1
  have hf : Integrable f σ := (integrable_const (1 : ℝ)).indicator (uncovered_measurable X).compl
  have h₁ (i : Fin N) : flatCellArea (siteSet X i ρ) ≤ H*(∫ y in voronoiCell X i, f y ∂σ) := by
    let S := siteSet X i ρ
    let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
    have hu : (∫ y in voronoiCell X i, f y ∂σ) = ∫ y in U, (1:ℝ) ∂σ := by
      rw [← setIntegral_indicator (s := voronoiCell X i) (sphericalClip_closed (X i) ρ clipRadius).measurableSet]
      refine setIntegral_congr_fun (voronoiCell_closed ..).measurableSet fun y hy => ?_
      have := uncovered_iff hy
      by_cases hc : y ∈ sphericalClip (X i) ρ clipRadius
      · simp [f, this, ρ, show y ∈ sphericalClip (X i) (densityScale N) clipRadius from hc]
      · simp [f, Set.indicator_of_notMem hc, this,
          show y ∉ sphericalClip (X i) (densityScale N) clipRadius from hc]
    rw [hu]
    change _ ≤ H * ∫ y in U, (1:ℝ) ∂sphereArea pole
    rw [physical_area_integral pole hN₀ hs i,←integral_const_mul]
    have hl := angularExit_continuous S
    have hlhs : Continuous (fun θ => (angularExit S θ)^2/2) := (hl.pow 2).div_const 2
    have hrhs : Continuous (fun θ => H * (∫ r in (0:ℝ)..angularExit S θ, radialAreaDensity ρ r)) := continuous_const.mul ((intervalIntegral.continuous_primitive (fun a b => hr.intervalIntegrable (μ := volume) a b) 0).comp hl)
    apply setIntegral_mono_on (hlhs.continuousOn.integrableOn_compact isCompact_Icc |>.mono Ioo_subset_Icc_self le_rfl)
      (hrhs.continuousOn.integrableOn_compact isCompact_Icc |>.mono Ioo_subset_Icc_self le_rfl) measurableSet_Ioo
    intro θ _
    exact raw_area_bound hρ ⟨(angularExit_pos S θ).le,(angularExit_bounds hN₀ hs i θ).2⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  have htot : (∫ y, f y ∂σ) = 4 * π - σ.real (uncovered X) := by
    have h4 : σ.real univ = 4 * π := sphereArea_total pole
    rw [integral_indicator_one (uncovered_measurable X).compl, measureReal_compl (uncovered_measurable X), h4]
  rw [←Finset.mul_sum,
    show (∑ i, ∫ y in voronoiCell X i, f y ∂σ) = ∫ y, f y ∂σ from (integral_spherical_cells pole hN₀ hx hf).symm,
    htot] at hsum
  have hρsq : ρ^2=(N:ℝ)/(4*π) := sq_sqrt (by positivity)
  have hx' : 0≤1+4*π*radiusSq/(N:ℝ) := by unfold radiusSq; positivity
  have he : 1+clipRadius^2/ρ^2=1+4*π*radiusSq/N := by rw [clipRadius_sq,hρsq]; field_simp
  have hHtot : H * (4 * π) ≤ N + 11.73 := by
    refine le_trans (le_of_eq ?_) (chart_area_excess hN)
    change (ρ^2*(sqrt (1+clipRadius^2/ρ^2))^3)*(4*π)=_
    rw [he,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hx',hρsq]
    norm_num1
    field_simp [Real.pi_ne_zero]
  have hHge : N / (4 * π) ≤ H := by
    have h1 : 1 ≤ gnomonicFactor ρ clipRadius := by
      unfold gnomonicFactor
      exact Real.one_le_sqrt.mpr (by have : 0 ≤ clipRadius ^ 2 / ρ ^ 2 := by positivity
                                     linarith)
    rw [← hρsq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  have hU : 0 ≤ σ.real (uncovered X) := measureReal_nonneg
  have := mul_le_mul_of_nonneg_right hHge hU
  unfold areaDefect
  change (∑ i, flatCellArea (siteSet X i (densityScale N))) ≤ _ at hsum
  linarith

/-! ## The excess measure -/

/-- The local excess measure `μ_X` (formula in reals: `excessMeasure_real`). -/
def excessMeasure (X : Configuration N) : Measure Point :=
  σ.withDensity (fun y => ENNReal.ofReal (‖mismatch X y‖ ^ 2 / (4 * π)))
    + ∑ i, ENNReal.ofReal (pointExcess X i) • Measure.dirac (X i)
    + ENNReal.ofReal ((-edgePressure) * N / (8 * π)) • σ.restrict (uncovered X)

theorem edgePressure_nonneg : 0 ≤ -edgePressure := by
  have := coefficient_bounds.2.1; linarith

theorem mismatch_sq_integrable (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    Integrable (fun y => ‖mismatch X y‖ ^ 2) σ := by
  obtain ⟨hm, ⟨B, hB⟩, -⟩ := placed_gnomonic_comparison_field hN hs
  refine Integrable.of_bound (hm.norm.pow 2) (B ^ 2) (hB.mono fun y hy => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

/-- `G_X` is a.e. the tangential gradient of the trial potential. -/
theorem trialField_spec (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    ∀ᵐ y ∂σ, IsSurfaceGradient (trialPot X) (trialField X y) y :=
  (placed_gnomonic_comparison_field hN hs).2.2.1

theorem excessMeasure_isFinite (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    IsFiniteMeasure (excessMeasure X) := by
  have h1 : IsFiniteMeasure (σ.withDensity (fun y => ENNReal.ofReal (‖mismatch X y‖ ^ 2 / (4 * π)))) :=
    isFiniteMeasure_withDensity_ofReal ((mismatch_sq_integrable hN hs).div_const _).2
  have h2 : ∀ (r : ℝ) (μ : Measure Point) [IsFiniteMeasure μ], IsFiniteMeasure (ENNReal.ofReal r • μ) :=
    fun r μ _ => μ.smul_finite ENNReal.ofReal_ne_top
  have h3 : IsFiniteMeasure (∑ i, ENNReal.ofReal (pointExcess X i) • Measure.dirac (X i)) := by
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => (h2 _ (Measure.dirac (X i))).measure_univ_lt_top
  have h4 := h2 ((-edgePressure) * N / (8 * π)) (σ.restrict (uncovered X))
  unfold excessMeasure
  infer_instance

/-- **The excess on a Borel set**, all terms nonnegative (`pointExcess_nonneg`, `edgePressure_nonneg`). -/
theorem excessMeasure_real (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {Ω : Set Point}
    (hΩ : MeasurableSet Ω) :
    (excessMeasure X).real Ω = (∫ y in Ω, ‖mismatch X y‖ ^ 2 ∂σ) / (4 * π)
      + ∑ i ∈ univ.filter (fun i => X i ∈ Ω), pointExcess X i
      + (-edgePressure) * N / (8 * π) * σ.real (Ω ∩ uncovered X) := by
  have hi := ((mismatch_sq_integrable hN hs).div_const (4 * π))
  have h0 : 0 ≤ (-edgePressure) * N / (8 * π) := by have := edgePressure_nonneg; positivity
  have e1 : σ.withDensity (fun y => ENNReal.ofReal (‖mismatch X y‖ ^ 2 / (4 * π))) Ω =
      ENNReal.ofReal ((∫ y in Ω, ‖mismatch X y‖ ^ 2 ∂σ) / (4 * π)) := by
    rw [withDensity_apply _ hΩ, ← integral_div, ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ fun y => by positivity)]
  have e2 : (∑ i, ENNReal.ofReal (pointExcess X i) • Measure.dirac (X i)) Ω =
      ENNReal.ofReal (∑ i ∈ univ.filter (fun i => X i ∈ Ω), pointExcess X i) := by
    rw [Measure.finsetSum_apply, Finset.sum_filter,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [pointExcess_nonneg hN hs i]]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : X i ∈ Ω <;> simp [Measure.dirac_apply' _ hΩ, h]
  have e3 : (ENNReal.ofReal ((-edgePressure) * N / (8 * π)) • σ.restrict (uncovered X)) Ω =
      ENNReal.ofReal ((-edgePressure) * N / (8 * π) * σ.real (Ω ∩ uncovered X)) := by
    rw [Measure.smul_apply, Measure.restrict_apply hΩ, smul_eq_mul, ENNReal.ofReal_mul h0, ofReal_measureReal]
  have hA : 0 ≤ (∫ y in Ω, ‖mismatch X y‖ ^ 2 ∂σ) / (4 * π) :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have hB : 0 ≤ ∑ i ∈ univ.filter (fun i => X i ∈ Ω), pointExcess X i :=
    Finset.sum_nonneg fun i _ => pointExcess_nonneg hN hs i
  have hC : 0 ≤ (-edgePressure) * N / (8 * π) * σ.real (Ω ∩ uncovered X) := mul_nonneg h0 measureReal_nonneg
  rw [measureReal_def, excessMeasure, Measure.add_apply, Measure.add_apply, e1, e2, e3,
    ← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) hC,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg hA hB) hC)]

/-! ## Total mass -/

/-- **Total mass, every separated configuration**: `μ_X(S²) ≤ V_N(X) − A_N + 123.466`
(`orderedEnergy X = 2 V_N(X)`, `baseline N = 2 A_N`). -/
theorem excessMeasure_univ_le (hN : 3 ≤ N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    (excessMeasure X).real univ ≤ (orderedEnergy X - baseline N) / 2 + 123.466 := by
  have hN₀ : 0 < N := by omega
  have h1 := orderedEnergy_kept_field hN hs
  have h2 := sum_pointExcess_le hN X
  have h3 := mul_le_mul_of_nonneg_left (uncovered_area_le hN hs) edgePressure_nonneg
  have h4 : (-edgePressure) * 11.73 ≤ 0.587 := by
    have := coefficient_bounds.1; linarith
  rw [excessMeasure_real hN₀ hs MeasurableSet.univ]
  simp only [Measure.restrict_univ, Set.mem_univ, Finset.filter_true, Set.univ_inter]
  have e1 : (∫ y, ‖mismatch X y‖ ^ 2 ∂σ) / (4 * π) = (∫ y, ‖mismatch X y‖ ^ 2 ∂σ) / (2 * π) / 2 := by
    rw [div_div]; congr 1; ring
  have e2 : (-edgePressure) * N / (8 * π) * σ.real (uncovered X) =
      (-edgePressure) * (N / (4 * π) * σ.real (uncovered X)) / 2 := by
    field_simp; ring
  rw [e1, e2]
  linarith

/-- **The total mass of the excess measure.** For `N ≥ 3` and every minimiser `X` of `V_N`,
`μ_X(S²) ≤ D_N + 123.466` with `D_N = V*_N − A_N`. -/
theorem excess_le (hN : 3 ≤ N) {X : Configuration N} (hX : IsMinimizer X) :
    (excessMeasure X).real univ ≤ Vstar N - AN N + 123.466 := by
  have h := excessMeasure_univ_le hN (separated_of_minimizer hN hX)
  rw [← hX.minimumEnergy_eq, Strain.minimumEnergy_sub_baseline] at h
  rw [vstar_eq, an_eq]
  linarith

end Paper3.SqrtLimit.Excess
