import SqrtLimit.O.Faces
import SqrtLimit.Statements
import SqrtUpper.A.Defect

/-!
# Node O, part 4: the excess measure near a face

* `edge_le`: `min(ε_ij², η₁²) ≤ C · pointExcess i + C/N²` for every edge of the triangulation (margin of the facet, or a
  lost facet).
* `chart_near`: points near a chart point are chart points, with inverse Lipschitz constant `1.2`.
* `good_mass`: `|ε_t|² ≤ C (μ(B(y, 3ρ)) + ρ⁴)` for `y` in the region of a good face `t`.
* `bad_mass`: `μ(B(y, 8ρ)) ≥ c` for `y` in the region of a bad face, however long: either `y` lies in the middle of an
  uncovered disk, or a point `x_i` is close to `y`, and then a vertex of a bad face is close to `y` (`bad_near`).
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.KeptMargin SphericalLogEnergy.Strain SphericalLogEnergy.Triangular
  SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (σ rhoN rhoOf)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)
open Paper3.SqrtLimit.Excess

variable {N : ℕ}

theorem rhoN_eq (N : ℕ) : rhoN N = rho0 N := by
  unfold rhoN rhoOf SqrtUpper.cellArea rho0
  congr 1
  rw [mul_div_assoc', div_div, mul_comm √3 (N : ℝ)]; ring

/-- The configuration as points of space. -/
abbrev Zc (X : Configuration N) : Fin N → Space := fun i => (X i : Space)

/-! ## Edges -/

def cE : ℝ := 80 + 2 * etaS ^ 2 / (-facetCoefficient)

theorem cE_pos : 0 < cE := by
  have := facetCoefficient_neg
  unfold cE; positivity

/-- **Every edge of the triangulation is paid by the point excess of its end points.** -/
theorem edge_le (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (hZ : HullConfig (Zc X))
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) {i j : Fin N} (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) :
    min (eps (Zc X) i j ^ 2) (etaS ^ 2) ≤ cE * pointExcess X i + errB3c / (N : ℝ) ^ 2 := by
  have hx := injective_of_separated hN hs
  have hγ := facetCoefficient_neg
  have hpe := pointExcess_nonneg hN hs i
  have hlost := lostAt_nonneg hN hs i
  have hcm := cellMargin_nonneg hN hs i
  have herr : 0 ≤ errB3c / (N : ℝ) ^ 2 := by have := errB3c_nonneg; positivity
  by_cases hf : j ∈ (physicalFacets X i).image (Strain.facetNbr X i)
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    have h1 := QuadGain.facet_edge_boundQ (K := 40) (by have := QuadGain.Klocq_le; linarith) hN hx hs i ha
    have h2 := QuadGain.sectorMargin_gainQ QuadGain.perBoxGain_40 (by norm_num) hN hs i ha
    have h3 : sectorMargin X i a ≤ cellMargin X i :=
      single_le_sum (f := fun a => sectorMargin X i a) (fun a ha => sectorMargin_nonneg hN hs i ha) ha
    have h4 : cellMargin X i ≤ 2 * pointExcess X i := by
      unfold pointExcess; nlinarith [mul_nonneg hγ.le hlost]
    have h5 : 80 * pointExcess X i ≤ cE * pointExcess X i := by
      refine mul_le_mul_of_nonneg_right ?_ hpe
      unfold cE
      have : 0 ≤ 2 * etaS ^ 2 / (-facetCoefficient) := by positivity
      linarith
    change min (eps (fun k => (X k : Space)) i (Strain.facetNbr X i a) ^ 2) (etaS ^ 2) ≤ _
    linarith
  · -- the edge is lost: `lostAt ≥ 1`
    have hdeg : Strain.deg (Zc X) i = (univ.filter fun j =>
        Smale7.ErrorControl.ChandlerSpec.strictExposedPair (genericRescale (Zc X)) i j).card := by
      unfold Strain.deg surfDeg
      rw [if_pos hZ.2.2.2]; rfl
    have hsub : insert j ((physicalFacets X i).image (Strain.facetNbr X i)) ⊆ univ.filter fun j =>
        Smale7.ErrorControl.ChandlerSpec.strictExposedPair (genericRescale (Zc X)) i j := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_filter.mpr ⟨mem_univ _, edge_pair hZ ht hi hj hij⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        exact Strain.strict_generic hZ.2.1 hZ.2.2.1 hZ.2.2.2 (Strain.facetNbr_spec hN hx hs i ha).2.1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hf, card_image_of_injOn (Strain.facetNbr_injOn hN hx hs i), ← hdeg] at hc
    have h1 : 1 ≤ lostAt X i := by
      unfold lostAt
      have : ((physicalFacets X i).card : ℝ) + 1 ≤ Strain.deg (Zc X) i := by exact_mod_cast hc
      linarith
    have h2 : (-facetCoefficient) / 2 ≤ pointExcess X i := by
      unfold pointExcess; nlinarith
    have h3 : etaS ^ 2 ≤ 2 * etaS ^ 2 / (-facetCoefficient) * pointExcess X i := by
      calc etaS ^ 2 = 2 * etaS ^ 2 / (-facetCoefficient) * ((-facetCoefficient) / 2) := by
            have := hγ.ne'
            generalize -facetCoefficient = γ at this
            field_simp
        _ ≤ _ := by gcongr
    have h4 : 2 * etaS ^ 2 / (-facetCoefficient) * pointExcess X i ≤ cE * pointExcess X i := by
      refine mul_le_mul_of_nonneg_right ?_ hpe
      unfold cE; linarith
    exact (min_le_right _ _).trans (by linarith)

/-! ## The mass of a ball -/

theorem measurableSet_cball (y : Space) (r : ℝ) : MeasurableSet {x : Point | ‖(x : Space) - y‖ ≤ r} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem point_mass' (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {i : Fin N}
    {Ω : Set Point} (hΩ : MeasurableSet Ω) (h : X i ∈ Ω) : pointExcess X i ≤ (excessMeasure X).real Ω := by
  rw [excessMeasure_real hN hs hΩ]
  have h1 : 0 ≤ (∫ x in Ω, ‖mismatch X x‖ ^ 2 ∂σ) / (4 * π) :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have h2 : 0 ≤ (-edgePressure) * N / (8 * π) * σ.real (Ω ∩ uncovered X) := by
    have := edgePressure_nonneg; positivity
  have h3 := single_le_sum (f := fun i => pointExcess X i) (s := univ.filter fun i => X i ∈ Ω)
    (fun i _ => pointExcess_nonneg hN hs i) (mem_filter.mpr ⟨mem_univ i, h⟩)
  linarith

theorem point_mass (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {i : Fin N} {y : Space}
    {r : ℝ} (h : ‖(X i : Space) - y‖ ≤ r) : pointExcess X i ≤ excessBall X y r :=
  point_mass' hN hs (measurableSet_cball y r) h

theorem uncovered_mass' (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {y : Point}
    {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) {Ω : Set Point} (hΩ : MeasurableSet Ω) (hsr : Metric.ball y s ⊆ Ω)
    (h : Metric.ball y s ⊆ uncovered X) :
    (-edgePressure) * N / 8 * s ^ 2 ≤ (excessMeasure X).real Ω := by
  rw [excessMeasure_real hN hs hΩ]
  have h1 : 0 ≤ (∫ x in Ω, ‖mismatch X x‖ ^ 2 ∂σ) / (4 * π) :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have h3 : 0 ≤ ∑ i ∈ univ.filter (fun i => X i ∈ Ω), pointExcess X i :=
    Finset.sum_nonneg fun i _ => pointExcess_nonneg hN hs i
  have h4 : π * s ^ 2 ≤ σ.real (Ω ∩ uncovered X) := by
    rw [← sphereArea_ball SqrtUpper.pole y hs0 hs2]
    exact measureReal_mono fun x hx => ⟨hsr hx, h hx⟩
  have h5 : (-edgePressure) * N / (8 * π) * (π * s ^ 2) = (-edgePressure) * N / 8 * s ^ 2 := by
    field_simp
  have h0 : 0 ≤ (-edgePressure) * N / (8 * π) := by have := edgePressure_nonneg; positivity
  have := mul_le_mul_of_nonneg_left h4 h0
  linarith

theorem uncovered_mass (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) {y : Point}
    {r s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (hsr : s ≤ r) (h : Metric.ball y s ⊆ uncovered X) :
    (-edgePressure) * N / 8 * s ^ 2 ≤ excessBall X y r := by
  refine uncovered_mass' hN hs hs0 hs2 (measurableSet_cball y r) (fun x hx => ?_) h
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hx
  exact hx.le.trans hsr

theorem excessBall_nonneg (X : Configuration N) (y : Space) (r : ℝ) : 0 ≤ excessBall X y r := measureReal_nonneg

/-! ## Scales -/

theorem N_rho (hN : 0 < N) : 14 ≤ N * rho0 N ^ 2 ∧ 1 / (N : ℝ) ^ 2 ≤ rho0 N ^ 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : N * rho0 N ^ 2 = 8 * π / √3 := by rw [rho0_sq]; field_simp
  have h14 : 14 ≤ N * rho0 N ^ 2 := by rw [e]; linarith [a_bounds.1]
  refine ⟨h14, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : rho0 N ^ 4 * (N : ℝ) ^ 2 = (N * rho0 N ^ 2) ^ 2 := by ring
  rw [this]; nlinarith

theorem edgePressure_pos : 0 < -edgePressure := by
  obtain ⟨-, hhi⟩ := physicalCalibrationEnclosures.alpha
  norm_num [Archive.alphaBounds] at hhi
  linarith

/-- A covered point is within `0.58 ρ₀` of a point of the configuration. -/
theorem clip_dist (hN : 0 < N) {X : Configuration N} {i : Fin N} {y : Point}
    (h : y ∈ sphericalClip (X i) (densityScale N) clipRadius) : ‖(y : Space) - X i‖ ≤ 58 / 100 * rho0 N := by
  have hρ := rho0_pos hN
  have hd := Strain.densityScale_pos hN
  have hprod := Strain.densityScale_mul_rho0 hN
  change 1 / gnomonicFactor (densityScale N) clipRadius ≤ siteCosine (X i) y at h
  unfold gnomonicFactor siteCosine at h
  rw [Subtype.dist_eq, dist_eq_norm] at h
  set s := clipRadius ^ 2 / densityScale N ^ 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have h1 : 1 - s / 2 ≤ 1 / √(1 + s) := by
    have hq : 0 < √(1 + s) := Real.sqrt_pos.mpr (by linarith)
    have hq2 : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
    rw [le_div_iff₀ hq]
    have hq1 : 1 ≤ √(1 + s) := Real.one_le_sqrt.mpr (by linarith)
    have : s = √(1 + s) ^ 2 - 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hq1), sq_nonneg (√(1 + s) - 1)]
  have h2 : ‖(y : Space) - X i‖ ^ 2 ≤ s := by linarith
  have hs : s = rho0 N ^ 2 / 3 := by
    have hsp : spacing ^ 2 * √3 = 2 := by
      unfold Triangular.spacing
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h30 : (0 : ℝ) < √3 := by positivity
    rw [hsdef, clipRadius_sq, div_eq_div_iff (by positivity) (by norm_num)]
    have e : rho0 N ^ 2 * densityScale N ^ 2 = spacing ^ 2 := by rw [← hprod]; ring
    rw [e, radiusSq]
    have : spacing ^ 2 = 2 / √3 := by field_simp; linarith
    rw [this]; field_simp
  rw [hs] at h2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (rho0 N)]

/-! ## The chart -/

/-- The plane component in a frame. -/
def pln (F : Frame) (x : Space) : ℂ := ⟨⟪x, F.v⟫, ⟪x, F.w⟫⟩

theorem frame_norm (F : Frame) (x : Space) : ‖x‖ ^ 2 = ⟪x, F.u⟫ ^ 2 + ‖pln F x‖ ^ 2 := by
  have h := F.norm_comb ⟪x, F.u⟫ ⟪x, F.v⟫ ⟪x, F.w⟫
  rw [← F.expand x] at h
  rw [h, SqrtUpper.A.normSq_eq]; simp only [pln]; ring

theorem pln_sub (F : Frame) (x y : Space) : pln F (x - y) = pln F x - pln F y := by
  unfold pln; apply Complex.ext <;> simp [inner_sub_left]

theorem pln_le (F : Frame) (x : Space) : ‖pln F x‖ ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [frame_norm F x]; nlinarith [sq_nonneg ⟪x, F.u⟫]

theorem inner_u_le (F : Frame) (x : Space) : |⟪x, F.u⟫| ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frame_norm F x]; nlinarith [sq_nonneg ‖pln F x‖]

theorem gnomF_norm (F : Frame) (p : ℂ) : ‖gnomF F p‖ = 1 := by
  have h := SqrtUpper.A.gnomF_unit F p
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem pln_gnomF (F : Frame) (p : ℂ) : pln F (gnomF F p) = ((⟪gnomF F p, F.u⟫ : ℝ) : ℂ) * p := by
  unfold pln
  rw [SqrtUpper.A.inner_gnomF_u, SqrtUpper.A.inner_gnomF_v, SqrtUpper.A.inner_gnomF_w]
  apply Complex.ext <;> simp

/-- The chart coordinate of a point of the open hemisphere around `F.u`. -/
def inv (F : Frame) (x : Space) : ℂ := ⟨⟪x, F.v⟫ / ⟪x, F.u⟫, ⟪x, F.w⟫ / ⟪x, F.u⟫⟩

theorem inner_u_ge (F : Frame) {p : ℂ} (hp : ‖p‖ ≤ 1 / 10) : 99 / 100 ≤ ⟪gnomF F p, F.u⟫ := by
  rw [SqrtUpper.A.inner_gnomF_u]
  have h1 : √(1 + ‖p‖ ^ 2) ≤ 100 / 99 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := pow_le_pow_left₀ (norm_nonneg p) hp 2
    linarith
  have h0 : 0 < √(1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [show (99 / 100 : ℝ) = (100 / 99)⁻¹ by norm_num]
  exact inv_anti₀ h0 h1

theorem chart_near (F : Frame) {p : ℂ} (hp : ‖p‖ ≤ 1 / 10) {x : Space} (hx : ‖x‖ = 1) {s : ℝ} (hs : s ≤ 1 / 20)
    (h : ‖x - gnomF F p‖ ≤ s) : 0 < ⟪x, F.u⟫ ∧ gnomF F (inv F x) = x ∧ ‖inv F x - p‖ ≤ 12 / 10 * s := by
  have h1 := inner_u_ge F hp
  have h2 : |⟪x, F.u⟫ - ⟪gnomF F p, F.u⟫| ≤ s := by
    rw [← inner_sub_left]; exact (inner_u_le F _).trans h
  have h3 : 94 / 100 ≤ ⟪x, F.u⟫ := by linarith [(abs_le.mp h2).1]
  have h0 : 0 < ⟪x, F.u⟫ := by linarith
  refine ⟨h0, (SqrtUpper.A3.Defect.eq_gnomF F hx h0).symm, ?_⟩
  set α := ⟪x, F.u⟫ with hα
  set β := ⟪gnomF F p, F.u⟫ with hβ
  have hinv : pln F x = (α : ℂ) * inv F x := by
    unfold pln inv; rw [← hα]
    apply Complex.ext <;> simp <;> field_simp
  have hd : ‖pln F x - pln F (gnomF F p)‖ ≤ s := by rw [← pln_sub]; exact (pln_le F _).trans h
  have e : (α : ℂ) * (inv F x - p) = (pln F x - pln F (gnomF F p)) + ((β - α : ℝ) : ℂ) * p := by
    rw [hinv, pln_gnomF, ← hβ]; push_cast; ring
  have h4 : α * ‖inv F x - p‖ ≤ s + s * (1 / 10) := by
    calc α * ‖inv F x - p‖ = ‖(α : ℂ) * (inv F x - p)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      _ ≤ ‖pln F x - pln F (gnomF F p)‖ + ‖((β - α : ℝ) : ℂ) * p‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ s + s * (1 / 10) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          have hs0 : 0 ≤ s := (norm_nonneg _).trans h
          gcongr
  nlinarith [norm_nonneg (inv F x - p)]

/-! ## Faces -/

theorem triSq_le_edges (Z : Fin N → Space) {t : Fin N × Fin N × Fin N} (hg : triSq Z t ≤ etaS ^ 2) :
    triSq Z t = min (eps Z t.1 t.2.1 ^ 2) (etaS ^ 2) + min (eps Z t.2.1 t.2.2 ^ 2) (etaS ^ 2) +
      min (eps Z t.1 t.2.2 ^ 2) (etaS ^ 2) := by
  have a := sq_nonneg (eps Z t.1 t.2.1)
  have b := sq_nonneg (eps Z t.2.1 t.2.2)
  have c := sq_nonneg (eps Z t.1 t.2.2)
  unfold triSq at hg ⊢
  rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]

/-- **Good faces.** -/
theorem good_mass (hZr : rho0 N ≤ 1 / 100) (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ)))
    (hZ : HullConfig (Zc X)) {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) (hg : triSq (Zc X) t ≤ etaS ^ 2)
    {y : Space} (hy : y ∈ region (Zc X) t) {r : ℝ} (hr : 3 * rho0 N ≤ r) :
    triSq (Zc X) t ≤ 3 * cE * excessBall X y r + 3 * errB3c * rho0 N ^ 4 := by
  have hρ := rho0_pos hN
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  have hv : ∀ i, MemT i t → pointExcess X i ≤ excessBall X y r := fun i hi => by
    refine point_mass hN hs ?_
    rw [norm_sub_rev]
    exact (NodeGAux.region_near hN hZr hZ.2.1 hg hy hi).trans (by linarith)
  have e1 := edge_le hN hs hZ ht (memT_fst t) (memT_snd t) l1.ne
  have e2 := edge_le hN hs hZ ht (memT_snd t) (memT_thd t) l2.ne
  have e3 := edge_le hN hs hZ ht (memT_fst t) (memT_thd t) (l1.trans l2).ne
  have m1 := mul_le_mul_of_nonneg_left (hv _ (memT_fst t)) cE_pos.le
  have m2 := mul_le_mul_of_nonneg_left (hv _ (memT_snd t)) cE_pos.le
  have m4 : errB3c / (N : ℝ) ^ 2 ≤ errB3c * rho0 N ^ 4 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (N_rho hN).2 errB3c_nonneg
  rw [triSq_le_edges _ hg]
  linarith

/-- The mass near a bad face. -/
def cB : ℝ := min (etaS ^ 2 / (6 * cE)) (14 * (-edgePressure) / 800)

theorem cB_pos : 0 < cB := by
  have := cE_pos
  have := edgePressure_pos
  have := etaS_pos
  unfold cB; exact lt_min (by positivity) (by positivity)

/-- A bad face has a vertex with large excess near any given vertex. -/
theorem bad_vertex (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ)))
    (hZ : HullConfig (Zc X)) (herr : errB3c * rho0 N ^ 4 ≤ etaS ^ 2 / 6) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T (Zc X)) (hb : etaS ^ 2 < triSq (Zc X) t) {w : Fin N} (hw : MemT w t) :
    ∃ j, ‖Zc X j - Zc X w‖ ≤ 2 * rho0 N ∧ etaS ^ 2 / (6 * cE) ≤ pointExcess X j := by
  have hρ := rho0_pos hN
  have hη := etaS_pos
  have m4 : errB3c / (N : ℝ) ^ 2 ≤ etaS ^ 2 / 6 := by
    refine le_trans ?_ herr
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (N_rho hN).2 errB3c_nonneg
  -- a bad edge at `i`
  have key : ∀ i j, MemT i t → MemT j t → i ≠ j → etaS ^ 2 / 3 ≤ eps (Zc X) i j ^ 2 →
      etaS ^ 2 / (6 * cE) ≤ pointExcess X i := by
    intro i j hi hj hij h
    have h1 := edge_le hN hs hZ ht hi hj hij
    have h2 : etaS ^ 2 / 3 ≤ min (eps (Zc X) i j ^ 2) (etaS ^ 2) := le_min h (by nlinarith)
    rw [div_le_iff₀ (by have := cE_pos; positivity)]
    linarith
  -- an edge that is not bad is short
  have short : ∀ i j, eps (Zc X) i j ^ 2 < etaS ^ 2 / 3 → ‖Zc X i - Zc X j‖ ≤ 2 * rho0 N := by
    intro i j h
    have h1 : eps (Zc X) i j ≤ 1 := by
      have : etaS = 1 / 20 := rfl
      rw [this] at h
      nlinarith
    unfold eps at h1
    have h2 : ‖Zc X i - Zc X j‖ / rho0 N ≤ 2 := by linarith
    rwa [div_le_iff₀ hρ] at h2
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  have hself : ‖Zc X w - Zc X w‖ ≤ 2 * rho0 N := by simp [hρ.le]
  -- three vertices `w, a, b`
  have main : ∀ a b, MemT a t → MemT b t → w ≠ a → w ≠ b → a ≠ b →
      etaS ^ 2 < eps (Zc X) w a ^ 2 + eps (Zc X) w b ^ 2 + eps (Zc X) a b ^ 2 →
      ∃ j, ‖Zc X j - Zc X w‖ ≤ 2 * rho0 N ∧ etaS ^ 2 / (6 * cE) ≤ pointExcess X j := by
    intro a b ha hb' hwa hwb hab h
    by_cases c1 : etaS ^ 2 / 3 ≤ eps (Zc X) w a ^ 2
    · exact ⟨w, hself, key w a hw ha hwa c1⟩
    by_cases c2 : etaS ^ 2 / 3 ≤ eps (Zc X) w b ^ 2
    · exact ⟨w, hself, key w b hw hb' hwb c2⟩
    push Not at c1 c2
    refine ⟨a, ?_, key a b ha hb' hab (by linarith)⟩
    rw [norm_sub_rev]; exact short w a c1
  unfold triSq at hb
  rcases memT_cases hw with rfl | rfl | rfl
  · exact main _ _ (memT_snd t) (memT_thd t) l1.ne (l1.trans l2).ne l2.ne (by linarith)
  · exact main _ _ (memT_fst t) (memT_thd t) l1.ne' l2.ne (l1.trans l2).ne
      (by rw [eps_comm _ t.2.1 t.1]; linarith)
  · exact main _ _ (memT_fst t) (memT_snd t) (l1.trans l2).ne' l2.ne' l1.ne
      (by rw [eps_comm _ t.2.2 t.1, eps_comm _ t.2.2 t.2.1]; linarith)

/-- **Bad faces**, also long ones. -/
theorem bad_mass (hZr : rho0 N ≤ 1 / 100) (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ)))
    (hZ : HullConfig (Zc X)) (herr : errB3c * rho0 N ^ 4 ≤ etaS ^ 2 / 6) (F : Frame) {z : ℂ}
    (hz : ‖(rhoN N : ℂ) * z‖ ≤ 1 / 10) {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X))
    (hb : etaS ^ 2 < triSq (Zc X) t) (hy : chartPt N F z ∈ region (Zc X) t) {r : ℝ} (hr : 8 * rho0 N ≤ r) :
    cB ≤ excessBall X (chartPt N F z) r := by
  have hρ := rho0_pos hN
  set y : Space := chartPt N F z with hydef
  have hy1 : ‖y‖ = 1 := gnomF_norm F _
  set yP : Point := ⟨y, mem_sphere_zero_iff_norm.mpr hy1⟩ with hyP
  by_cases hu : Metric.ball yP (rho0 N / 10) ⊆ uncovered X
  · refine (min_le_right _ _).trans ?_
    have h1 := uncovered_mass hN hs (r := r) (by positivity : 0 < rho0 N / 10) (by linarith) (by linarith) hu
    refine le_trans ?_ h1
    have h2 := (N_rho hN).1
    have h3 := edgePressure_pos
    calc 14 * (-edgePressure) / 800 ≤ (N * rho0 N ^ 2) * (-edgePressure) / 800 := by gcongr
      _ = _ := by ring
  · refine (min_le_left _ _).trans ?_
    obtain ⟨q, hq, hqu⟩ := Set.not_subset.mp hu
    simp only [uncovered, Set.mem_setOf_eq, not_forall, not_not] at hqu
    obtain ⟨i, hi⟩ := hqu
    have h1 := clip_dist hN hi
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hq
    have h2 : ‖(X i : Space) - y‖ ≤ 7 / 10 * rho0 N := by
      calc ‖(X i : Space) - y‖ ≤ ‖(X i : Space) - q‖ + ‖(q : Space) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 58 / 100 * rho0 N + rho0 N / 10 := by
            rw [norm_sub_rev (X i : Space)]; exact add_le_add h1 hq.le
        _ ≤ _ := by linarith
    obtain ⟨-, g1, g2⟩ := chart_near F hz (hZ.2.1 i) (by linarith) h2
    -- the chart image of a disk around `z`
    set g : ℂ → Point := fun p => ⟨gnomF F p, mem_sphere_zero_iff_norm.mpr (gnomF_norm F p)⟩ with hg
    have hgc : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => by
        rw [dist_eq_norm, dist_eq_norm]; simpa using SqrtUpper.A3.Defect.gnomF_lip F p p').continuous
    have hP : IsPreconnected (g '' Metric.closedBall ((rhoN N : ℂ) * z) (rho0 N)) :=
      (convex_closedBall _ _).isPreconnected.image g hgc.continuousOn
    obtain ⟨t', ht', hb', w, hw, hwd⟩ := bad_near hZ hZr hP (y := yP)
      ⟨_, Metric.mem_closedBall_self hρ.le, rfl⟩
      (Set.mem_iUnion₂.mpr ⟨t, mem_filter.mpr ⟨ht, hb⟩, hy⟩) (i := i) (q := g (inv F (Zc X i)))
      ⟨_, by rw [Metric.mem_closedBall, dist_eq_norm]; exact g2.trans (by linarith), rfl⟩ g1
      (by
        rintro x ⟨p, hp, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hp
        exact (SqrtUpper.A3.Defect.gnomF_lip F _ _).trans hp)
    obtain ⟨j, hj, hjm⟩ := bad_vertex hN hs hZ herr ht' hb' hw
    refine hjm.trans (point_mass hN hs ?_)
    calc ‖(X j : Space) - y‖ ≤ ‖Zc X j - Zc X w‖ + ‖Zc X w - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * rho0 N + 5 * rho0 N := add_le_add hj hwd
      _ ≤ r := by linarith

end Paper3.SqrtLimit.O
