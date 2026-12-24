import SqrtLimit.U.EnergyField
import SqrtUpper.F.Cut
import SqrtUpper.F.Sphere
import SqrtUpper.NodeE

/-!
# Node U, sub-prop (E): the energy criterion with several points per cell

1. `merge`: finitely many pieces that meet in null sets give one `Fld` on their union, with energy `Σ W`.
2. `pts_energy`: Steps 1 and 2 of `NodeE` (copy of the proof of `Paper3.SqrtUpper.nodeE`) for abstract charges.
3. `energyPieces`: the union of the pieces, of area `n A`, is cut into `n` sets of area `A`
   (`SqrtUpper/F/Cut`), one for each point; `Fld.step3` and `pts_energy` give the claim.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy
open Paper3.SqrtUpper (σ pole cellArea)
open Paper3.SqrtUpper.E

/-! ## Pieces -/

theorem Piece.integrableOn_E {A : ℝ} (c : Piece A) : IntegrableOn c.E c.D σ := by
  obtain ⟨r, hr, M, hM⟩ := c.pole_bound
  let g : Point → ℝ := fun y => 1 + |M| + ∑ x ∈ c.pts, (dist y x)⁻¹ +
    (c.D \ ⋃ x ∈ c.pts, ball x r).indicator (fun y => ‖c.E y‖ ^ 2) y
  have hms : MeasurableSet (⋃ x ∈ c.pts, ball x r) := c.pts.measurableSet_biUnion fun _ _ => measurableSet_ball
  have hg : Integrable g (σ.restrict c.D) := by
    refine ((integrable_const _).add (integrable_finsetSum _ fun x _ =>
      (spherical_reciprocal_integrable pole x).restrict)).add ?_
    exact ((c.sq_integrable r hr).integrable_indicator (c.measurableSet_D.diff hms)).restrict
  refine hg.mono' c.aestronglyMeasurable_E ?_
  have hne : ∀ᵐ y ∂σ, ∀ x ∈ c.pts, y ≠ x := (Finset.eventually_all c.pts).mpr fun x _ => ae_ne x
  filter_upwards [ae_restrict_mem c.measurableSet_D, ae_restrict_of_ae hne] with y hyD hyx
  have h0 : 0 ≤ (c.D \ ⋃ x ∈ c.pts, ball x r).indicator (fun y => ‖c.E y‖ ^ 2) y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
  have h1 : 0 ≤ ∑ x ∈ c.pts, (dist y x)⁻¹ := sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg
  by_cases hb : ∃ x ∈ c.pts, dist y x < r
  · obtain ⟨x, hx, hb⟩ := hb
    have h4 := hM x hx y hyD (hyx x hx) hb
    have h2 := norm_sub_norm_le (c.E y) (poleGradient x y)
    have h3 := poleGradient_norm_le x y
    have h5 : (dist y x)⁻¹ ≤ ∑ x ∈ c.pts, (dist y x)⁻¹ :=
      single_le_sum (f := fun x => (dist y x)⁻¹) (fun _ _ => inv_nonneg.mpr dist_nonneg) hx
    simp only [g]
    linarith [le_abs_self M]
  · have hin : y ∈ c.D \ ⋃ x ∈ c.pts, ball x r := by
      refine ⟨hyD, ?_⟩
      simp only [Set.mem_iUnion, mem_ball, exists_prop]
      exact hb
    simp only [g, Set.indicator_of_mem hin]
    nlinarith [sq_nonneg (‖c.E y‖ - 1), norm_nonneg (c.E y), abs_nonneg M]

section merge

variable {A : ℝ} {ι : Type} [Fintype ι] (pc : ι → Piece A)

/-- The points of all pieces. -/
abbrev PtIx := Σ i, {x // x ∈ (pc i).pts}

/-- The number of points. -/
def npts : ℕ := Fintype.card (PtIx pc)

theorem npts_eq : npts pc = ∑ i, (pc i).pts.card := by
  simp [npts, Fintype.card_sigma]

/-- An enumeration of the points. -/
def ptE : Fin (npts pc) ≃ PtIx pc := (Fintype.equivFin (PtIx pc)).symm

/-- The configuration of all points. -/
def ptX (a : Fin (npts pc)) : Point := (ptE pc a).2.1

/-- The field of all pieces. -/
def fieldS (z : Point) : Space := ∑ i, (pc i).D.indicator (pc i).E z

theorem sum_ptX (f : Point → ℝ) : ∑ a, f (ptX pc a) = ∑ i, ∑ x ∈ (pc i).pts, f x := by
  have h1 : ∑ a, f (ptX pc a) = ∑ q : PtIx pc, f q.2.1 := (ptE pc).sum_comp fun q => f q.2.1
  rw [h1, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Finset.sum_coe_sort (pc i).pts f

theorem integrable_fieldS : Integrable (fieldS pc) σ :=
  integrable_finsetSum _ fun i _ => (pc i).integrableOn_E.integrable_indicator (pc i).measurableSet_D

theorem integral_inner_fieldS (g : Point → Space)
    (hg : ∀ i, IntegrableOn (fun z => ⟪(pc i).E z, g z⟫_ℝ) (pc i).D σ) :
    ∫ z, ⟪fieldS pc z, g z⟫_ℝ ∂σ = ∑ i, ∫ z in (pc i).D, ⟪(pc i).E z, g z⟫_ℝ ∂σ := by
  have hp : ∀ z, ⟪fieldS pc z, g z⟫_ℝ = ∑ i, (pc i).D.indicator (fun z => ⟪(pc i).E z, g z⟫_ℝ) z := by
    intro z
    rw [fieldS, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : z ∈ (pc i).D
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  simp_rw [hp]
  rw [integral_finsetSum _ fun i _ => (hg i).integrable_indicator (pc i).measurableSet_D]
  exact sum_congr rfl fun i _ => integral_indicator (pc i).measurableSet_D

variable {pc} (hd : ∀ i j, i ≠ j → σ ((pc i).D ∩ (pc j).D) = 0)

include hd

theorem piece_ae_unique : ∀ᵐ z ∂σ, ∀ i j, z ∈ (pc i).D → z ∈ (pc j).D → i = j := by
  have h : ∀ i j, ∀ᵐ z ∂σ, z ∈ (pc i).D → z ∈ (pc j).D → i = j := by
    intro i j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ _ => hij
    · rw [ae_iff]
      refine measure_mono_null (fun z hz => ?_) (hd i j hij)
      simp only [Classical.not_imp, Set.mem_setOf_eq] at hz
      exact ⟨hz.1, hz.2.1⟩
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h i

theorem fieldS_eq : ∀ᵐ z ∂σ, ∀ i, z ∈ (pc i).D → fieldS pc z = (pc i).E z := by
  filter_upwards [piece_ae_unique hd] with z hz i hi
  rw [fieldS, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (hz j i hj hi)) _
  · intro h; exact absurd (mem_univ i) h

omit [Fintype ι] in
/-- A point belongs to one piece only. -/
theorem piece_pt_unique {i j : ι} {x : Point} (hi : x ∈ (pc i).pts) (hj : x ∈ (pc j).pts) : i = j := by
  by_contra hne
  obtain ⟨r, hr, hb⟩ := (pc i).mem_interior x hi
  obtain ⟨r', hr', hb'⟩ := (pc j).mem_interior x hj
  have hsub : ball x (min r r') ⊆ (pc i).D ∩ (pc j).D := fun y hy =>
    ⟨hb y (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _)),
      hb' y (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _))⟩
  exact absurd (measure_mono_null hsub (hd i j hne)) (σ_ball_pos x (lt_min hr hr')).ne'

theorem ptX_injective : Function.Injective (ptX pc) := by
  have h : Function.Injective fun q : PtIx pc => (q.2.1 : Point) := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    simp only at h
    subst h
    obtain rfl := piece_pt_unique hd hx hy
    rfl
  exact h.comp (ptE pc).injective

theorem norm_fieldS_sq : ∀ᵐ z ∂σ, ‖fieldS pc z‖ ^ 2 = ∑ i, (pc i).D.indicator (fun z => ‖(pc i).E z‖ ^ 2) z := by
  filter_upwards [piece_ae_unique hd, fieldS_eq hd] with z hu hω
  by_cases h : ∃ i, z ∈ (pc i).D
  · obtain ⟨i, hi⟩ := h
    rw [hω i hi, Finset.sum_eq_single i (fun j _ hji => Set.indicator_of_notMem
      (fun hj => hji (hu j i hj hi)) _) (by simp), Set.indicator_of_mem hi]
  · push Not at h
    simp [fieldS, Set.indicator_of_notMem (h _)]

omit hd in
theorem ptX_mem (i : ι) {x : Point} (hx : x ∈ (pc i).pts) : ∃ a, ptX pc a = x :=
  ⟨(ptE pc).symm ⟨i, x, hx⟩, congrArg (fun q : PtIx pc => (q.2.1 : Point)) ((ptE pc).apply_symm_apply ⟨i, x, hx⟩)⟩

omit hd in
theorem integrableOn_piece_sq (i : ι) {η : ℝ} (hη : 0 < η) :
    IntegrableOn ((pc i).D.indicator fun z => ‖(pc i).E z‖ ^ 2) (capsExterior (ptX pc) η) σ := by
  rw [IntegrableOn, integrable_indicator_iff (pc i).measurableSet_D, IntegrableOn,
    Measure.restrict_restrict (pc i).measurableSet_D]
  refine ((pc i).sq_integrable η hη).mono_set fun z hz => ⟨hz.1, ?_⟩
  simp only [Set.mem_iUnion, mem_ball, exists_prop, not_exists, not_and, not_lt]
  intro x hx
  obtain ⟨a, rfl⟩ := ptX_mem i hx
  exact hz.2 a

theorem piece_ext_ae {η : ℝ} (hball : ∀ j, ∀ x ∈ (pc j).pts, ∀ y, dist y x < η → y ∈ (pc j).D) (i : ι) :
    (capsExterior (ptX pc) η ∩ (pc i).D : Set Point) =ᵐ[σ] ((pc i).D \ ⋃ x ∈ (pc i).pts, ball x η : Set Point) := by
  rw [Filter.eventuallyEq_set]
  filter_upwards [piece_ae_unique hd] with z hu
  constructor
  · intro hz
    refine ⟨hz.2, ?_⟩
    simp only [Set.mem_iUnion, mem_ball, exists_prop, not_exists, not_and, not_lt]
    intro x hx
    obtain ⟨a, rfl⟩ := ptX_mem i hx
    exact hz.1 a
  · intro hz
    refine ⟨fun a => ?_, hz.1⟩
    by_contra hlt
    push Not at hlt
    have hmem := (ptE pc a).2.2
    obtain hj := hu _ i (hball _ _ hmem z hlt) hz.1
    refine hz.2 ?_
    simp only [Set.mem_iUnion, mem_ball, exists_prop]
    exact ⟨_, hj ▸ hmem, hlt⟩

theorem piece_energy_eq {η : ℝ} (hη : 0 < η)
    (hball : ∀ j, ∀ x ∈ (pc j).pts, ∀ y, dist y x < η → y ∈ (pc j).D) :
    ∫ y in capsExterior (ptX pc) η, ‖fieldS pc y‖ ^ 2 ∂σ =
      ∑ i, ∫ y in (pc i).D \ ⋃ x ∈ (pc i).pts, ball x η, ‖(pc i).E y‖ ^ 2 ∂σ := by
  rw [integral_congr_ae (ae_restrict_of_ae (norm_fieldS_sq hd)),
    integral_finsetSum _ fun i _ => integrableOn_piece_sq i hη]
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (pc i).measurableSet_D]
  exact setIntegral_congr_set (piece_ext_ae hd hball i)

/-- **The merged field.** -/
def merge : Fld A (npts pc) where
  D := ⋃ i, (pc i).D
  X := ptX pc
  ω := fieldS pc
  W := ∑ i, (pc i).W
  measurableSet_D := MeasurableSet.iUnion fun i => (pc i).measurableSet_D
  area := by
    rw [measureReal_iUnion_eq _ (fun i => (pc i).measurableSet_D) hd, npts_eq, Nat.cast_sum, Finset.sum_mul]
    exact sum_congr rfl fun i _ => (pc i).area
  inj := ptX_injective hd
  integrable := integrable_fieldS pc
  weak := by
    intro φ hφ
    have hcg : Continuous (fun z : Point => gradient φ (z : Space)) :=
      ((InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)).comp
        continuous_subtype_val
    obtain ⟨C, hC⟩ := (isCompact_range hcg).isBounded.exists_norm_le
    have hC' : ∀ z : Point, ‖gradient φ (z : Space)‖ ≤ C := fun z => hC _ ⟨z, rfl⟩
    have hφi : Integrable (fun z : Point => φ z) σ := by
      have hc : Continuous (fun z : Point => φ z) := hφ.continuous.comp continuous_subtype_val
      obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
      exact Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun z => hC _ ⟨z, rfl⟩)
    rw [integral_inner_fieldS pc _ fun i => integrable_inner_bdd (pc i).integrableOn_E hcg.aestronglyMeasurable hC',
      sum_ptX pc (fun x => φ x), sum_congr rfl fun i _ => (pc i).weak_div φ hφ, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      sum_setIntegral_eq _ (fun i => (pc i).measurableSet_D) hd hφi]
  pole_ae := by
    have h1 : ∀ i, ∃ r > 0, ∃ M : ℝ, (∀ x ∈ (pc i).pts, ∀ y : Point, dist y x < r → y ∈ (pc i).D) ∧
        ∀ x ∈ (pc i).pts, ∀ y : Point, y ∈ (pc i).D → y ≠ x → dist y x < r → ‖(pc i).E y - poleGradient x y‖ ≤ M := by
      intro i
      obtain ⟨r, hr, M, hM⟩ := (pc i).pole_bound
      have h2 : ∀ x ∈ (pc i).pts, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y : Point, dist y x < s → y ∈ (pc i).D := by
        intro x hx
        obtain ⟨r', hr', hb⟩ := (pc i).mem_interior x hx
        filter_upwards [Ioo_mem_nhdsGT hr'] with s hs y hy using hb y (hy.trans hs.2)
      obtain ⟨s, hs1, hs2⟩ := (((Finset.eventually_all (pc i).pts).mpr h2).and (Ioo_mem_nhdsGT hr)).exists
      exact ⟨s, hs2.1, M, hs1, fun x hx y hy hne hyx => hM x hx y hy hne (hyx.trans hs2.2)⟩
    choose r hr M hM1 hM2 using h1
    have h3 : ∃ s > 0, ∀ i, s < r i := by
      obtain ⟨s, h1, h2⟩ := ((eventually_all.mpr fun i => (Ioo_mem_nhdsGT (hr i) :
        ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 (r i))).and self_mem_nhdsWithin).exists
      exact ⟨s, h2, fun i => (h1 i).2⟩
    obtain ⟨s, hs0, hs⟩ := h3
    refine ⟨s, hs0, ∑ i, |M i|, ?_⟩
    have hne : ∀ᵐ z ∂σ, ∀ a, z ≠ ptX pc a := by rw [ae_all_iff]; exact fun a => ae_ne _
    filter_upwards [fieldS_eq hd, hne] with z hω hz a ha
    set i := (ptE pc a).1
    have hx : ptX pc a ∈ (pc i).pts := (ptE pc a).2.2
    have hzD := hM1 i _ hx z (ha.trans (hs i))
    rw [hω i hzD]
    refine (hM2 i _ hx z hzD (hz a) (ha.trans (hs i))).trans ((le_abs_self _).trans ?_)
    exact single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  sq := by
    intro η hη
    refine (integrable_finsetSum (μ := σ.restrict (capsExterior (ptX pc) η))
      (f := fun i => (pc i).D.indicator fun z => ‖(pc i).E z‖ ^ 2) univ
      fun i _ => integrableOn_piece_sq (pc := pc) i hη).congr ?_
    filter_upwards [ae_restrict_of_ae (norm_fieldS_sq hd)] with z hz
    exact hz.symm
  energy := by
    have hball : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ (pc j).pts, ∀ y, dist y x < η → y ∈ (pc j).D := by
      rw [eventually_all]; intro j
      rw [Finset.eventually_all]; intro x hx
      obtain ⟨r, hr, hb⟩ := (pc j).mem_interior x hx
      filter_upwards [Ioo_mem_nhdsGT hr] with η hη y hy using hb y (hy.trans hη.2)
    refine (tendsto_finsetSum univ fun i _ => (pc i).energy).congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin] with η hb hη
    rw [piece_energy_eq hd hη hb, npts_eq, Finset.sum_add_distrib, Finset.sum_div, Nat.cast_sum, Finset.sum_mul]

end merge

/-! ## Steps 1 and 2 -/

/-- Steps 1 and 2 of `NodeE` for charges `(x i, D i)` with `Σ B ≤ W`. -/
theorem pts_energy {m K : ℕ} (hN : 2 ≤ m + K) (x : Fin m → Point) (hx : Function.Injective x)
    (D : Fin m → Set Point) (E : Fin K → Set Point) {W : ℝ}
    (hD : ∀ i, MeasurableSet (D i) ∧ σ.real (D i) = cellArea (m + K))
    (hdisjC : ∀ i j, i ≠ j → σ (D i ∩ D j) = 0)
    (hE : ∀ k, MeasurableSet (E k) ∧ σ.real (E k) = cellArea (m + K))
    (hdisjE : ∀ k l, k ≠ l → σ (E k ∩ E l) = 0) (hdisjCE : ∀ i k, σ (D i ∩ E k) = 0)
    (h3 : ∑ i, ∑ j, B (cellArea (m + K)) (x i, D i) (x j, D j) ≤ W) :
    2 * Smale7.Vstar (m + K) ≤ Smale7.ErrorControl.RouteA.kappa * ((m + K : ℕ) : ℝ) ^ 2 +
      W + ∑ k, log (diam (E k)) := by
  have hNpos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + K)
  have hA : 0 < cellArea (m + K) := by rw [cellArea]; positivity
  let E' : ℕ → Set Point := fun k => if h : k < K then E ⟨k, h⟩ else ∅
  have hEE' : ∀ k : Fin K, E k = E' k := fun k => by simp [E', k.2]
  have hE' : ∀ k < K, MeasurableSet (E' k) ∧ σ.real (E' k) = cellArea (m + K) := fun k hk => by
    simpa [E', hk] using hE ⟨k, hk⟩
  let c : Fin m → Charge := fun i => (x i, D i)
  obtain ⟨y, hy, hsum⟩ := choose_points (cellArea (m + K)) hA c E' (Set.range x) (Set.finite_range x) K hE'
  let X : Fin (m + K) → Point := Fin.append x (fun k : Fin K => y k)
  have hXinj : Function.Injective X := by
    refine Fin.append_injective_iff.mpr ⟨hx, fun k l hkl => ?_, fun i k h => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact (hy l l.2).2.2 k h hkl
      · exact (hy k k.2).2.2 l h hkl.symm
    · exact (hy k k.2).2.1 ⟨i, h⟩
  have hV : 2 * Smale7.Vstar (m + K) ≤ ∑ a, ∑ b, lk (X a) (X b) := by
    rw [← Paper3.SqrtUpper.nodeE_two_V_eq]
    have hadm : Smale7.Adm (m + K) (fun i => (X i : Smale7.R3)) :=
      ⟨fun i => norm_eq_of_mem_sphere (X i), Subtype.val_injective.comp hXinj⟩
    linarith [Smale7.Geometry.Vstar_le_V hadm]
  let S : Fin (m + K) → Set Point := Fin.append D E
  have hS : ∀ a, MeasurableSet (S a) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun k => ?_) a
    · simp [S, (hD i).1]
    · simp [S, (hE k).1]
  have hSa : ∀ a, σ.real (S a) = cellArea (m + K) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun k => ?_) a
    · simp [S, (hD i).2]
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
  have hsplit : ∑ a, ∑ b, B (cellArea (m + K)) (X a, S a) (X b, S b) =
      ∑ i, ∑ j, B (cellArea (m + K)) (x i, D i) (x j, D j) +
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
    have hmix : ∑ i : Fin m, ∑ k : Fin K, B (cellArea (m + K)) (x i, D i) ((y k, E' k)) =
        ∑ i : Fin m, ∑ k : Fin K, B (cellArea (m + K)) (c i) ((y k, E' k)) := rfl
    have hmix' : ∑ k : Fin K, ∑ i : Fin m, B (cellArea (m + K)) ((y k, E' k)) (x i, D i) =
        ∑ k : Fin K, ∑ i : Fin m, B (cellArea (m + K)) ((y k, E' k)) (c i) := rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmix, hmix', hsym, hcc, hll,
      Paper3.SqrtUpper.nodeE_sum_range_sq_symm (fun k l => B (cellArea (m + K)) ((y k, E' k)) ((y l, E' l))) (fun k l => B_symm _ _ _),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdiam : ∑ k ∈ range K, (-(∫ v in E' k, sm (E' k) v ∂σ) / cellArea (m + K) ^ 2) ≤
      ∑ k : Fin K, log (diam (E k)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => -(∫ v in E' k, sm (E' k) v ∂σ) / cellArea (m + K) ^ 2) K]
    refine sum_le_sum fun k _ => ?_
    rw [← hEE' k]
    exact self_le_log_diam _ hA (E k) (hE k).1 (hE k).2
  rw [kappa_eq]
  rw [hsplit] at h1
  linarith

/-- **(E) Energy criterion with pieces.** -/
theorem energyPieces : EnergyPieces := by
  intro N hN ι _ K pc E hcard hd hE hdE hdPE
  have hA : 0 < cellArea N := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [cellArea]; positivity
  let f : Fld (cellArea N) (npts pc) := merge hd
  obtain ⟨S, hS, hSd, -⟩ := Paper3.SqrtUpper.F.exists_ordered_cut σ f.measurableSet_D
    (g := Paper3.SqrtUpper.F.height) Paper3.SqrtUpper.F.continuous_height.measurable
    (fun t => Paper3.SqrtUpper.F.measure_height_eq t) (a := -2) (b := 2) (by norm_num)
    (fun x _ => by have := abs_le.mp (Paper3.SqrtUpper.F.abs_height_le x); constructor <;> linarith) hA f.area
  have hSd' : ∀ i j, i ≠ j → σ (S i ∩ S j) = 0 := fun i j hij => by
    rw [(hSd i j hij).inter_eq, measure_empty]
  have h3 := f.step3 hA S (fun i => (hS i).1) (fun i => (hS i).2.1) (fun i => (hS i).2.2) hSd'
  have hnK : npts pc + K = N := by rw [npts_eq]; exact hcard
  have hDE : ∀ i k, σ (S i ∩ E k) = 0 := fun i k => by
    refine measure_mono_null (t := ⋃ j, (pc j).D ∩ E k) (fun z hz => ?_) (measure_iUnion_null fun j => hdPE j k)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((hS i).2.1 hz.1)
    exact Set.mem_iUnion.mpr ⟨j, hj, hz.2⟩
  have h := pts_energy (m := npts pc) (K := K) (by omega) f.X f.inj S E (W := ∑ i, (pc i).W)
    (fun i => ⟨(hS i).1, by rw [hnK]; exact (hS i).2.2⟩) hSd' (fun k => by rw [hnK]; exact hE k) hdE hDE
    (by rw [hnK]; exact h3)
  rwa [hnK] at h

end Paper3.SqrtLimit.U
