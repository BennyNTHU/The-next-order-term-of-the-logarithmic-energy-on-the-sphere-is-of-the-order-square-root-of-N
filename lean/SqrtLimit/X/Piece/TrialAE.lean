import SqrtLimit.X.Piece.CellAct

/-!
# X1, part 8: the trial potential of a configuration on a clipped planar cell, almost everywhere

`Fp X i g` is the trial potential at the point of the sphere with gnomonic coordinate `g` at `x_i`. On the clipped planar
cell it is Chandler's ray profile, almost everywhere differentiable, with the bounds of `Trial.lean` (`trial_ae`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector

variable {N : ℕ}

theorem tN_pos (hN : 0 < N) : 0 < tN N := Real.sqrt_pos.mpr (by have : (0 : ℝ) < N := by exact_mod_cast hN
                                                                positivity)

theorem densityScale_eq (hN : 0 < N) : densityScale N = (tN N)⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [densityScale, tN, ← Real.sqrt_inv, inv_div]

/-- The clipped planar cell of `x_i`. -/
def Qc (X : Configuration N) (i : Fin N) : Set ℂ := clippedPlanarCell (↑(siteSet X i (densityScale N))) clipRadius

theorem Qc_eq (X : Configuration N) (i : Fin N) :
    Qc X i = clippedPlanarCell (effectiveSites X i (densityScale N)) clipRadius := by
  unfold Qc siteSet; rw [Set.Finite.coe_toFinset]

theorem Qc_measurable (X : Configuration N) (i : Fin N) : MeasurableSet (Qc X i) :=
  (clippedPlanarCell_compact _ _).isClosed.measurableSet

theorem Qc_norm {X : Configuration N} {i : Fin N} {g : ℂ} (hg : g ∈ Qc X i) : ‖g‖ ≤ clipRadius :=
  (clippedPlanarCell_mem.mp hg).1

/-- Membership in the clipped spherical cell, read in the gnomonic coordinate. -/
theorem mem_cell_iff (hN : 0 < N) (X : Configuration N) (i : Fin N) {y : Point} (hy : 0 < ⟪(y : Space), (X i : Space)⟫_ℝ) :
    (y ∈ voronoiCell X i ∧ y ∈ sphericalClip (X i) (densityScale N) clipRadius) ↔
      flatCoordinate (densityScale N) (X i) y ∈ Qc X i := by
  have hρ : 0 < densityScale N := by rw [densityScale_eq hN]; exact inv_pos.mpr (tN_pos hN)
  set c := ⟪(y : Space), (X i : Space)⟫_ℝ with hc
  have hne : y ≠ -(X i) := by
    rintro h
    rw [h, coe_neg_sphere, inner_neg_left, inner_self_pt] at hc
    linarith
  have hz : chartPoint (-(X i)) (centeredCoord (X i) y) = y := chartPoint_coordinateExtension _ _ hne
  have hlt : ‖centeredCoord (X i) y‖ < 1 := by
    have h := siteCosine_chart (X i) (centeredCoord (X i) y)
    rw [hz, siteCosine_eq_inner, ← hc] at h
    have h' := (div_pos_iff_of_pos_right (by positivity : 0 < 1 + ‖centeredCoord (X i) y‖ ^ 2)).mp (h ▸ hy)
    nlinarith [norm_nonneg (centeredCoord (X i) y)]
  have := clipped_spherical_cell_chart X i hρ clip_pos.le hlt
  rw [hz] at this
  rw [and_comm, ← mem_inter_iff, this, Qc_eq]
  rfl

/-- The trial potential in the gnomonic coordinate at `x_i`. -/
def Fp (X : Configuration N) (i : Fin N) (g : ℂ) : ℝ := Excess.trialPot X (gn (tN N) (X i) g)

theorem Fp_eq (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) {g : ℂ} (hg : g ∈ Qc X i) :
    Fp X i g = Tfl (siteSet X i (densityScale N)) g := by
  have h1 := gn_inner_pos (tN N) (X i) g
  have h2 := flat_gn (tN_pos hN) (X i) g
  rw [← densityScale_eq hN] at h2
  have h3 := (mem_cell_iff hN X i h1).mpr (by rw [h2]; exact hg)
  rw [Fp, trialPot_gn hN hs i h3.1 h3.2, h2]

theorem trialPot_split (hN : 0 < N) (X : Configuration N) {y : Point} (hy : ∀ i, y ≠ X i) :
    Excess.trialPot X y = configurationPotential X y + placedCorrection hN X y := by
  rw [Excess.trialPot_eq hN, ← placedTrial_off_poles hN X hy, trialPotential]

theorem measurable_trialPot (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) :
    Measurable (Excess.trialPot X) := by
  obtain ⟨L, hL⟩ := placedCorrection_lipschitz hN (Excess.injective_of_separated hN hs) hs
  have h1 : Measurable fun y => configurationPotential X y + placedCorrection hN X y := by
    refine Measurable.add ?_ hL.continuous.measurable
    unfold configurationPotential
    exact Finset.measurable_sum _ fun i _ => (measurable_id.dist measurable_const).log.neg
  have hfin : (Set.range X).Finite := Set.finite_range X
  refine h1.measurable_of_countable_ne (hfin.subset fun y hy => ?_).countable
  by_contra h
  exact hy (trialPot_split hN X fun i he => h ⟨i, he.symm⟩).symm

theorem gn_injective {t : ℝ} (ht : 0 < t) (x : Point) : Function.Injective (gn t x) := fun a b h => by
  rw [← flat_gn ht x a, h, flat_gn ht x b]

theorem Fp_measurable (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) : Measurable (Fp X i) :=
  (measurable_trialPot hN hs).comp (gn_continuous _ _).measurable

/-- `Fp` is differentiable almost everywhere in the unit disk. -/
theorem Fp_diff (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    ∀ᵐ g : ℂ, g ∈ ball (0 : ℂ) 1 → DifferentiableAt ℝ (Fp X i) g := by
  obtain ⟨L, hL⟩ := placedCorrection_lipschitz hN (Excess.injective_of_separated hN hs) hs
  have ht := tN_pos hN
  have h1 : HasLipschitzBoundOn (gn (tN N) (X i)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨K, hK⟩ := HasLipschitzBoundOn.smooth (isCompact_closedBall (0 : ℂ) 1)
      (fun g _ => (gnS_contDiff (tN N) (X i)).contDiffAt)
    exact ⟨K, fun a ha b hb => hK ha hb⟩
  obtain ⟨K, hK⟩ := h1
  have h2 : LipschitzOnWith (L * K) (placedCorrection hN X ∘ gn (tN N) (X i)) (ball (0 : ℂ) 1) :=
    (hL.comp_lipschitzOnWith hK).mono ball_subset_closedBall
  have h3 := h2.ae_differentiableWithinAt_of_mem (μ := volume)
  have hfin : (gn (tN N) (X i) ⁻¹' Set.range X).Finite := (Set.finite_range X).preimage (gn_injective ht _).injOn
  have h4 : ∀ᵐ g : ℂ, g ∉ gn (tN N) (X i) ⁻¹' Set.range X := compl_mem_ae_iff.mpr (hfin.measure_zero _)
  filter_upwards [h3, h4] with g hg hnp hgb
  have hd := (hg hgb).differentiableAt (isOpen_ball.mem_nhds hgb)
  have hopen : IsOpen (gn (tN N) (X i) ⁻¹' Set.range X)ᶜ := hfin.isClosed.isOpen_compl
  have he : Fp X i =ᶠ[𝓝 g] fun g => configurationPotential X (gn (tN N) (X i) g) + (placedCorrection hN X ∘ gn (tN N) (X i)) g := by
    filter_upwards [hopen.mem_nhds hnp] with z hz
    exact trialPot_split hN X fun j hj => hz ⟨j, hj.symm⟩
  refine (DifferentiableAt.add ?_ hd).congr_of_eventuallyEq he
  unfold configurationPotential
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hne : gnS (tN N) (X i) g - (X j : Space) ≠ 0 := sub_ne_zero.mpr fun h => hnp ⟨j, Subtype.ext h.symm⟩
  have h5 : DifferentiableAt ℝ (gnS (tN N) (X i)) g := (gnS_contDiff _ _).differentiable one_ne_zero g
  exact (((h5.sub_const _).norm ℝ hne).log (norm_ne_zero_iff.mpr hne)).neg

/-- Almost every point has a good direction. -/
theorem good_ae (S : Finset ℂ) : ∀ᵐ g : ℂ, g ≠ 0 ∧ Good S (flatDirection g) := by
  have h1 : ∀ u ∈ endpointDirections S clipRadius, ∀ᵐ g : ℂ, g ∉ Submodule.span ℝ {u} := by
    intro u _
    have hne : Submodule.span ℝ {u} ≠ ⊤ := by
      intro h
      have h2 : Module.finrank ℝ (Submodule.span ℝ {u}) ≤ 1 := by
        by_cases hu0 : u = 0
        · rw [hu0, Submodule.span_zero_singleton, finrank_bot]; norm_num
        · rw [finrank_span_singleton hu0]
      rw [h, finrank_top, Complex.finrank_real_complex] at h2
      norm_num at h2
    exact compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ hne)
  have h2 := (Finset.eventually_all (endpointDirections S clipRadius)).mpr h1
  filter_upwards [h2, Measure.ae_ne volume (0 : ℂ)] with g hg h0
  refine ⟨h0, flatDirection_unit h0, fun h => hg _ h ?_⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨‖g‖, flatDirection_recovers g⟩

theorem norm_sq_frame {u : ℂ} (hu : ‖u‖ = 1) (T : ℂ) : ‖T‖ ^ 2 = ⟪T, u⟫_ℝ ^ 2 + ⟪T, u * Complex.I⟫_ℝ ^ 2 := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Paper3.SqrtUpper.C.normSq_complex u; rw [hu] at this; linarith
  rw [Paper3.SqrtUpper.C.normSq_complex, Complex.inner, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  linear_combination (-(T.re ^ 2 + T.im ^ 2)) * h

/-- **The trial potential on the clipped planar cell.** -/
theorem trial_ae (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    ∀ᵐ g ∂volume.restrict (Qc X i), HasGradientAt (Fp X i) (gradient (Fp X i) g) g ∧
      ‖gradient (Fp X i) g + (‖g‖ ^ 2)⁻¹ • g‖ ≤ 2 * BT ∧ |Fp X i g + log ‖g‖| ≤ 2 * BT ∧
      Fp X i g = Tfl (siteSet X i (densityScale N)) g ∧ ‖gradient (Fp X i) g‖ ^ 2 = Dfl (siteSet X i (densityScale N)) g := by
  set S := siteSet X i (densityScale N) with hS
  have hn : ∀ b ∈ S, b ≠ 0 := fun _ h => siteSet_nonzero hN hs i h
  have hfr : ∀ᵐ g : ℂ, g ∉ frontier (Qc X i) := compl_mem_ae_iff.mpr (clippedPlanarCell_null_boundary _ _)
  rw [ae_restrict_iff' (Qc_measurable X i)]
  filter_upwards [hfr, Fp_diff hN hs i, good_ae S] with g hg1 hg2 ⟨h0, hgood⟩ hgQ
  have hcl : IsClosed (Qc X i) := (clippedPlanarCell_compact _ _).isClosed
  have hint : g ∈ interior (Qc X i) := by
    by_contra h
    exact hg1 (by rw [hcl.frontier_eq]; exact ⟨hgQ, h⟩)
  have hd := hg2 (by rw [mem_ball_zero_iff]; linarith [Qc_norm hgQ, clip_lt])
  have hG := hd.hasGradientAt
  set T := gradient (Fp X i) g with hT
  set u := flatDirection g with hu
  set r := ‖g‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h0
  have hgu : r • u = g := flatDirection_recovers g
  have hu1 : ‖u‖ = 1 := hgood.1
  have hnear : ∀ᶠ z in 𝓝 g, z ∈ Qc X i := mem_interior_iff_mem_nhds.mp hint
  have hFT : Fp X i =ᶠ[𝓝 g] Tfl S := hnear.mono fun z hz => Fp_eq hN hs i hz
  have hTg : HasFDerivAt (Tfl S) ((InnerProductSpace.toDual ℝ ℂ) T) g :=
    (hasGradientAt_iff_hasFDerivAt.mp hG).congr_of_eventuallyEq hFT.symm
  -- the ray does not end at `g`
  have hexit : r < cellExit S clipRadius u := by
    have hc : Tendsto (fun s : ℝ => s • u) (𝓝 r) (𝓝 g) := by
      have : Continuous fun s : ℝ => s • u := by fun_prop
      have h := this.tendsto r; rwa [hgu] at h
    have h1 := hc.eventually hnear
    obtain ⟨s, hs1, hs2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi r))).exists
    have hsr : r < s := hs2
    exact hsr.trans_le ((clipped_cell_on_ray S hn clip_pos hu1 (hr0.le.trans hsr.le)).mp hs1)
  obtain ⟨b1, b2, b3⟩ := ray_bounds hN hs i hgood hr0 hexit
  -- radial derivative
  have d1 : deriv (directionField S u) r = ⟪T, u⟫_ℝ := by
    have hl : HasDerivAt (fun s : ℝ => s • u) u r := by simpa using (hasDerivAt_id r).smul_const u
    have hTg' : HasFDerivAt (Tfl S) ((InnerProductSpace.toDual ℝ ℂ) T) (r • u) := by rw [hgu]; exact hTg
    have h2 := hTg'.comp_hasDerivAt r hl
    have h3 : directionField S u =ᶠ[𝓝 r] Tfl S ∘ fun s : ℝ => s • u := by
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      obtain ⟨e1, e2⟩ := flatDirection_ray hu1 hs
      simp only [Function.comp_apply, Tfl, e1, e2]; rfl
    rw [h3.deriv_eq, h2.deriv, InnerProductSpace.toDual_apply_apply]
  -- angular derivative
  have d2 : directionDerivative S u r = r * ⟪T, u * Complex.I⟫_ℝ := by
    have hmu0 : meridianUnit 0 = 1 := by simp [meridianUnit]
    have hm : HasDerivAt meridianUnit Complex.I 0 := by
      have := meridianUnit_hasDerivAt 0
      rwa [hmu0, mul_one] at this
    have hl : HasDerivAt (fun θ : ℝ => r • (u * meridianUnit θ)) (r • (u * Complex.I)) 0 := (hm.const_mul u).const_smul r
    have hTg' : HasFDerivAt (Tfl S) ((InnerProductSpace.toDual ℝ ℂ) T) (r • (u * meridianUnit 0)) := by
      rw [hmu0, mul_one, hgu]; exact hTg
    have h2 := hTg'.comp_hasDerivAt 0 hl
    have h3 : (fun θ => directionField S (u * meridianUnit θ) r) = Tfl S ∘ fun θ : ℝ => r • (u * meridianUnit θ) := by
      funext θ
      have hn1 : ‖u * meridianUnit θ‖ = 1 := by rw [norm_mul, hu1, norm_meridianUnit, one_mul]
      obtain ⟨e1, e2⟩ := flatDirection_ray hn1 hr0
      simp only [Function.comp_apply, Tfl, e1, e2]; rfl
    rw [directionDerivative, h3, h2.deriv, InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
  have hval : Fp X i g = Tfl S g := Fp_eq hN hs i hgQ
  refine ⟨hG, ?_, ?_, hval, ?_⟩
  · have e : (r ^ 2)⁻¹ • g = r⁻¹ • u := by
      conv_lhs => rw [← hgu]
      rw [smul_smul]; congr 1; field_simp
    rw [e]
    set V := T + r⁻¹ • u
    have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
    have ui : ⟪u, u * Complex.I⟫_ℝ = 0 := by
      rw [Complex.inner]; simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]; ring
    have c1 : ⟪V, u⟫_ℝ = deriv (directionField S u) r + 1 / r := by
      rw [inner_add_left, real_inner_smul_left, uu, d1]; ring
    have c2 : ⟪V, u * Complex.I⟫_ℝ = directionDerivative S u r / r := by
      rw [inner_add_left, real_inner_smul_left, ui, d2]; field_simp; ring
    have k1 : |⟪V, u⟫_ℝ| ≤ BT := by rw [c1]; exact b2
    have k2 : |⟪V, u * Complex.I⟫_ℝ| ≤ BT := by
      rw [c2, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; exact b3
    have hB : 0 ≤ BT := (abs_nonneg _).trans k1
    have h3 := norm_sq_frame hu1 V
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    have k3 := pow_le_pow_left₀ (abs_nonneg _) k1 2
    have k4 := pow_le_pow_left₀ (abs_nonneg _) k2 2
    rw [sq_abs] at k3 k4
    rw [h3]
    linarith [sq_nonneg BT]
  · have : |Fp X i g + log r| ≤ BT := by rw [hval]; exact b1
    unfold BT at *; linarith
  · rw [norm_sq_frame hu1 T]
    unfold Dfl
    rw [← hu, ← hr, d1, d2]
    congr 1
    field_simp

/-- The area of the planar cell. -/
theorem flat_area (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) :
    volume.real (Qc X i) = flatCellArea (siteSet X i (densityScale N)) := by
  set S := siteSet X i (densityScale N) with hS
  have hn : ∀ b ∈ S, b ≠ 0 := fun _ h => siteSet_nonzero hN hs i h
  have hfin : volume (Qc X i) ≠ ⊤ := (clippedPlanarCell_compact _ _).measure_lt_top.ne
  have hi : Integrable ((Qc X i).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff (Qc_measurable X i)).mpr (integrableOn_const hfin)
  have h1 : volume.real (Qc X i) = ∫ g, (Qc X i).indicator (fun _ => (1 : ℝ)) g := by
    rw [integral_indicator (Qc_measurable X i), setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, (polar_fubini hi).1, flatCellArea]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have hu := norm_meridianUnit θ
  have hL := cellExit_pos S clip_pos (meridianUnit θ)
  have e : ∫ r in Ioi (0 : ℝ), r * (Qc X i).indicator (fun _ => (1 : ℝ)) (r • meridianUnit θ) =
      ∫ r in Ioi (0 : ℝ), (Iic (cellExit S clipRadius (meridianUnit θ))).indicator (fun r => r) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hiff := clipped_cell_on_ray S hn clip_pos hu (show 0 ≤ r from (show 0 < r from hr).le)
    by_cases hc : r ≤ cellExit S clipRadius (meridianUnit θ)
    · rw [indicator_of_mem (show r • meridianUnit θ ∈ Qc X i from hiff.mpr hc), indicator_of_mem (show r ∈ Iic _ from hc), mul_one]
    · rw [indicator_of_notMem (show r • meridianUnit θ ∉ Qc X i from fun h => hc (hiff.mp h)),
        indicator_of_notMem (show r ∉ Iic _ from hc), mul_zero]
  rw [e, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hL.le, integral_id]
  unfold angularExit; ring

end Paper3.SqrtLimit.X.PieceAux
