import SqrtLimit.X.Piece.Trial
import SqrtLimit.X.Identity
import ReferenceHexagonPolarIntegral

/-!
# X1, part 2: the action of the clipped planar cell is `cellSectorAction`

`om r = (1 − 5r)₊` replaces the excision of the pole: `∫_K (|∇z|² − om/r²)` converges absolutely. `flat_action` is the
exact identity `2 z_reg(0) − 2∫z − (1/2π)∫(|∇z|² − om/r²) − (log ⅕ − 1) = cellSectorAction` in the gnomonic coordinate
(Chandler's ray-by-ray computation, here with both inequalities).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector

/-- The weight `(1 − 5r)₊`. -/
def om (r : ℝ) : ℝ := max 0 (1 - 5 * r)

theorem om_continuous : Continuous om := by unfold om; fun_prop
theorem om_nonneg (r : ℝ) : 0 ≤ om r := le_max_left _ _
theorem om_le_one {r : ℝ} (hr : 0 ≤ r) : om r ≤ 1 := max_le zero_le_one (by linarith)
theorem om_of_ge {r : ℝ} (hr : 1 / 5 ≤ r) : om r = 0 := max_eq_left (by linarith)
theorem om_of_le {r : ℝ} (hr : r ≤ 1 / 5) : om r = 1 - 5 * r := max_eq_right (by linarith)

/-- `(1 − om r)/r = min 5 (1/r)`. -/
theorem one_sub_om_div {r : ℝ} (hr : 0 < r) : (1 - om r) / r = min 5 (1 / r) := by
  rcases le_total r (1 / 5) with h | h
  · rw [om_of_le h, min_eq_left (by rw [le_div_iff₀ hr]; linarith)]; field_simp; ring
  · rw [om_of_ge h, min_eq_right (by rw [div_le_iff₀ hr]; linarith)]; ring

/-- `∫_δ^L om/r = log(1/(5δ)) − 1 + 5δ`. -/
theorem integral_om {δ L : ℝ} (hδ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (hL : 1 / 5 ≤ L) :
    IntervalIntegrable (fun r => om r / r) volume δ L ∧
    ∫ r in δ..L, om r / r = log (1 / 5) - log δ - 1 + 5 * δ := by
  have hc : ContinuousOn (fun r => om r / r) (uIcc δ L) := by
    rw [uIcc_of_le (hδ5.trans hL)]
    exact om_continuous.continuousOn.div continuousOn_id fun r hr => (hδ.trans_le hr.1).ne'
  have hc1 : IntervalIntegrable (fun r => om r / r) volume δ (1 / 5) := hc.mono (by
    rw [uIcc_of_le (hδ5.trans hL), uIcc_of_le hδ5]; exact Icc_subset_Icc_right hL) |>.intervalIntegrable
  have hc2 : IntervalIntegrable (fun r => om r / r) volume (1 / 5) L := hc.mono (by
    rw [uIcc_of_le (hδ5.trans hL), uIcc_of_le hL]; exact Icc_subset_Icc_left hδ5) |>.intervalIntegrable
  refine ⟨hc.intervalIntegrable, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
  have e2 : ∫ r in (1 / 5 : ℝ)..L, om r / r = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_]
    · simp
    · rw [uIcc_of_le hL] at hr; rw [om_of_ge hr.1, zero_div]
  have e1 : ∫ r in δ..(1 / 5 : ℝ), om r / r = ∫ r in δ..(1 / 5 : ℝ), (r⁻¹ - 5) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hδ5] at hr
    have : 0 < r := hδ.trans_le hr.1
    rw [om_of_le hr.2]; field_simp
  have h0 : (0 : ℝ) ∉ uIcc δ (1 / 5) := by rw [uIcc_of_le hδ5]; intro h; linarith [h.1]
  rw [e1, e2, intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_inv (fun r hr h => h0 (h ▸ hr)) continuousOn_id)
    intervalIntegrable_const, integral_inv h0, intervalIntegral.integral_const, Real.log_div (by norm_num) hδ.ne', smul_eq_mul]
  ring

/-! ## One ray -/

/-- The integrand of the action on a ray, with the weight `om`. -/
def rayI (V A : ℝ → ℝ) (r : ℝ) : ℝ := flatRayDensity V A r + om r / r / (2 * π)

theorem rayI_integrable {V A B : ℝ → ℝ} {L K : ℝ} (hL : 0 < L) (hV : HasLipschitzBoundOn V (Icc 0 L))
    (hm : Measurable B) (he : EqOn A B (Ioo 0 L)) (hK : 0 ≤ K) (hbound : ∀ r ∈ Ioo 0 L, ‖B r‖ ≤ r * K) :
    IntervalIntegrable (rayI V A) volume 0 L := by
  have hi := regular_ray_integrable le_rfl hL.le hV hm he hK hbound
  obtain ⟨C, hC⟩ := hV
  have hreg : IntervalIntegrable (regularRayDensity V A) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi
  have hVi : IntervalIntegrable V volume 0 L := (hC.continuousOn.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hdV : IntervalIntegrable (deriv V) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine (integrableOn_const (C := (C : ℝ)) measure_Ioo_lt_top.ne).mono' (measurable_deriv V).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hC
  have hq1 : IntervalIntegrable (fun r : ℝ => -2 * (-(r * log r) + π * r ^ 3 / 2)) volume 0 L := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (Real.continuous_mul_log.neg.add (by fun_prop))
  have hmin : IntervalIntegrable (fun r : ℝ => (1 - om r) / r) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine (integrableOn_const (C := (5 : ℝ)) measure_Ioo_lt_top.ne).mono'
      ((measurable_const.sub om_continuous.measurable).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [one_sub_om_div hr.1, Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by have := hr.1; positivity))]
    exact min_le_left _ _
  have hVr : IntervalIntegrable (fun r => (-2 * r) * V r) volume 0 L :=
    hVi.continuousOn_mul (by fun_prop)
  have hdr : IntervalIntegrable (fun r => (2 * (-1 + π * r ^ 2)) * deriv V r) volume 0 L :=
    hdV.continuousOn_mul (by fun_prop)
  have hpol : IntervalIntegrable (fun r : ℝ => -2 * π * r + π ^ 2 * r ^ 3) volume 0 L :=
    (by fun_prop : Continuous fun r : ℝ => -2 * π * r + π ^ 2 * r ^ 3).intervalIntegrable _ _
  have hall := (hq1.add hVr).sub (((hreg.add hdr).add (hpol.add hmin)).div_const (2 * π))
  refine hall.congr_ae ?_
  rw [Filter.EventuallyEq, uIoc_of_le hL.le]
  have hae := (hC.mono (by rw [uIcc_of_le hL.le]) : LipschitzOnWith C V (uIcc 0 L)).absolutelyContinuousOnInterval.ae_differentiableAt
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with r hr hmem
  have hv := (hr (by rw [uIcc_of_le hL.le]; exact ⟨hmem.1.le, hmem.2⟩)).hasDerivAt
  have hr0 : r ≠ 0 := hmem.1.ne'
  have hs : HasDerivAt singularRadial (-1 / r + π * r) r := by
    have h := (Real.hasDerivAt_log hr0).neg.add (((hasDerivAt_id r).pow 2).const_mul π |>.div_const 2)
    refine h.congr_deriv ?_
    dsimp; ring
  have hZ := (hs.add hv).deriv
  change deriv (fun t => singularRadial t + V t) r = _ at hZ
  simp only [rayI, flatRayDensity, regularRayDensity]
  rw [hZ]
  simp only [singularRadial]
  field_simp
  ring

/-- The finite part on a ray, evaluated with the weight `om`. -/
theorem rayI_integral {V A B : ℝ → ℝ} {L K : ℝ} (hL : 1 / 5 ≤ L) (hV : HasLipschitzBoundOn V (Icc 0 L))
    (hm : Measurable B) (he : EqOn A B (Ioo 0 L)) (hK : 0 ≤ K) (hbound : ∀ r ∈ Ioo 0 L, ‖B r‖ ≤ r * K) :
    (∫ r in (0 : ℝ)..L, rayI V A r) + (2 * V 0 - log (1 / 5) + 1) / (2 * π) =
      rayBoundary V L - (∫ r in (0 : ℝ)..L, regularRayDensity V A r) / (2 * π) := by
  have hL0 : 0 < L := by linarith
  have hI := rayI_integrable hL0 hV hm he hK hbound
  have h1 := flat_ray_action_limit hL0 hV hm he hK hbound
  have h2 : Tendsto (fun δ => ∫ r in δ..L, rayI V A r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..L, rayI V A r)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left
      (show IntegrableOn (rayI V A) (uIcc 0 L) by
        rw [uIcc_of_le hL0.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL0.le).mp hI)
    refine (hc 0 left_mem_uIcc).tendsto.mono_left ?_
    rw [uIcc_of_le hL0.le]
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL0)] with r hr hr'
    exact ⟨(show 0 < r from hr).le, (show r < L from hr').le⟩
  have h3 : Tendsto (fun δ : ℝ => (∫ r in δ..L, rayI V A r) + (2 * V 0 - log (1 / 5) + 1) / (2 * π) - 5 * δ / (2 * π))
      (𝓝[>] 0) (𝓝 ((∫ r in (0 : ℝ)..L, rayI V A r) + (2 * V 0 - log (1 / 5) + 1) / (2 * π))) := by
    have h5 : Tendsto (fun δ : ℝ => 5 * δ / (2 * π)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => 5 * δ / (2 * π)) (𝓝 0) (𝓝 (5 * 0 / (2 * π))) := (by fun_prop : Continuous fun δ : ℝ => 5 * δ / (2 * π)).tendsto 0
      rw [mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h2.add_const ((2 * V 0 - log (1 / 5) + 1) / (2 * π))).sub h5
  refine tendsto_nhds_unique h3 (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 5 by norm_num))] with δ hδ hδ5
  have hδ0 : 0 < δ := hδ
  have hδ5' : δ ≤ 1 / 5 := (show δ < 1 / 5 from hδ5).le
  obtain ⟨j1, j2⟩ := integral_om hδ0 hδ5' hL
  have hIδ : IntervalIntegrable (rayI V A) volume δ L := hI.mono_set (by
    rw [uIcc_of_le hL0.le, uIcc_of_le (hδ5'.trans hL)]; exact Icc_subset_Icc_left hδ0.le)
  have e : ∫ r in δ..L, flatRayDensity V A r = (∫ r in δ..L, rayI V A r) - (∫ r in δ..L, om r / r) / (2 * π) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hIδ (j1.div_const _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [rayI]; ring
  rw [e, j2, Real.log_inv]
  field_simp
  ring

/-! ## Polar coordinates -/

theorem polarPoint_eq (r θ : ℝ) : polarPoint r θ = r • meridianUnit θ := by
  rw [polarPoint, meridianUnit, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.real_smul]

theorem polar_ae {P : ℂ → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P (r • meridianUnit θ) := by
  set N := toMeasurable volume {z | ¬ P z}
  have hN : volume N = 0 := by rw [measure_toMeasurable]; exact h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let f : ℂ → ENNReal := N.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hNm
  have h0 : (∫⁻ z, f z) = 0 := by rw [lintegral_indicator hNm, setLIntegral_const, one_mul, hN]
  have hh := (Complex.lintegral_comp_polarCoord_symm f).trans h0
  have hpc : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by unfold polarPoint; fun_prop
  simp_rw [reference_polarCoord, smul_eq_mul] at hh
  have hm : Measurable (fun t : ℝ × ℝ => ENNReal.ofReal t.1 * f (polarPoint t.1 t.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp hpc.measurable)
  have ha := (lintegral_eq_zero_iff hm).mp hh
  change _ =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)] 0 at ha
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at ha
  have hk : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)), polarPoint t.1 t.2 ∉ N := by
    have ht : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)), t.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ha, ht] with t hz hr hex
    have hpos : 0 < ENNReal.ofReal t.1 := ENNReal.ofReal_pos.mpr hr
    simp [f, hex, hpos.ne'] at hz
  have := (Measure.ae_ae_comm (p := fun r θ => polarPoint r θ ∉ N) ((hNm.compl).preimage hpc.measurable)).mp
    (Measure.ae_ae_of_ae_prod hk)
  filter_upwards [this] with θ hθ
  filter_upwards [hθ] with r hr
  rw [← polarPoint_eq]
  by_contra hc
  exact hr (subset_toMeasurable _ _ hc)

theorem polar_fubini {f : ℂ → ℝ} (hi : Integrable f) :
    (∫ z, f z) = (∫ θ in Ioo (-π) π, ∫ r in Ioi (0 : ℝ), r * f (r • meridianUnit θ)) ∧
    IntegrableOn (fun θ => ∫ r in Ioi (0 : ℝ), r * f (r • meridianUnit θ)) (Ioo (-π) π) := by
  obtain ⟨g, hg, hfg⟩ := hi.1
  obtain ⟨h1, h2⟩ := reference_polar_fubini hg.measurable (hi.congr hfg)
  simp only [polarPoint_eq] at h1 h2
  have e : (fun θ => ∫ r in Ioi (0 : ℝ), r * f (r • meridianUnit θ)) =ᵐ[volume.restrict (Ioo (-π) π)]
      fun θ => ∫ r in Ioi (0 : ℝ), r * g (r • meridianUnit θ) := by
    filter_upwards [polar_ae hfg] with θ hθ
    exact integral_congr_ae (hθ.mono fun r hr => by simp only [hr])
  exact ⟨by rw [integral_congr_ae hfg, h1, integral_congr_ae e], h2.congr e.symm⟩

/-! ## The clipped planar cell -/

/-- The square of the gradient of the trial potential in polar coordinates. -/
def Dfl (S : Finset ℂ) (g : ℂ) : ℝ :=
  deriv (directionField S (flatDirection g)) ‖g‖ ^ 2 + (directionDerivative S (flatDirection g) ‖g‖ / ‖g‖) ^ 2

/-- The trial potential in the gnomonic coordinate. -/
def Tfl (S : Finset ℂ) (g : ℂ) : ℝ := clippedTrialRay S clipRadius (flatDirection g) ‖g‖

/-- The integrand of the action. -/
def Ufl (S : Finset ℂ) (g : ℂ) : ℝ := -2 * Tfl S g - (Dfl S g - om ‖g‖ / ‖g‖ ^ 2) / (2 * π)

/-- The integrand on the ray of direction `u`. -/
def rayU (S : Finset ℂ) (u : ℂ) (r : ℝ) : ℝ :=
  r * (-2 * directionField S u r - (deriv (directionField S u) r ^ 2 + (directionDerivative S u r / r) ^ 2 - om r / r ^ 2) / (2 * π))

theorem flatDirection_ray {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) : flatDirection (r • u) = u ∧ ‖r • u‖ = r := by
  have h : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨?_, h⟩
  rw [flatDirection, h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem Ufl_ray (S : Finset ℂ) {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) : r * Ufl S (r • u) = rayU S u r := by
  obtain ⟨h1, h2⟩ := flatDirection_ray hu hr
  unfold Ufl Tfl Dfl rayU; rw [h1, h2]; rfl

/-- The action of one direction. -/
def dirU (S : Finset ℂ) (u : ℂ) : ℝ :=
  (∫ r in (0 : ℝ)..cellExit S clipRadius u, rayU S u r) + (2 * coreShift - log (1 / 5) + 1) / (2 * π)

theorem dirU_straight {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {a : ℂ} (ha : a ∈ S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a))
    (h5 : 1 / 5 ≤ cellExit S clipRadius (facetUnit a θ)) :
    dirU S (facetUnit a θ) =
      straightActionDensity (‖a‖ / 2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) θ := by
  let d := ‖a‖ / 2
  let L := sectorLength d θ
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let V := fun r => trialRegular d m w r θ
  let A := fun r => deriv (trialRegular d m w r) θ
  have hθc : θ ∈ Icc (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a) := ⟨hθ.1.le, hθ.2.le⟩
  obtain ⟨hu, hLen, heθ⟩ := facet_angular_interval hn clip_pos ha hne hθc
  have hL : 0 < L := (cellExit_pos S clip_pos _).trans_eq hLen
  have hmL : L ≤ clipRadius := by
    have := Excess.cellExit_le S clip_pos (facetUnit a θ); rwa [hLen] at this
  have hV := physical_straight_radial_lipschitz hn ha hu
  dsimp only at hV
  rw [heθ] at hV
  obtain ⟨K, P, hP, hmatch⟩ := actual_regular_extension hn ha hne
  let B := fun r => deriv (fun t => extendedRegular P a r t) θ
  have hB : Measurable B := (extendedRegular_measurable_partials (hn a ha) hP).1.comp
    (show Measurable (fun r : ℝ => (r, θ)) from measurable_id.prodMk measurable_const)
  have he : EqOn A B (Ioo 0 L) := by
    intro r hr
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact hmatch r ⟨hr.1.le, hr.2.le.trans hmL⟩ t ⟨ht.1.le, ht.2.le⟩
  have hv0 : V 0 = coreShift := by simpa [V, d, m, w, extendedRegular] using hmatch 0 ⟨le_rfl, clip_pos.le⟩ θ hθc
  have hborder : singularRadial L + V L = edgeTrace L := trial_on_facet (m := m) (w := w) hL.ne'
  have hdir : (∫ r in (0 : ℝ)..L, regularRayDensity V A r) = sectorDirichlet d m w θ := by
    unfold sectorDirichlet
    simp only [regularRayDensity, div_pow, V, A, L]
  have h := rayI_integral (V := V) (A := A) (h5.trans_eq hLen) (hV.mono (Icc_subset_Icc_right hmL)) hB he K.coe_nonneg
    (fun r hr => by simpa only [B, abs_of_pos hr.1] using extendedRegular_angular_bound (hn a ha) hP r θ)
  rw [hv0, rayBoundary, hborder, hdir] at h
  have hZ : directionField S (facetUnit a θ) = fun r => singularRadial r + V r :=
    funext fun r => straight_directionField hn ha hne hθc r
  have hA (r : ℝ) : directionDerivative S (facetUnit a θ) r = A r := by
    rw [straight_directionDerivative hn ha hne hθ]
    change deriv (fun t => singularRadial r + trialRegular d m w r t) θ = deriv (trialRegular d m w r) θ
    simp only [deriv_const_add]
  unfold dirU straightActionDensity
  rw [hLen]
  refine Eq.trans ?_ h
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_le hL.le] at hr
  have hr0 : r ≠ 0 := hr.1.ne'
  simp only [rayU, rayI, flatRayDensity, hZ, hA]
  field_simp
  ring

theorem dirU_circle {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {θ : ℝ} (hc : meridianUnit θ ∈ circleDirections S clipRadius)
    (hu : ∃! k, meridianUnit θ ∈ sectorDirections S clipRadius k) :
    dirU S (meridianUnit θ) = (diskAction - circularLoss) / (2 * π) := by
  have h := rayI_integral (V := circleRegular) (A := fun _ => 0) (B := fun _ => 0) (by linarith [clip_gt])
    circleRegular_lipschitz measurable_const (fun _ _ => rfl) (K := 0) le_rfl (by simp)
  have hv0 : circleRegular 0 = coreShift := by simp [circleRegular]
  have hZ := circleRegular_represents clip_pos le_rfl
  rw [vertexTrace_clip] at hZ
  rw [hv0, rayBoundary, hZ, circleRegular_energy] at h
  have hout : π * clipRadius ^ 4 / 8 - clipRadius ^ 2 / 2 + log clipRadius / (2 * π) - 0 * (clipRadius ^ 2 - 1 / π) - circularLoss / (2 * π) =
      (diskAction - circularLoss) / (2 * π) := by unfold diskAction; field_simp [pi_ne_zero]; ring
  rw [hout] at h
  unfold dirU
  rw [hc.2, ← h]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume clipRadius] with r hn' hr
  rw [uIoc_of_le clip_pos.le] at hr
  have hri : r ∈ Ioo 0 clipRadius := ⟨hr.1, lt_of_le_of_ne hr.2 hn'⟩
  obtain ⟨e1, e2, e3⟩ := circular_direction_derivatives hn hc hu hri
  have hd : deriv (fun t => singularRadial t + circleRegular t) r = deriv vertexTrace r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hri.1 hri.2] with s hs
    exact circleRegular_represents hs.1 hs.2.le
  have hr0 : r ≠ 0 := hri.1.ne'
  simp only [rayU, rayI, flatRayDensity, e1, e2, e3, hd]
  rw [circleRegular_represents hri.1 hri.2.le]
  field_simp
  ring

open private facet_direction_integrable from SphericalCellSectorAction

/-- `∫ dirU = cellSectorAction`. -/
theorem integral_dirU {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) (h5 : ∀ u : ℂ, ‖u‖ = 1 → 1 / 5 ≤ cellExit S clipRadius u)
    (hi : IntegrableOn (fun θ => dirU S (meridianUnit θ)) (Ioo (-π) π)) :
    ∫ θ in Ioo (-π) π, dirU S (meridianUnit θ) = cellSectorAction S := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hp := integral_over_cell_sectors hn (dirU S) hi
  rw [Fintype.sum_option] at hp
  rw [hp, cellSectorAction, ← Finset.sum_coe_sort S]
  congr 1
  · rw [show circularAngle S * (diskAction - circularLoss) / (2 * π) =
      circularAngle S * ((diskAction - circularLoss) / (2 * π)) by ring, circularAngle, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_unique_physical_sector S hn clip_pos] with θ hu
    change (circleDirections S clipRadius).indicator (dirU S) (meridianUnit θ) = _
    by_cases hc : meridianUnit θ ∈ circleDirections S clipRadius
    · rw [indicator_of_mem hc, indicator_of_mem hc, one_mul, dirU_circle hn hc hu]
    · rw [indicator_of_notMem hc, indicator_of_notMem hc, zero_mul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change ∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator (dirU S) (meridianUnit θ) = _
    by_cases hne : (facetParameters (↑S) clipRadius a).Nonempty
    · let l := facetLower (↑S) clipRadius a
      let u := facetUpper (↑S) clipRadius a
      let m := facetMid (↑S) clipRadius a
      let w := facetWidth (↑S) clipRadius a
      have hlu : l ≤ u := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
        (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))
      change _ = ∫ t in (m - w)..(m + w), straightActionDensity (‖(a : ℂ)‖ / 2) m w t
      rw [facet_angular_integral hn clip_pos a.property hne, show m - w = l by dsimp [m, w, l, facetMid, facetWidth]; ring,
        show m + w = u by dsimp [m, w, u, facetMid, facetWidth]; ring, intervalIntegral.integral_of_le hlu,
        intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      exact dirU_straight hn a.property hne hθ (h5 _ (norm_facetUnit (hn a a.property) θ))
    · have he := facetDirections_eq_empty_of_no_parameters hn a.property hne
      have ht := Set.not_nonempty_iff_eq_empty.mp hne
      simp [he, straightAction, facetWidth, facetLower, facetMid, facetUpper, ht]

/-- **The flat action**: Chandler's sector action is the action of the trial potential on the clipped planar cell. -/
theorem flat_action {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) (h5 : ∀ u : ℂ, ‖u‖ = 1 → 1 / 5 ≤ cellExit S clipRadius u)
    (hi : IntegrableOn (Ufl S) (clippedPlanarCell (↑S) clipRadius)) :
    (∫ g in clippedPlanarCell (↑S) clipRadius, Ufl S g) + (2 * coreShift - log (1 / 5) + 1) = cellSectorAction S := by
  have hπ := pi_pos
  have hcm : MeasurableSet (clippedPlanarCell (↑S) clipRadius) := (clippedPlanarCell_compact _ _).isClosed.measurableSet
  have hF := (integrable_indicator_iff hcm).mpr hi
  obtain ⟨h1, h2⟩ := polar_fubini hF
  have hray (θ : ℝ) : (∫ r in Ioi (0 : ℝ), r * (clippedPlanarCell (↑S) clipRadius).indicator (Ufl S) (r • meridianUnit θ)) =
      dirU S (meridianUnit θ) - (2 * coreShift - log (1 / 5) + 1) / (2 * π) := by
    have hu := norm_meridianUnit θ
    have hL := cellExit_pos S clip_pos (meridianUnit θ)
    unfold dirU
    rw [add_sub_cancel_right, intervalIntegral.integral_of_le hL.le, ← Ioi_inter_Iic, inter_comm,
      ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    have hiff := clipped_cell_on_ray S hn clip_pos hu hr0.le
    by_cases hc : r ≤ cellExit S clipRadius (meridianUnit θ)
    · rw [indicator_of_mem (hiff.mpr hc), indicator_of_mem (show r ∈ Iic _ from hc), Ufl_ray S hu hr0]
    · rw [indicator_of_notMem (fun h => hc (hiff.mp h)), indicator_of_notMem (show r ∉ Iic _ from hc), mul_zero]
  have hdi : IntegrableOn (fun θ => dirU S (meridianUnit θ)) (Ioo (-π) π) := by
    have := h2.add (integrableOn_const (C := (2 * coreShift - log (1 / 5) + 1) / (2 * π)) measure_Ioo_lt_top.ne)
    refine this.congr (Eventually.of_forall fun θ => ?_)
    simp only [Pi.add_apply, hray]; ring
  rw [← integral_dirU hn h5 hdi, ← integral_indicator hcm, h1]
  simp only [hray]
  rw [integral_sub hdi (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  field_simp
  ring

end Paper3.SqrtLimit.X.PieceAux
