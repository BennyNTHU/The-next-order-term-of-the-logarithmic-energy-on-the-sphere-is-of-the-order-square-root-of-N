/-
Node C, planar part 2: the weak (Neumann) identity of the cell field on the reference hexagon.

`corr = J∇(χ h)` is weakly divergence free: in polar coordinates
`r ⟨corr, ∇ψ⟩ = χ k ∂_r ψ̂ + χ' η ∂_θ ψ̂` with `k = −η'`; one integration by parts in `r`
(`χ(rOut) = 0`, `χ(0) = 1`), one in `θ` (periodic) and `∫ η' = 0` give `0`. With
`H.hex_weak_green` this gives the weak identity of `field = ∇H + corr` (`field_weak`).
-/
import SqrtUpper.C.Field

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate
open Paper3.SqrtUpper.H

variable {α : ℝ} {β : ℂ}

/-- The inscribed disc lies in the hexagon. -/
theorem mem_hex_of_norm_le {u : ℂ} (hu : ‖u‖ ≤ inradius) : u ∈ referenceHexagon := by
  have hs := spacing_pos
  have hn : u.re ^ 2 + u.im ^ 2 ≤ (spacing / 2) ^ 2 := by
    have h1 : ‖u‖ ^ 2 ≤ (spacing / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    nlinarith
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' := Real.sqrt_nonneg 3
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.im]
  · have : (u.re + √3 * u.im) ^ 2 ≤ spacing ^ 2 := by
      nlinarith [sq_nonneg (√3 * u.re - u.im)]
    rw [abs_le]; constructor <;> nlinarith
  · have : (u.re - √3 * u.im) ^ 2 ≤ spacing ^ 2 := by
      nlinarith [sq_nonneg (√3 * u.re + u.im)]
    rw [abs_le]; constructor <;> nlinarith

theorem norm_gt_of_not_mem_hex {u : ℂ} (hu : u ∉ referenceHexagon) : inradius < ‖u‖ :=
  lt_of_not_ge fun h => hu (mem_hex_of_norm_le h)

theorem qf_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) : qf α β (polarPoint r θ) = qf α β (direction θ) := by
  simp only [qf, unitv_polar hr, unitv_direction]

theorem kf_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) : kf α β (polarPoint r θ) = kf α β (direction θ) := by
  simp only [kf, qf_polar hr]

theorem etaf_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    etaf α β (polarPoint r θ) = etaf α β (direction θ) := by
  simp only [etaf, wf, unitv_polar hr, unitv_direction]

theorem continuous_qf_dir (α : ℝ) (β : ℂ) : Continuous fun θ => qf α β (direction θ) := by
  have : (fun θ => qf α β (direction θ)) = fun θ => 1 + α + (β * direction θ ^ 2).re := by
    funext _; simp [qf, unitv_direction]
  rw [this]; unfold direction; fun_prop

theorem continuous_kf_dir (h : Adm α β) : Continuous fun θ => kf α β (direction θ) :=
  continuous_const.sub (continuous_const.div (continuous_qf_dir α β) fun _ => (h.qf_pos _).ne')

theorem direction_neg_pi : direction (-π) = direction π := by
  unfold direction
  rw [show ((-π : ℝ) : ℂ) * Complex.I = (π : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem polar_hasDerivAt_r (r θ : ℝ) :
    HasDerivAt (fun t => polarPoint t θ) (direction θ) r := by
  have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (direction θ)
  simpa [polarPoint_eq] using this

theorem polar_hasDerivAt_θ (r θ : ℝ) :
    HasDerivAt (fun t => polarPoint r t) (polarPoint r θ * Complex.I) θ := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  refine (h1.cexp.const_mul (r : ℂ)).congr_deriv ?_
  simp only [polarPoint]; ring

section Weak

variable {U : Set ℂ} (hU : IsOpen U) (hsub : referenceHexagon ⊆ U) {ψ : ℂ → ℝ}
  (hψ : ContDiffOn ℝ 1 ψ U)
include hU hsub hψ

theorem corr_weak (h : Adm α β) :
    ∫ u in referenceHexagon, fderiv ℝ ψ u (corr α β u) = 0 := by
  set f : ℂ → ℝ := fun u => fderiv ℝ ψ u (corr α β u) with hf
  have hcont : ContinuousOn (fderiv ℝ ψ) U := hψ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdisc : ∀ u : ℂ, ‖u‖ ≤ rOut → u ∈ U := fun u hu =>
    hsub (mem_hex_of_norm_le (hu.trans rOut_lt_inradius.le))
  have hzero : ∀ u : ℂ, rOut ≤ ‖u‖ → f u = 0 := by
    intro u hu; simp only [hf, corr_of_ge hu, map_zero]
  -- step 1: the integral over the hexagon is the integral over the plane
  have h1 : (∫ u in referenceHexagon, f u) = ∫ u, f u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    exact hzero u (rOut_lt_inradius.le.trans (norm_gt_of_not_mem_hex hu).le)
  -- step 2: measurability and integrability
  have hm : Measurable f :=
    ContinuousLinearMap.measurable_apply₂.comp ((measurable_fderiv ℝ ψ).prodMk (measurable_corr α β))
  obtain ⟨Kψ, hKψ⟩ := (isCompact_closedBall (0 : ℂ) rOut).exists_bound_of_continuousOn
    (hcont.mono fun u hu => hdisc u (mem_closedBall_zero_iff.mp hu))
  obtain ⟨Cc, hCc, hc⟩ := exists_corr_bound
  have hint : Integrable f := by
    have hb : IntegrableOn f (ball (0 : ℂ) rOut) := by
      refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := max Kψ 0 * Cc) ?_ ?_ ?_ ?_
      · rw [Complex.finrank_real_complex]; norm_num
      · rw [Complex.finrank_real_complex]; norm_num
      · refine ae_restrict_of_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu0
        rw [Real.rpow_neg_one]
        by_cases hr : ‖u‖ < rOut
        · calc ‖f u‖ ≤ ‖fderiv ℝ ψ u‖ * ‖corr α β u‖ := (fderiv ℝ ψ u).le_opNorm _
            _ ≤ max Kψ 0 * (Cc / ‖u‖) :=
                mul_le_mul ((hKψ u (mem_closedBall_zero_iff.mpr hr.le)).trans (le_max_left _ _))
                  (hc α β h u hu0 (hr.trans (rOut_lt_inradius.trans inradius_lt_spacing)))
                  (norm_nonneg _) (le_max_right _ _)
            _ = _ := by rw [div_eq_mul_inv, mul_assoc]
        · rw [hzero u (not_lt.mp hr), norm_zero]; positivity
      · exact hm.aestronglyMeasurable
    exact hb.integrable_of_forall_notMem_eq_zero fun u hu =>
      hzero u (by simpa [mem_ball_zero_iff] using hu)
  -- step 3: polar coordinates
  obtain ⟨hpol, -⟩ := reference_polar_fubini hm hint
  -- notation for the polar derivatives
  set ψh : ℝ → ℝ → ℝ := fun r θ => ψ (polarPoint r θ) with hψh
  set Pr : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ ψ (polarPoint r θ) (direction θ) with hPr
  set Pθ : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ ψ (polarPoint r θ) (polarPoint r θ * Complex.I)
    with hPθ
  set kθ : ℝ → ℝ := fun θ => kf α β (direction θ) with hkθ
  set eθ : ℝ → ℝ := fun θ => etaf α β (direction θ) with heθ
  have hpolU : ∀ r θ, r ∈ Icc 0 rOut → polarPoint r θ ∈ U := fun r θ hr =>
    hdisc _ (by rw [polarPoint_norm, abs_of_nonneg hr.1]; exact hr.2)
  have hdiff : ∀ r θ, r ∈ Icc 0 rOut →
      HasFDerivAt ψ (fderiv ℝ ψ (polarPoint r θ)) (polarPoint r θ) := fun r θ hr =>
    ((hψ.contDiffAt (hU.mem_nhds (hpolU r θ hr))).differentiableAt one_ne_zero).hasFDerivAt
  have hdr : ∀ r θ, r ∈ Icc 0 rOut → HasDerivAt (fun t => ψh t θ) (Pr r θ) r := fun r θ hr =>
    (hdiff r θ hr).comp_hasDerivAt r (polar_hasDerivAt_r r θ)
  have hdθ : ∀ r θ, r ∈ Icc 0 rOut → HasDerivAt (fun t => ψh r t) (Pθ r θ) θ := fun r θ hr =>
    (hdiff r θ hr).comp_hasDerivAt θ (polar_hasDerivAt_θ r θ)
  -- continuity on the closed rectangle
  set Kr : Set (ℝ × ℝ) := Icc 0 rOut ×ˢ univ with hKr
  have hpc : Continuous fun p : ℝ × ℝ => polarPoint p.1 p.2 := by unfold polarPoint; fun_prop
  have hDc : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ ψ (polarPoint p.1 p.2)) Kr :=
    hcont.comp hpc.continuousOn fun p hp => hpolU p.1 p.2 hp.1
  have hψc : ContinuousOn (fun p : ℝ × ℝ => ψh p.1 p.2) Kr :=
    hψ.continuousOn.comp hpc.continuousOn fun p hp => hpolU p.1 p.2 hp.1
  have hdirc : Continuous fun p : ℝ × ℝ => direction p.2 := by unfold direction; fun_prop
  have hPrc : ContinuousOn (fun p : ℝ × ℝ => Pr p.1 p.2) Kr :=
    hDc.clm_apply hdirc.continuousOn
  have hPθc : ContinuousOn (fun p : ℝ × ℝ => Pθ p.1 p.2) Kr :=
    hDc.clm_apply (hpc.mul continuous_const).continuousOn
  have hkc := continuous_kf_dir h
  have heta := hasDerivAt_eta h
  have hec : Continuous eθ := continuous_iff_continuousAt.mpr fun θ => (heta θ).continuousAt
  have hqc : Continuous fun θ => 1 / qf α β (direction θ) - 1 :=
    (continuous_const.div (continuous_qf_dir α β) fun θ => (h.qf_pos _).ne').sub continuous_const
  have slice_r : ∀ θ : ℝ, ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g Kr →
      ContinuousOn (fun r => g (r, θ)) (Icc 0 rOut) := fun θ g hg =>
    hg.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ _⟩
  have slice_θ : ∀ r ∈ Icc 0 rOut, ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g Kr →
      Continuous fun θ => g (r, θ) := fun r hr g hg =>
    continuousOn_univ.mp (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ _ => ⟨hr, mem_univ _⟩)
  have hrOut := rOut_pos.le
  have iir : ∀ θ : ℝ, ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g Kr →
      IntervalIntegrable (fun r => g (r, θ)) volume 0 rOut := fun θ g hg =>
    (slice_r θ hg).intervalIntegrable_of_Icc hrOut
  -- step 4: the ray integral
  set g : ℝ → ℝ → ℝ := fun r θ => cut r * kθ θ * Pr r θ + cut' r * eθ θ * Pθ r θ with hg
  have hray : ∀ θ : ℝ, (∫ r in Ioi (0 : ℝ), r * f (polarPoint r θ)) = ∫ r in (0 : ℝ)..rOut, g r θ := by
    intro θ
    have hpt : ∀ r ∈ Ioi (0 : ℝ), r * f (polarPoint r θ) = (Iio rOut).indicator (fun r => g r θ) r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hn : ‖polarPoint r θ‖ = r := by rw [polarPoint_norm, abs_of_pos hr0]
      by_cases hlt : r < rOut
      · rw [indicator_of_mem (show r ∈ Iio rOut from hlt)]
        simp only [hf]
        rw [corr_of_lt (by rw [hn]; exact hlt), hn, unitv_polar hr0, kf_polar hr0, etaf_polar hr0,
          clm_complex_mul]
        have hI : Complex.I * direction θ = (r⁻¹ : ℝ) • (polarPoint r θ * Complex.I) := by
          rw [Complex.real_smul, polarPoint_eq]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
        rw [hI, map_smul, smul_eq_mul]
        simp only [hg, hPr, hPθ, hkθ, heθ]
        field_simp
      · rw [indicator_of_notMem (show r ∉ Iio rOut from hlt)]
        simp only [hf]
        rw [corr_of_ge (by rw [hn]; exact not_lt.mp hlt), map_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      intervalIntegral.integral_of_le hrOut, integral_Ioc_eq_integral_Ioo]
  rw [h1, hpol, setIntegral_congr_fun measurableSet_Ioo (fun θ _ => hray θ),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  -- step 5: integrations by parts
  have hIBPr : ∀ θ : ℝ, (∫ r in (0 : ℝ)..rOut, cut r * Pr r θ) =
      -ψ 0 - ∫ r in (0 : ℝ)..rOut, cut' r * ψh r θ := by
    intro θ
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _ => cut_hasDerivAt r)
      (fun r hr => hdr r θ (by rw [uIcc_of_le hrOut] at hr; exact hr))
      (continuous_cut'.intervalIntegrable _ _)
      (iir θ (g := fun p => Pr p.1 p.2) hPrc)]
    rw [cut_eq_zero le_rfl, cut_eq_one rIn_pos.le]
    simp only [hψh, polarPoint, Complex.ofReal_zero, zero_mul]
    ring
  have hIBPθ : ∀ r ∈ Icc 0 rOut, (∫ θ in (-π)..π, eθ θ * Pθ r θ) =
      ∫ θ in (-π)..π, kθ θ * ψh r θ := by
    intro r hr
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ => heta θ)
      (fun θ _ => hdθ r θ hr) (hqc.intervalIntegrable _ _)
      ((slice_θ r hr (g := fun p => Pθ p.1 p.2) hPθc).intervalIntegrable _ _)]
    have hb : eθ π * ψh r π - eθ (-π) * ψh r (-π) = 0 := by
      simp only [heθ, hψh, direction_neg_pi, polarPoint_eq]; ring
    rw [hb, zero_sub, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [hkθ, kf]; ring
  have hk0 : (∫ θ in (-π)..π, kθ θ) = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => heta θ)
      (hqc.intervalIntegrable (-π) π)
    have he : eθ π - eθ (-π) = 0 := by simp only [heθ, direction_neg_pi]; ring
    rw [show (fun θ => kθ θ) = fun θ => -(1 / qf α β (direction θ) - 1) by
      funext θ; simp only [hkθ, kf]; ring, intervalIntegral.integral_neg, this]
    change -(eθ π - eθ (-π)) = 0
    rw [he, neg_zero]
  -- step 6: the two swaps
  have hcompact : IsCompact (Icc (-π) π ×ˢ Icc (0 : ℝ) rOut) := isCompact_Icc.prod isCompact_Icc
  have hsubK : uIoc (-π) π ×ˢ uIoc (0 : ℝ) rOut ⊆ Icc (-π) π ×ˢ Icc (0 : ℝ) rOut := by
    rw [uIoc_of_le (by linarith [pi_pos]), uIoc_of_le hrOut]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have swapK : ∀ {F : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry F)
      (Icc (-π) π ×ˢ Icc (0 : ℝ) rOut) →
      (∫ θ in (-π)..π, ∫ r in (0 : ℝ)..rOut, F θ r) = ∫ r in (0 : ℝ)..rOut, ∫ θ in (-π)..π, F θ r :=
    fun hF => MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hF.integrableOn_compact hcompact).mono_set hsubK)
  have hflip : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G Kr →
      ContinuousOn (fun p : ℝ × ℝ => G (p.2, p.1)) (Icc (-π) π ×ˢ Icc (0 : ℝ) rOut) :=
    fun hG => hG.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, mem_univ _⟩
  have hcut'c : Continuous fun p : ℝ × ℝ => cut' p.1 := continuous_cut'.comp continuous_fst
  have hkcp : Continuous fun p : ℝ × ℝ => kθ p.2 := hkc.comp continuous_snd
  have hecp : Continuous fun p : ℝ × ℝ => eθ p.2 := hec.comp continuous_snd
  have sw1 := swapK (F := fun θ r => kθ θ * (cut' r * ψh r θ))
    (hflip (G := fun p => kθ p.2 * (cut' p.1 * ψh p.1 p.2))
      (hkcp.continuousOn.mul (hcut'c.continuousOn.mul hψc)))
  have sw2 := swapK (F := fun θ r => cut' r * (eθ θ * Pθ r θ))
    (hflip (G := fun p => cut' p.1 * (eθ p.2 * Pθ p.1 p.2))
      (hcut'c.continuousOn.mul (hecp.continuousOn.mul hPθc)))
  -- step 7: assemble
  have hsplit : ∀ θ : ℝ, (∫ r in (0 : ℝ)..rOut, g r θ) =
      -ψ 0 * kθ θ - (∫ r in (0 : ℝ)..rOut, kθ θ * (cut' r * ψh r θ)) +
        ∫ r in (0 : ℝ)..rOut, cut' r * (eθ θ * Pθ r θ) := by
    intro θ
    have i1 : IntervalIntegrable (fun r => cut r * kθ θ * Pr r θ) volume 0 rOut :=
      iir θ (g := fun p => cut p.1 * kθ θ * Pr p.1 p.2)
        ((continuous_cut.comp continuous_fst).continuousOn.mul continuousOn_const |>.mul hPrc)
    have i2 : IntervalIntegrable (fun r => cut' r * eθ θ * Pθ r θ) volume 0 rOut :=
      iir θ (g := fun p => cut' p.1 * eθ θ * Pθ p.1 p.2)
        (hcut'c.continuousOn.mul continuousOn_const |>.mul hPθc)
    simp only [hg]
    rw [intervalIntegral.integral_add i1 i2]
    have e1 : (∫ r in (0 : ℝ)..rOut, cut r * kθ θ * Pr r θ) =
        kθ θ * ∫ r in (0 : ℝ)..rOut, cut r * Pr r θ := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
    have e2 : (∫ r in (0 : ℝ)..rOut, kθ θ * (cut' r * ψh r θ)) =
        kθ θ * ∫ r in (0 : ℝ)..rOut, cut' r * ψh r θ := intervalIntegral.integral_const_mul _ _
    have e3 : (∫ r in (0 : ℝ)..rOut, cut' r * eθ θ * Pθ r θ) =
        ∫ r in (0 : ℝ)..rOut, cut' r * (eθ θ * Pθ r θ) := by
      congr 1; funext r; ring
    rw [e1, e2, e3, hIBPr θ]
    ring
  have iiθ : ∀ {F : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry F)
      (Icc (-π) π ×ˢ Icc (0 : ℝ) rOut) →
      IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..rOut, F θ r) volume (-π) π := by
    intro F hF
    have hI : IntegrableOn (Function.uncurry F) (Ioc (-π) π ×ˢ Ioc (0 : ℝ) rOut) :=
      (hF.integrableOn_compact hcompact).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    have := hI.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
    refine this.congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hrOut]
  have ii1 : IntervalIntegrable (fun θ => -ψ 0 * kθ θ) volume (-π) π :=
    (continuous_const.mul hkc).intervalIntegrable _ _
  have ii2 := iiθ (F := fun θ r => kθ θ * (cut' r * ψh r θ))
    (hflip (G := fun p => kθ p.2 * (cut' p.1 * ψh p.1 p.2))
      (hkcp.continuousOn.mul (hcut'c.continuousOn.mul hψc)))
  have ii3 := iiθ (F := fun θ r => cut' r * (eθ θ * Pθ r θ))
    (hflip (G := fun p => cut' p.1 * (eθ p.2 * Pθ p.1 p.2))
      (hcut'c.continuousOn.mul (hecp.continuousOn.mul hPθc)))
  rw [intervalIntegral.integral_congr (fun θ _ => hsplit θ),
    intervalIntegral.integral_add (ii1.sub ii2) ii3, intervalIntegral.integral_sub ii1 ii2, sw1, sw2]
  have hBA : (∫ r in (0 : ℝ)..rOut, ∫ θ in (-π)..π, cut' r * (eθ θ * Pθ r θ)) =
      ∫ r in (0 : ℝ)..rOut, ∫ θ in (-π)..π, kθ θ * (cut' r * ψh r θ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hrOut] at hr
    simp only
    rw [intervalIntegral.integral_const_mul, hIBPθ r hr, ← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  rw [hBA, intervalIntegral.integral_const_mul, hk0]
  ring

theorem corr_integrableOn (h : Adm α β) :
    IntegrableOn (fun u => fderiv ℝ ψ u (corr α β u)) referenceHexagon := by
  have hcont : ContinuousOn (fderiv ℝ ψ) U := hψ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hmeas := referenceHexagon_closed.measurableSet
  obtain ⟨Kψ, hKψ⟩ := referenceHexagon_compact.exists_bound_of_continuousOn (hcont.mono hsub)
  obtain ⟨Cc, hCc, hc⟩ := exists_corr_bound
  have hm : Measurable (fun u => fderiv ℝ ψ u (corr α β u)) :=
    ContinuousLinearMap.measurable_apply₂.comp ((measurable_fderiv ℝ ψ).prodMk (measurable_corr α β))
  have hball : IntegrableOn (referenceHexagon.indicator fun u => fderiv ℝ ψ u (corr α β u))
      (ball (0 : ℂ) spacing) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := max Kψ 0 * Cc) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · refine ae_restrict_of_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
      rw [Real.rpow_neg_one]
      by_cases hin : u ∈ referenceHexagon
      · rw [indicator_of_mem hin]
        calc ‖fderiv ℝ ψ u (corr α β u)‖ ≤ ‖fderiv ℝ ψ u‖ * ‖corr α β u‖ := (fderiv ℝ ψ u).le_opNorm _
          _ ≤ max Kψ 0 * (Cc / ‖u‖) :=
            mul_le_mul ((hKψ u hin).trans (le_max_left _ _))
              (hc α β h u hu (norm_lt_spacing_of_mem_hex hin)) (norm_nonneg _) (le_max_right _ _)
          _ = _ := by rw [div_eq_mul_inv, mul_assoc]
      · rw [indicator_of_notMem hin, norm_zero]; positivity
    · exact (hm.indicator hmeas).aestronglyMeasurable
  have h := hball.mono_set (fun z hz => mem_ball_zero_iff.mpr (norm_lt_spacing_of_mem_hex hz))
  exact h.congr_fun (fun z hz => indicator_of_mem hz _) hmeas

/-- **Weak identity of the cell field** on the reference hexagon. -/
theorem field_weak (h : Adm α β) :
    ∫ u in referenceHexagon, fderiv ℝ ψ u (field α β u) =
      2 * π * ψ 0 - 2 * π * ∫ u in referenceHexagon, ψ u := by
  simp only [field, map_add]
  rw [integral_add (pairing_integrableOn hU hsub hψ) (corr_integrableOn hU hsub hψ h),
    hex_weak_green hU hsub hψ, corr_weak hU hsub hψ h, add_zero]

end Weak

end Paper3.SqrtUpper.C
