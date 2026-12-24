/-
Node C, planar part 8: the six sectors.

* `diff_eq`: `planarEnergy η − hexEnergyAt η = (1/2π) ∫_hex fEta η`;
* `hex_polar_ii`: each sector ray integral is integrable in the angle;
* `ray_sum`: summing the six rays `θ + kπ/3`,
  `Σ_k ∫_0^{L(θ)} r fEta = Λ(θ)(log rIn − log η) + S(θ) + E_η(θ)`;
* `integral_Lam`: `∫ Λ = 0` (telescoping of `η(θ)`);
* `exists_S_bound`: `|S(θ)| ≤ C |β|²` (six-fold averaging kills the terms linear in `β`).
-/
import SqrtUpper.C.Energy2
import SqrtUpper.C.Planar

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set
open scoped Interval
open Paper3.SqrtUpper.H

variable {α : ℝ} {β : ℂ}

/-! ### Integrability of the sector rays -/

theorem hex_polar_ii {f : ℂ → ℝ} (hm : Measurable (referenceHexagon.indicator f))
    (hi : IntegrableOn f referenceHexagon) (k : ℕ) :
    IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..sectorLength inradius θ,
      r * f (tau ^ k * polarPoint r θ)) volume (-(π / 6)) (π / 6) := by
  set F := referenceHexagon.indicator f
  have hmeas := referenceHexagon_closed.measurableSet
  have hF : Integrable F := (integrable_indicator_iff hmeas).mpr hi
  obtain ⟨-, hg⟩ := reference_polar_fubini hm hF
  set ray : ℝ → ℝ := fun θ => ∫ r in Ioi (0 : ℝ), r * F (polarPoint r θ) with hray
  change IntegrableOn ray (Ioo (-π) π) at hg
  have hp : Function.Periodic ray (2 * π) := by
    intro θ; simp only [hray, polarPoint_periodic _ θ]
  have hT : (2 * π) ≠ 0 := by positivity
  have hii : ∀ a b : ℝ, IntervalIntegrable ray volume a b := by
    have h0 : IntervalIntegrable ray volume (-π) (-π + 2 * π) := by
      rw [show -π + 2 * π = π by ring]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).mpr
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hg)
    exact hp.intervalIntegrable hT h0
  have h1 : IntervalIntegrable (fun θ => ray (θ + k * (π / 3))) volume (-(π / 6)) (π / 6) := by
    have := (hii (-(π / 6) + k * (π / 3)) (π / 6 + k * (π / 3))).comp_add_right (k * (π / 3))
    simpa using this
  refine (ii_congr_Icc (by linarith [pi_pos]) h1 (fun θ ht => ?_)).1
  set L := sectorLength inradius θ
  have hL := sectorLength_spec ht
  have hpos : 0 ≤ L := (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hL.1
  simp only [hray]
  calc (∫ r in Ioi (0 : ℝ), r * F (polarPoint r (θ + k * (π / 3))))
      = ∫ r in Ioi (0 : ℝ), (Iic L).indicator (fun r => r * f (tau ^ k * polarPoint r θ)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 < r := hr
        change r * referenceHexagon.indicator f (polarPoint r (θ + k * (π / 3))) = _
        rw [polarPoint_rotate]
        by_cases hl : r ≤ L
        · rw [indicator_of_mem ((hex_rotate_pow k _).mpr
            ((referenceHexagon_on_sector hr'.le ht).mpr hl)), indicator_of_mem (show r ∈ Iic L from hl)]
        · rw [indicator_of_notMem ((hex_rotate_pow k _).not.mpr
            ((referenceHexagon_on_sector hr'.le ht).not.mpr hl)),
            indicator_of_notMem (show r ∉ Iic L from hl), mul_zero]
    _ = _ := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          inter_comm, Ioi_inter_Iic, intervalIntegral.integral_of_le hpos]

/-! ### The integrand on the hexagon -/

def fA (α : ℝ) (β : ℂ) (η : ℝ) (u : ℂ) : ℝ :=
  if η ^ 2 ≤ Qf α β u then Qf α β (field α β u) else 0

def fB (η : ℝ) (u : ℂ) : ℝ := if η ≤ ‖u‖ then ‖gradH u‖ ^ 2 else 0

theorem fEta_eq (α : ℝ) (β : ℂ) (η : ℝ) : fEta α β η = fun u => fA α β η u - fB η u := rfl

theorem continuous_Qf (α : ℝ) (β : ℂ) : Continuous (Qf α β) := by
  unfold Qf
  exact (continuous_const.mul (continuous_norm.pow 2)).add
    (Complex.continuous_re.comp (continuous_const.mul (continuous_id.pow 2)))

theorem Qf_abs_le (h : Adm α β) (v : ℂ) : |Qf α β v| ≤ 2 * ‖v‖ ^ 2 := by
  have h1 : |(β * v ^ 2).re| ≤ ‖β‖ * ‖v‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])
  have := h.small; have := h.alpha_small; have := h.nonneg
  have h2 : ‖β‖ * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  unfold Qf
  rw [abs_le] at h1 ⊢; constructor <;> nlinarith [sq_nonneg ‖v‖]

theorem measurable_fA (α : ℝ) (β : ℂ) (η : ℝ) : Measurable (fA α β η) := by
  have hQ := (continuous_Qf α β).measurable
  exact Measurable.ite (measurableSet_le measurable_const hQ) (hQ.comp (measurable_field α β))
    measurable_const

theorem measurable_fB (η : ℝ) : Measurable (fB η) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm)
    (measurable_gradH.norm.pow_const 2) measurable_const

theorem volume_hex_ne_top : volume referenceHexagon ≠ ⊤ :=
  referenceHexagon_compact.measure_lt_top.ne

theorem integrableOn_fA (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fA α β η) referenceHexagon := by
  obtain ⟨C, hC0, hC⟩ := exists_field_bound
  refine Measure.integrableOn_of_bounded (M := 2 * (2 * C / η) ^ 2) volume_hex_ne_top
    (measurable_fA α β η).aestronglyMeasurable ?_
  rw [ae_restrict_iff' referenceHexagon_closed.measurableSet]
  refine Eventually.of_forall fun u hu => ?_
  unfold fA
  split_ifs with hq
  · have hq' : η ^ 2 ≤ ‖u‖ ^ 2 * qf α β u := by rwa [Qf_eq] at hq
    have h65 := (h.qf_bounds u).2
    have hn : η / 2 ≤ ‖u‖ := by
      by_contra hc
      have : ‖u‖ ^ 2 < (η / 2) ^ 2 := pow_lt_pow_left₀ (not_le.mp hc) (norm_nonneg _) two_ne_zero
      nlinarith [sq_nonneg ‖u‖]
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
    have hf := hC α β h u hu hu0
    have hf' : ‖field α β u‖ ≤ 2 * C / η := hf.trans (by
      rw [div_le_div_iff₀ (norm_pos_iff.mpr hu0) hη]; nlinarith)
    rw [Real.norm_eq_abs]
    refine (Qf_abs_le h _).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hf' 2
    linarith
  · rw [norm_zero]; positivity

theorem integrableOn_fB {η : ℝ} (hη : 0 < η) : IntegrableOn (fB η) referenceHexagon := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  refine Measure.integrableOn_of_bounded (M := (C / η) ^ 2) volume_hex_ne_top
    (measurable_fB η).aestronglyMeasurable ?_
  rw [ae_restrict_iff' referenceHexagon_closed.measurableSet]
  refine Eventually.of_forall fun u hu => ?_
  unfold fB
  split_ifs with hq
  · have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq; linarith
    have hg : ‖gradH u‖ ≤ C / η := (hC u hu hu0).trans
      (div_le_div_of_nonneg_left hC0 hη hq)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hg 2
  · rw [norm_zero]; positivity

theorem measurable_fEta (α : ℝ) (β : ℂ) (η : ℝ) : Measurable (fEta α β η) :=
  (measurable_fA α β η).sub (measurable_fB η)

theorem integrableOn_fEta (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fEta α β η) referenceHexagon :=
  (integrableOn_fA h hη).sub (integrableOn_fB hη)

theorem diff_eq (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    planarEnergy α β η - hexEnergyAt η = (∫ u in referenceHexagon, fEta α β η u) / (2 * π) := by
  have hmeas := referenceHexagon_closed.measurableSet
  have e1 : (∫ u in referenceHexagon \ {u | Qf α β u < η ^ 2}, Qf α β (field α β u)) =
      ∫ u in referenceHexagon, fA α β η u := by
    have hs : referenceHexagon \ {u | Qf α β u < η ^ 2} =
        referenceHexagon ∩ {u | η ^ 2 ≤ Qf α β u} := by
      ext u; simp [not_lt]
    have hf : fA α β η = {u | η ^ 2 ≤ Qf α β u}.indicator (fun u => Qf α β (field α β u)) := by
      funext u; simp only [fA, Set.indicator_apply, Set.mem_setOf_eq]
    rw [hs, hf, setIntegral_indicator (measurableSet_le measurable_const
      (continuous_Qf α β).measurable)]
  have e2 : (∫ z in referenceHexagon \ ball (0 : ℂ) η, ‖fderiv ℝ thetaPotential z‖ ^ 2) =
      ∫ u in referenceHexagon, fB η u := by
    have hs : referenceHexagon \ ball (0 : ℂ) η = referenceHexagon ∩ {u | η ≤ ‖u‖} := by
      ext u; simp [not_lt]
    have hf : fB η = {u : ℂ | η ≤ ‖u‖}.indicator (fun u => ‖gradH u‖ ^ 2) := by
      funext u; simp only [fB, Set.indicator_apply, Set.mem_setOf_eq]
    have hms : MeasurableSet {u : ℂ | η ≤ ‖u‖} := measurableSet_le measurable_const measurable_norm
    rw [hs, hf, setIntegral_indicator hms]
    apply setIntegral_congr_fun (hmeas.inter hms)
    intro u hu
    have hu0 : u ≠ 0 := fun h0 => by
      have := hu.2; simp only [Set.mem_setOf_eq, h0, norm_zero] at this; linarith
    simp only
    rw [norm_fderiv_thetaPotential hu0 (norm_lt_spacing_of_mem_hex hu.1)]
  unfold planarEnergy hexEnergyAt
  rw [e1, e2, fEta_eq, integral_sub (integrableOn_fA h hη) (integrableOn_fB hη)]
  ring

/-! ### Summing the six rays -/

/-- `Λ(θ) = Σ_k (1/q(θ + kπ/3) − 1)`. -/
def Lam (α : ℝ) (β : ℂ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, (1 / qB α (Bray β (θ + k * (π / 3))) - 1)

/-- The finite part `S(θ)`. -/
def Sfun (α : ℝ) (β : ℂ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, (d0 α (Bray β (θ + k * (π / 3))) (sray (θ + k * (π / 3))) +
    outerRay α β (θ + k * (π / 3)) (sectorLength inradius θ))

def Efun (α : ℝ) (β : ℂ) (η θ : ℝ) : ℝ := ∑ k ∈ Finset.range 6, eRay α β η (θ + k * (π / 3))

theorem sector_L {θ : ℝ} (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    rOut ≤ sectorLength inradius θ ∧ sectorLength inradius θ < spacing := by
  have hL := sectorLength_spec ht
  exact ⟨rOut_lt_inradius.le.trans hL.1, hL.2.trans_lt clip_below_spacing⟩

theorem ray_sum (h : Adm α β) {η : ℝ} (hη : 0 < η) (hηr : η ≤ rIn / 2) {θ : ℝ}
    (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    (∑ k ∈ Finset.range 6, ∫ r in (0 : ℝ)..sectorLength inradius θ,
      r * fEta α β η (tau ^ k * polarPoint r θ)) =
      Lam α β θ * (Real.log rIn - Real.log η) + Sfun α β θ + Efun α β η θ := by
  obtain ⟨hL, hLs⟩ := sector_L ht
  simp_rw [← polarPoint_rotate]
  refine (Finset.sum_congr rfl fun (k : ℕ) _ =>
    (ray_identity h hη hηr (θ + (k : ℝ) * (π / 3)) hL hLs).2).trans ?_
  unfold Lam Sfun Efun
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  ring

theorem continuous_invq (h : Adm α β) : Continuous fun t => 1 / qB α (Bray β t) - 1 := by
  have e : (fun t => 1 / qB α (Bray β t) - 1) = fun t => 1 / qf α β (direction t) - 1 := by
    funext t; rw [qf_dir]
  rw [e]
  exact (continuous_const.div (continuous_qf_dir α β) (fun t => (h.qf_pos _).ne')).sub
    continuous_const

theorem continuous_Lam (h : Adm α β) : Continuous (Lam α β) := by
  unfold Lam
  exact continuous_finsetSum _ fun k _ => (continuous_invq h).comp (continuous_add_const _)

theorem direction_periodic (t : ℝ) : direction (t + 2 * π) = direction t := by
  have := polarPoint_periodic 1 t
  simpa [polarPoint_eq] using this

theorem integral_Lam (h : Adm α β) : ∫ θ in (-(π / 6))..(π / 6), Lam α β θ = 0 := by
  set E : ℝ → ℝ := fun t => etaf α β (direction t) with hE
  have hd : ∀ t, HasDerivAt E (1 / qB α (Bray β t) - 1) t := fun t => by
    have := hasDerivAt_eta h t; rwa [qf_dir] at this
  have hk : ∀ k : ℕ, (∫ θ in (-(π / 6))..(π / 6), (1 / qB α (Bray β (θ + k * (π / 3))) - 1)) =
      E (-(π / 6) + ((k + 1 : ℕ) : ℝ) * (π / 3)) - E (-(π / 6) + (k : ℝ) * (π / 3)) := by
    intro k
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => E (θ + k * (π / 3)))
      (fun x _ => (hd _).comp_add_const x _)
      (((continuous_invq h).comp (continuous_add_const _)).intervalIntegrable _ _)]
    congr 2
    push_cast; ring
  unfold Lam
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℕ) θ => 1 / qB α (Bray β (θ + k * (π / 3))) - 1)
      (fun k _ => ((continuous_invq h).comp (continuous_add_const _)).intervalIntegrable _ _),
    Finset.sum_congr rfl (fun k _ => hk k),
    Finset.sum_range_sub (fun k : ℕ => E (-(π / 6) + (k : ℝ) * (π / 3)))]
  simp only [hE]
  rw [show -(π / 6) + ((6 : ℕ) : ℝ) * (π / 3) = -(π / 6) + 2 * π by push_cast; ring,
    direction_periodic]
  simp

/-! ### The bound on `S` -/

theorem Phi_congr {s s' : ℝ → ℂ} (h : ∀ r ∈ Icc 0 rOut, s r = s' r) : Phi s = Phi s' := by
  have h1 : (∫ r in (0 : ℝ)..rOut, Xray s r) = ∫ r in (0 : ℝ)..rOut, Xray s' r := by
    apply intervalIntegral.integral_congr
    intro r hr; rw [uIcc_of_le rOut_pos.le] at hr
    simp only [Xray, aS, bS, h r hr]
  have h2 : (∫ r in (0 : ℝ)..rOut, Yray s r) = ∫ r in (0 : ℝ)..rOut, Yray s' r := by
    apply intervalIntegral.integral_congr
    intro r hr; rw [uIcc_of_le rOut_pos.le] at hr
    simp only [Yray, aS, bS, h r hr]
  simp only [Phi, PhiR, PhiI, h1, h2]

theorem sray_rotate (θ : ℝ) (k : ℕ) : ∀ r ∈ Icc 0 rOut, sray (θ + k * (π / 3)) r = sray θ r :=
  fun r hr => polarSlope_rotate_pow (by
    rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt (rOut_lt_inradius.trans inradius_lt_spacing)) θ k

theorem sum_re_BPhi (β : ℂ) (θ : ℝ) (Φ : ℂ) :
    ∑ k ∈ Finset.range 6, ((Bray β (θ + k * (π / 3))) * Φ).re = 0 := by
  rw [← Complex.re_sum]
  have : ∑ k ∈ Finset.range 6, Bray β (θ + k * (π / 3)) * Φ =
      (β * direction θ ^ 2 * Φ) * ∑ k ∈ Finset.range 6, (tau ^ 2) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Bray, direction_rotate]; ring
  rw [this, sum_tau_sq, mul_zero, Complex.zero_re]

theorem outer_sum {θ : ℝ} (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    ∑ k ∈ Finset.range 6, outerRay α β (θ + k * (π / 3)) (sectorLength inradius θ) =
      ∫ r in rOut..sectorLength inradius θ, 6 * α * (r * ‖gradH (polarPoint r θ)‖ ^ 2) := by
  obtain ⟨hL, hLs⟩ := sector_L ht
  unfold outerRay
  rw [← intervalIntegral.integral_finsetSum (fun k _ =>
    (continuousOn_outer α β _ hLs).intervalIntegrable_of_Icc hL)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hL] at hr
  have hr0 : 0 < r := rOut_pos.trans_le hr.1
  have hn : ‖polarPoint r θ‖ < spacing := by
    rw [polarPoint_norm, abs_of_pos hr0]; exact hr.2.trans_lt hLs
  set g := gradH (polarPoint r θ)
  have hk : ∀ k : ℕ, r * outerF α β (polarPoint r (θ + k * (π / 3))) =
      r * α * ‖g‖ ^ 2 + r * ((β * g ^ 2) * (tau ^ 2) ^ k).re := by
    intro k
    rw [polarPoint_rotate, outerF, gradH_rotate_pow hn, norm_mul, norm_pow, norm_tau, one_pow,
      one_mul, show β * (tau ^ k * g) ^ 2 = β * g ^ 2 * (tau ^ 2) ^ k by ring]
    ring
  simp only
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib]
  have h0 : ∑ k ∈ Finset.range 6, r * ((β * g ^ 2) * (tau ^ 2) ^ k).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, sum_tau_sq]; simp
  rw [h0]
  simp
  ring

theorem exists_S_bound : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ α β, Adm α β → ∀ θ ∈ Icc (-(π / 6)) (π / 6),
    |Sfun α β θ| ≤ Cs * ‖β‖ ^ 2 := by
  obtain ⟨K, hK, hab, hc⟩ := exists_ray_K
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradH_bound
  set G := Cg / rOut with hG
  refine ⟨6 * (5 + 40 * K ^ 2) + 6 * clipRadius * G ^ 2 * clipRadius, ?_, fun α β h θ ht => ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc (-(π / 6)) (π / 6) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have : 0 ≤ clipRadius := rOut_pos.le.trans ((sector_L h0).1.trans (sectorLength_spec h0).2)
    positivity
  obtain ⟨hL, hLs⟩ := sector_L ht
  have hLc : sectorLength inradius θ ≤ clipRadius := (sectorLength_spec ht).2
  have hc0 : 0 ≤ clipRadius := rOut_pos.le.trans (hL.trans hLc)
  -- linear part
  have hd : ∀ k : ℕ, |d0 α (Bray β (θ + k * (π / 3))) (sray (θ + k * (π / 3))) -
      (Bray β (θ + k * (π / 3)) * Phi (sray θ)).re| ≤ (5 + 40 * K ^ 2) * ‖β‖ ^ 2 := by
    intro k
    have := d0_linear (h.ray (θ + k * (π / 3))) hK (sray_continuousOn (θ + k * (π / 3)))
      (fun r hr => (hab (θ + k * (π / 3)) r hr).1) (fun r hr => (hab (θ + k * (π / 3)) r hr).2) hc
    rwa [Phi_congr (sray_rotate θ k), norm_Bray] at this
  have hD : |∑ k ∈ Finset.range 6, d0 α (Bray β (θ + k * (π / 3))) (sray (θ + k * (π / 3)))| ≤
      6 * (5 + 40 * K ^ 2) * ‖β‖ ^ 2 := by
    have e : ∑ k ∈ Finset.range 6, d0 α (Bray β (θ + k * (π / 3))) (sray (θ + k * (π / 3))) =
        ∑ k ∈ Finset.range 6, (d0 α (Bray β (θ + k * (π / 3))) (sray (θ + k * (π / 3))) -
          (Bray β (θ + k * (π / 3)) * Phi (sray θ)).re) := by
      rw [Finset.sum_sub_distrib, sum_re_BPhi, sub_zero]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hd k).trans ?_
    simp; ring_nf; rfl
  -- outer part
  have hO : |∑ k ∈ Finset.range 6, outerRay α β (θ + k * (π / 3)) (sectorLength inradius θ)| ≤
      6 * clipRadius * G ^ 2 * clipRadius * ‖β‖ ^ 2 := by
    rw [outer_sum ht, ← Real.norm_eq_abs]
    have hb : ∀ r ∈ Ι rOut (sectorLength inradius θ),
        ‖6 * α * (r * ‖gradH (polarPoint r θ)‖ ^ 2)‖ ≤ 6 * ‖β‖ ^ 2 * (clipRadius * G ^ 2) := by
      intro r hr
      rw [uIoc_of_le hL] at hr
      have hr0 : 0 < r := rOut_pos.trans hr.1
      have hn : ‖polarPoint r θ‖ = r := by rw [polarPoint_norm, abs_of_pos hr0]
      have hmem : polarPoint r θ ∈ referenceHexagon :=
        (referenceHexagon_on_sector hr0.le ht).mpr hr.2
      have h0 : polarPoint r θ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
      have hg : ‖gradH (polarPoint r θ)‖ ≤ G := (hCg _ hmem h0).trans (by
        rw [hn, hG]; exact div_le_div_of_nonneg_left hCg0 rOut_pos hr.1.le)
      have hg2 : ‖gradH (polarPoint r θ)‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
      have hα := h.alpha_le; have hα0 := h.nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrc : r ≤ clipRadius := hr.2.trans hLc
      have : r * ‖gradH (polarPoint r θ)‖ ^ 2 ≤ clipRadius * G ^ 2 :=
        mul_le_mul hrc hg2 (sq_nonneg _) hc0
      have : 6 * α ≤ 6 * ‖β‖ ^ 2 := by nlinarith [sq_nonneg ‖β‖]
      exact mul_le_mul this (by assumption) (by positivity) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [abs_of_nonneg (by linarith)]
    have : sectorLength inradius θ - rOut ≤ clipRadius := by linarith [rOut_pos]
    calc 6 * ‖β‖ ^ 2 * (clipRadius * G ^ 2) * (sectorLength inradius θ - rOut)
        ≤ 6 * ‖β‖ ^ 2 * (clipRadius * G ^ 2) * clipRadius :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  unfold Sfun
  rw [Finset.sum_add_distrib]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 6 * (5 + 40 * K ^ 2) * ‖β‖ ^ 2 + 6 * clipRadius * G ^ 2 * clipRadius * ‖β‖ ^ 2 :=
        add_le_add hD hO
    _ = _ := by ring

end Paper3.SqrtUpper.C
