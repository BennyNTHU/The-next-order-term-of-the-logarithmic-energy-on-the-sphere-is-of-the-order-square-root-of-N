/-
Node H, part 3: the excised Dirichlet integral on one sector, and its value through Chandler's
exact reference identities (`reference_straight_action`, `regular_energy`,
`radial_first_moment`, `logarithmic_pole_flux`).

On the reference sector, `r |∇H|² = (1/r − 2πr + π²r³) + tailDensity`, where the first part is
explicit and `tailDensity` (the cross term and the Dirichlet density of the regular part) is
bounded near the pole. In Chandler's parameter rectangle the integral of `tailDensity` over a
whole ray is `2π·bulkFirst + bulkEnergy − 2·width·(topReg − coreShift)`.
-/
import SqrtUpper.H.HexPolar

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set

/-- Primitive of the explicit part `1/r − 2πr + π²r³`. -/
def explicitL (x : ℝ) : ℝ := log x - π * x ^ 2 + π ^ 2 * x ^ 4 / 4

/-- The bounded part of `r |∇H|²` on a ray. -/
def tailDensity (θ r : ℝ) : ℝ :=
  2 * (π * r ^ 2 - 1) * (polarSlope r θ).re +
    r * ((polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2)

theorem rayDensity_split {θ r : ℝ} (hr : r ≠ 0) :
    rayDensity θ r = (1 / r - 2 * π * r + π ^ 2 * r ^ 3) + tailDensity θ r := by
  unfold rayDensity tailDensity qSlope
  field_simp
  ring

theorem polarSlope_continuousAt (θ : ℝ) {r : ℝ} (hr : |r| < spacing) :
    ContinuousAt (fun t => polarSlope t θ) r :=
  (polar_slope_smooth (θ := θ) hr).continuousAt.comp (f := fun t : ℝ => (t, θ))
    (continuous_id.prodMk continuous_const).continuousAt

theorem tailDensity_continuousAt (θ : ℝ) {r : ℝ} (hr : |r| < spacing) :
    ContinuousAt (tailDensity θ) r := by
  have hs := polarSlope_continuousAt θ hr
  have h1 := Complex.continuous_re.continuousAt.comp hs
  have h2 := Complex.continuous_im.continuousAt.comp hs
  unfold tailDensity
  exact ((continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.pow 2)).sub
    continuousAt_const)).mul h1).add (continuousAt_id.mul ((h1.pow 2).add (h2.pow 2)))

theorem intervalIntegrable_of_small {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < spacing) (hb' : b < spacing) (hf : ∀ r, |r| < spacing → ContinuousAt f r) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro r hr
  refine (hf r ?_).continuousWithinAt
  have h1 : min a b ≤ r := hr.1
  have h2 : r ≤ max a b := hr.2
  rw [abs_lt]; constructor
  · have : 0 ≤ min a b := le_min ha hb
    have : 0 < spacing := by unfold spacing; positivity
    linarith
  · exact h2.trans_lt (max_lt ha' hb')

theorem explicit_integral {η L : ℝ} (hη : 0 < η) (hL : η ≤ L) :
    (∫ r in η..L, (1 / r - 2 * π * r + π ^ 2 * r ^ 3)) = explicitL L - explicitL η := by
  have hpos : ∀ r ∈ uIcc η L, 0 < r := fun r hr => by
    rw [uIcc_of_le hL] at hr; exact hη.trans_le hr.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    have h := hpos r hr
    apply (((hasDerivAt_log h.ne').sub ((hasDerivAt_pow 2 r).const_mul π)).add
      (((hasDerivAt_pow 4 r).const_mul (π ^ 2)).div_const 4)).congr_deriv
    field_simp; ring
  · apply ContinuousOn.intervalIntegrable
    intro r hr
    have h := (hpos r hr).ne'
    exact ((((continuousAt_const.div continuousAt_id h).sub (continuousAt_const.mul
      continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 3)))).continuousWithinAt

/-- The ray integral, split into the explicit part and two integrals of `tailDensity`. -/
theorem energyRay_split {η θ : ℝ} (hη : 0 < η) (hηr : η ≤ inradius)
    (ht : θ ∈ Icc (-(π / 6)) (π / 6)) :
    energyRay η θ = explicitL (sectorLength inradius θ) - explicitL η +
      ((∫ r in (0 : ℝ)..sectorLength inradius θ, tailDensity θ r) -
        ∫ r in (0 : ℝ)..η, tailDensity θ r) := by
  set L := sectorLength inradius θ
  have hL := sectorLength_spec ht
  have hηL : η ≤ L := hηr.trans hL.1
  have hLs : L < spacing := hL.2.trans_lt clip_below_spacing
  have hηs : η < spacing := hηL.trans_lt hLs
  have tc : ∀ r, |r| < spacing → ContinuousAt (tailDensity θ) r :=
    fun r hr => tailDensity_continuousAt θ hr
  have i0L := intervalIntegrable_of_small le_rfl (hη.le.trans hηL) (by unfold spacing; positivity)
    hLs tc
  have i0η := intervalIntegrable_of_small le_rfl hη.le (by unfold spacing; positivity) hηs tc
  have iηL := intervalIntegrable_of_small hη.le (hη.le.trans hηL) hηs hLs tc
  have hpos : ∀ r ∈ uIcc η L, 0 < r := fun r hr => by
    rw [uIcc_of_le hηL] at hr; exact hη.trans_le hr.1
  have iE : IntervalIntegrable (fun r => 1 / r - 2 * π * r + π ^ 2 * r ^ 3) volume η L := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    have h := (hpos r hr).ne'
    exact ((((continuousAt_const.div continuousAt_id h).sub (continuousAt_const.mul
      continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 3)))).continuousWithinAt
  rw [energyRay_sector hη hηr ht, intervalIntegral.integral_interval_sub_left i0L i0η,
    ← explicit_integral hη hηL, ← intervalIntegral.integral_add iE iηL]
  apply intervalIntegral.integral_congr
  intro r hr
  exact rayDensity_split (hpos r hr).ne'

theorem harmonicField_zero : harmonicField 0 = 0 := by
  simp [harmonicField, complexHarmonicTerm]

theorem reField_zero (θ : ℝ) : reField 0 θ = 0 := by
  simp [reField, polarPoint, harmonicField_zero]

/-- A full ray of the sector, in Chandler's parameter rectangle. -/
theorem tail_full_ray {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    width * (∫ r in (0 : ℝ)..lengthAt u, tailDensity (angleAt u) r) =
      2 * π * (∫ s in (0 : ℝ)..1, bulkFirst (u, s)) + (∫ s in (0 : ℝ)..1, bulkEnergy (u, s)) -
        2 * width * (topReg u - coreShift) := by
  have hp : (u, (1 : ℝ)) ∈ rectangle := ⟨hu, by constructor <;> norm_num⟩
  have b := bounds hp
  set L := lengthAt u
  set θ := angleAt u
  have hLs : L < spacing := b.2.2.2.1.trans_lt clip_below_spacing
  have hs0 : (0 : ℝ) < spacing := by unfold spacing; positivity
  have hc : ∀ r, |r| < spacing → ContinuousAt (fun t => polarSlope t θ) r :=
    fun r hr => polarSlope_continuousAt θ hr
  have cre : ∀ r, |r| < spacing → ContinuousAt (fun t => (polarSlope t θ).re) r :=
    fun r hr => Complex.continuous_re.continuousAt.comp (hc r hr)
  have cim : ∀ r, |r| < spacing → ContinuousAt (fun t => (polarSlope t θ).im) r :=
    fun r hr => Complex.continuous_im.continuousAt.comp (hc r hr)
  have iF := intervalIntegrable_of_small le_rfl b.2.2.1.le hs0 hLs
    (f := fun r => r ^ 2 * (polarSlope r θ).re) fun r hr => (continuousAt_id.pow 2).mul (cre r hr)
  have iR := intervalIntegrable_of_small le_rfl b.2.2.1.le hs0 hLs
    (f := fun r => (polarSlope r θ).re) cre
  have iE := intervalIntegrable_of_small le_rfl b.2.2.1.le hs0 hLs
    (f := fun r => r * ((polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2))
    fun r hr => continuousAt_id.mul (((cre r hr).pow 2).add ((cim r hr).pow 2))
  have split : (∫ r in (0 : ℝ)..L, tailDensity θ r) =
      2 * π * (∫ r in (0 : ℝ)..L, r ^ 2 * (polarSlope r θ).re) -
        2 * (∫ r in (0 : ℝ)..L, (polarSlope r θ).re) +
        ∫ r in (0 : ℝ)..L, r * ((polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iF.const_mul _) (iR.const_mul _),
      ← intervalIntegral.integral_add ((iF.const_mul _).sub (iR.const_mul _)) iE]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [tailDensity]; ring
  have ftc : (∫ r in (0 : ℝ)..L, (polarSlope r θ).re) = topReg u - coreShift := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => reField r θ)
      (fun r hr => by
        have hr' : |r| < spacing := by
          rw [uIcc_of_le b.2.2.1.le] at hr
          rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hLs
        simpa using polar_re_derivative (hasDerivAt_id r) (hasDerivAt_const r θ) hr') iR
    rw [h, reField_zero, sub_zero]
    simp only [topReg, regularAt, fieldAt, radiusAt, one_mul, reField]
    ring
  have sF : width * (∫ r in (0 : ℝ)..L, r ^ 2 * (polarSlope r θ).re) =
      ∫ s in (0 : ℝ)..1, bulkFirst (u, s) := by
    rw [radial_scale]
    apply intervalIntegral.integral_congr; intro s _
    simp only [bulkFirst, slopeAt]; ring
  have sE : width * (∫ r in (0 : ℝ)..L,
      r * ((polarSlope r θ).re ^ 2 + (polarSlope r θ).im ^ 2)) =
      ∫ s in (0 : ℝ)..1, bulkEnergy (u, s) := by
    rw [radial_scale]
    apply intervalIntegral.integral_congr; intro s _
    simp only [bulkEnergy, slopeAt]; ring
  rw [split, ← sF, ← sE, ftc]
  ring

end Paper3.SqrtUpper.H
