/-
Green's identity on the reference sector, for `C¹` test functions (used for the whole hexagon in
`SqrtUpper.H.Green`).

For `ψ` of class `C¹` on an open set containing the reference hexagon,
`∫_{sector} ⟨∇H, ∇ψ⟩ = (π/3) ψ(0) − 2π ∫_{sector} ψ`,
where the sector is `|θ| ≤ π/6, 0 < r ≤ L(θ)` in polar coordinates and `∇H = gradH`.
The proof runs in Chandler's parameter rectangle `(u,s) ↦ polarPoint (s L(u)) (width u)`:
the regular part of `H` pairs with `ψ` through the harmonic conjugate (`rectangle_green` with a
`C¹` first argument, `top_flux`, `side_flux`, `bottom_flux`), the radial part `(πr² − 1)/r`
by one integration by parts in `s`; the two boundary terms on the outer edge cancel (Neumann).
-/
import SqrtUpper.H.Core

noncomputable section
namespace Paper3.SqrtUpper.H
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity SphericalLogEnergy.Sector.ReferenceGreen
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate

/-! ### Rectangle Green identity with a `C¹` first argument -/

theorem partial_continuousAt {F : ParameterRectangle → ℝ} {p : ParameterRectangle}
    (h : ContDiffAt ℝ 1 F p) (v : ParameterRectangle) : ContinuousAt (partialAlong F v) p :=
  ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt

theorem rectangle_green_C1 (D G : ParameterRectangle → ℝ)
    (hD : ∀ p ∈ rectangle, ContDiffAt ℝ 1 D p) (hG : ∀ p ∈ rectangle, ContDiffAt ℝ ⊤ G p) :
    rectangleIntegral (fun p => ds D p * du G p - du D p * ds G p) =
      (∫ u in (-1 : ℝ)..1, D (u, 1) * du G (u, 1) - D (u, 0) * du G (u, 0)) -
      ∫ s in (0 : ℝ)..1, D (1, s) * ds G (1, s) - D (-1, s) * ds G (-1, s) := by
  let U := fun p : ParameterRectangle => D p * du G p
  let S := fun p : ParameterRectangle => D p * ds G p
  have hU (p) (hp : p ∈ rectangle) : ContDiffAt ℝ 1 U p :=
    (hD p hp).mul ((partial_smooth (hG p hp) _).of_le le_top)
  have hS (p) (hp : p ∈ rectangle) : ContDiffAt ℝ 1 S p :=
    (hD p hp).mul ((partial_smooth (hG p hp) _).of_le le_top)
  have cU : ContinuousOn (ds U) rectangle := fun p hp =>
    (partial_continuousAt (hU p hp) _).continuousWithinAt
  have cS : ContinuousOn (du S) rectangle := fun p hp =>
    (partial_continuousAt (hS p hp) _).continuousWithinAt
  have eq (p : ParameterRectangle) (hp : p ∈ rectangle) :
      ds D p * du G p - du D p * ds G p = ds U p - du S p := by
    have dm := (hD p hp).differentiableAt one_ne_zero
    have gu := (partial_smooth (hG p hp) (1, 0)).differentiableAt (by simp)
    have gs := (partial_smooth (hG p hp) (0, 1)).differentiableAt (by simp)
    have h₁ := DFunLike.congr_fun (dm.hasFDerivAt.mul gu.hasFDerivAt).fderiv (0, 1)
    have h₂ := DFunLike.congr_fun (dm.hasFDerivAt.mul gs.hasFDerivAt).fderiv (1, 0)
    change ds U p = _ at h₁
    change du S p = _ at h₂
    rw [h₁, h₂]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change _ = D p * ds (du G) p + du G p * ds D p - (D p * du (ds G) p + ds G p * du D p)
    rw [mixed_partial (hG p hp)]; ring
  rw [rect_congr eq, rect_sub cU cS, rect_fubini cS]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => U (u, s))
    · intro s hs
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      exact along_s ((hU (u, s) ⟨hu, hs⟩).differentiableAt one_ne_zero)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact cU.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hu, hs⟩)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => S (u, s))
    · intro u hu
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      exact along_u ((hS (u, s) ⟨hu, hs⟩).differentiableAt one_ne_zero)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact cS.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, hs⟩)

/-- Pairing of a `C¹` function with the harmonic conjugate of the regular part: only the outer
edge contributes (the analogue of Chandler's `physical_green`). -/
theorem physical_green_C1 (D : ParameterRectangle → ℝ) (h : ∀ p ∈ rectangle, ContDiffAt ℝ 1 D p) :
    rectangleIntegral (fun p => ds D p * du conjugateAt p - du D p * ds conjugateAt p) =
      ∫ u in (-1 : ℝ)..1, D (u, 1) * (width * (1 - π * (lengthAt u) ^ 2)) := by
  rw [rectangle_green_C1 D conjugateAt h (fun _ hp => conjugate_smooth hp)]
  have st : (∫ s in (0 : ℝ)..1, D (1, s) * ds conjugateAt (1, s) -
      D (-1, s) * ds conjugateAt (-1, s)) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    intro s hs
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    dsimp only
    rw [(side_flux (Or.inl rfl) hs).1, (side_flux (Or.inr rfl) hs).1]; ring
  rw [st, sub_zero]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  dsimp only
  rw [top_flux hu, bottom_flux hu, mul_zero, sub_zero]

theorem rect_add {F G : ParameterRectangle → ℝ} (hF : ContinuousOn F rectangle)
    (hG : ContinuousOn G rectangle) :
    rectangleIntegral (fun p => F p + G p) = rectangleIntegral F + rectangleIntegral G := by
  have hc : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  rw [rect_value (F := fun p => F p + G p) (hF.add hG), rect_value hF, rect_value hG,
    integral_add (hF.integrableOn_compact hc) (hG.integrableOn_compact hc)]

/-! ### The sector chart -/

/-- Chandler's parametrisation of the reference sector. -/
def sectorPoint (p : ParameterRectangle) : ℂ := polarPoint (radiusAt p) (angleAt p.1)

theorem radius_bounds {p : ParameterRectangle} (hp : p ∈ rectangle) :
    0 ≤ radiusAt p ∧ radiusAt p ≤ lengthAt p.1 := by
  have hl := (bounds hp).2.2.1
  exact ⟨mul_nonneg hp.2.1 hl.le, mul_le_of_le_one_left hl.le hp.2.2⟩

theorem sectorPoint_mem_hex {p : ParameterRectangle} (hp : p ∈ rectangle) :
    sectorPoint p ∈ referenceHexagon :=
  (referenceHexagon_on_sector (radius_bounds hp).1 (bounds hp).1).mpr (radius_bounds hp).2

theorem sectorPoint_smooth {p : ParameterRectangle} (hp : p ∈ rectangle) :
    ContDiffAt ℝ ⊤ sectorPoint p :=
  polar_point_smooth.contDiffAt.comp (g := fun q : ℝ × ℝ => polarPoint q.1 q.2) p (coords_smooth hp)

theorem sector_to_rect (g : ℂ → ℝ) :
    (∫ θ in (-(π / 6))..(π / 6), ∫ r in (0 : ℝ)..sectorLength inradius θ, r * g (polarPoint r θ)) =
      rectangleIntegral (fun p => width * lengthAt p.1 * radiusAt p * g (sectorPoint p)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1)
    (fun θ => ∫ r in (0 : ℝ)..sectorLength inradius θ, r * g (polarPoint r θ)) width
  rw [mul_neg_one, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
  change _ = ∫ u in (-1 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    width * lengthAt u * radiusAt (u, s) * g (sectorPoint (u, s))
  rw [show -(π / 6) = -width from rfl, show π / 6 = width from rfl, ← h]
  apply intervalIntegral.integral_congr
  intro u _
  refine (radial_scale (fun r => r * g (polarPoint r (angleAt u))) u).trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  simp only [sectorPoint]; ring

/-! ### The pointwise identity -/

theorem clm_complex_mul (ℓ : ℂ →L[ℝ] ℝ) (a b : ℝ) (w : ℂ) :
    ℓ (((a : ℂ) + (b : ℂ) * Complex.I) * w) = a * ℓ w + b * ℓ (Complex.I * w) := by
  have : ((a : ℂ) + (b : ℂ) * Complex.I) * w = a • w + b • (Complex.I * w) := by
    simp only [Complex.real_smul]; ring
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem gradH_polar_vec {r θ : ℝ} (hr : 0 < r) :
    gradH (polarPoint r θ) = (((qSlope r + (polarSlope r θ).re : ℝ) : ℂ) +
      ((-(polarSlope r θ).im : ℝ) : ℂ) * Complex.I) * direction θ := by
  have h := congrArg conj (gradH_polar (θ := θ) hr)
  rw [map_mul, Complex.conj_conj, map_add, Complex.conj_ofReal] at h
  have hc := conj_direction_mul θ
  have hs : conj (polarSlope r θ) = ((polarSlope r θ).re : ℂ) +
      ((-(polarSlope r θ).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  calc gradH (polarPoint r θ) = gradH (polarPoint r θ) * conj (direction θ) * direction θ := by
        rw [mul_assoc, hc, mul_one]
    _ = _ := by rw [h, hs]; push_cast; ring

theorem polar_hasDerivAt_s (p : ParameterRectangle) :
    HasDerivAt (fun t => sectorPoint (p.1, t))
      ((((lengthAt p.1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * direction (angleAt p.1)) p.2 := by
  apply (polarPoint_derivative (radius_s p) (hasDerivAt_const p.2 (angleAt p.1))).congr_deriv
  push_cast; ring

theorem polar_hasDerivAt_u {p : ParameterRectangle} (hp : p ∈ rectangle) :
    HasDerivAt (fun v => sectorPoint (v, p.2))
      ((((width * radiusAt p * tan (angleAt p.1) : ℝ) : ℂ) + ((radiusAt p * width : ℝ) : ℂ) *
        Complex.I) * direction (angleAt p.1)) p.1 := by
  apply (polarPoint_derivative (radius_u hp) (angle_deriv p.1)).congr_deriv
  push_cast; ring

section TestFunction

variable {U : Set ℂ} (hU : IsOpen U) (hsub : referenceHexagon ⊆ U) {ψ : ℂ → ℝ}
  (hψ : ContDiffOn ℝ 1 ψ U)
include hU hsub hψ

theorem psi_contDiffAt {z : ℂ} (hz : z ∈ referenceHexagon) : ContDiffAt ℝ 1 ψ z :=
  hψ.contDiffAt (hU.mem_nhds (hsub hz))

theorem D_contDiffAt {p : ParameterRectangle} (hp : p ∈ rectangle) :
    ContDiffAt ℝ 1 (fun q => ψ (sectorPoint q)) p :=
  (psi_contDiffAt hU hsub hψ (sectorPoint_mem_hex hp)).comp p ((sectorPoint_smooth hp).of_le le_top)

theorem D_partials {p : ParameterRectangle} (hp : p ∈ rectangle) :
    ds (fun q => ψ (sectorPoint q)) p =
        lengthAt p.1 * fderiv ℝ ψ (sectorPoint p) (direction (angleAt p.1)) ∧
      du (fun q => ψ (sectorPoint q)) p =
        width * radiusAt p * tan (angleAt p.1) * fderiv ℝ ψ (sectorPoint p) (direction (angleAt p.1)) +
        radiusAt p * width * fderiv ℝ ψ (sectorPoint p) (Complex.I * direction (angleAt p.1)) := by
  have hd := ((psi_contDiffAt hU hsub hψ (sectorPoint_mem_hex hp)).differentiableAt one_ne_zero).hasFDerivAt
  have dD := (D_contDiffAt hU hsub hψ hp).differentiableAt one_ne_zero
  constructor
  · have h1 := hd.comp_hasDerivAt p.2 (polar_hasDerivAt_s p)
    rw [clm_complex_mul, zero_mul, add_zero] at h1
    exact (along_s dD).unique h1
  · have h1 := hd.comp_hasDerivAt p.1 (polar_hasDerivAt_u hp)
    rw [clm_complex_mul] at h1
    exact (along_u dD).unique h1

theorem sector_pointwise {p : ParameterRectangle} (hp : p ∈ rectangle) (hs : 0 < p.2) :
    width * lengthAt p.1 * radiusAt p * fderiv ℝ ψ (sectorPoint p) (gradH (sectorPoint p)) =
      (ds (fun q => ψ (sectorPoint q)) p * du conjugateAt p -
        du (fun q => ψ (sectorPoint q)) p * ds conjugateAt p) +
      width * (π * radiusAt p ^ 2 - 1) * ds (fun q => ψ (sectorPoint q)) p := by
  have hl := (bounds hp).2.2.1
  have hr : 0 < radiusAt p := mul_pos hs hl
  obtain ⟨h1, h2⟩ := D_partials hU hsub hψ hp
  obtain ⟨c1, c2⟩ := conjugate_partials hp
  rw [h1, h2, c1, c2]
  simp only [sectorPoint]
  rw [gradH_polar_vec hr, clm_complex_mul]
  simp only [slopeAt, qSlope]
  field_simp
  ring

end TestFunction

/-- **Green's identity on the reference sector** for a `C¹` test function. -/
theorem sector_weak_green {U : Set ℂ} (hU : IsOpen U) (hsub : referenceHexagon ⊆ U) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ U) :
    (∫ θ in (-(π / 6))..(π / 6), ∫ r in (0 : ℝ)..sectorLength inradius θ,
        r * fderiv ℝ ψ (polarPoint r θ) (gradH (polarPoint r θ))) =
      π / 3 * ψ 0 - 2 * π * ∫ θ in (-(π / 6))..(π / 6),
        ∫ r in (0 : ℝ)..sectorLength inradius θ, r * ψ (polarPoint r θ) := by
  rw [sector_to_rect (fun z => fderiv ℝ ψ z (gradH z)), sector_to_rect ψ]
  set D : ParameterRectangle → ℝ := fun q => ψ (sectorPoint q) with hDdef
  have hD : ∀ p ∈ rectangle, ContDiffAt ℝ 1 D p := fun p hp => D_contDiffAt hU hsub hψ hp
  have cD : ContinuousOn D rectangle := fun p hp => (hD p hp).continuousAt.continuousWithinAt
  have cdsD : ContinuousOn (ds D) rectangle := fun p hp =>
    (partial_continuousAt (hD p hp) _).continuousWithinAt
  have cduD : ContinuousOn (du D) rectangle := fun p hp =>
    (partial_continuousAt (hD p hp) _).continuousWithinAt
  have cconj (v : ParameterRectangle) : ContinuousOn (partialAlong conjugateAt v) rectangle :=
    fun p hp => (partial_smooth (conjugate_smooth hp) v).continuousAt.continuousWithinAt
  have cL : ContinuousOn (fun p : ParameterRectangle => lengthAt p.1) rectangle := fun p hp =>
    ((length_cont hp.1).comp continuous_fst.continuousAt).continuousWithinAt
  have cR : ContinuousOn radiusAt rectangle := fun p hp =>
    (radius_smooth hp).continuousAt.continuousWithinAt
  set A : ParameterRectangle → ℝ := fun p => ds D p * du conjugateAt p - du D p * ds conjugateAt p
  set B : ParameterRectangle → ℝ := fun p => width * (π * radiusAt p ^ 2 - 1) * ds D p
  set K : ParameterRectangle → ℝ := fun p => width * lengthAt p.1 * radiusAt p * D p
  have cA : ContinuousOn A rectangle := (cdsD.mul (cconj _)).sub (cduD.mul (cconj _))
  have cB : ContinuousOn B rectangle :=
    (continuousOn_const.mul ((continuousOn_const.mul (cR.pow 2)).sub continuousOn_const)).mul cdsD
  have cK : ContinuousOn K rectangle := ((continuousOn_const.mul cL).mul cR).mul cD
  -- the integrand equals `A + B` away from the apex `s = 0`
  have hJ : rectangleIntegral (fun p => width * lengthAt p.1 * radiusAt p *
      fderiv ℝ ψ (sectorPoint p) (gradH (sectorPoint p))) = rectangleIntegral (fun p => A p + B p) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro s hs
    exact sector_pointwise hU hsub hψ ⟨hu, mem_Icc_of_Ioo hs⟩ hs.1
  -- the radial part, integrated by parts along each ray
  have hB : rectangleIntegral B = (∫ u in (-1 : ℝ)..1, width * (π * lengthAt u ^ 2 - 1) * D (u, 1)) +
      2 * width * ψ 0 - 2 * π * rectangleIntegral K := by
    have ray (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : (∫ s in (0 : ℝ)..1, B (u, s)) =
        width * (π * lengthAt u ^ 2 - 1) * D (u, 1) + width * ψ 0 -
          2 * π * ∫ s in (0 : ℝ)..1, K (u, s) := by
      have mem (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : (u, s) ∈ rectangle :=
        ⟨hu, by rwa [uIcc_of_le zero_le_one] at hs⟩
      have hv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t => D (u, t)) (ds D (u, s)) s :=
        along_s ((hD _ (mem s hs)).differentiableAt one_ne_zero)
      have hw (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt
          (fun t => width * (π * (t * lengthAt u) ^ 2 - 1)) (width * (π * (2 * s * lengthAt u ^ 2))) s := by
        apply (((((hasDerivAt_id s).mul_const (lengthAt u)).pow 2).const_mul π).sub_const 1
          |>.const_mul width).congr_deriv
        simp only [id_eq]; ring
      have iv : IntervalIntegrable (fun s => ds D (u, s)) volume 0 1 :=
        (cdsD.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => mem s (by rwa [uIcc_of_le zero_le_one]))).intervalIntegrable_of_Icc zero_le_one
      have iw : IntervalIntegrable (fun s => width * (π * (2 * s * lengthAt u ^ 2))) volume 0 1 :=
        (by fun_prop : Continuous (fun s : ℝ => width * (π * (2 * s * lengthAt u ^ 2)))).intervalIntegrable _ _
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hv iw iv
      have e1 : (∫ s in (0 : ℝ)..1, B (u, s)) =
          ∫ s in (0 : ℝ)..1, width * (π * (s * lengthAt u) ^ 2 - 1) * ds D (u, s) := rfl
      have e2 : (∫ s in (0 : ℝ)..1, width * (π * (2 * s * lengthAt u ^ 2)) * D (u, s)) =
          2 * π * ∫ s in (0 : ℝ)..1, K (u, s) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro s _
        simp only [K, radiusAt]; ring
      have e0 : D (u, 0) = ψ 0 := by
        simp only [hDdef, sectorPoint, radiusAt, zero_mul, polarPoint, Complex.ofReal_zero]
      rw [e1, h, e2, e0]
      simp only [one_mul, zero_mul]; ring
    have i1 : IntervalIntegrable (fun u => width * (π * lengthAt u ^ 2 - 1) * D (u, 1)) volume (-1) 1 :=
      intervalIntegrable_unit fun u hu => by
        have l := length_cont hu
        have d : ContinuousAt (fun v => D (v, 1)) u :=
          (hD _ (top_mem hu)).continuousAt.comp (f := fun v : ℝ => (v, (1 : ℝ)))
            (continuous_id.prodMk continuous_const).continuousAt
        exact (continuousAt_const.mul ((continuousAt_const.mul (l.pow 2)).sub continuousAt_const)).mul d
    have iK := (inner_integrable cK).const_mul (2 * π)
    calc rectangleIntegral B = ∫ u in (-1 : ℝ)..1, (width * (π * lengthAt u ^ 2 - 1) * D (u, 1) +
          width * ψ 0 - 2 * π * ∫ s in (0 : ℝ)..1, K (u, s)) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
          exact ray u hu
      _ = _ := by
          rw [intervalIntegral.integral_sub (i1.add intervalIntegrable_const) iK,
            intervalIntegral.integral_add i1 intervalIntegrable_const,
            intervalIntegral.integral_const_mul (2 * π), intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          rw [show rectangleIntegral K = ∫ u in (-1 : ℝ)..1, ∫ s in (0 : ℝ)..1, K (u, s) from rfl]
          ring
  have hA : rectangleIntegral A = ∫ u in (-1 : ℝ)..1, D (u, 1) * (width * (1 - π * (lengthAt u) ^ 2)) :=
    physical_green_C1 D hD
  have hcancel : (∫ u in (-1 : ℝ)..1, D (u, 1) * (width * (1 - π * (lengthAt u) ^ 2))) +
      (∫ u in (-1 : ℝ)..1, width * (π * lengthAt u ^ 2 - 1) * D (u, 1)) = 0 := by
    have c : ∀ u ∈ Icc (-1 : ℝ) 1, ContinuousAt (fun v => D (v, 1)) u := fun u hu =>
      (hD _ (top_mem hu)).continuousAt.comp (f := fun v : ℝ => (v, (1 : ℝ)))
        (continuous_id.prodMk continuous_const).continuousAt
    have j1 : IntervalIntegrable (fun u => D (u, 1) * (width * (1 - π * (lengthAt u) ^ 2))) volume (-1) 1 :=
      intervalIntegrable_unit fun u hu => (c u hu).mul (continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.mul ((length_cont hu).pow 2))))
    have j2 : IntervalIntegrable (fun u => width * (π * lengthAt u ^ 2 - 1) * D (u, 1)) volume (-1) 1 :=
      intervalIntegrable_unit fun u hu => (continuousAt_const.mul ((continuousAt_const.mul
        ((length_cont hu).pow 2)).sub continuousAt_const)).mul (c u hu)
    rw [← intervalIntegral.integral_add j1 j2]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    intro u _
    simp only; ring
  have hw : width = π / 6 := rfl
  rw [hJ, rect_add cA cB, hA, hB]
  change _ = π / 3 * ψ 0 - 2 * π * rectangleIntegral K
  linear_combination hcancel + 2 * ψ 0 * hw

end Paper3.SqrtUpper.H
