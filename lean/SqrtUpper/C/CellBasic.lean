/-
Node C, the cell: strain parameters of a chart, the cell field, and the conditions
`weak_div`, `pole_bound`, `sq_integrable` of a regular cell.

For a chart `c` with centre `p` and `L = DΨ(p)`, the Gram form is `‖L v‖² = Qf α β v`
(`normSq_L`) with `α = (a₁₁ + a₂₂)/2 − 1`, `β = (a₁₁ − a₂₂)/2 − i a₁₂`; `Adm α β` and
`‖β‖ ≤ 3s` for `s ≤ 1/40` (`adm_of`). The planar cell field is
`F z = A^{-1/2} field α β ((z − p)/√A)`, and the cell field is `E = pushField c F`.
-/
import SqrtUpper.C.Planar
import SqrtUpper.C.SphereArea
import SqrtUpper.C.Taylor

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace ComplexConjugate

variable {A : ℝ}

/-! ### Strain parameters -/

/-- `α = (‖L 1‖² + ‖L i‖²)/2 − 1`. -/
def alphaOf (c : CellChart A) : ℝ :=
  (‖fderiv ℝ c.Ψ c.p 1‖ ^ 2 + ‖fderiv ℝ c.Ψ c.p Complex.I‖ ^ 2) / 2 - 1

/-- `β = (‖L 1‖² − ‖L i‖²)/2 − i ⟪L 1, L i⟫`. -/
def betaOf (c : CellChart A) : ℂ :=
  ⟨(‖fderiv ℝ c.Ψ c.p 1‖ ^ 2 - ‖fderiv ℝ c.Ψ c.p Complex.I‖ ^ 2) / 2,
    -⟪fderiv ℝ c.Ψ c.p 1, fderiv ℝ c.Ψ c.p Complex.I⟫_ℝ⟩

theorem clm_apply_decomp (L : ℂ →L[ℝ] Space) (v : ℂ) : L v = v.re • L 1 + v.im • L Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

theorem normSq_complex (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The Gram form of `DΨ(p)`. -/
theorem normSq_L (c : CellChart A) (v : ℂ) :
    ‖fderiv ℝ c.Ψ c.p v‖ ^ 2 = Qf (alphaOf c) (betaOf c) v := by
  rw [clm_apply_decomp, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    Qf, normSq_complex]
  simp only [alphaOf, betaOf, Complex.mul_re, pow_two, Complex.mul_im]
  ring

theorem Qf_smul (α : ℝ) (β : ℂ) (t : ℝ) (v : ℂ) : Qf α β (t • v) = t ^ 2 * Qf α β v := by
  rw [Qf, Qf, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_pow, show β * ((t : ℂ) ^ 2 * v ^ 2) = ((t ^ 2 : ℝ) : ℂ) * (β * v ^ 2) by push_cast; ring,
    Complex.re_ofReal_mul]
  ring

theorem Qf_ge (h : Adm α β) (v : ℂ) : 9 / 10 * ‖v‖ ^ 2 ≤ Qf α β v := by
  have hq := (h.qf_bounds v).1
  rw [Qf_eq]; nlinarith [sq_nonneg ‖v‖]

/-- For `s ≤ 1/40` the parameters are admissible and `‖β‖ ≤ 3s`. -/
theorem adm_of (c : CellChart A) (hs : c.s ≤ 1 / 40) :
    Adm (alphaOf c) (betaOf c) ∧ ‖betaOf c‖ ≤ 3 * c.s := by
  have hpH : c.p ∈ hexAt A c.p := center_mem_hexAt c.p
  have hgd := gram_det c (c.hex_subset hpH)
  have hst : ∀ v, |Qf (alphaOf c) (betaOf c) v - ‖v‖ ^ 2| ≤ c.s * ‖v‖ ^ 2 := fun v => by
    rw [← normSq_L]; exact c.strain c.p hpH v
  set α := alphaOf c with hα
  set β := betaOf c with hβ
  have h1 := hst 1
  have h2 := hst Complex.I
  have h3 := hst (1 + Complex.I)
  have e1 : Qf α β 1 - ‖(1 : ℂ)‖ ^ 2 = α + β.re := by simp [Qf]; ring
  have e2 : Qf α β Complex.I - ‖Complex.I‖ ^ 2 = α - β.re := by
    simp [Qf, pow_two]; ring
  have hn3 : ‖(1 + Complex.I)‖ ^ 2 = 2 := by rw [normSq_complex]; simp; norm_num
  have e3 : Qf α β (1 + Complex.I) - ‖(1 + Complex.I)‖ ^ 2 = 2 * α - 2 * β.im := by
    rw [Qf, hn3]; simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
  rw [e1] at h1; rw [e2] at h2; rw [e3, hn3] at h3
  simp only [norm_one, one_pow, mul_one, Complex.norm_I] at h1 h2
  have hs0 := c.s_nonneg
  have hre : |β.re| ≤ c.s := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hal : |α| ≤ c.s := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have him : |β.im| ≤ 2 * c.s := by
    rw [abs_le] at h3 hal ⊢; constructor <;> linarith
  have hb3 : ‖β‖ ≤ 3 * c.s :=
    (Complex.norm_le_abs_re_add_abs_im β).trans (by linarith)
  have hdet : 2 * α + α ^ 2 = ‖β‖ ^ 2 := by
    rw [normSq_complex]
    simp only [hα, hβ, alphaOf, betaOf]
    linear_combination hgd
  refine ⟨⟨?_, hdet, by linarith⟩, hb3⟩
  have : -c.s ≤ α := (abs_le.mp hal).1
  nlinarith [sq_nonneg ‖β‖]

/-! ### The planar cell field -/

/-- `F z = A^{-1/2} field α β ((z − p)/√A)`. -/
def cellF (c : CellChart A) (z : ℂ) : ℂ :=
  ((√A)⁻¹ : ℝ) • field (alphaOf c) (betaOf c) ((z - c.p) / (√A : ℂ))

theorem sqrtA_ne (hA : 0 < A) : (√A : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hA).ne'

theorem cellF_affine (hA : 0 < A) (c : CellChart A) (u : ℂ) :
    cellF c (c.p + (√A : ℂ) * u) = ((√A)⁻¹ : ℝ) • field (alphaOf c) (betaOf c) u := by
  rw [cellF, add_sub_cancel_left, mul_div_cancel_left₀ _ (sqrtA_ne hA)]

theorem measurable_cellF (c : CellChart A) : Measurable (cellF c) := by
  have h : Measurable fun z : ℂ => field (alphaOf c) (betaOf c) ((z - c.p) / (√A : ℂ)) :=
    (measurable_field _ _).comp ((measurable_id.sub_const _).div_const _)
  exact h.const_smul ((√A)⁻¹ : ℝ)

theorem norm_div_sqrt (w : ℂ) : ‖w / (√A : ℂ)‖ = ‖w‖ / √A := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `|F z| ≤ C/|z − p|` on the hexagon. -/
theorem cellF_bound (hA : 0 < A) (c : CellChart A) (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ}
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
    {z : ℂ} (hz : z ∈ hexAt A c.p) (hzp : z ≠ c.p) : ‖cellF c z‖ ≤ Cf / ‖z - c.p‖ := by
  have hsA := Real.sqrt_pos.mpr hA
  have hw : 0 < ‖z - c.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hu0 : (z - c.p) / (√A : ℂ) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzp) (sqrtA_ne hA)
  rw [cellF, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsA.le)]
  calc (√A)⁻¹ * ‖field _ _ ((z - c.p) / (√A : ℂ))‖ ≤ (√A)⁻¹ * (Cf / ‖(z - c.p) / (√A : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (hfb _ _ hadm _ hz hu0) (by positivity)
    _ = Cf / ‖z - c.p‖ := by rw [norm_div_sqrt]; field_simp

/-! ### Convexity and the Lipschitz bound -/

theorem hex_convex : Convex ℝ referenceHexagon := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  have hs : 0 < spacing := by unfold spacing; positivity
  simp only [referenceHexagon, mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  rw [abs_le] at x1 x2 x3 y1 y2 y3 ⊢
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals nlinarith [mul_nonneg ha (sub_nonneg.mpr x1.1), mul_nonneg ha (sub_nonneg.mpr x1.2),
    mul_nonneg hb (sub_nonneg.mpr y1.1), mul_nonneg hb (sub_nonneg.mpr y1.2),
    mul_nonneg ha (sub_nonneg.mpr x2.1), mul_nonneg ha (sub_nonneg.mpr x2.2),
    mul_nonneg hb (sub_nonneg.mpr y2.1), mul_nonneg hb (sub_nonneg.mpr y2.2),
    mul_nonneg ha (sub_nonneg.mpr x3.1), mul_nonneg ha (sub_nonneg.mpr x3.2),
    mul_nonneg hb (sub_nonneg.mpr y3.1), mul_nonneg hb (sub_nonneg.mpr y3.2)]

theorem hexAt_convex (hA : 0 < A) (p : ℂ) : Convex ℝ (hexAt A p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hexAt_iff hA] at hx hy ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨a • u + b • v, hex_convex hu hv ha hb hab, ?_⟩
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  linear_combination p * hab'

theorem norm_fderiv_le (c : CellChart A) (hs : c.s ≤ 1 / 2) {z : ℂ} (hz : z ∈ hexAt A c.p) :
    ‖fderiv ℝ c.Ψ z‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_fderiv_apply_le c hs hz)

theorem dist_toPoint (c : CellChart A) {z w : ℂ} (hz : z ∈ c.U) (hw : w ∈ c.U) :
    dist (toPoint c z) (toPoint c w) = ‖c.Ψ z - c.Ψ w‖ := by
  rw [show dist (toPoint c z) (toPoint c w) = dist (toPoint c z : Space) (toPoint c w : Space) from rfl,
    dist_eq_norm, coe_toPoint c hz, coe_toPoint c hw]

/-- `Ψ` is `2`-Lipschitz on the hexagon. -/
theorem dist_le_two (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 2) {z : ℂ} (hz : z ∈ hexAt A c.p) :
    dist (toPoint c z) (toPoint c c.p) ≤ 2 * ‖z - c.p‖ := by
  have hpH := center_mem_hexAt (A := A) c.p
  rw [dist_toPoint c (c.hex_subset hz) (c.hex_subset hpH)]
  exact (hexAt_convex hA c.p).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => differentiableAt_Ψ c (c.hex_subset hx)) (fun x hx => norm_fderiv_le c hs hx) hpH hz

theorem far_of_dist (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 2) {z : ℂ} (hz : z ∈ hexAt A c.p)
    {η : ℝ} (h : η ≤ dist (toPoint c z) (toPoint c c.p)) : η / 2 ≤ ‖z - c.p‖ := by
  have := dist_le_two hA c hs hz; linarith

end Paper3.SqrtUpper.C
