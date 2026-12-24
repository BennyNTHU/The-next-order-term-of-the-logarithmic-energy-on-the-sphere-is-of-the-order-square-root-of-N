import SqrtUpper.P1.Frame

/-!
# Tools for the atlas: Archimedes' map in a frame

For a positive orthonormal frame `F = (u, v, w)` the inverse chart
`Ψ(x + iy) = √(1−y²) (cos x · u + sin x · v) + y · w` (longitude `x`, height `y`; Archimedes'
cylindrical equal-area map). On `|y| < 1` it is smooth, `‖Ψ‖ = 1`, `det[Ψ, ∂ₓΨ, ∂ᵧΨ] = 1`, and its
Gram matrix is `diag(1 − y², 1/(1 − y²))`.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy

/-- `r(y) = √(1 − y²)`. -/
def rad (y : ℝ) : ℝ := √(1 - y ^ 2)

/-- `r'(y) = −y/√(1 − y²)`. -/
def rad' (y : ℝ) : ℝ := -y / rad y

theorem rad_sq {y : ℝ} (hy : |y| < 1) : rad y ^ 2 = 1 - y ^ 2 := by
  have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
  rw [rad, sq_sqrt (by linarith)]

theorem rad_pos {y : ℝ} (hy : |y| < 1) : 0 < rad y := by
  have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
  exact sqrt_pos.mpr (by linarith)

theorem hasDerivAt_rad {y : ℝ} (hy : |y| < 1) : HasDerivAt rad (rad' y) y := by
  have h1 : 1 - y ^ 2 ≠ 0 := by
    have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith
  have h := (((hasDerivAt_pow 2 y).const_sub 1)).sqrt h1
  refine h.congr_deriv ?_
  have hr : 0 < √(1 - y ^ 2) := sqrt_pos.mpr (by
    have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith)
  simp only [rad', rad]
  field_simp
  push_cast
  ring

theorem contDiffAt_rad {y : ℝ} (hy : |y| < 1) : ContDiffAt ℝ 2 rad y := by
  have h1 : 1 - y ^ 2 ≠ 0 := by
    have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1

namespace Frame

variable (F : Frame)

/-- Archimedes' inverse chart in the frame `F`. -/
def Ψ (z : ℂ) : Space :=
  (rad z.im * cos z.re) • F.u + (rad z.im * sin z.re) • F.v + z.im • F.w

/-- Its differential (valid for `|im z| < 1`). -/
def dΨ (z : ℂ) : ℂ →L[ℝ] Space :=
  ((rad z.im * -sin z.re) • Complex.reCLM + (cos z.re * rad' z.im) • Complex.imCLM).smulRight F.u +
  ((rad z.im * cos z.re) • Complex.reCLM + (sin z.re * rad' z.im) • Complex.imCLM).smulRight F.v +
  Complex.imCLM.smulRight F.w

theorem hasFDerivAt_Ψ {z : ℂ} (hz : |z.im| < 1) : HasFDerivAt F.Ψ (F.dΨ z) z := by
  have hr : HasFDerivAt (fun z : ℂ => rad z.im) (rad' z.im • Complex.imCLM) z :=
    (hasDerivAt_rad hz).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hc : HasFDerivAt (fun z : ℂ => cos z.re) (-sin z.re • Complex.reCLM) z :=
    (hasDerivAt_cos z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hs : HasFDerivAt (fun z : ℂ => sin z.re) (cos z.re • Complex.reCLM) z :=
    (hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have h1 := (hr.mul hc).smul_const F.u
  have h2 := (hr.mul hs).smul_const F.v
  have h3 := Complex.imCLM.hasFDerivAt.smul_const F.w (x := z)
  refine ((h1.add h2).add h3).congr_fderiv ?_
  ext1 v
  simp [dΨ]
  congr 2 <;> ring

theorem fderiv_Ψ {z : ℂ} (hz : |z.im| < 1) : fderiv ℝ F.Ψ z = F.dΨ z := (F.hasFDerivAt_Ψ hz).fderiv

theorem dΨ_apply (z v : ℂ) :
    F.dΨ z v = (-(rad z.im * sin z.re) * v.re + rad' z.im * cos z.re * v.im) • F.u +
      (rad z.im * cos z.re * v.re + rad' z.im * sin z.re * v.im) • F.v + v.im • F.w := by
  simp [dΨ]
  congr 2 <;> ring

theorem contDiffAt_Ψ {z : ℂ} (hz : |z.im| < 1) : ContDiffAt ℝ 2 F.Ψ z := by
  have hr : ContDiffAt ℝ 2 (fun z : ℂ => rad z.im) z :=
    (contDiffAt_rad hz).comp z Complex.imCLM.contDiff.contDiffAt
  have hc : ContDiffAt ℝ 2 (fun z : ℂ => cos z.re) z :=
    (contDiff_cos.comp Complex.reCLM.contDiff).contDiffAt
  have hs : ContDiffAt ℝ 2 (fun z : ℂ => sin z.re) z :=
    (contDiff_sin.comp Complex.reCLM.contDiff).contDiffAt
  have hi : ContDiffAt ℝ 2 (fun z : ℂ => z.im) z := Complex.imCLM.contDiff.contDiffAt
  exact (((hr.mul hc).smul contDiffAt_const).add ((hr.mul hs).smul contDiffAt_const)).add
    (hi.smul contDiffAt_const)

theorem norm_Ψ {z : ℂ} (hz : |z.im| < 1) : ‖F.Ψ z‖ = 1 := by
  have h := F.norm_comb (rad z.im * cos z.re) (rad z.im * sin z.re) z.im
  have h2 : ‖F.Ψ z‖ ^ 2 = 1 := by
    rw [Ψ, h, mul_pow, mul_pow, rad_sq hz]
    linear_combination (1 - z.im ^ 2) * sin_sq_add_cos_sq z.re
  have := norm_nonneg (F.Ψ z)
  nlinarith

theorem inner_Ψ_w (z : ℂ) : ⟪F.Ψ z, F.w⟫_ℝ = z.im := F.inner_comb_w _ _ _

theorem inner_Ψ_u (z : ℂ) : ⟪F.Ψ z, F.u⟫_ℝ = rad z.im * cos z.re := F.inner_comb_u _ _ _

theorem inner_Ψ_v (z : ℂ) : ⟪F.Ψ z, F.v⟫_ℝ = rad z.im * sin z.re := F.inner_comb_v _ _ _

theorem triple_Ψ {z : ℂ} (hz : |z.im| < 1) :
    tripleProduct (F.Ψ z) (fderiv ℝ F.Ψ z 1) (fderiv ℝ F.Ψ z Complex.I) = 1 := by
  rw [F.fderiv_Ψ hz, dΨ_apply, dΨ_apply, Ψ, F.triple_comb]
  have hr := rad_pos hz
  have h2 := rad_sq hz
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, rad']
  field_simp
  linear_combination (rad z.im ^ 2 * rad z.im ^ 2 + rad z.im ^ 2 * z.im ^ 2 - rad z.im ^ 2 -
    z.im ^ 2 + (rad z.im ^ 2 + z.im ^ 2)) * sin_sq_add_cos_sq z.re + (rad z.im ^ 2 - 1 + 1) * h2

/-- The Gram form: `‖DΨ v‖² = (1 − y²) v₁² + v₂²/(1 − y²)`. -/
theorem norm_dΨ_sq {z : ℂ} (hz : |z.im| < 1) (v : ℂ) :
    ‖F.dΨ z v‖ ^ 2 = (1 - z.im ^ 2) * v.re ^ 2 + v.im ^ 2 / (1 - z.im ^ 2) := by
  rw [dΨ_apply, F.norm_comb]
  have hr := rad_pos hz
  have h2 := rad_sq hz
  rw [← h2]
  simp only [rad']
  field_simp
  linear_combination (rad z.im ^ 2 * v.re ^ 2 * rad z.im ^ 2 + z.im ^ 2 * v.im ^ 2) *
    sin_sq_add_cos_sq z.re + v.im ^ 2 * h2

/-- Strain: `|‖DΨ v‖² − ‖v‖²| ≤ 2y²‖v‖²` for `y² ≤ 1/2`. -/
theorem strain_Ψ {z : ℂ} (hz : z.im ^ 2 ≤ 1 / 2) (v : ℂ) :
    |‖F.dΨ z v‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * z.im ^ 2 * ‖v‖ ^ 2 := by
  have hz' : |z.im| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith
  rw [F.norm_dΨ_sq hz', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hd : 0 < 1 - z.im ^ 2 := by linarith
  have e : (1 - z.im ^ 2) * v.re ^ 2 + v.im ^ 2 / (1 - z.im ^ 2) - (v.re * v.re + v.im * v.im) =
      -(z.im ^ 2 * v.re ^ 2) + z.im ^ 2 / (1 - z.im ^ 2) * v.im ^ 2 := by
    field_simp; ring
  rw [e]
  have h1 : z.im ^ 2 / (1 - z.im ^ 2) ≤ 2 * z.im ^ 2 := by
    rw [div_le_iff₀ hd]; nlinarith [sq_nonneg z.im]
  have h0 : 0 ≤ z.im ^ 2 / (1 - z.im ^ 2) := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg v.re, sq_nonneg v.im, sq_nonneg z.im]

/-- Lipschitz bound of the Gram form: for `y², y'² ≤ 1/16`,
`|‖DΨ(z)v‖² − ‖DΨ(z')v‖²| ≤ 2|y − y'||y + y'|‖v‖²`. -/
theorem strain_lip_Ψ {z z' : ℂ} (hz : z.im ^ 2 ≤ 1 / 16) (hz' : z'.im ^ 2 ≤ 1 / 16) (v : ℂ) :
    |‖F.dΨ z v‖ ^ 2 - ‖F.dΨ z' v‖ ^ 2| ≤ 2 * |z.im - z'.im| * |z.im + z'.im| * ‖v‖ ^ 2 := by
  have ha : |z.im| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
  have ha' : |z'.im| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
  rw [F.norm_dΨ_sq ha, F.norm_dΨ_sq ha', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  set y := z.im
  set y' := z'.im
  have hd : 0 < 1 - y ^ 2 := by linarith
  have hd' : 0 < 1 - y' ^ 2 := by linarith
  have e : (1 - y ^ 2) * v.re ^ 2 + v.im ^ 2 / (1 - y ^ 2) -
      ((1 - y' ^ 2) * v.re ^ 2 + v.im ^ 2 / (1 - y' ^ 2)) =
      ((y - y') * (y + y')) * (-v.re ^ 2 + v.im ^ 2 / ((1 - y ^ 2) * (1 - y' ^ 2))) := by
    field_simp; ring
  rw [e, abs_mul, abs_mul]
  have hq : 1 / ((1 - y ^ 2) * (1 - y' ^ 2)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hb : |-v.re ^ 2 + v.im ^ 2 / ((1 - y ^ 2) * (1 - y' ^ 2))| ≤
      2 * (v.re * v.re + v.im * v.im) := by
    have h0 : 0 ≤ v.im ^ 2 / ((1 - y ^ 2) * (1 - y' ^ 2)) := by positivity
    have h1 : v.im ^ 2 / ((1 - y ^ 2) * (1 - y' ^ 2)) ≤ 2 * v.im ^ 2 := by
      rw [div_eq_mul_one_div]; nlinarith [sq_nonneg v.im]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  have := mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg (y - y')) (abs_nonneg (y + y')))
  linarith

/-- Operator norm bound `‖DΨ‖ ≤ 3/2` on `|y| ≤ 1/2`. -/
theorem norm_dΨ_le {z : ℂ} (hz : |z.im| ≤ 1 / 2) : ‖F.dΨ z‖ ≤ 3 / 2 := by
  have hz1 : |z.im| < 1 := by linarith
  have hy2 : z.im ^ 2 ≤ 1 / 4 := by
    have := sq_abs z.im; nlinarith [abs_nonneg z.im]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hsq : ‖F.dΨ z v‖ ^ 2 ≤ (3 / 2 * ‖v‖) ^ 2 := by
    rw [F.norm_dΨ_sq hz1, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hd : 0 < 1 - z.im ^ 2 := by linarith
    have h1 : v.im ^ 2 / (1 - z.im ^ 2) ≤ 2 * v.im ^ 2 := by
      rw [div_le_iff₀ hd]; nlinarith [sq_nonneg v.im]
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, sq_nonneg z.im]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem injective_Ψ {z z' : ℂ} (hz : |z.im| < 1) (hzz : |z.re - z'.re| < 2 * π)
    (h : F.Ψ z = F.Ψ z') : z = z' := by
  have him : z.im = z'.im := by rw [← F.inner_Ψ_w, ← F.inner_Ψ_w, h]
  have hr := rad_pos hz
  have hc : cos z.re = cos z'.re := by
    have := congrArg (fun y => ⟪y, F.u⟫_ℝ) h
    simp only [inner_Ψ_u, ← him] at this
    exact mul_left_cancel₀ hr.ne' this
  have hs : sin z.re = sin z'.re := by
    have := congrArg (fun y => ⟪y, F.v⟫_ℝ) h
    simp only [inner_Ψ_v, ← him] at this
    exact mul_left_cancel₀ hr.ne' this
  have h1 : cos (z.re - z'.re) = 1 := by
    rw [cos_sub, ← hc, ← hs]; linear_combination sin_sq_add_cos_sq z.re
  have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le (z.re - z'.re)])
    (by linarith [le_abs_self (z.re - z'.re)])).mp h1
  exact Complex.ext (by linarith) him

theorem convex_strip (a : ℝ) : Convex ℝ {z : ℂ | |z.im| ≤ a} := by
  have : {z : ℂ | |z.im| ≤ a} = Complex.imLm ⁻¹' Set.Icc (-a) a := by
    ext z; simp [abs_le]
  rw [this]
  exact (convex_Icc _ _).linear_preimage _

/-- `Ψ` is `3/2`-Lipschitz on the strip `|y| ≤ 1/2`. -/
theorem lipschitz_Ψ {z z' : ℂ} (hz : |z.im| ≤ 1 / 2) (hz' : |z'.im| ≤ 1 / 2) :
    ‖F.Ψ z - F.Ψ z'‖ ≤ 3 / 2 * ‖z - z'‖ := by
  refine (convex_strip (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (F.hasFDerivAt_Ψ (by simp at hy; linarith)).differentiableAt)
    (fun y hy => ?_) hz' hz
  rw [F.fderiv_Ψ (by simp at hy; linarith)]
  exact F.norm_dΨ_le hy

theorem abs_arcsin_le {t : ℝ} (ht : |t| ≤ 1) : |arcsin t| ≤ π / 2 * |t| := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → arcsin t ≤ π / 2 * t := by
    intro t h0 h1
    have hθ0 : 0 ≤ arcsin t := arcsin_nonneg.mpr h0
    have hθ1 : arcsin t ≤ π / 2 := arcsin_le_pi_div_two t
    have hs := mul_le_sin hθ0 hθ1
    rw [sin_arcsin (by linarith) h1] at hs
    have hπ := pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at hs
    nlinarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.mpr h)]
    exact key t h (by rwa [abs_of_nonneg h] at ht)
  · rw [abs_of_nonpos h, abs_of_nonpos (arcsin_nonpos.mpr h), ← arcsin_neg]
    exact key (-t) (by linarith) (by rw [abs_of_nonpos h] at ht; exact ht)

/-- The inverse chart: a point `x` of the sphere with `⟨x,u⟩ > 0` is `Ψ(z)` for
`z = arg(⟨x,u⟩ + i⟨x,v⟩) + i⟨x,w⟩`, with `|re z| ≤ (π/2)|⟨x,v⟩|/⟨x,u⟩`. -/
theorem exists_preimage {x : Space} (hx : ‖x‖ = 1) (hu : 0 < ⟪x, F.u⟫_ℝ) :
    ∃ z : ℂ, F.Ψ z = x ∧ z.im = ⟪x, F.w⟫_ℝ ∧ |z.re| ≤ π / 2 * |⟪x, F.v⟫_ℝ| / ⟪x, F.u⟫_ℝ := by
  set ζ : ℂ := ⟨⟪x, F.u⟫_ℝ, ⟪x, F.v⟫_ℝ⟩
  refine ⟨⟨Complex.arg ζ, ⟪x, F.w⟫_ℝ⟩, ?_, rfl, ?_⟩
  · have h1 : ⟪x, F.u⟫_ℝ ^ 2 + ⟪x, F.v⟫_ℝ ^ 2 + ⟪x, F.w⟫_ℝ ^ 2 = 1 := by
      have := F.norm_comb ⟪x, F.u⟫_ℝ ⟪x, F.v⟫_ℝ ⟪x, F.w⟫_ℝ
      rw [← F.expand x, hx] at this; linarith
    have hr : rad ⟪x, F.w⟫_ℝ = ‖ζ‖ := by
      rw [rad, Complex.norm_eq_sqrt_sq_add_sq]
      congr 1; simp only [ζ]; linarith
    conv_rhs => rw [F.expand x]
    simp only [Ψ, hr, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    rfl
  · have hre : 0 ≤ ζ.re := hu.le
    simp only
    rw [Complex.arg_of_re_nonneg hre]
    have hn : ⟪x, F.u⟫_ℝ ≤ ‖ζ‖ := by
      have := Complex.re_le_norm ζ; simpa [ζ] using this
    have hnpos : 0 < ‖ζ‖ := lt_of_lt_of_le hu hn
    have him : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
    have ht : |ζ.im / ‖ζ‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]; exact him
    refine (abs_arcsin_le ht).trans ?_
    rw [abs_div, abs_of_pos hnpos, mul_div_assoc]
    have hπ := pi_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hu hn

end Frame

end Paper3.SqrtUpper.P1
