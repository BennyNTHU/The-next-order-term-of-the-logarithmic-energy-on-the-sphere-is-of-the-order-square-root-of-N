import SqrtUpper.A.Interface
import SqrtUpper.A.Lens

/-!
# Node A, part 4a: the transition between two Archimedes charts

For frames `E` (the wall) and `F` (a square), `Tf E F z = Ξ F (wallChart E z)`. With
`(α, β, γ)` the coordinates of `F.w` in `E`, `x = re z`, `y = im z`, `R = √(1 − x²)`,
`U = α cos y + β sin y`, `V = β cos y − α sin y`, `g = RU − γx = ⟨P, F.w⟩`:

* `D(Tf)(1) = V/(R(1−g²)) − i(xU/R + γ)`, `D(Tf)(i) = R(xU + γR)/(1−g²) + iRV` (`Gmap`);
* its determinant is `1`;
* it is within `80t²` of the multiplication by `β − iγ` if `|x| ≤ t²` and `|y|, |α|, |g| ≤ t ≤ 1/10`;
* its derivative in `z` is bounded by an absolute constant (compactness).
-/

noncomputable section

open Real Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A.Tr

open SphericalLogEnergy P1 A3

/-! ### The closed form -/

/-- `U = α cos y + β sin y`. -/
def fU (α β y : ℝ) : ℝ := α * cos y + β * sin y
/-- `V = β cos y − α sin y`. -/
def fV (α β y : ℝ) : ℝ := β * cos y - α * sin y
/-- `g = RU − γx`. -/
def fg (α β γ x y : ℝ) : ℝ := rad x * fU α β y - γ * x

def a11 (α β γ x y : ℝ) : ℝ := fV α β y / (rad x * (1 - fg α β γ x y ^ 2))
def a21 (α β γ x y : ℝ) : ℝ := -(x * fU α β y / rad x + γ)
def a12 (α β γ x y : ℝ) : ℝ := rad x * (x * fU α β y + γ * rad x) / (1 - fg α β γ x y ^ 2)
def a22 (α β _γ x y : ℝ) : ℝ := rad x * fV α β y

/-- The real-linear map of `ℂ` with matrix `(a b; c d)`: `1 ↦ a + ic`, `i ↦ b + id`. -/
def matL (a c b d : ℝ) : ℂ →L[ℝ] ℂ :=
  a • Complex.reCLM.smulRight (1 : ℂ) + c • Complex.reCLM.smulRight Complex.I +
    b • Complex.imCLM.smulRight (1 : ℂ) + d • Complex.imCLM.smulRight Complex.I

theorem matL_one (a c b d : ℝ) : matL a c b d 1 = ⟨a, c⟩ := by
  apply Complex.ext <;> simp [matL]

theorem matL_I (a c b d : ℝ) : matL a c b d Complex.I = ⟨b, d⟩ := by
  apply Complex.ext <;> simp [matL]

theorem clm_ext {M N : ℂ →L[ℝ] ℂ} (h1 : M 1 = N 1) (h2 : M Complex.I = N Complex.I) : M = N := by
  ext1 v
  rw [eq_re_add_im v, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

theorem norm_matL_le (a c b d : ℝ) : ‖matL a c b d‖ ≤ |a| + |c| + |b| + |d| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : matL a c b d v = ((a * v.re : ℝ) : ℂ) + ((c * v.re : ℝ) : ℂ) * Complex.I +
      ((b * v.im : ℝ) : ℂ) + ((d * v.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [matL]
  rw [e]
  have h1 := Complex.abs_re_le_norm v
  have h2 := Complex.abs_im_le_norm v
  refine (norm_add₄_le).trans ?_
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg c), mul_le_mul_of_nonneg_left h2 (abs_nonneg b),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg d)]

/-- The differential of the transition. -/
def Gmap (α β γ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  matL (a11 α β γ z.re z.im) (a21 α β γ z.re z.im) (a12 α β γ z.re z.im) (a22 α β γ z.re z.im)

theorem det_Gmap {α β γ : ℝ} (hn : α ^ 2 + β ^ 2 + γ ^ 2 = 1) {z : ℂ} (hz : |z.re| < 1)
    (hg : fg α β γ z.re z.im ^ 2 < 1) :
    LinearMap.det (Gmap α β γ z : ℂ →ₗ[ℝ] ℂ) = 1 := by
  rw [det_eq, Gmap, matL_one, matL_I]
  have hR := rad_pos hz
  have hR2 := rad_sq hz
  have h1 : 1 - fg α β γ z.re z.im ^ 2 ≠ 0 := by linarith
  have key : fV α β z.im ^ 2 + (z.re * fU α β z.im + γ * rad z.re) ^ 2 =
      1 - fg α β γ z.re z.im ^ 2 := by
    have hUV : fU α β z.im ^ 2 + fV α β z.im ^ 2 = α ^ 2 + β ^ 2 := by
      unfold fU fV; linear_combination (α ^ 2 + β ^ 2) * sin_sq_add_cos_sq z.im
    unfold fg
    linear_combination hUV + hn + (fU α β z.im ^ 2 + γ ^ 2) * hR2
  simp only [a11, a12, a21, a22]
  field_simp
  linear_combination key

/-! ### The transition and its derivative -/

/-- The transition `Ξ_F ∘ Ψ_E`. -/
def Tf (E F : Frame) (z : ℂ) : ℂ := Ξ F (wallChart E z)

theorem sum_sq {F : Frame} {p : Space} (hp : ‖p‖ = 1) :
    ⟪p, F.u⟫_ℝ ^ 2 + ⟪p, F.v⟫_ℝ ^ 2 + ⟪p, F.w⟫_ℝ ^ 2 = 1 := by
  have h := F.norm_comb ⟪p, F.u⟫_ℝ ⟪p, F.v⟫_ℝ ⟪p, F.w⟫_ℝ
  rw [← F.expand p, hp] at h; linarith

/-- `⟨P,u⟩⟨X,v⟩ − ⟨P,v⟩⟨X,u⟩ = det[w, P, X]`. -/
theorem triple_w (F : Frame) (P X : Space) :
    ⟪P, F.u⟫_ℝ * ⟪X, F.v⟫_ℝ - ⟪P, F.v⟫_ℝ * ⟪X, F.u⟫_ℝ = tripleProduct F.w P X := by
  have h := F.triple_comb 0 0 1 ⟪P, F.u⟫_ℝ ⟪P, F.v⟫_ℝ ⟪P, F.w⟫_ℝ ⟪X, F.u⟫_ℝ ⟪X, F.v⟫_ℝ ⟪X, F.w⟫_ℝ
  rw [← F.expand P, ← F.expand X] at h
  simp only [zero_smul, one_smul, zero_add] at h
  rw [h]; ring

theorem wall_comb (E : Frame) (z : ℂ) : wallChart E z =
    (rad z.re * cos z.im) • E.u + (rad z.re * sin z.im) • E.v + (-z.re) • E.w := by
  have h : rad (-z.re) = rad z.re := by simp [rad]
  simp only [wallChart, Frame.Ψ, negI_im, negI_re, h]

theorem dWall_one (E : Frame) (z : ℂ) : dWall E z 1 =
    (-z.re / rad z.re * cos z.im) • E.u + (-z.re / rad z.re * sin z.im) • E.v + (-1 : ℝ) • E.w := by
  have h : rad (-z.re) = rad z.re := by simp [rad]
  rw [dWall_apply, Frame.dΨ_apply, negI_im, negI_re, h, rad', h]
  simp only [mul_one, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  congr 2 <;> congr 1 <;> ring

theorem dWall_I (E : Frame) (z : ℂ) : dWall E z Complex.I =
    (-(rad z.re * sin z.im)) • E.u + (rad z.re * cos z.im) • E.v + (0 : ℝ) • E.w := by
  have h : rad (-z.re) = rad z.re := by simp [rad]
  rw [dWall_apply, Frame.dΨ_apply, negI_im, negI_re, h, rad', h,
    show -Complex.I * Complex.I = 1 by simp]
  simp only [Complex.one_re, Complex.one_im]
  congr 2 <;> congr 1 <;> ring

/-- `⟨wallChart E z, F.w⟩ = g`. -/
theorem inner_wall (E F : Frame) (z : ℂ) : ⟪wallChart E z, F.w⟫_ℝ =
    fg ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ z.re z.im := by
  conv_lhs => rw [wall_comb, E.expand F.w, Frame.inner_comb2]
  unfold fg fU; ring

theorem hasFDerivAt_arctan_div {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (h0 : g z ≠ 0) :
    HasFDerivAt (fun ζ => arctan (f ζ / g ζ))
      ((g z ^ 2 + f z ^ 2)⁻¹ • (g z • f' - f z • g')) z := by
  have h1 := (hf.mul ((hasDerivAt_inv h0).comp_hasFDerivAt z hg)).arctan
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => by
    simp [div_eq_mul_inv])).congr_fderiv ?_
  have hD : g z ^ 2 + f z ^ 2 ≠ 0 := by positivity
  ext1 v
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
  field_simp
  ring

theorem hasFDerivAt_pair {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun ζ => (f ζ : ℂ) + (g ζ : ℂ) * Complex.I)
      (matL (f' 1) (g' 1) (f' Complex.I) (g' Complex.I)) z := by
  have h := (hf.smul_const (1 : ℂ)).add (hg.smul_const Complex.I)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => by simp)).congr_fderiv ?_
  apply clm_ext
  · rw [matL_one]; apply Complex.ext <;> simp
  · rw [matL_I]; apply Complex.ext <;> simp

theorem hasFDerivAt_Tf (E F : Frame) {z : ℂ} (hz : |z.re| < 1)
    (hu : 0 < ⟪wallChart E z, F.u⟫_ℝ) :
    HasFDerivAt (Tf E F) (Gmap ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ z) z := by
  have hP := hasFDerivAt_wall E hz
  have hi : ∀ y : Space, HasFDerivAt (fun ζ => ⟪wallChart E ζ, y⟫_ℝ)
      ((innerSL ℝ y).comp (dWall E z)) z := by
    intro y
    have := (innerSL ℝ y).hasFDerivAt.comp z hP
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => ?_)
    simp [real_inner_comm]
  have h1 := hasFDerivAt_arctan_div (hi F.v) (hi F.u) hu.ne'
  have h2 := hasFDerivAt_pair h1 (hi F.w)
  have hs := sum_sq (F := F) (norm_wall E hz)
  have hR := rad_pos hz
  have hR2 := rad_sq hz
  set α := ⟪F.w, E.u⟫_ℝ with hα
  set β := ⟪F.w, E.v⟫_ℝ with hβ
  set γ := ⟪F.w, E.w⟫_ℝ with hγ
  have hw : F.w = α • E.u + β • E.v + γ • E.w := E.expand F.w
  have hg : ⟪wallChart E z, F.w⟫_ℝ = fg α β γ z.re z.im := inner_wall E F z
  have t1 := triple_w F (wallChart E z) (dWall E z 1)
  have t2 := triple_w F (wallChart E z) (dWall E z Complex.I)
  rw [hw, wall_comb, dWall_one, E.triple_comb, ← wall_comb, ← dWall_one] at t1
  rw [hw, wall_comb, dWall_I, E.triple_comb, ← wall_comb, ← dWall_I] at t2
  have w1 : ⟪dWall E z 1, F.w⟫_ℝ = a21 α β γ z.re z.im := by
    rw [hw, dWall_one, Frame.inner_comb2]; unfold a21 fU; ring
  have w2 : ⟪dWall E z Complex.I, F.w⟫_ℝ = a22 α β γ z.re z.im := by
    rw [hw, dWall_I, Frame.inner_comb2]; unfold a22 fV; ring
  set a := ⟪wallChart E z, F.u⟫_ℝ
  set b := ⟪wallChart E z, F.v⟫_ℝ
  rw [hg] at hs
  have hD : 1 - fg α β γ z.re z.im ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have hD0 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have e1 : a11 α β γ z.re z.im =
      (a * ⟪dWall E z 1, F.v⟫_ℝ - b * ⟪dWall E z 1, F.u⟫_ℝ) / (a ^ 2 + b ^ 2) := by
    rw [t1, a11, hD]; unfold fV
    field_simp
    linear_combination (-(β * cos z.im - α * sin z.im)) * hR2 +
      0 * sin_sq_add_cos_sq z.im
  have e2 : a12 α β γ z.re z.im =
      (a * ⟪dWall E z Complex.I, F.v⟫_ℝ - b * ⟪dWall E z Complex.I, F.u⟫_ℝ) / (a ^ 2 + b ^ 2) := by
    rw [t2, a12, hD]; unfold fU
    congr 1
    linear_combination (-γ * rad z.re ^ 2) * sin_sq_add_cos_sq z.im
  refine h2.congr_fderiv ?_
  have c1 : ∀ v y, ((innerSL ℝ y).comp (dWall E z)) v = ⟪dWall E z v, y⟫_ℝ := fun v y => by
    simp [real_inner_comm]
  rw [Gmap, e1, e2, ← w1, ← w2]
  simp only [smul_apply, sub_apply, c1, smul_eq_mul, div_eq_inv_mul, a, b]

theorem contDiffAt_Tf (E F : Frame) {z : ℂ} (hz : |z.re| < 1)
    (hu : 0 < ⟪wallChart E z, F.u⟫_ℝ) : ContDiffAt ℝ 2 (Tf E F) z := by
  have hP := contDiffAt_wall E hz
  have hi : ∀ y : Space, ContDiffAt ℝ 2 (fun ζ => ⟪wallChart E ζ, y⟫_ℝ) z := fun y =>
    hP.inner ℝ contDiffAt_const
  have h1 := ((hi F.v).div (hi F.u) hu.ne').arctan
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z h1).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hi F.w)).mul contDiffAt_const)

/-! ### First order bounds -/

/-- The four elementary estimates (`r = rad x`). -/
theorem entry11 {V r g β t : ℝ} (ht2 : t ^ 2 ≤ 1 / 100) (hV : |V - β| ≤ 3 / 2 * t ^ 2)
    (hV2 : |V| ≤ 2) (hr : 1 - t ^ 2 / 100 ≤ r) (hr1 : r ≤ 1) (hg : g ^ 2 ≤ t ^ 2) :
    |V / (r * (1 - g ^ 2)) - β| ≤ 20 * t ^ 2 := by
  have hDl : 1 - 2 * t ^ 2 ≤ r * (1 - g ^ 2) := by
    have := mul_le_mul hr (by linarith : 1 - t ^ 2 ≤ 1 - g ^ 2) (by linarith) (by linarith)
    nlinarith [sq_nonneg (t ^ 2)]
  have hDu : r * (1 - g ^ 2) ≤ 1 :=
    mul_le_one₀ hr1 (by linarith) (by linarith [sq_nonneg g])
  set D := r * (1 - g ^ 2)
  have hD9 : 1 / 2 ≤ D := by linarith
  have hD0 : D ≠ 0 := by linarith
  have e : V / D - β = (V - β) + V * (1 - D) / D := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |V * (1 - D) / D| ≤ 8 * t ^ 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < D), div_le_iff₀ (by linarith),
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - D)]
    have h1 := mul_le_mul hV2 (by linarith : 1 - D ≤ 2 * t ^ 2) (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hD9 (by positivity : 0 ≤ 8 * t ^ 2)]
  linarith [sq_nonneg t]

theorem entry21 {W r γ t : ℝ} (hW : |W| ≤ t ^ 2 / 5) (hr : 99 / 100 ≤ r) :
    |-(W / r + γ) - -γ| ≤ 20 * t ^ 2 := by
  have hr0 : 0 < r := by linarith
  rw [show -(W / r + γ) - -γ = -(W / r) by ring, abs_neg, abs_div, abs_of_pos hr0,
    div_le_iff₀ hr0]
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 20 * t ^ 2), sq_nonneg t]

theorem entry12 {W r γ g x t : ℝ} (ht2 : t ^ 2 ≤ 1 / 100) (hW : |W| ≤ t ^ 2 / 5) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hR2 : r ^ 2 = 1 - x ^ 2) (hγ : |γ| ≤ 1) (hg : g ^ 2 ≤ t ^ 2)
    (hx : x ^ 2 ≤ t ^ 2 / 100) : |r * (W + γ * r) / (1 - g ^ 2) - γ| ≤ 20 * t ^ 2 := by
  have hq : 0 < 1 - g ^ 2 := by linarith
  have e : r * (W + γ * r) / (1 - g ^ 2) - γ = (r * W + γ * (g ^ 2 - x ^ 2)) / (1 - g ^ 2) := by
    field_simp
    linear_combination γ * hR2
  rw [e, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have h1 : |r * W| ≤ t ^ 2 / 5 := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hW
  have h2 : |γ * (g ^ 2 - x ^ 2)| ≤ t ^ 2 := by
    rw [abs_mul]
    have : |g ^ 2 - x ^ 2| ≤ t ^ 2 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg g, sq_nonneg x, sq_nonneg t]
    exact (mul_le_of_le_one_left (abs_nonneg _) hγ).trans this
  have h3 := abs_add_le (r * W) (γ * (g ^ 2 - x ^ 2))
  linarith [mul_le_mul_of_nonneg_left (by linarith : 99 / 100 ≤ 1 - g ^ 2)
    (by positivity : 0 ≤ 20 * t ^ 2), sq_nonneg t]

theorem entry22 {V r β t : ℝ} (hV : |V - β| ≤ 3 / 2 * t ^ 2)
    (hV2 : |V| ≤ 2) (hr : 1 - t ^ 2 / 100 ≤ r) (hr1 : r ≤ 1) :
    |r * V - β| ≤ 20 * t ^ 2 := by
  rw [show r * V - β = (V - β) + -((1 - r) * V) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
  have := mul_le_mul (by linarith [sq_nonneg t] : 1 - r ≤ t ^ 2) hV2 (abs_nonneg _) (sq_nonneg t)
  linarith [sq_nonneg t]

theorem fU_bound {α β y t : ℝ} (hβ : |β| ≤ 1) (hy : |y| ≤ t) (hα : |α| ≤ t) :
    |fU α β y| ≤ 2 * t := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hy
  have hs : |sin y| ≤ t := (abs_sin_le_abs).trans hy
  unfold fU
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hα (abs_cos_le_one y) (abs_nonneg _) ht0
  have h2 := mul_le_mul hβ hs (abs_nonneg _) zero_le_one
  linarith

theorem fV_bound {α β y t : ℝ} (hβ : |β| ≤ 1) (hy : |y| ≤ t) (hα : |α| ≤ t) :
    |fV α β y - β| ≤ 3 / 2 * t ^ 2 := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hy
  have hs : |sin y| ≤ t := (abs_sin_le_abs).trans hy
  have hc1 : cos y ≤ 1 := cos_le_one y
  have hc2 : 1 - t ^ 2 / 2 ≤ cos y := by
    have := one_sub_sq_div_two_le_cos (x := y)
    have h2 : y ^ 2 ≤ t ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  have e : fV α β y - β = β * (cos y - 1) + -(α * sin y) := by unfold fV; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  have h0 : |cos y - 1| ≤ t ^ 2 / 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg t]
  have h1 := mul_le_mul hβ h0 (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul hα hs (abs_nonneg _) ht0
  linarith

theorem Gmap_approx {α β γ t : ℝ} {z : ℂ} (hn : α ^ 2 + β ^ 2 + γ ^ 2 = 1) (ht : t ≤ 1 / 10)
    (hx : |z.re| ≤ t ^ 2) (hy : |z.im| ≤ t) (hα : |α| ≤ t) (hg : |fg α β γ z.re z.im| ≤ t) :
    ‖Gmap α β γ z - mulL ⟨β, -γ⟩‖ ≤ 80 * t ^ 2 := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hy
  have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
  have hβ : |β| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg α, sq_nonneg γ]
  have hγ : |γ| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg α, sq_nonneg β]
  have hx1 : |z.re| < 1 := by linarith
  have hR := rad_pos hx1
  have hR2 := rad_sq hx1
  have hx2 : z.re ^ 2 ≤ t ^ 2 / 100 := by
    have := mul_le_mul hx (hx.trans ht2) (abs_nonneg _) (sq_nonneg t)
    rw [← sq_abs, sq]; linarith
  have hR1 : rad z.re ≤ 1 := by nlinarith [sq_nonneg z.re]
  have hR3 : 1 - t ^ 2 / 100 ≤ rad z.re := by nlinarith
  have hU := fU_bound hβ hy hα
  have hV := fV_bound hβ hy hα
  have hV2 : |fV α β z.im| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (fV α β z.im) β; linarith
  have hg2 : fg α β γ z.re z.im ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hxU : |z.re * fU α β z.im| ≤ t ^ 2 / 5 := by
    rw [abs_mul]
    have := mul_le_mul hx hU (abs_nonneg _) (sq_nonneg t)
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
    linarith
  have b11 : |a11 α β γ z.re z.im - β| ≤ 20 * t ^ 2 := entry11 ht2 hV hV2 hR3 hR1 hg2
  have b21 : |a21 α β γ z.re z.im - -γ| ≤ 20 * t ^ 2 := entry21 hxU (by linarith)
  have b12 : |a12 α β γ z.re z.im - γ| ≤ 20 * t ^ 2 := entry12 ht2 hxU hR hR1 hR2 hγ hg2 hx2
  have b22 : |a22 α β γ z.re z.im - β| ≤ 20 * t ^ 2 := entry22 hV hV2 hR3 hR1
  have e : Gmap α β γ z - mulL ⟨β, -γ⟩ =
      matL (a11 α β γ z.re z.im - β) (a21 α β γ z.re z.im - -γ)
        (a12 α β γ z.re z.im - γ) (a22 α β γ z.re z.im - β) := by
    apply clm_ext
    · rw [sub_apply, Gmap, matL_one, matL_one, mulL_apply]
      apply Complex.ext <;> simp
    · rw [sub_apply, Gmap, matL_I, matL_I, mulL_apply]
      apply Complex.ext <;> simp
  rw [e]
  refine (norm_matL_le _ _ _ _).trans ?_
  linarith

/-! ### Second order bound, by compactness -/

theorem contDiffAt_rad' {n : WithTop ℕ∞} {y : ℝ} (hy : |y| < 1) : ContDiffAt ℝ n rad y := by
  have h1 : 1 - y ^ 2 ≠ 0 := by
    have : y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1

/-- The parameters `(α, β, γ, z)`. -/
abbrev Par := (ℝ × ℝ × ℝ) × ℂ

def Gpar (p : Par) : ℂ →L[ℝ] ℂ := Gmap p.1.1 p.1.2.1 p.1.2.2 p.2

theorem contDiffAt_Gpar {p : Par} (hx : |p.2.re| < 1)
    (hg : fg p.1.1 p.1.2.1 p.1.2.2 p.2.re p.2.im ^ 2 < 1) : ContDiffAt ℝ 2 Gpar p := by
  have hα : ContDiffAt ℝ 2 (fun p : Par => p.1.1) p := by fun_prop
  have hβ : ContDiffAt ℝ 2 (fun p : Par => p.1.2.1) p := by fun_prop
  have hγ : ContDiffAt ℝ 2 (fun p : Par => p.1.2.2) p := by fun_prop
  have hX : ContDiffAt ℝ 2 (fun p : Par => p.2.re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd
  have hY : ContDiffAt ℝ 2 (fun p : Par => p.2.im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd
  have hc : ContDiffAt ℝ 2 (fun p : Par => cos p.2.im) p := hY.cos
  have hs : ContDiffAt ℝ 2 (fun p : Par => sin p.2.im) p := hY.sin
  have hR : ContDiffAt ℝ 2 (fun p : Par => rad p.2.re) p := ContDiffAt.comp (g := rad) p (contDiffAt_rad' hx) hX
  have hU : ContDiffAt ℝ 2 (fun p : Par => fU p.1.1 p.1.2.1 p.2.im) p :=
    (hα.mul hc).add (hβ.mul hs)
  have hV : ContDiffAt ℝ 2 (fun p : Par => fV p.1.1 p.1.2.1 p.2.im) p :=
    (hβ.mul hc).sub (hα.mul hs)
  have hG : ContDiffAt ℝ 2 (fun p : Par => 1 - fg p.1.1 p.1.2.1 p.1.2.2 p.2.re p.2.im ^ 2) p :=
    contDiffAt_const.sub (((hR.mul hU).sub (hγ.mul hX)).pow 2)
  have hR0 : rad p.2.re ≠ 0 := (rad_pos hx).ne'
  have hG0 : 1 - fg p.1.1 p.1.2.1 p.1.2.2 p.2.re p.2.im ^ 2 ≠ 0 := by linarith
  have h11 := hV.div (hR.mul hG) (mul_ne_zero hR0 hG0)
  have h21 := (((hX.mul hU).div hR hR0).add hγ).neg
  have h12 := (hR.mul ((hX.mul hU).add (hγ.mul hR))).div hG hG0
  have h22 := hR.mul hV
  exact (((h11.smul contDiffAt_const).add (h21.smul contDiffAt_const)).add
    (h12.smul contDiffAt_const)).add (h22.smul contDiffAt_const)

theorem exists_second_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (α β γ : ℝ) (z : ℂ),
    α ^ 2 + β ^ 2 + γ ^ 2 = 1 → |z.re| ≤ 1 / 2 → |z.im| ≤ 1 → |fg α β γ z.re z.im| ≤ 1 / 2 →
    DifferentiableAt ℝ (Gmap α β γ) z ∧ ‖fderiv ℝ (Gmap α β γ) z‖ ≤ K := by
  set S : Set Par := {p | |p.1.1| ≤ 1 ∧ |p.1.2.1| ≤ 1 ∧ |p.1.2.2| ≤ 1 ∧ |p.2.re| ≤ 1 / 2 ∧
    |p.2.im| ≤ 1 ∧ |fg p.1.1 p.1.2.1 p.1.2.2 p.2.re p.2.im| ≤ 1 / 2} with hS
  have hcont : Continuous fun p : Par => fg p.1.1 p.1.2.1 p.1.2.2 p.2.re p.2.im := by
    unfold fg fU rad
    fun_prop
  have hclosed : IsClosed S := by
    have c1 : Continuous fun p : Par => |p.1.1| := by fun_prop
    have c2 : Continuous fun p : Par => |p.1.2.1| := by fun_prop
    have c3 : Continuous fun p : Par => |p.1.2.2| := by fun_prop
    have c4 : Continuous fun p : Par => |p.2.re| := by fun_prop
    have c5 : Continuous fun p : Par => |p.2.im| := by fun_prop
    exact (isClosed_le c1 continuous_const).inter
      ((isClosed_le c2 continuous_const).inter
      ((isClosed_le c3 continuous_const).inter
      ((isClosed_le c4 continuous_const).inter
      ((isClosed_le c5 continuous_const).inter
      (isClosed_le hcont.abs continuous_const)))))
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Par)) (r := 2)).subset fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith
    · have := Complex.norm_le_abs_re_add_abs_im p.2; linarith
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hCD : ∀ p ∈ S, ContDiffAt ℝ 2 Gpar p := by
    rintro p ⟨-, -, -, h4, -, h6⟩
    refine contDiffAt_Gpar (by linarith) ?_
    rw [sq_lt_one_iff_abs_lt_one]; linarith
  have hfd : ContinuousOn (fun p => ‖fderiv ℝ Gpar p‖) S := fun p hp =>
    (((hCD p hp).fderiv_right (m := 1) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨K, hK⟩ := hcpt.bddAbove_image hfd
  refine ⟨max K 1, le_max_right _ _, fun α β γ z hn hx hy hg => ?_⟩
  have hp : (((α, β, γ), z) : Par) ∈ S := by
    refine ⟨?_, ?_, ?_, hx, hy, hg⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;>
      nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
  have hd : HasFDerivAt Gpar (fderiv ℝ Gpar ((α, β, γ), z)) ((α, β, γ), z) :=
    ((hCD _ hp).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (Gmap α β γ) ((fderiv ℝ Gpar ((α, β, γ), z)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℂ)) z :=
    hd.comp z (hasFDerivAt_prodMk_right (α, β, γ) z)
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖fderiv ℝ Gpar ((α, β, γ), z)‖ ≤ K := hK ⟨_, hp, rfl⟩
  have h2 := ContinuousLinearMap.norm_inr_le_one ℝ (ℝ × ℝ × ℝ) ℂ
  have h0 : 0 ≤ ‖fderiv ℝ Gpar ((α, β, γ), z)‖ := norm_nonneg (fderiv ℝ Gpar ((α, β, γ), z))
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  rw [mul_one] at h3
  exact h3.trans (h1.trans (le_max_left _ _))

end Paper3.SqrtUpper.A.Tr
