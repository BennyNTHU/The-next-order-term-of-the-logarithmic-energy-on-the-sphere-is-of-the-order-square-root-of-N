import SqrtUpper.A.Inverse

/-!
# Node A: the charts of one lens

The wall chart of a frame `E` is `ψ z = E.Ψ(−i z)` (Archimedes' chart turned by `90°`, so that
the great circle `⟨·, E.w⟩ = 0` is the line `re z = 0` and `⟨ψ z, E.w⟫ = −re z`).

A lens of `NodeW` (`T`, `w` on `V`, between the cores `y₀ < y₁`) gives the inverse chart
`ζ ↦ ψ(T⁻¹(a ζ))` (`|a| = 1` turns the lattice of `NodeW` into the lattice of `hexAt`) on
`U = a⁻¹ T(V_b)`, `V_b = {|x| < 4D, m > C₃ρ}` (convex, inside `V`), with domain `W = a⁻¹ T(V_o)`,
`V_o = {|x| + 4ρ < 3m/10, m > (C₃ + 20)ρ}` (`3/10` instead of the `1/2` of the paper:
the side-triangle condition needs `|x| < m/√3`; the lens middle `|x| ≤ w/8 ≤ m/4` still fits). Its
strain on the hexagon at `p` is
`≤ 4C₄(ρ/w + δ) + 40D²` and its strain gradient `≤ ρ(23D + 7C₄(ρ/w² + δ'))`, `w` taken at
`T⁻¹(a p)`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A3

open SphericalLogEnergy A

/-! ## Linear algebra in `ℂ = R²` -/

/-- The determinant of a real-linear map of `ℂ`. -/
theorem det_eq (M : ℂ →L[ℝ] ℂ) :
    LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem eq_re_add_im (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp

/-- `det[P, L(M1), L(Mi)] = det M · det[P, L1, Li]`. -/
theorem triple_comp (P : Space) (L : ℂ →L[ℝ] Space) (M : ℂ →L[ℝ] ℂ) :
    tripleProduct P (L (M 1)) (L (M Complex.I)) =
      ((M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im) *
        tripleProduct P (L 1) (L Complex.I) := by
  rw [eq_re_add_im (M 1), eq_re_add_im (M Complex.I)]
  simp only [map_add, map_smul]
  unfold tripleProduct
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, smul_eq_mul]
  ring

/-- Multiplication by a complex number, as a real-linear map. -/
def mulL (a : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a

@[simp] theorem mulL_apply (a v : ℂ) : mulL a v = a * v := rfl

theorem hasFDerivAt_mul (a z : ℂ) : HasFDerivAt (fun ζ : ℂ => a * ζ) (mulL a) z :=
  (mulL a).hasFDerivAt

/-! ## The wall chart -/

/-- The wall chart `ψ z = E.Ψ(−i z)`. -/
def wallChart (E : P1.Frame) (z : ℂ) : Space := E.Ψ (-Complex.I * z)

theorem negI_im (z : ℂ) : (-Complex.I * z).im = -z.re := by simp

theorem negI_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp

/-- Its differential. -/
def dWall (E : P1.Frame) (z : ℂ) : ℂ →L[ℝ] Space := (E.dΨ (-Complex.I * z)).comp (mulL (-Complex.I))

variable (E : P1.Frame)

theorem hasFDerivAt_wall {z : ℂ} (hz : |z.re| < 1) : HasFDerivAt (wallChart E) (dWall E z) z := by
  have h1 : |(-Complex.I * z).im| < 1 := by rw [negI_im, abs_neg]; exact hz
  exact (E.hasFDerivAt_Ψ h1).comp z (hasFDerivAt_mul _ z)

theorem fderiv_wall {z : ℂ} (hz : |z.re| < 1) : fderiv ℝ (wallChart E) z = dWall E z :=
  (hasFDerivAt_wall E hz).fderiv

theorem contDiffAt_wall {z : ℂ} (hz : |z.re| < 1) : ContDiffAt ℝ 2 (wallChart E) z := by
  have h1 : |(-Complex.I * z).im| < 1 := by rw [negI_im, abs_neg]; exact hz
  exact (E.contDiffAt_Ψ h1).comp z (contDiff_const.mul contDiff_id).contDiffAt

theorem norm_wall {z : ℂ} (hz : |z.re| < 1) : ‖wallChart E z‖ = 1 := by
  have h1 : |(-Complex.I * z).im| < 1 := by rw [negI_im, abs_neg]; exact hz
  exact E.norm_Ψ h1

theorem inner_wall_w (z : ℂ) : ⟪wallChart E z, E.w⟫_ℝ = -z.re := by
  rw [wallChart, E.inner_Ψ_w, negI_im]

theorem dWall_apply (z v : ℂ) : dWall E z v = E.dΨ (-Complex.I * z) (-Complex.I * v) := by
  simp [dWall]

theorem triple_wall {z : ℂ} (hz : |z.re| < 1) :
    tripleProduct (wallChart E z) (dWall E z 1) (dWall E z Complex.I) = 1 := by
  have h1 : |(-Complex.I * z).im| < 1 := by rw [negI_im, abs_neg]; exact hz
  have h := E.triple_Ψ h1
  rw [E.fderiv_Ψ h1] at h
  rw [dWall_apply, dWall_apply, show -Complex.I * Complex.I = 1 by simp,
    show -Complex.I * (1 : ℂ) = -Complex.I by ring, map_neg]
  rw [← h, wallChart]
  unfold tripleProduct
  simp only [PiLp.neg_apply]
  ring

theorem strain_wall {z : ℂ} (hz : z.re ^ 2 ≤ 1 / 2) (v : ℂ) :
    |‖dWall E z v‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * z.re ^ 2 * ‖v‖ ^ 2 := by
  have h1 : (-Complex.I * z).im ^ 2 ≤ 1 / 2 := by rw [negI_im, neg_sq]; exact hz
  have := E.strain_Ψ h1 (-Complex.I * v)
  rw [dWall_apply]
  have hn : ‖-Complex.I * v‖ = ‖v‖ := by simp
  rw [hn, negI_im, neg_sq] at this
  exact this

theorem strain_lip_wall {z z' : ℂ} (hz : z.re ^ 2 ≤ 1 / 16) (hz' : z'.re ^ 2 ≤ 1 / 16) (v : ℂ) :
    |‖dWall E z v‖ ^ 2 - ‖dWall E z' v‖ ^ 2| ≤
      2 * |z.re - z'.re| * |z.re + z'.re| * ‖v‖ ^ 2 := by
  have h1 : (-Complex.I * z).im ^ 2 ≤ 1 / 16 := by rw [negI_im, neg_sq]; exact hz
  have h2 : (-Complex.I * z').im ^ 2 ≤ 1 / 16 := by rw [negI_im, neg_sq]; exact hz'
  have := E.strain_lip_Ψ h1 h2 (-Complex.I * v)
  rw [dWall_apply, dWall_apply]
  have hn : ‖-Complex.I * v‖ = ‖v‖ := by simp
  rw [hn, negI_im, negI_im] at this
  have e1 : |-z.re - -z'.re| = |z.re - z'.re| := by rw [← abs_neg]; ring_nf
  have e2 : |-z.re + -z'.re| = |z.re + z'.re| := by rw [← abs_neg]; ring_nf
  rw [e1, e2] at this
  exact this

/-- `‖Dψ v‖ ≤ (1 + D²)‖v‖`-type bound: `‖Dψ v‖² ≤ (1 + 2x²)‖v‖²`. -/
theorem norm_dWall_sq_le {z : ℂ} (hz : z.re ^ 2 ≤ 1 / 2) (v : ℂ) :
    ‖dWall E z v‖ ^ 2 ≤ (1 + 2 * z.re ^ 2) * ‖v‖ ^ 2 := by
  have := (abs_le.mp (strain_wall E hz v)).2
  nlinarith

theorem wall_injective {z z' : ℂ} (hz : |z.re| < 1) (hzz : |z.im - z'.im| < 2 * π)
    (h : wallChart E z = wallChart E z') : z = z' := by
  have h1 : |(-Complex.I * z).im| < 1 := by rw [negI_im, abs_neg]; exact hz
  have h2 : |(-Complex.I * z).re - (-Complex.I * z').re| < 2 * π := by
    rw [negI_re, negI_re]; exact hzz
  have := E.injective_Ψ h1 h2 h
  have h3 : Complex.I * (-Complex.I * z) = Complex.I * (-Complex.I * z') := by rw [this]
  simpa [← mul_assoc] using h3

/-! ## One lens -/

/-- One lens of a wall, with the properties delivered by `NodeW` (`D = ρ/θ`). -/
structure Lens (ρ D C₃ C₄ δ δ' s₀ : ℝ) where
  y₀ : ℝ
  y₁ : ℝ
  V : Set ℂ
  T : ℂ → ℂ
  w : ℂ → ℝ
  lt : y₀ < y₁
  span : y₁ - y₀ ≤ 16 * D
  isOpen : IsOpen V
  sub : {z : ℂ | |z.re| < 4 * D ∧ C₃ * ρ < gapDist y₀ y₁ z.im} ⊆ V
  cdT : ContDiffOn ℝ 2 T V
  cdw : ContDiffOn ℝ 1 w V
  det : ∀ z ∈ V, LinearMap.det (fderiv ℝ T z).toLinearMap = 1
  wlo : ∀ z ∈ V, gapDist y₀ y₁ z.im / 3 ≤ w z
  dw : ∀ z ∈ V, ‖fderiv ℝ w z‖ ≤ 3
  dT : ∀ z ∈ V, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C₄ * (ρ / w z + δ)
  dTs : ∀ z ∈ V, C₄ * (ρ / w z + δ) ≤ s₀ / 10
  d2T : ∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ C₄ * (ρ / w z ^ 2 + δ')

/-- Standing assumptions on the parameters. -/
structure LensParams (ρ D C₃ C₄ δ δ' s₀ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  D_le : D ≤ 1 / 100
  C₃_ge : 1 ≤ C₃
  C₄_ge : 1 ≤ C₄
  δ_nonneg : 0 ≤ δ
  δ'_nonneg : 0 ≤ δ'
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1

namespace Lens

variable {ρ D C₃ C₄ δ δ' s₀ : ℝ} (L : Lens ρ D C₃ C₄ δ δ' s₀)

/-- `V_b = {|x| < 4D, m > C₃ρ}`. -/
def Vb : Set ℂ := {z | |z.re| < 4 * D ∧ C₃ * ρ < gapDist L.y₀ L.y₁ z.im}

/-- `V_o = {|x| + 4ρ < 3m/10, m > (C₃ + 20)ρ}`. -/
def Vo : Set ℂ := {z | |z.re| + 4 * ρ < 3 / 10 * gapDist L.y₀ L.y₁ z.im ∧
  (C₃ + 20) * ρ < gapDist L.y₀ L.y₁ z.im}

theorem gap_le (t : ℝ) : gapDist L.y₀ L.y₁ t ≤ (L.y₁ - L.y₀) / 2 := by
  unfold gapDist
  rcases le_total (t - L.y₀) (L.y₁ - t) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem gap_lip (t t' : ℝ) : gapDist L.y₀ L.y₁ t' ≥ gapDist L.y₀ L.y₁ t - |t - t'| := by
  unfold gapDist
  have h1 := le_abs_self (t - t')
  have h2 := neg_abs_le (t - t')
  rcases le_total (t' - L.y₀) (L.y₁ - t') with h | h
  · rw [min_eq_left h]; linarith [min_le_left (t - L.y₀) (L.y₁ - t)]
  · rw [min_eq_right h]; linarith [min_le_right (t - L.y₀) (L.y₁ - t)]

theorem gap_eq (t : ℝ) : gapDist L.y₀ L.y₁ t = min (t - L.y₀) (L.y₁ - t) := rfl

theorem continuous_gap : Continuous (fun z : ℂ => gapDist L.y₀ L.y₁ z.im) := by
  unfold gapDist; fun_prop

theorem isOpen_Vb : IsOpen L.Vb := by
  apply IsOpen.inter
  · exact isOpen_lt (f := fun z : ℂ => |z.re|) (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const L.continuous_gap

theorem convex_Vb : Convex ℝ L.Vb := by
  have e : L.Vb = {z : ℂ | Complex.reCLM z < 4 * D} ∩ {z : ℂ | -(4 * D) < Complex.reCLM z} ∩
      ({z : ℂ | L.y₀ + C₃ * ρ < Complex.imCLM z} ∩ {z : ℂ | Complex.imCLM z < L.y₁ - C₃ * ρ}) := by
    ext z
    simp only [Vb, gapDist, mem_setOf_eq, mem_inter_iff, abs_lt, lt_min_iff,
      Complex.reCLM_apply, Complex.imCLM_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, h1⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, h1⟩, by linarith, by linarith⟩
  rw [e]
  exact ((convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _).inter
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _)).inter
    ((convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear _).inter
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear _))

variable (hP : LensParams ρ D C₃ C₄ δ δ' s₀)
include hP

theorem gap_pos_of_Vb {z : ℂ} (hz : z ∈ L.Vb) : 0 < gapDist L.y₀ L.y₁ z.im :=
  lt_of_le_of_lt (by nlinarith [hP.ρ_pos, hP.C₃_ge]) hz.2

theorem w_pos {z : ℂ} (hz : z ∈ L.Vb) : 0 < L.w z := by
  have := L.wlo z (L.sub hz)
  have := L.gap_pos_of_Vb hP hz
  linarith

theorem w_ge {z : ℂ} (hz : z ∈ L.Vb) : 10 * ρ ≤ L.w z := by
  have hw := L.w_pos hP hz
  have h1 := L.dTs z (L.sub hz)
  have h2 : ρ / L.w z ≤ C₄ * (ρ / L.w z + δ) := by
    have : 0 ≤ ρ / L.w z := div_nonneg hP.ρ_pos.le hw.le
    nlinarith [hP.C₄_ge, hP.δ_nonneg]
  have h3 : ρ / L.w z ≤ 1 / 10 := by linarith [hP.s₀_le]
  rw [div_le_iff₀ hw] at h3
  linarith

theorem im_mem {z : ℂ} (hz : z ∈ L.Vb) : L.y₀ < z.im ∧ z.im < L.y₁ := by
  have h := L.gap_pos_of_Vb hP hz
  simp only [gapDist, lt_min_iff] at h
  constructor <;> linarith [h.1, h.2]

theorem re_lt_one {z : ℂ} (hz : z ∈ L.Vb) : |z.re| < 1 := by
  have := hz.1; linarith [hP.D_le]

omit hP in
theorem re_sq_le {z : ℂ} (hz : z ∈ L.Vb) : z.re ^ 2 ≤ 16 * D ^ 2 := by
  have h := hz.1
  have h0 : 0 ≤ |z.re| := abs_nonneg _
  have : |z.re| ^ 2 ≤ (4 * D) ^ 2 := by nlinarith
  rw [sq_abs] at this; linarith

theorem nearId : NearId L.T L.Vb where
  isOpen := L.isOpen_Vb
  convex := L.convex_Vb
  contDiff := L.cdT.mono L.sub
  near := fun z hz => (L.dT z (L.sub hz)).trans ((L.dTs z (L.sub hz)).trans
    (by linarith [hP.s₀_le]))

omit hP in
theorem Vo_sub_Vb_ball (_hC : 1 ≤ C₃) (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ L.Vo) :
    ball z (4 * ρ) ⊆ L.Vb := by
  intro z' hz'
  rw [mem_ball, dist_eq_norm] at hz'
  have hre : |z'.re - z.re| < 4 * ρ :=
    lt_of_le_of_lt (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) hz'
  have him : |z.im - z'.im| < 4 * ρ := by
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _) hz'
  have hg := L.gap_lip z.im z'.im
  have hgl := L.gap_le z.im
  have hsp := L.span
  refine ⟨?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub z'.re z.re
    linarith [hz.1, L.lt]
  · nlinarith [hz.2]

theorem Vo_sub_Vb : L.Vo ⊆ L.Vb := fun z hz =>
  L.Vo_sub_Vb_ball hP.C₃_ge hP.ρ_pos hz (mem_ball_self (by linarith [hP.ρ_pos]))

/-- The chart domain `U = a⁻¹ T(V_b)`. -/
def U (a : ℂ) : Set ℂ := {ζ | a * ζ ∈ L.T '' L.Vb}

/-- The domain `W = a⁻¹ T(V_o)`. -/
def W (a : ℂ) : Set ℂ := {ζ | a * ζ ∈ L.T '' L.Vo}

/-- The inverse chart `ζ ↦ ψ(T⁻¹(a ζ))`. -/
def chart (a : ℂ) (ζ : ℂ) : Space := wallChart E ((L.nearId hP).inv (a * ζ))

theorem W_sub_U (a : ℂ) : L.W a ⊆ L.U a := fun _ hζ => image_mono (L.Vo_sub_Vb hP) hζ

theorem inv_mem_Vb {a ζ : ℂ} (hζ : ζ ∈ L.U a) : (L.nearId hP).inv (a * ζ) ∈ L.Vb :=
  (L.nearId hP).inv_mem hζ

theorem inv_mem_Vo {a ζ : ℂ} (hζ : ζ ∈ L.W a) : (L.nearId hP).inv (a * ζ) ∈ L.Vo := by
  obtain ⟨z, hz, hzζ⟩ := hζ
  rw [← hzζ, (L.nearId hP).inv_apply (L.Vo_sub_Vb hP hz)]
  exact hz

theorem isOpen_U (a : ℂ) : IsOpen (L.U a) :=
  (L.nearId hP).isOpen_image.preimage (continuous_const.mul continuous_id)

theorem hasFDerivAt_chart {a ζ : ℂ} (hζ : ζ ∈ L.U a) :
    HasFDerivAt (L.chart E hP a)
      ((dWall E ((L.nearId hP).inv (a * ζ))).comp
        ((((L.nearId hP).dEquiv (L.inv_mem_Vb hP hζ)).symm : ℂ →L[ℝ] ℂ).comp (mulL a))) ζ := by
  have h1 := hasFDerivAt_wall E (L.re_lt_one hP (L.inv_mem_Vb hP hζ))
  have h2 := (L.nearId hP).hasFDerivAt_inv hζ
  have h3 := hasFDerivAt_mul a ζ
  exact h1.comp ζ (h2.comp ζ h3)

theorem contDiffOn_chart (a : ℂ) : ContDiffOn ℝ 2 (L.chart E hP a) (L.U a) := by
  intro ζ hζ
  have h1 := contDiffAt_wall E (L.re_lt_one hP (L.inv_mem_Vb hP hζ))
  have h2 := (L.nearId hP).contDiffAt_inv hζ
  have h3 : ContDiffAt ℝ 2 (fun ζ : ℂ => a * ζ) ζ := (contDiff_const.mul contDiff_id).contDiffAt
  exact (h1.comp ζ (h2.comp ζ h3)).contDiffWithinAt

theorem injOn_chart {a : ℂ} (ha : a ≠ 0) : InjOn (L.chart E hP a) (L.U a) := by
  intro ζ hζ ζ' hζ' h
  have hz := L.inv_mem_Vb hP hζ
  have hz' := L.inv_mem_Vb hP hζ'
  have h1 := L.im_mem hP hz
  have h2 := L.im_mem hP hz'
  have hsp := L.span
  have hD := hP.D_le
  have hpi : (16 : ℝ) * D < 2 * π := by nlinarith [pi_gt_three]
  have hzz := wall_injective E (L.re_lt_one hP hz) (by
    rw [abs_lt]; constructor <;> linarith) h
  have e1 := (L.nearId hP).apply_inv hζ
  have e2 := (L.nearId hP).apply_inv hζ'
  rw [hzz, e2] at e1
  exact mul_left_cancel₀ ha e1.symm

theorem norm_chart {a ζ : ℂ} (hζ : ζ ∈ L.U a) : ‖L.chart E hP a ζ‖ = 1 :=
  norm_wall E (L.re_lt_one hP (L.inv_mem_Vb hP hζ))

omit hP in
theorem det_mulL {a : ℂ} (ha : ‖a‖ = 1) :
    (mulL a 1).re * (mulL a Complex.I).im - (mulL a Complex.I).re * (mulL a 1).im = 1 := by
  have h : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at this
    nlinarith
  simp only [mulL_apply, mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith

theorem area_chart {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ L.U a) :
    tripleProduct (L.chart E hP a ζ) (fderiv ℝ (L.chart E hP a) ζ 1)
      (fderiv ℝ (L.chart E hP a) ζ Complex.I) = 1 := by
  rw [(L.hasFDerivAt_chart E hP hζ).fderiv]
  set z := (L.nearId hP).inv (a * ζ)
  have hz := L.inv_mem_Vb hP hζ
  set e := (L.nearId hP).dEquiv hz
  set M : ℂ →L[ℝ] ℂ := ((e.symm : ℂ →L[ℝ] ℂ).comp (mulL a))
  show tripleProduct (wallChart E z) (dWall E z (M 1)) (dWall E z (M Complex.I)) = 1
  rw [triple_comp (wallChart E z) (dWall E z) M, triple_wall E (L.re_lt_one hP hz), mul_one]
  -- the determinant of `M`
  have hdet : LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have hT : LinearMap.det ((e : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := L.det z (L.sub hz)
    have hid : ((e : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.id := by
      ext v; simp
    have h1 : LinearMap.det ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := by
      have := congrArg LinearMap.det hid
      rw [LinearMap.det_comp, LinearMap.det_id, hT, one_mul] at this
      exact this
    have e2 : (M : ℂ →ₗ[ℝ] ℂ) =
        ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((mulL a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := rfl
    rw [e2, LinearMap.det_comp, h1, one_mul, det_eq]
    exact det_mulL ha
  rw [det_eq] at hdet
  simpa [M] using hdet

omit hP in
theorem norm_dWall_le {z : ℂ} (hz : z.re ^ 2 ≤ 1 / 400) (v : ℂ) :
    ‖dWall E z v‖ ≤ 101 / 100 * ‖v‖ := by
  have h := norm_dWall_sq_le E (z := z) (by linarith) v
  have h2 : ‖dWall E z v‖ ^ 2 ≤ (101 / 100 * ‖v‖) ^ 2 := by
    have := sq_nonneg ‖v‖
    nlinarith
  nlinarith [norm_nonneg (dWall E z v), norm_nonneg v]

theorem re_sq_small {z : ℂ} (hz : z ∈ L.Vb) : z.re ^ 2 ≤ 1 / 400 := by
  have := L.re_sq_le hz
  have hD := hP.D_le
  have hD0 : 0 ≤ D := by
    have := hz.1; have := abs_nonneg z.re; linarith
  nlinarith

theorem fderiv_chart_apply {a ζ : ℂ} (hζ : ζ ∈ L.U a) (v : ℂ) :
    fderiv ℝ (L.chart E hP a) ζ v = dWall E ((L.nearId hP).inv (a * ζ))
      (((L.nearId hP).dEquiv (L.inv_mem_Vb hP hζ)).symm (a * v)) := by
  rw [(L.hasFDerivAt_chart E hP hζ).fderiv]
  simp

theorem norm_fderiv_chart {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ L.U a) :
    ‖fderiv ℝ (L.chart E hP a) ζ‖ ≤ 6 / 5 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [L.fderiv_chart_apply E hP hζ]
  have hz := L.inv_mem_Vb hP hζ
  have h1 := norm_dWall_le E (L.re_sq_small hP hz)
    (((L.nearId hP).dEquiv hz).symm (a * v))
  have h2 := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v)
  have h3 : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  rw [h3] at h2
  have : ‖((L.nearId hP).dEquiv hz).symm (a * v)‖ ≤ 10 / 9 * ‖v‖ := h2
  nlinarith [norm_nonneg v]

theorem ball_subset_U {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ L.W a) :
    ball ζ (2 * ρ) ⊆ L.U a := by
  obtain ⟨z₀, hz₀, hz₀ζ⟩ := hζ
  have hρ := hP.ρ_pos
  have hcl : closedBall z₀ (39 / 10 * ρ) ⊆ L.Vb := fun x hx =>
    L.Vo_sub_Vb_ball hP.C₃_ge hρ hz₀ (by
      rw [mem_closedBall] at hx; rw [mem_ball]; linarith)
  have hT := (L.nearId hP).ball_subset (by positivity) hcl
  intro ζ' hζ'
  apply hT
  rw [mem_closedBall, hz₀ζ, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul, ← dist_eq_norm]
  rw [mem_ball] at hζ'
  linarith

omit hP in
theorem w_lip {z z' : ℂ} (hz : z ∈ L.Vb) (hz' : z' ∈ L.Vb) : |L.w z - L.w z'| ≤ 3 * ‖z - z'‖ := by
  have hd : ∀ x ∈ L.Vb, DifferentiableAt ℝ L.w x := fun x hx =>
    (L.cdw.contDiffAt (L.isOpen.mem_nhds (L.sub hx))).differentiableAt one_ne_zero
  have := L.convex_Vb.norm_image_sub_le_of_norm_fderiv_le hd
    (fun x hx => L.dw x (L.sub hx)) hz' hz
  rwa [Real.norm_eq_abs] at this

/-- The strain of the cell at `p`. -/
def sL (a p : ℂ) : ℝ := 4 * C₄ * (ρ / |L.w ((L.nearId hP).inv (a * p))| + δ) + 40 * D ^ 2

/-- The strain gradient of the cell at `p`. -/
def oL (a p : ℂ) : ℝ :=
  ρ * (23 * D + 7 * C₄ * (ρ / |L.w ((L.nearId hP).inv (a * p))| ^ 2 + δ'))

omit hP in
include L in
theorem D_nonneg : 0 ≤ D := by
  have := L.span; have := L.lt; linarith

theorem sL_nonneg (a p : ℂ) : 0 ≤ L.sL hP a p := by
  have := hP.C₄_ge; have := hP.δ_nonneg; have := hP.ρ_pos
  unfold sL; positivity

theorem oL_nonneg (a p : ℂ) : 0 ≤ L.oL hP a p := by
  have := hP.C₄_ge; have := hP.δ'_nonneg; have := hP.ρ_pos; have := L.D_nonneg
  unfold oL; positivity

/-- Points of a cell are within `8ρ/9` of the preimage of its centre. -/
theorem cell_close {A : ℝ} (hA : 0 < A) (hρA : rhoOf A = ρ) {a p ζ : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) (hζ : ζ ∈ hexAt A p) :
    ‖(L.nearId hP).inv (a * ζ) - (L.nearId hP).inv (a * p)‖ ≤ 8 / 9 * ρ := by
  have h1 := (L.nearId hP).inv_lip (L.W_sub_U hP a (hW hζ))
    (L.W_sub_U hP a (hW (P1.self_mem_hexAt A p)))
  have h2 := P1.norm_sub_le_of_mem_hexAt hA hζ
  rw [← mul_sub, norm_mul, ha, one_mul] at h1
  rw [hρA] at h2
  linarith

theorem w_cell {A : ℝ} (hA : 0 < A) (hρA : rhoOf A = ρ) {a p ζ : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) (hζ : ζ ∈ hexAt A p) :
    11 / 15 * L.w ((L.nearId hP).inv (a * p)) ≤ L.w ((L.nearId hP).inv (a * ζ)) := by
  have hp := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW (P1.self_mem_hexAt A p)))
  have hz := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW hζ))
  have h1 := L.cell_close hP hA hρA ha hW hζ
  have h2 := L.w_lip hz hp
  have h3 := L.w_ge hP hp
  have := (abs_le.mp h2).1
  linarith

theorem strain_chart {A : ℝ} (hA : 0 < A) (hρA : rhoOf A = ρ) {a p : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) {ζ : ℂ} (hζ : ζ ∈ hexAt A p) (v : ℂ) :
    |‖fderiv ℝ (L.chart E hP a) ζ v‖ ^ 2 - ‖v‖ ^ 2| ≤ L.sL hP a p * ‖v‖ ^ 2 := by
  have hζU := L.W_sub_U hP a (hW hζ)
  rw [L.fderiv_chart_apply E hP hζU]
  set zp := (L.nearId hP).inv (a * p)
  set z := (L.nearId hP).inv (a * ζ)
  have hz : z ∈ L.Vb := L.inv_mem_Vb hP hζU
  have hzp : zp ∈ L.Vb := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW (P1.self_mem_hexAt A p)))
  set e := (L.nearId hP).dEquiv hz
  set u := e.symm (a * v)
  have hav : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  have hwp := L.w_ge hP hzp
  have hwp0 := L.w_pos hP hzp
  have hwz := L.w_cell hP hA hρA ha hW hζ
  have hρ := hP.ρ_pos
  have hC := hP.C₄_ge
  have hδ := hP.δ_nonneg
  -- `η = ‖DT − I‖`
  set η := ‖fderiv ℝ L.T z - ContinuousLinearMap.id ℝ ℂ‖
  have hη : η ≤ 15 / 11 * (C₄ * (ρ / L.w zp + δ)) := by
    have h1 := L.dT z (L.sub hz)
    have h2 : ρ / L.w z ≤ 15 / 11 * (ρ / L.w zp) := by
      have := div_le_div_of_nonneg_left hρ.le (by positivity) hwz
      refine this.trans_eq ?_
      show ρ / (11 / 15 * L.w zp) = _
      field_simp
    have h3 : 0 ≤ ρ / L.w zp := by positivity
    nlinarith
  have hu : ‖u‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hu2 : ‖u - a * v‖ ≤ 10 / 9 * η * ‖v‖ := by
    have := nearEquiv_symm_sub _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hA1 : |‖dWall E z u‖ ^ 2 - ‖u‖ ^ 2| ≤ 32 * D ^ 2 * ‖u‖ ^ 2 := by
    have := strain_wall E (z := z) (by linarith [L.re_sq_small hP hz]) u
    have h2 := L.re_sq_le hz
    have := sq_nonneg ‖u‖
    nlinarith
  have hA4 : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 10 / 9 * η * ‖v‖ * (19 / 9 * ‖v‖) := by
    have h1 : |‖u‖ - ‖v‖| ≤ 10 / 9 * η * ‖v‖ := by
      have := abs_norm_sub_norm_le u (a * v); rw [hav] at this; exact this.trans hu2
    have h2 : ‖u‖ + ‖v‖ ≤ 19 / 9 * ‖v‖ := by linarith
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hfin : |‖dWall E z u‖ ^ 2 - ‖v‖ ^ 2| ≤
      32 * D ^ 2 * ‖u‖ ^ 2 + 10 / 9 * η * ‖v‖ * (19 / 9 * ‖v‖) := by
    have := abs_add_le (‖dWall E z u‖ ^ 2 - ‖u‖ ^ 2) (‖u‖ ^ 2 - ‖v‖ ^ 2)
    rw [show ‖dWall E z u‖ ^ 2 - ‖u‖ ^ 2 + (‖u‖ ^ 2 - ‖v‖ ^ 2) =
      ‖dWall E z u‖ ^ 2 - ‖v‖ ^ 2 by ring] at this
    linarith
  refine hfin.trans ?_
  have hu' : ‖u‖ ^ 2 ≤ 100 / 81 * ‖v‖ ^ 2 := by
    have := norm_nonneg u; nlinarith
  unfold sL
  rw [abs_of_pos hwp0]
  have hv := sq_nonneg ‖v‖
  have hD2 := sq_nonneg D
  have hη0 : 0 ≤ η := norm_nonneg _
  nlinarith

theorem strain_lip_chart {A : ℝ} (hA : 0 < A) (hρA : rhoOf A = ρ) {a p : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) {ζ ζ' : ℂ} (hζ : ζ ∈ hexAt A p) (hζ' : ζ' ∈ hexAt A p) (v : ℂ) :
    |‖fderiv ℝ (L.chart E hP a) ζ v‖ ^ 2 - ‖fderiv ℝ (L.chart E hP a) ζ' v‖ ^ 2| ≤
      L.oL hP a p / rhoOf A * ‖ζ - ζ'‖ * ‖v‖ ^ 2 := by
  have hζU := L.W_sub_U hP a (hW hζ)
  have hζU' := L.W_sub_U hP a (hW hζ')
  rw [L.fderiv_chart_apply E hP hζU, L.fderiv_chart_apply E hP hζU']
  set zp := (L.nearId hP).inv (a * p)
  set z := (L.nearId hP).inv (a * ζ)
  set z' := (L.nearId hP).inv (a * ζ')
  have hz : z ∈ L.Vb := L.inv_mem_Vb hP hζU
  have hz' : z' ∈ L.Vb := L.inv_mem_Vb hP hζU'
  have hzp : zp ∈ L.Vb := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW (P1.self_mem_hexAt A p)))
  set e := (L.nearId hP).dEquiv hz
  set e' := (L.nearId hP).dEquiv hz'
  set u := e.symm (a * v)
  set u' := e'.symm (a * v)
  have hav : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  have hwp := L.w_ge hP hzp
  have hwp0 := L.w_pos hP hzp
  have hρ := hP.ρ_pos
  have hC := hP.C₄_ge
  have hδ' := hP.δ'_nonneg
  have hD := L.D_nonneg
  have hzz : ‖z - z'‖ ≤ 10 / 9 * ‖ζ - ζ'‖ := by
    have := (L.nearId hP).inv_lip hζU hζU'
    rwa [← mul_sub, norm_mul, ha, one_mul] at this
  have hzzp := L.cell_close hP hA hρA ha hW hζ
  have hzzp' := L.cell_close hP hA hρA ha hW hζ'
  have hu : ‖u‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hu' : ‖u'‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz') (a * v); rwa [hav] at this
  -- the second derivative of `T` near `zp`
  set M₂ := 100 / 49 * (C₄ * (ρ / L.w zp ^ 2 + δ')) with hM₂def
  have hK : ∀ x ∈ L.Vb ∩ ball zp ρ, ‖fderiv ℝ (fderiv ℝ L.T) x‖ ≤ M₂ := by
    intro x hx
    have hxz := hx.2
    rw [mem_ball, dist_eq_norm] at hxz
    have h1 := L.w_lip hx.1 hzp
    have h2 : 7 / 10 * L.w zp ≤ L.w x := by
      have := (abs_le.mp h1).1; linarith
    have h3 : ρ / L.w x ^ 2 ≤ 100 / 49 * (ρ / L.w zp ^ 2) := by
      have := div_le_div_of_nonneg_left hρ.le (by positivity)
        (pow_le_pow_left₀ (by positivity) h2 2)
      refine this.trans_eq ?_
      field_simp; norm_num
    refine (L.d2T x (L.sub hx.1)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ C₄)
    have h6 := mul_nonneg (by linarith : (0:ℝ) ≤ C₄) hδ'
    rw [hM₂def]
    nlinarith
  have hDT : ‖fderiv ℝ L.T z - fderiv ℝ L.T z'‖ ≤ M₂ * ‖z - z'‖ := by
    have hconv : Convex ℝ (L.Vb ∩ ball zp ρ) := L.convex_Vb.inter (convex_ball _ _)
    have hd : ∀ x ∈ L.Vb ∩ ball zp ρ, DifferentiableAt ℝ (fderiv ℝ L.T) x := by
      intro x hx
      have h1 : ContDiffAt ℝ 2 L.T x := L.cdT.contDiffAt (L.isOpen.mem_nhds (L.sub hx.1))
      exact (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hzb : z ∈ L.Vb ∩ ball zp ρ := ⟨hz, by rw [mem_ball, dist_eq_norm]; linarith⟩
    have hzb' : z' ∈ L.Vb ∩ ball zp ρ := ⟨hz', by rw [mem_ball, dist_eq_norm]; linarith⟩
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hd hK hzb' hzb
  -- `u − u'`
  have huu : ‖u - u'‖ ≤ 10 / 9 * (M₂ * ‖z - z'‖) * (10 / 9 * ‖v‖) := by
    have e1 : (e' : ℂ →L[ℝ] ℂ) u' = a * v := e'.apply_symm_apply (a * v)
    have e2 : u - u' = e.symm (((e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)) u') := by
      rw [sub_apply, map_sub, e1]
      have : e.symm ((e : ℂ →L[ℝ] ℂ) u') = u' := e.symm_apply_apply u'
      rw [this]
    rw [e2]
    refine (nearEquiv_symm_le _ ((L.nearId hP).near _ hz) _).trans ?_
    have h3 : ‖((e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)) u'‖ ≤
        ‖(e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)‖ * ‖u'‖ := ContinuousLinearMap.le_opNorm _ _
    have h4 : ‖(e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)‖ ≤ M₂ * ‖z - z'‖ := by
      rw [norm_sub_rev]; exact hDT
    have h5 : 0 ≤ M₂ * ‖z - z'‖ := (norm_nonneg _).trans h4
    have := mul_le_mul h4 hu' (norm_nonneg _) h5
    linarith
  -- the two terms
  have hsm := L.re_sq_small hP hz
  have hsm' := L.re_sq_small hP hz'
  have hT1 : |‖dWall E z u‖ ^ 2 - ‖dWall E z' u‖ ^ 2| ≤ 16 * D * ‖z - z'‖ * ‖u‖ ^ 2 := by
    have h1 := strain_lip_wall E (z := z) (z' := z') (by linarith) (by linarith) u
    have h2 : |z.re - z'.re| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have h3 : |z.re + z'.re| ≤ 8 * D := by
      have := hz.1; have := hz'.1
      exact (abs_add_le _ _).trans (by linarith)
    refine h1.trans ?_
    have := sq_nonneg ‖u‖
    have := abs_nonneg (z.re - z'.re); have := abs_nonneg (z.re + z'.re)
    calc 2 * |z.re - z'.re| * |z.re + z'.re| * ‖u‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (8 * D) * ‖u‖ ^ 2 := by gcongr
      _ = 16 * D * ‖z - z'‖ * ‖u‖ ^ 2 := by ring
  have hT2 : |‖dWall E z' u‖ ^ 2 - ‖dWall E z' u'‖ ^ 2| ≤
      101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * ‖u - u'‖) := by
    have h1 := norm_dWall_le E hsm' u
    have h2 := norm_dWall_le E hsm' u'
    have h3 := norm_dWall_le E hsm' (u - u')
    rw [map_sub] at h3
    rw [show ‖dWall E z' u‖ ^ 2 - ‖dWall E z' u'‖ ^ 2 =
      (‖dWall E z' u‖ + ‖dWall E z' u'‖) * (‖dWall E z' u‖ - ‖dWall E z' u'‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have h4 := abs_norm_sub_norm_le (dWall E z' u) (dWall E z' u')
    have h5 : ‖dWall E z' u‖ + ‖dWall E z' u'‖ ≤ 101 / 100 * (20 / 9 * ‖v‖) := by
      linarith
    exact mul_le_mul h5 (h4.trans h3) (abs_nonneg _) (by positivity)
  have htot := abs_add_le (‖dWall E z u‖ ^ 2 - ‖dWall E z' u‖ ^ 2)
    (‖dWall E z' u‖ ^ 2 - ‖dWall E z' u'‖ ^ 2)
  rw [show ‖dWall E z u‖ ^ 2 - ‖dWall E z' u‖ ^ 2 + (‖dWall E z' u‖ ^ 2 - ‖dWall E z' u'‖ ^ 2) =
    ‖dWall E z u‖ ^ 2 - ‖dWall E z' u'‖ ^ 2 by ring] at htot
  refine htot.trans ?_
  unfold oL
  rw [abs_of_pos hwp0, hρA, mul_div_cancel_left₀ _ hρ.ne']
  have hu2 : ‖u‖ ^ 2 ≤ 100 / 81 * ‖v‖ ^ 2 := by have := norm_nonneg u; nlinarith
  have hM : 0 ≤ M₂ := by positivity
  have hv := norm_nonneg v
  have hz0 := norm_nonneg (z - z')
  have hζ0 := norm_nonneg (ζ - ζ')
  have hb1 : 16 * D * ‖z - z'‖ * ‖u‖ ^ 2 ≤ 16 * D * (10 / 9 * ‖ζ - ζ'‖) * (100 / 81 * ‖v‖ ^ 2) := by
    gcongr
  have hb2 : 101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * ‖u - u'‖) ≤
      101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * (10 / 9 * (M₂ * (10 / 9 * ‖ζ - ζ'‖)) *
        (10 / 9 * ‖v‖))) := by
    gcongr
    refine huu.trans ?_
    gcongr
  set X := C₄ * (ρ / L.w zp ^ 2 + δ') with hXdef
  have hX : 0 ≤ X := by positivity
  set d := ‖ζ - ζ'‖
  set V := ‖v‖
  have e1 : 16 * D * (10 / 9 * d) * (100 / 81 * V ^ 2) = 16000 / 729 * (D * (d * V ^ 2)) := by ring
  have e2 : 101 / 100 * (20 / 9 * V) * (101 / 100 * (10 / 9 * (M₂ * (10 / 9 * d)) *
      (10 / 9 * V))) = 2040200 / 321489 * (X * (d * V ^ 2)) := by rw [hM₂def]; ring
  have e3 : (23 * D + 7 * C₄ * (ρ / L.w zp ^ 2 + δ')) * d * V ^ 2 =
      23 * (D * (d * V ^ 2)) + 7 * (X * (d * V ^ 2)) := by
    rw [hXdef]; ring
  have m1 : 0 ≤ D * (d * V ^ 2) := by positivity
  have m2 : 0 ≤ X * (d * V ^ 2) := by positivity
  rw [e3]
  linarith

end Lens

end Paper3.SqrtUpper.A3
