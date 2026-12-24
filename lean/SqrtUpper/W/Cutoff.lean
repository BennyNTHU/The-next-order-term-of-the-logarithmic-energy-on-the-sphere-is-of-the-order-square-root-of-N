import Mathlib

/-!
# Node W: the cut-off `G = χ(x/𝑤(Y)) · S`

For a lens `Y₀ < Y < Y₁` with width `𝑤(Y) = (Y − Y₀)(Y₁ − Y)/(Y₁ − Y₀)` and a function `S`
on the strip `{|x| < r, Y₀ < Y < Y₁}` with the scale-correct bounds
`|S| ≤ A𝑤` (where `|x| ≤ 𝑤`), `‖DS‖ ≤ A`, `‖D²S‖ 𝑤 ≤ A`, `‖D³S‖ 𝑤² ≤ A`,
the product `G = χ(x/𝑤(Y)) · S` satisfies the same derivative bounds with an absolute
constant, vanishes (with its first derivative) for `x ≤ −𝑤/8` and agrees with `S`
(with its first derivative) for `x ≥ 𝑤/8`.

Proof: the cut-off factor is `Ψ ∘ L`, where `Ψ(z) = χ(re z / im z)` on `{im z > 0}` and
`L(v) = (v.re + i·𝑤(v.im)) / 𝑤(u.im)` is rescaled at the point `u`; `L(u)` lies in the fixed
compact disc `‖z − i‖ ≤ 1/2`, so Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`) gives
`‖Dʲ(χ∘h)(u)‖ ≲ 𝑤(u.im)^{-j}`, and Leibniz (`norm_iteratedFDerivWithin_mul_le`) finishes.
-/

noncomputable section

open Real Set Filter Topology

namespace Paper3.SqrtUpper.W

/-- The lens width `𝑤(Y) = (Y − Y₀)(Y₁ − Y)/(Y₁ − Y₀)`. -/
def lensW (Y₀ Y₁ Y : ℝ) : ℝ := (Y - Y₀) * (Y₁ - Y) / (Y₁ - Y₀)
/-- The cut-off `χ`: `0` on `(−∞, −1/8]`, `1` on `[1/8, ∞)`. -/
def chiW (t : ℝ) : ℝ := Real.smoothTransition (4 * t + 1 / 2)
/-- `G(u) = χ(x/𝑤(Y)) · S(u)`, `u = x + iY`. -/
def cutoffMul (Y₀ Y₁ : ℝ) (S : ℂ → ℝ) (u : ℂ) : ℝ := chiW (u.re / lensW Y₀ Y₁ u.im) * S u
/-- The open strip `{|x| < r, Y₀ < Y < Y₁}`. -/
def lensStrip (Y₀ Y₁ r : ℝ) : Set ℂ := {u | |u.re| < r ∧ Y₀ < u.im ∧ u.im < Y₁}

/-! ## The lens width -/

section lens

variable {Y₀ Y₁ Y : ℝ}

theorem lensW_pos (hY : Y ∈ Ioo Y₀ Y₁) : 0 < lensW Y₀ Y₁ Y := by
  obtain ⟨h₀, h₁⟩ := hY
  unfold lensW
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem lensW_le_min (h : Y₀ < Y₁) : lensW Y₀ Y₁ Y ≤ min (Y - Y₀) (Y₁ - Y) := by
  have hℓ : 0 < Y₁ - Y₀ := by linarith
  unfold lensW
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hℓ]; nlinarith [sq_nonneg (Y - Y₀)]
  · rw [div_le_iff₀ hℓ]; nlinarith [sq_nonneg (Y₁ - Y)]

theorem min_le_two_lensW (h : Y₀ < Y₁) (hY : Y ∈ Icc Y₀ Y₁) :
    min (Y - Y₀) (Y₁ - Y) ≤ 2 * lensW Y₀ Y₁ Y := by
  obtain ⟨h₀, h₁⟩ := hY
  have hℓ : 0 < Y₁ - Y₀ := by linarith
  unfold lensW
  rw [mul_div_assoc', le_div_iff₀ hℓ]
  rcases le_total (Y - Y₀) (Y₁ - Y) with hab | hab
  · rw [min_eq_left hab]; nlinarith
  · rw [min_eq_right hab]; nlinarith

theorem lensW_le_quarter (h : Y₀ < Y₁) : lensW Y₀ Y₁ Y ≤ (Y₁ - Y₀) / 4 := by
  have hℓ : 0 < Y₁ - Y₀ := by linarith
  unfold lensW
  rw [div_le_iff₀ hℓ]
  nlinarith [sq_nonneg (Y - Y₀ - (Y₁ - Y))]

theorem hasDerivAt_lensW (Y₀ Y₁ Y : ℝ) :
    HasDerivAt (lensW Y₀ Y₁) ((Y₁ + Y₀ - 2 * Y) / (Y₁ - Y₀)) Y := by
  have h := (((hasDerivAt_id' Y).sub_const Y₀).mul ((hasDerivAt_id' Y).const_sub Y₁)).div_const
    (Y₁ - Y₀)
  exact h.congr_deriv (by ring)

theorem abs_deriv_lensW_le (h : Y₀ < Y₁) (hY : Y ∈ Icc Y₀ Y₁) :
    |(Y₁ + Y₀ - 2 * Y) / (Y₁ - Y₀)| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hY
  have hℓ : 0 < Y₁ - Y₀ := by linarith
  rw [abs_div, abs_of_pos hℓ, div_le_one hℓ, abs_le]
  constructor <;> linarith

theorem contDiff_lensW {n : WithTop ℕ∞} : ContDiff ℝ n (lensW Y₀ Y₁) := by
  unfold lensW
  fun_prop

end lens

/-! ## The cut-off `χ` -/

theorem chiW_of_le {t : ℝ} (ht : t ≤ -1 / 8) : chiW t = 0 := by
  unfold chiW
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chiW_of_ge {t : ℝ} (ht : 1 / 8 ≤ t) : chiW t = 1 := by
  unfold chiW
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem chiW_nonneg (t : ℝ) : 0 ≤ chiW t := Real.smoothTransition.nonneg _

theorem chiW_le_one (t : ℝ) : chiW t ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_chiW {n : ℕ∞} : ContDiff ℝ n chiW := by
  unfold chiW
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-! ## Smoothness of the coordinates and of the strip -/

theorem contDiff_re' {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℂ => z.re) :=
  Complex.reCLM.contDiff

theorem contDiff_im' {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℂ => z.im) :=
  Complex.imCLM.contDiff

theorem isOpen_lensStrip (Y₀ Y₁ r : ℝ) : IsOpen (lensStrip Y₀ Y₁ r) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-! ## The homogeneous cut-off `Ψ(z) = χ(re z / im z)` on the upper half-plane -/

/-- The open upper half-plane `{im z > 0}`. -/
def upperHalf : Set ℂ := {z | 0 < z.im}

/-- `Ψ(z) = χ(re z / im z)`. -/
def psiW (z : ℂ) : ℝ := chiW (z.re / z.im)

theorem isOpen_upperHalf : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem contDiffOn_psiW : ContDiffOn ℝ 3 psiW upperHalf := by
  have h1 : ContDiffOn ℝ 3 (fun z : ℂ => z.re / z.im) upperHalf :=
    contDiff_re'.contDiffOn.div contDiff_im'.contDiffOn (fun z hz => ne_of_gt hz)
  exact (contDiff_chiW (n := 3)).comp_contDiffOn h1

theorem closedBall_I_subset_upperHalf : Metric.closedBall Complex.I (1 / 2) ⊆ upperHalf := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have h := Complex.abs_im_le_norm (z - Complex.I)
  simp only [Complex.sub_im, Complex.I_im] at h
  have h' := abs_le.1 (h.trans hz)
  show 0 < z.im
  linarith [h'.1]

/-- The derivatives of `Ψ` up to order three are bounded on the disc `‖z − i‖ ≤ 1/2`. -/
theorem psiW_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 3 → ∀ z ∈ Metric.closedBall Complex.I (1 / 2),
    ‖iteratedFDerivWithin ℝ i psiW upperHalf z‖ ≤ C := by
  have hb : ∀ i : ℕ, i ≤ 3 → ∃ C, ∀ z ∈ Metric.closedBall Complex.I (1 / 2),
      ‖iteratedFDerivWithin ℝ i psiW upperHalf z‖ ≤ C := by
    intro i hi
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((contDiffOn_psiW.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
        isOpen_upperHalf.uniqueDiffOn).mono closedBall_I_subset_upperHalf)
  obtain ⟨C0, h0⟩ := hb 0 (by norm_num)
  obtain ⟨C1, h1⟩ := hb 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hb 2 (by norm_num)
  obtain ⟨C3, h3⟩ := hb 3 (by norm_num)
  refine ⟨max (max C0 C1) (max (max C2 C3) 0), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro i hi z hz
  interval_cases i
  · exact (h0 z hz).trans (le_max_of_le_left (le_max_left _ _))
  · exact (h1 z hz).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h2 z hz).trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  · exact (h3 z hz).trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))

/-! ## The rescaled lens map `L(v) = c·(v.re + i·𝑤(v.im))` -/

/-- The rescaled lens map `L(v) = c·v.re + i·c·𝑤(v.im)`. -/
def lensMap (Y₀ Y₁ c : ℝ) (v : ℂ) : ℂ :=
  ((c * v.re : ℝ) : ℂ) + ((c * lensW Y₀ Y₁ v.im : ℝ) : ℂ) * Complex.I

/-- The linear part `v ↦ c·v.re`. -/
def lensP (c : ℝ) : ℂ →L[ℝ] ℂ := c • (Complex.ofRealCLM.comp Complex.reCLM)

/-- `t ↦ t·i`. -/
def lensQ : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I

/-- The scalar part `Y ↦ c·𝑤(Y)`. -/
def lensG (Y₀ Y₁ c : ℝ) (Y : ℝ) : ℝ := c * lensW Y₀ Y₁ Y

section lensMap

variable {Y₀ Y₁ c : ℝ}

@[simp] theorem lensMap_re (v : ℂ) : (lensMap Y₀ Y₁ c v).re = c * v.re := by simp [lensMap]

@[simp] theorem lensMap_im (v : ℂ) : (lensMap Y₀ Y₁ c v).im = c * lensW Y₀ Y₁ v.im := by
  simp [lensMap]

theorem lensMap_eq :
    lensMap Y₀ Y₁ c = ⇑(lensP c) + ⇑lensQ ∘ (lensG Y₀ Y₁ c ∘ Complex.imCLM) := by
  funext v
  apply Complex.ext <;> simp [lensMap, lensP, lensQ, lensG]

theorem norm_lensP_le : ‖lensP c‖ ≤ |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) (fun v => ?_)
  simp only [lensP, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg c)

theorem norm_lensQ_le : ‖lensQ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => ?_)
  simp [lensQ]

theorem contDiff_lensG {n : WithTop ℕ∞} : ContDiff ℝ n (lensG Y₀ Y₁ c) :=
  contDiff_const.mul contDiff_lensW

theorem contDiff_lensMap {n : WithTop ℕ∞} : ContDiff ℝ n (lensMap Y₀ Y₁ c) := by
  rw [lensMap_eq]
  exact (lensP c).contDiff.add (lensQ.contDiff.comp (contDiff_lensG.comp Complex.imCLM.contDiff))

theorem norm_iteratedFDeriv_clm_eq_zero (L : ℂ →L[ℝ] ℂ) (u : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    ‖iteratedFDeriv ℝ k L u‖ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ L = fun _ => L := by funext x; exact L.fderiv
  rw [h, iteratedFDeriv_const_of_ne (by omega)]
  simp

theorem deriv_lensG :
    deriv (lensG Y₀ Y₁ c) = fun Y => c * ((Y₁ + Y₀ - 2 * Y) / (Y₁ - Y₀)) := by
  funext Y
  exact ((hasDerivAt_lensW Y₀ Y₁ Y).const_mul c).deriv

theorem deriv_deriv_lensG :
    deriv (fun Y : ℝ => c * ((Y₁ + Y₀ - 2 * Y) / (Y₁ - Y₀))) = fun _ => c * (-2 / (Y₁ - Y₀)) := by
  funext Y
  have h := ((((hasDerivAt_id' Y).const_mul 2).const_sub (Y₁ + Y₀)).div_const (Y₁ - Y₀)).const_mul c
  exact (h.congr_deriv (by ring)).deriv

theorem iteratedDeriv_one_lensG :
    iteratedDeriv 1 (lensG Y₀ Y₁ c) = fun Y => c * ((Y₁ + Y₀ - 2 * Y) / (Y₁ - Y₀)) := by
  rw [iteratedDeriv_one, deriv_lensG]

theorem iteratedDeriv_two_lensG :
    iteratedDeriv 2 (lensG Y₀ Y₁ c) = fun _ => c * (-2 / (Y₁ - Y₀)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one_lensG, deriv_deriv_lensG]

theorem iteratedDeriv_three_lensG : iteratedDeriv 3 (lensG Y₀ Y₁ c) = fun _ => 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_lensG]
  funext Y
  exact deriv_const _ _

/-- `‖Dⁱ L(u)‖ ≤ (2c)ⁱ` for `i = 1, 2, 3`, when `c·(Y₁ − Y₀) ≥ 4`. -/
theorem norm_iteratedFDeriv_lensMap_le (h : Y₀ < Y₁) (hc : 0 < c) (hcℓ : 4 ≤ c * (Y₁ - Y₀))
    {u : ℂ} (hu : u.im ∈ Icc Y₀ Y₁) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (lensMap Y₀ Y₁ c) u‖ ≤ (2 * c) ^ i := by
  have hℓ : 0 < Y₁ - Y₀ := by linarith
  have hg : ContDiff ℝ ⊤ (lensG Y₀ Y₁ c) := contDiff_lensG
  have hgi : ContDiff ℝ ⊤ (lensG Y₀ Y₁ c ∘ Complex.imCLM) := hg.comp Complex.imCLM.contDiff
  have hsplit : ‖iteratedFDeriv ℝ i (lensMap Y₀ Y₁ c) u‖ ≤
      ‖iteratedFDeriv ℝ i (lensP c) u‖ + ‖iteratedDeriv i (lensG Y₀ Y₁ c) u.im‖ := by
    rw [lensMap_eq, iteratedFDeriv_add_apply ((lensP c).contDiff.contDiffAt)
      (((lensQ.contDiff.comp hgi).of_le le_top).contDiffAt)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have h1 := lensQ.norm_iteratedFDeriv_comp_left (x := u) (n := i) hgi.contDiffAt le_top
    have h2 := Complex.imCLM.iteratedFDeriv_comp_right hg u (i := i) le_top
    have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i (lensG Y₀ Y₁ c) (Complex.imCLM u)) (fun _ => Complex.imCLM)
    simp only [Complex.imCLM_norm, Finset.prod_const_one, mul_one, Complex.imCLM_apply] at h3 h2
    rw [h2] at h1
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc _ ≤ ‖lensQ‖ * ‖((iteratedFDeriv ℝ i (lensG Y₀ Y₁ c) u.im).compContinuousLinearMap
            fun _ => Complex.imCLM)‖ := h1
      _ ≤ 1 * ‖iteratedFDeriv ℝ i (lensG Y₀ Y₁ c) u.im‖ :=
          mul_le_mul norm_lensQ_le h3 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine hsplit.trans ?_
  obtain ⟨h₀, h₁⟩ := hu
  interval_cases i
  · rw [norm_iteratedFDeriv_one, (lensP c).fderiv, iteratedDeriv_one_lensG]
    have hP := (norm_lensP_le (c := c)).trans_eq (abs_of_pos hc)
    have hd : ‖c * ((Y₁ + Y₀ - 2 * u.im) / (Y₁ - Y₀))‖ ≤ c := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le (abs_deriv_lensW_le h ⟨h₀, h₁⟩)
    linarith
  · rw [norm_iteratedFDeriv_clm_eq_zero _ _ le_rfl, iteratedDeriv_two_lensG, zero_add,
      Real.norm_eq_abs, abs_mul, abs_of_pos hc, abs_div, abs_of_pos hℓ]
    rw [mul_div_assoc', div_le_iff₀ hℓ]
    norm_num
    nlinarith
  · rw [norm_iteratedFDeriv_clm_eq_zero _ _ (by norm_num), iteratedDeriv_three_lensG]
    simp only [norm_zero, add_zero]
    positivity

end lensMap

/-! ## The Leibniz sum -/

theorem leibniz_sum_bound (a b : ℕ → ℝ) {w α β : ℝ} (hw : 0 < w) (hα : 0 ≤ α)
    (hb0 : ∀ m, 0 ≤ b m) (ha : ∀ j, j ≤ 3 → a j * w ^ j ≤ α)
    (hb : ∀ m, m ≤ 3 → b m * w ^ m ≤ β * w) {k : ℕ} (hk : k ≤ 3) :
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j * b (k - j)) * w ^ k ≤
      2 ^ k * (α * (β * w)) := by
  rw [Finset.sum_mul]
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j * b (k - j) * w ^ k
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((a j * w ^ j) * (b (k - j) * w ^ (k - j)))
        := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : w ^ k = w ^ j * w ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
        rw [hp]; ring
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (α * (β * w)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (ha j (by omega)) (hb (k - j) (by omega))
          (mul_nonneg (hb0 _) (pow_nonneg hw.le _)) hα
    _ = 2 ^ k * (α * (β * w)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k

/-! ## Bounds for `S` in the scale-correct form `‖DᵐS‖ 𝑤ᵐ ≤ A 𝑤` -/

theorem S_bound_scaled {Y₀ Y₁ r A : ℝ} {S : ℂ → ℝ} {u : ℂ} (hu : u ∈ lensStrip Y₀ Y₁ r)
    (hS1 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖fderiv ℝ S u‖ ≤ A)
    (hS2 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 2 S u‖ * lensW Y₀ Y₁ u.im ≤ A)
    (hS3 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 3 S u‖ * lensW Y₀ Y₁ u.im ^ 2 ≤ A)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    ‖iteratedFDeriv ℝ m S u‖ * lensW Y₀ Y₁ u.im ^ m ≤ A * lensW Y₀ Y₁ u.im := by
  have hw : 0 < lensW Y₀ Y₁ u.im := lensW_pos ⟨hu.2.1, hu.2.2⟩
  interval_cases m
  · rw [norm_iteratedFDeriv_one, pow_one]
    exact mul_le_mul_of_nonneg_right (hS1 u hu) hw.le
  · rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hS2 u hu) hw.le
  · rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hS3 u hu) hw.le

/-! ## Smoothness of the cut-off product -/

theorem contDiffOn_chiFactor {Y₀ Y₁ r : ℝ} {n : ℕ} :
    ContDiffOn ℝ n (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) (lensStrip Y₀ Y₁ r) := by
  have h1 : ContDiffOn ℝ n (fun v : ℂ => v.re / lensW Y₀ Y₁ v.im) (lensStrip Y₀ Y₁ r) :=
    contDiff_re'.contDiffOn.div (contDiff_lensW.comp contDiff_im').contDiffOn
      (fun v hv => (lensW_pos ⟨hv.2.1, hv.2.2⟩).ne')
  exact (contDiff_chiW (n := n)).comp_contDiffOn h1

theorem contDiffOn_cutoffMul {Y₀ Y₁ r : ℝ} {S : ℂ → ℝ}
    (hS : ContDiffOn ℝ 3 S (lensStrip Y₀ Y₁ r)) :
    ContDiffOn ℝ 3 (cutoffMul Y₀ Y₁ S) (lensStrip Y₀ Y₁ r) :=
  (contDiffOn_chiFactor (n := 3)).mul hS

/-! ## The middle region `|x| ≤ 𝑤/4` -/

theorem middle_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : ℕ, i ≤ 3 → ∀ z ∈ Metric.closedBall Complex.I (1 / 2),
      ‖iteratedFDerivWithin ℝ i psiW upperHalf z‖ ≤ C)
    {Y₀ Y₁ r A : ℝ} {S : ℂ → ℝ} (h : Y₀ < Y₁)
    (hS : ContDiffOn ℝ 3 S (lensStrip Y₀ Y₁ r))
    (hS0 : ∀ u ∈ lensStrip Y₀ Y₁ r, |u.re| ≤ lensW Y₀ Y₁ u.im → |S u| ≤ A * lensW Y₀ Y₁ u.im)
    (hS1 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖fderiv ℝ S u‖ ≤ A)
    (hS2 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 2 S u‖ * lensW Y₀ Y₁ u.im ≤ A)
    (hS3 : ∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 3 S u‖ * lensW Y₀ Y₁ u.im ^ 2 ≤ A)
    {u : ℂ} (hu : u ∈ lensStrip Y₀ Y₁ r) (hmid : |u.re| ≤ lensW Y₀ Y₁ u.im / 4)
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (cutoffMul Y₀ Y₁ S) u‖ * lensW Y₀ Y₁ u.im ^ k ≤
      384 * C * A * lensW Y₀ Y₁ u.im := by
  set s := lensStrip Y₀ Y₁ r with hs_def
  set w := lensW Y₀ Y₁ u.im with hw_def
  have hsopen : IsOpen s := isOpen_lensStrip Y₀ Y₁ r
  have hsU : UniqueDiffOn ℝ s := hsopen.uniqueDiffOn
  have hw : 0 < w := lensW_pos ⟨hu.2.1, hu.2.2⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hS1 u hu)
  set c := 1 / w with hc_def
  have hc : 0 < c := by positivity
  have hcw : c * w = 1 := by rw [hc_def]; field_simp
  have hcℓ : 4 ≤ c * (Y₁ - Y₀) := by
    have hq := lensW_le_quarter (Y := u.im) h
    rw [← hw_def] at hq
    rw [hc_def, one_div, ← div_eq_inv_mul, le_div_iff₀ hw]
    linarith
  -- the cut-off factor as `Ψ ∘ L`
  have hfac : (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) = psiW ∘ lensMap Y₀ Y₁ c := by
    funext v
    simp only [Function.comp, psiW, lensMap_re, lensMap_im]
    rw [mul_div_mul_left _ _ hc.ne']
  have hG : cutoffMul Y₀ Y₁ S = fun v => (psiW ∘ lensMap Y₀ Y₁ c) v * S v := by
    funext v
    rw [← hfac]
    rfl
  have hfacC : ContDiffOn ℝ 3 (psiW ∘ lensMap Y₀ Y₁ c) s := by
    rw [← hfac]; exact contDiffOn_chiFactor (n := 3)
  -- the point `L(u)` lies in the disc
  have hLu : lensMap Y₀ Y₁ c u ∈ Metric.closedBall Complex.I (1 / 2) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : lensMap Y₀ Y₁ c u - Complex.I = ((c * u.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.sub_im, lensMap_im, Complex.I_im, Complex.ofReal_im]
        rw [← hw_def, hcw]; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    calc c * |u.re| ≤ c * (w / 4) := mul_le_mul_of_nonneg_left hmid hc.le
      _ = (c * w) / 4 := by ring
      _ ≤ 1 / 2 := by rw [hcw]; norm_num
  have hmaps : MapsTo (lensMap Y₀ Y₁ c) s upperHalf := by
    intro v hv
    show 0 < (lensMap Y₀ Y₁ c v).im
    rw [lensMap_im]
    exact mul_pos hc (lensW_pos ⟨hv.2.1, hv.2.2⟩)
  -- Faà di Bruno for the factor
  have ha : ∀ j, j ≤ 3 →
      ‖iteratedFDerivWithin ℝ j (psiW ∘ lensMap Y₀ Y₁ c) s u‖ * w ^ j ≤ 48 * C := by
    intro j hj
    have hfdb := norm_iteratedFDerivWithin_comp_le (n := j) (N := 3) contDiffOn_psiW
      (contDiff_lensMap (Y₀ := Y₀) (Y₁ := Y₁) (c := c)).contDiffOn (by exact_mod_cast hj)
      isOpen_upperHalf.uniqueDiffOn hsU hmaps hu (C := C) (D := 2 * c)
      (fun i hi => hC i (hi.trans hj) _ hLu)
      (fun i hi1 hi3 => by
        rw [iteratedFDerivWithin_of_isOpen i hsopen hu]
        exact norm_iteratedFDeriv_lensMap_le h hc hcℓ ⟨hu.2.1.le, hu.2.2.le⟩ hi1 (hi3.trans hj))
    calc ‖iteratedFDerivWithin ℝ j (psiW ∘ lensMap Y₀ Y₁ c) s u‖ * w ^ j
        ≤ (j.factorial * C * (2 * c) ^ j) * w ^ j :=
          mul_le_mul_of_nonneg_right hfdb (pow_nonneg hw.le _)
      _ = j.factorial * 2 ^ j * C := by
          rw [mul_assoc, ← mul_pow, mul_assoc 2 c w, hcw, mul_one]; ring
      _ ≤ 48 * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC0
          interval_cases j <;> norm_num [Nat.factorial]
  -- bounds for `S`
  have hb : ∀ m, m ≤ 3 → ‖iteratedFDerivWithin ℝ m S s u‖ * w ^ m ≤ A * w := by
    intro m hm
    rw [iteratedFDerivWithin_of_isOpen m hsopen hu]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
      exact hS0 u hu (hmid.trans (by linarith))
    · exact S_bound_scaled hu hS1 hS2 hS3 hm1 hm
  -- Leibniz
  have hleib := norm_iteratedFDerivWithin_mul_le hfacC hS hsU hu (n := k) (by exact_mod_cast hk)
  rw [hG, ← iteratedFDerivWithin_of_isOpen k hsopen hu]
  calc ‖iteratedFDerivWithin ℝ k (fun v => (psiW ∘ lensMap Y₀ Y₁ c) v * S v) s u‖ * w ^ k
      ≤ (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ j (psiW ∘ lensMap Y₀ Y₁ c) s u‖ *
          ‖iteratedFDerivWithin ℝ (k - j) S s u‖) * w ^ k :=
        mul_le_mul_of_nonneg_right hleib (pow_nonneg hw.le _)
    _ ≤ 2 ^ k * (48 * C * (A * w)) :=
        leibniz_sum_bound _ (fun m => ‖iteratedFDerivWithin ℝ m S s u‖) hw (by positivity)
          (fun _ => norm_nonneg _) ha hb hk
    _ ≤ 2 ^ 3 * (48 * C * (A * w)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hk
    _ = 384 * C * A * w := by ring

/-! ## Local behaviour away from the middle region, and the boundary values -/

theorem continuousAt_ratio {Y₀ Y₁ : ℝ} {u : ℂ} (hw : lensW Y₀ Y₁ u.im ≠ 0) :
    ContinuousAt (fun v : ℂ => v.re / lensW Y₀ Y₁ v.im) u :=
  Complex.continuous_re.continuousAt.div
    ((contDiff_lensW (n := 0)).continuous.comp Complex.continuous_im).continuousAt hw

theorem differentiableAt_chiFactor {Y₀ Y₁ : ℝ} {u : ℂ} (hw : lensW Y₀ Y₁ u.im ≠ 0) :
    DifferentiableAt ℝ (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) u := by
  have h1 : DifferentiableAt ℝ (fun v : ℂ => v.re / lensW Y₀ Y₁ v.im) u :=
    ((contDiff_re' (n := 1)).contDiffAt.div
      ((contDiff_lensW.comp contDiff_im').contDiffAt) hw).differentiableAt (by norm_num)
  exact ((contDiff_chiW (n := 1)).differentiable (by norm_num) _).comp u h1

/-- To the right of `𝑤/4` the product agrees with `S` near `u`. -/
theorem cutoffMul_eventuallyEq_right {Y₀ Y₁ : ℝ} {S : ℂ → ℝ} {u : ℂ}
    (hw : 0 < lensW Y₀ Y₁ u.im) (hx : lensW Y₀ Y₁ u.im / 4 < u.re) :
    cutoffMul Y₀ Y₁ S =ᶠ[𝓝 u] S := by
  have hlt : 1 / 8 < u.re / lensW Y₀ Y₁ u.im := by rw [lt_div_iff₀ hw]; linarith
  have hev := continuousAt_const.eventually_lt (continuousAt_ratio hw.ne') hlt
  filter_upwards [hev] with v hv
  simp only [cutoffMul, chiW_of_ge hv.le, one_mul]

/-- To the left of `−𝑤/4` the product vanishes near `u`. -/
theorem cutoffMul_eventuallyEq_left {Y₀ Y₁ : ℝ} {S : ℂ → ℝ} {u : ℂ}
    (hw : 0 < lensW Y₀ Y₁ u.im) (hx : u.re < -(lensW Y₀ Y₁ u.im / 4)) :
    cutoffMul Y₀ Y₁ S =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
  have hlt : u.re / lensW Y₀ Y₁ u.im < -1 / 8 := by rw [div_lt_iff₀ hw]; linarith
  have hev := (continuousAt_ratio hw.ne').eventually_lt continuousAt_const hlt
  filter_upwards [hev] with v hv
  simp only [cutoffMul, chiW_of_le hv.le, zero_mul]

theorem cutoffMul_left_values {Y₀ Y₁ r : ℝ} {S : ℂ → ℝ}
    (hS : ContDiffOn ℝ 3 S (lensStrip Y₀ Y₁ r)) {u : ℂ} (hu : u ∈ lensStrip Y₀ Y₁ r)
    (hx : u.re ≤ -(lensW Y₀ Y₁ u.im) / 8) :
    cutoffMul Y₀ Y₁ S u = 0 ∧ fderiv ℝ (cutoffMul Y₀ Y₁ S) u = 0 := by
  have hw : 0 < lensW Y₀ Y₁ u.im := lensW_pos ⟨hu.2.1, hu.2.2⟩
  have hle : u.re / lensW Y₀ Y₁ u.im ≤ -1 / 8 := by rw [div_le_iff₀ hw]; linarith
  have hχ : chiW (u.re / lensW Y₀ Y₁ u.im) = 0 := chiW_of_le hle
  have hmin : IsLocalMin (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) u :=
    Filter.Eventually.of_forall fun v => by
      show chiW (u.re / lensW Y₀ Y₁ u.im) ≤ chiW (v.re / lensW Y₀ Y₁ v.im)
      rw [hχ]; exact chiW_nonneg _
  have hSd : DifferentiableAt ℝ S u :=
    (hS.contDiffAt ((isOpen_lensStrip Y₀ Y₁ r).mem_nhds hu)).differentiableAt (by norm_num)
  refine ⟨by simp only [cutoffMul, hχ, zero_mul], ?_⟩
  have hd : fderiv ℝ (cutoffMul Y₀ Y₁ S) u =
      chiW (u.re / lensW Y₀ Y₁ u.im) • fderiv ℝ S u +
        S u • fderiv ℝ (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) u :=
    fderiv_fun_mul (differentiableAt_chiFactor hw.ne') hSd
  rw [hd, hχ, hmin.fderiv_eq_zero, zero_smul, smul_zero, add_zero]

theorem cutoffMul_right_values {Y₀ Y₁ r : ℝ} {S : ℂ → ℝ}
    (hS : ContDiffOn ℝ 3 S (lensStrip Y₀ Y₁ r)) {u : ℂ} (hu : u ∈ lensStrip Y₀ Y₁ r)
    (hx : lensW Y₀ Y₁ u.im / 8 ≤ u.re) :
    cutoffMul Y₀ Y₁ S u = S u ∧ fderiv ℝ (cutoffMul Y₀ Y₁ S) u = fderiv ℝ S u := by
  have hw : 0 < lensW Y₀ Y₁ u.im := lensW_pos ⟨hu.2.1, hu.2.2⟩
  have hge : 1 / 8 ≤ u.re / lensW Y₀ Y₁ u.im := by rw [le_div_iff₀ hw]; linarith
  have hχ : chiW (u.re / lensW Y₀ Y₁ u.im) = 1 := chiW_of_ge hge
  have hmax : IsLocalMax (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) u :=
    Filter.Eventually.of_forall fun v => by
      show chiW (v.re / lensW Y₀ Y₁ v.im) ≤ chiW (u.re / lensW Y₀ Y₁ u.im)
      rw [hχ]; exact chiW_le_one _
  have hSd : DifferentiableAt ℝ S u :=
    (hS.contDiffAt ((isOpen_lensStrip Y₀ Y₁ r).mem_nhds hu)).differentiableAt (by norm_num)
  refine ⟨by simp only [cutoffMul, hχ, one_mul], ?_⟩
  have hd : fderiv ℝ (cutoffMul Y₀ Y₁ S) u =
      chiW (u.re / lensW Y₀ Y₁ u.im) • fderiv ℝ S u +
        S u • fderiv ℝ (fun v : ℂ => chiW (v.re / lensW Y₀ Y₁ v.im)) u :=
    fderiv_fun_mul (differentiableAt_chiFactor hw.ne') hSd
  rw [hd, hχ, hmax.fderiv_eq_zero, one_smul, smul_zero, add_zero]

/-! ## Main theorem -/

theorem cutoffMul_bounds : ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ (Y₀ Y₁ r A : ℝ) (S : ℂ → ℝ), Y₀ < Y₁ →
    ContDiffOn ℝ 3 S (lensStrip Y₀ Y₁ r) →
    (∀ u ∈ lensStrip Y₀ Y₁ r, |u.re| ≤ lensW Y₀ Y₁ u.im → |S u| ≤ A * lensW Y₀ Y₁ u.im) →
    (∀ u ∈ lensStrip Y₀ Y₁ r, ‖fderiv ℝ S u‖ ≤ A) →
    (∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 2 S u‖ * lensW Y₀ Y₁ u.im ≤ A) →
    (∀ u ∈ lensStrip Y₀ Y₁ r, ‖iteratedFDeriv ℝ 3 S u‖ * lensW Y₀ Y₁ u.im ^ 2 ≤ A) →
    ContDiffOn ℝ 3 (cutoffMul Y₀ Y₁ S) (lensStrip Y₀ Y₁ r) ∧
    ∀ u ∈ lensStrip Y₀ Y₁ r,
      ‖fderiv ℝ (cutoffMul Y₀ Y₁ S) u‖ ≤ Cχ * A ∧
      ‖iteratedFDeriv ℝ 2 (cutoffMul Y₀ Y₁ S) u‖ * lensW Y₀ Y₁ u.im ≤ Cχ * A ∧
      ‖iteratedFDeriv ℝ 3 (cutoffMul Y₀ Y₁ S) u‖ * lensW Y₀ Y₁ u.im ^ 2 ≤ Cχ * A ∧
      (u.re ≤ -(lensW Y₀ Y₁ u.im) / 8 →
        cutoffMul Y₀ Y₁ S u = 0 ∧ fderiv ℝ (cutoffMul Y₀ Y₁ S) u = 0) ∧
      (lensW Y₀ Y₁ u.im / 8 ≤ u.re →
        cutoffMul Y₀ Y₁ S u = S u ∧ fderiv ℝ (cutoffMul Y₀ Y₁ S) u = fderiv ℝ S u) := by
  obtain ⟨C, hC0, hC⟩ := psiW_bound
  refine ⟨max 1 (384 * C), le_max_of_le_left zero_le_one, ?_⟩
  intro Y₀ Y₁ r A S h hS hS0 hS1 hS2 hS3
  refine ⟨contDiffOn_cutoffMul hS, fun u hu => ?_⟩
  set w := lensW Y₀ Y₁ u.im with hw_def
  have hw : 0 < w := lensW_pos ⟨hu.2.1, hu.2.2⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hS1 u hu)
  have hK : 1 ≤ max 1 (384 * C) := le_max_left _ _
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k (cutoffMul Y₀ Y₁ S) u‖ * w ^ k ≤ max 1 (384 * C) * A * w := by
    intro k hk1 hk3
    rcases le_or_gt |u.re| (w / 4) with hmid | hout
    · calc _ ≤ 384 * C * A * w := middle_bound hC0 hC h hS hS0 hS1 hS2 hS3 hu hmid hk3
        _ ≤ max 1 (384 * C) * A * w := by
          have := le_max_right 1 (384 * C)
          have hAw : 0 ≤ A * w := mul_nonneg hA hw.le
          nlinarith
    · rcases lt_abs.1 hout with hr | hl
      · rw [((cutoffMul_eventuallyEq_right (S := S) hw hr).iteratedFDeriv ℝ k).eq_of_nhds]
        calc _ ≤ A * w := S_bound_scaled hu hS1 hS2 hS3 hk1 hk3
          _ = 1 * A * w := by ring
          _ ≤ max 1 (384 * C) * A * w := by
            have hAw : 0 ≤ A * w := mul_nonneg hA hw.le
            nlinarith
      · have hl' : u.re < -(w / 4) := by linarith
        rw [((cutoffMul_eventuallyEq_left (S := S) hw hl').iteratedFDeriv ℝ k).eq_of_nhds,
          iteratedFDeriv_const_of_ne (by omega)]
        simp only [Pi.zero_apply, norm_zero, zero_mul]
        have : 0 ≤ max 1 (384 * C) := le_trans zero_le_one hK
        positivity
  refine ⟨?_, ?_, ?_, cutoffMul_left_values hS hu, cutoffMul_right_values hS hu⟩
  · have h1 := key 1 le_rfl (by norm_num)
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    exact le_of_mul_le_mul_right h1 hw
  · have h2 := key 2 (by norm_num) (by norm_num)
    rw [pow_two, ← mul_assoc] at h2
    exact le_of_mul_le_mul_right h2 hw
  · have h3 := key 3 (by norm_num) (by norm_num)
    rw [pow_succ, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 hw

end Paper3.SqrtUpper.W
