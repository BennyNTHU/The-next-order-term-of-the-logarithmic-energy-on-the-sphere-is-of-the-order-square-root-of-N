import SqrtLimit.B.Translate

/-!
# Node B, step 5: mollification

Under the hypotheses of Node B the mollified function has increments approximately on the rays of a fixed real-linear
map, and it is close to `u` in `L¹`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

lemma norm_dirV (i : Fin 2) : ‖dirV i‖ = 1 := by
  unfold dirV; split_ifs <;> simp

lemma continuous_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : ContDiff ℝ 1 f)
    (i : Fin 2) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A mollifier. -/
lemma exists_kernel {l : ℝ} (hl : 0 < l) : ∃ (φ : ℂ → ℝ) (C₀ C₁ : ℝ), ContDiff ℝ 1 φ ∧ 0 < C₀ ∧ 0 ≤ C₁ ∧
    (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ C₀) ∧ (∀ z, ‖fderiv ℝ φ z‖ ≤ C₁) ∧ (∀ z, l ≤ ‖z‖ → φ z = 0) ∧
    ∫ z, φ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨l / 2, l, by linarith, by linarith⟩
  have hs : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  have hd : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  obtain ⟨C₀, h₀⟩ := hs.exists_bound_of_continuous hd.continuous
  obtain ⟨C₁, h₁⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv one_ne_zero)
  refine ⟨b.normed volume, max C₀ 1, max C₁ 0, hd, by positivity, by positivity, fun z => b.nonneg_normed z,
    fun z => ((le_abs_self _).trans (h₀ z)).trans (le_max_left _ _), fun z => (h₁ z).trans (le_max_left _ _),
    fun z hz => ?_, b.integral_normed⟩
  have : z ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq, mem_ball_zero_iff]; exact not_lt.2 hz
  simpa using this

/-- The corner of a cell. -/
def corner (n : ℕ) (a b : Fin n) : ℂ := ⟨(a : ℝ) / n, (b : ℝ) / n⟩

/-- Integration by parts in one cell. -/
lemma cell_ibp {n : ℕ} (hn : 1 ≤ n) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {K : ℝ} (hK : ∀ z, ‖fderiv ℝ φ z‖ ≤ K)
    {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (a b : Fin n) (c : ℂ) (i : Fin 2) :
    ‖(∫ z in cellQ n a b, (φ z : ℂ) * pd i u z) - φ (corner n a b) * ∫ z in cellQ n a b, pd i u z‖ ≤
      2 * K / n * (bdryDist u n a b c + n * ∫ z in cellQ n a b, ‖u z - c‖) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set y := corner n a b
  have hle : ∀ j : ℕ, (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := fun a => by gcongr; linarith
  have hlen : ∀ j : ℕ, ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / n := fun j => by ring
  let g : ℂ → ℂ := fun z => ((φ z - φ y : ℝ) : ℂ)
  have hg : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hφ.sub contDiff_const)
  have hG : ContDiff ℝ 1 fun z => g z * (u z - c) := hg.mul (hu.sub contDiff_const)
  -- size of `g`
  have hgs : ∀ z ∈ cellQ n a b, ‖g z‖ ≤ 2 * K / n := by
    intro z hz
    have h1 : ‖φ z - φ y‖ ≤ K * ‖z - y‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hφ.differentiable one_ne_zero) x) (fun x _ => hK x) (mem_univ y) (mem_univ z)
    have h2 : ‖z - y‖ ≤ 2 / n := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      obtain ⟨z1, z2, z3, z4⟩ := hz
      have e1 : (z - y).re = z.re - (a : ℝ) / n := rfl
      have e2 : (z - y).im = z.im - (b : ℝ) / n := rfl
      rw [e1, e2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have := hlen a
      have := hlen b
      have e3 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
      linarith
    calc ‖g z‖ = ‖φ z - φ y‖ := Complex.norm_real _
      _ ≤ K * (2 / n) := h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
      _ = _ := by ring
  -- the derivative of the product
  have hpd : ∀ z, pd i (fun z => g z * (u z - c)) z = ((pd i φ z : ℝ) : ℂ) * (u z - c) + g z * pd i u z := by
    intro z
    have d1 : HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (((hφ.differentiable one_ne_zero) z).hasFDerivAt.sub_const _)
    have d2 : HasFDerivAt (fun z => u z - c) (fderiv ℝ u z) z :=
      ((hu.differentiable one_ne_zero) z).hasFDerivAt.sub_const _
    unfold pd
    rw [(d1.fun_mul d2).fderiv]
    simp
    ring
  have hcomp : IsCompact (cellQ n a b) := by rw [cellQ_eq]; exact isCompact_rect _ _ _ _
  have hint : ∀ f : ℂ → ℂ, Continuous f → IntegrableOn f (cellQ n a b) := fun f hf =>
    hf.continuousOn.integrableOn_compact hcomp
  have cφ := hφ.continuous
  have cu := hu.continuous
  have cg := hg.continuous
  have cpφ := continuous_pd hφ i
  have cpu := continuous_pd hu i
  have e1 : (∫ z in cellQ n a b, (φ z : ℂ) * pd i u z) - φ y * ∫ z in cellQ n a b, pd i u z =
      ∫ z in cellQ n a b, g z * pd i u z := by
    rw [← integral_const_mul, ← integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [g]; push_cast; ring
  have e2 : ∫ z in cellQ n a b, g z * pd i u z = (∫ z in cellQ n a b, pd i (fun z => g z * (u z - c)) z) -
      ∫ z in cellQ n a b, ((pd i φ z : ℝ) : ℂ) * (u z - c) := by
    rw [← integral_sub (hint _ (continuous_pd hG i)) (hint _ (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hpd]; ring
  -- the volume term
  have h1 : ‖∫ z in cellQ n a b, ((pd i φ z : ℝ) : ℂ) * (u z - c)‖ ≤ K * ∫ z in cellQ n a b, ‖u z - c‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((by fun_prop : Continuous fun z => K * ‖u z - c‖).continuousOn.integrableOn_compact hcomp)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖pd i φ z‖ ≤ ‖fderiv ℝ φ z‖ * ‖dirV i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K := by rw [norm_dirV, mul_one]; exact hK z
  -- the boundary term
  have hu' : ∀ x : ℝ, Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := fun x => by
    have : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x + t * Complex.I : ℂ) := by
      ext t; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hu'' : ∀ x : ℝ, Continuous fun t : ℝ => (⟨t, x⟩ : ℂ) := fun x => by
    have : (fun t : ℝ => (⟨t, x⟩ : ℂ)) = fun t : ℝ => (t + x * Complex.I : ℂ) := by
      ext t; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have side : ∀ (γ : ℝ → ℂ) (_ : Continuous γ) (j : ℕ), (∀ t ∈ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n), γ t ∈ cellQ n a b) →
      ‖∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, g (γ t) * (u (γ t) - c)‖ ≤
        2 * K / n * ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖u (γ t) - c‖ := by
    intro γ hγ j hmem
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (hle j) (Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgs _ (hmem t (Ioc_subset_Icc_self ht))) (norm_nonneg _)
  have sn : ∀ (γ : ℝ → ℂ) (j : ℕ), 0 ≤ ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖u (γ t) - c‖ :=
    fun γ j => intervalIntegral.integral_nonneg (hle j) fun _ _ => norm_nonneg _
  have hbd : bdryDist u n a b c = ((∫ t in (a : ℝ) / n..((a : ℝ) + 1) / n, ‖u ⟨t, (b : ℝ) / n⟩ - c‖) +
      ∫ t in (a : ℝ) / n..((a : ℝ) + 1) / n, ‖u ⟨t, ((b : ℝ) + 1) / n⟩ - c‖) +
      ((∫ t in (b : ℝ) / n..((b : ℝ) + 1) / n, ‖u ⟨(a : ℝ) / n, t⟩ - c‖) +
      ∫ t in (b : ℝ) / n..((b : ℝ) + 1) / n, ‖u ⟨((a : ℝ) + 1) / n, t⟩ - c‖) := by
    unfold bdryDist
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
    · exact (((cu.comp (hu' _)).sub continuous_const).norm).intervalIntegrable _ _
    · exact (((cu.comp (hu' _)).sub continuous_const).norm).intervalIntegrable _ _
    · exact (((cu.comp (hu'' _)).sub continuous_const).norm).intervalIntegrable _ _
    · exact (((cu.comp (hu'' _)).sub continuous_const).norm).intervalIntegrable _ _
  have h2 : ‖∫ z in cellQ n a b, pd i (fun z => g z * (u z - c)) z‖ ≤ 2 * K / n * bdryDist u n a b c := by
    have hKn : 0 ≤ 2 * K / n := by positivity
    have s1 := side _ (hu' ((a : ℝ) / n)) b fun t ht => ⟨le_rfl, hle a, ht.1, ht.2⟩
    have s2 := side _ (hu' (((a : ℝ) + 1) / n)) b fun t ht => ⟨hle a, le_rfl, ht.1, ht.2⟩
    have s3 := side _ (hu'' ((b : ℝ) / n)) a fun t ht => ⟨ht.1, ht.2, le_rfl, hle b⟩
    have s4 := side _ (hu'' (((b : ℝ) + 1) / n)) a fun t ht => ⟨ht.1, ht.2, hle b, le_rfl⟩
    have n1 := mul_nonneg hKn (sn (fun t => ⟨(a : ℝ) / n, t⟩) b)
    have n2 := mul_nonneg hKn (sn (fun t => ⟨((a : ℝ) + 1) / n, t⟩) b)
    have n3 := mul_nonneg hKn (sn (fun t => ⟨t, (b : ℝ) / n⟩) a)
    have n4 := mul_nonneg hKn (sn (fun t => ⟨t, ((b : ℝ) + 1) / n⟩) a)
    rw [hbd, cellQ_eq]
    fin_cases i
    · change ‖∫ z in rect _ _ _ _, pd 0 _ z‖ ≤ _
      rw [integral_pd0 hG (hle a) (hle b)]
      refine (norm_sub_le _ _).trans ?_
      linarith
    · change ‖∫ z in rect _ _ _ _, pd 1 _ z‖ ≤ _
      rw [integral_pd1 hG (hle a) (hle b)]
      refine (norm_sub_le _ _).trans ?_
      linarith
  rw [e1, e2]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans ?_)
  have h3 : 0 ≤ ∫ z in cellQ n a b, ‖u z - c‖ := integral_nonneg fun _ => norm_nonneg _
  have h4 : 2 * K / n * (n * ∫ z in cellQ n a b, ‖u z - c‖) = 2 * (K * ∫ z in cellQ n a b, ‖u z - c‖) := by
    field_simp
  rw [mul_add, h4]
  linarith [mul_nonneg hK0 h3]

/-- Almost equality in the triangle inequality: the vectors are almost nonnegative multiples of one unit vector. -/
lemma aligned {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    (d : ι → E) {ε B : ℝ} (hB : ‖∑ i, d i‖ ≤ B) (h : ∑ i, ‖d i‖ ≤ ‖∑ i, d i‖ + ε) :
    ∃ P : E, ‖P‖ = 1 ∧ ∑ i, ‖d i - (‖d i‖ : ℂ) • P‖ ≤ √(2 * (B + ε) * ε) := by
  obtain ⟨P, hP, hPD⟩ : ∃ P : E, ‖P‖ = 1 ∧ RCLike.re (inner ℂ P (∑ i, d i)) = ‖∑ i, d i‖ := by
    set D := ∑ i, d i
    by_cases hD : D = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, by simp [hD]⟩
      rw [norm_smul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · have hn := norm_ne_zero_iff.2 hD
      refine ⟨((‖D‖⁻¹ : ℝ) : ℂ) • D, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
      · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
        have : ((‖D‖⁻¹ : ℝ) : ℂ) * ((‖D‖ : ℝ) : ℂ) ^ 2 = ((‖D‖ : ℝ) : ℂ) := by
          have : ((‖D‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
          push_cast; field_simp
        exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  refine ⟨P, hP, ?_⟩
  let g : ι → ℝ := fun i => ‖d i‖ - RCLike.re (inner ℂ P (d i))
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    have h1 := (RCLike.re_le_norm (inner ℂ P (d i))).trans (norm_inner_le_norm (𝕜 := ℂ) P (d i))
    rw [hP, one_mul] at h1
    exact sub_nonneg.2 h1
  have hgs : ∑ i, g i ≤ ε := by
    simp only [g]
    rw [Finset.sum_sub_distrib, ← map_sum, ← inner_sum, hPD]; linarith
  have hterm : ∀ i, ‖d i - (‖d i‖ : ℂ) • P‖ = √(2 * ‖d i‖) * √(g i) := by
    intro i
    rw [← Real.sqrt_mul (by positivity), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by have := hg0 i; positivity)
      (norm_nonneg _), ← pow_two, @norm_sub_sq ℂ, inner_smul_right, norm_smul, hP]
    have e : RCLike.re (((‖d i‖ : ℝ) : ℂ) * inner ℂ (d i) P) = ‖d i‖ * RCLike.re (inner ℂ P (d i)) := by
      rw [← inner_re_symm]
      exact Complex.re_ofReal_mul _ _
    rw [e]
    simp only [g, Complex.norm_real, norm_norm, mul_one]
    ring
  simp only [hterm]
  have hs0 : 0 ≤ ∑ i, ‖d i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hε : 0 ≤ ε := (Finset.sum_nonneg fun i _ => hg0 i).trans hgs
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have e1 : ∑ i, √(2 * ‖d i‖) ^ 2 = 2 * ∑ i, ‖d i‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  have e2 : ∑ i, √(g i) ^ 2 = ∑ i, g i := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hg0 i)
  rw [e1, e2]
  exact mul_le_mul (by linarith) hgs (Finset.sum_nonneg fun i _ => hg0 i) (by linarith)

/-- The gradients of the cells are almost nonnegative multiples of one vector `(p, q)`. -/
lemma cells_aligned {n : ℕ} (hn : 1 ≤ n) {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) {T ε : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ z ∈ unitQ, ‖u z‖ ≤ T)
    (h : ∑ a : Fin n, ∑ b : Fin n, gradNorm u (cellQ n a b) ≤ gradNorm u unitQ + ε) :
    ∃ (P : Fin 2 → ℂ) (m : Fin n → Fin n → ℝ), ‖P 0‖ ^ 2 + ‖P 1‖ ^ 2 = 1 ∧ (∀ a b, 0 ≤ m a b) ∧
      ∀ i, ∑ a, ∑ b, ‖(∫ z in cellQ n a b, pd i u z) - m a b * P i‖ ≤ √(2 * (4 * T + ε) * ε) := by
  let D : Set ℂ → EuclideanSpace ℂ (Fin 2) := fun S => WithLp.toLp 2 fun i => ∫ z in S, pd i u z
  have hD : ∀ S, ‖D S‖ = gradNorm u S := fun S => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; rfl
  have hint : ∀ i, IntegrableOn (pd i u) unitQ := fun i =>
    (continuous_pd hu i).continuousOn.integrableOn_compact isCompact_unitQ
  have hsum : ∑ x : Fin n × Fin n, D (cellQ n x.1 x.2) = D unitQ := by
    ext i
    simp only [D, WithLp.ofLp_sum, Finset.sum_apply]
    rw [sum_cells hn (hint i), Fintype.sum_prod_type]
  have hside : ∀ γ : ℝ → ℂ, (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ unitQ) → ‖∫ t in (0 : ℝ)..1, u (γ t)‖ ≤ T := by
    intro γ hγ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun t => u (γ t)) (C := T)
      fun t ht => hT _ (hγ t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)))
    simpa using this
  have hB : ‖D unitQ‖ ≤ 4 * T := by
    have h0 : ‖∫ z in unitQ, pd 0 u z‖ ≤ 2 * T := by
      rw [unitQ_eq, integral_pd0 hu zero_le_one zero_le_one]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hside (fun t => ⟨1, t⟩) fun t ht => ⟨zero_le_one, le_rfl, ht.1, ht.2⟩
      have h2 := hside (fun t => ⟨0, t⟩) fun t ht => ⟨le_rfl, zero_le_one, ht.1, ht.2⟩
      linarith
    have h1 : ‖∫ z in unitQ, pd 1 u z‖ ≤ 2 * T := by
      rw [unitQ_eq, integral_pd1 hu zero_le_one zero_le_one]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hside (fun t => ⟨t, 1⟩) fun t ht => ⟨ht.1, ht.2, zero_le_one, le_rfl⟩
      have h2 := hside (fun t => ⟨t, 0⟩) fun t ht => ⟨ht.1, ht.2, le_rfl, zero_le_one⟩
      linarith
    rw [hD, gradNorm]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [norm_nonneg (∫ z in unitQ, pd 0 u z), norm_nonneg (∫ z in unitQ, pd 1 u z)]
  obtain ⟨P, hP, hPs⟩ := aligned (fun x : Fin n × Fin n => D (cellQ n x.1 x.2)) (ε := ε) (B := 4 * T)
    (by rw [hsum]; exact hB) (by
      rw [hsum]; simp only [hD]; rw [Fintype.sum_prod_type]; exact h)
  refine ⟨fun i => P i, fun a b => ‖D (cellQ n a b)‖, ?_, fun a b => norm_nonneg _, fun i => ?_⟩
  · have := EuclideanSpace.norm_sq_eq P
    rw [hP, Fin.sum_univ_two] at this
    linarith
  · refine le_trans ?_ hPs
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have := PiLp.norm_apply_le (D (cellQ n a b) - (‖D (cellQ n a b)‖ : ℂ) • P) i
    simpa [D] using this

end Paper3.SqrtLimit.B
