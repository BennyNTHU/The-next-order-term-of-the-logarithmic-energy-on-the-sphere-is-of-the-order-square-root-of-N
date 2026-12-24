import SqrtLimit.G.Basic

/-!
# Node G, part 2: localisation of the equation at scale `s`

A continuous partition of unity `(s² I₀)⁻¹ ∫ ω((y - x)/s) dx = 1` and Fubini replace a discrete partition of unity and
the counting of overlaps.
* `integral_real_ball`: `∫ μ(B_ρ(x)) dx = π ρ² μ(ℂ)`.
* `defect_bound`: the equation tested with a `C¹` function `φ`, `|φ| ≤ a`, `|Dφ| ≤ b`, from the equation tested in the
  disks `B_s(x)` that meet the support of `φ`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

/-! ## Fubini for disks -/

lemma lintegral_ball (μ : Measure ℂ) [IsFiniteMeasure μ] (ρ : ℝ) :
    ∫⁻ x, μ (ball x ρ) = ENNReal.ofReal ρ ^ 2 * NNReal.pi * μ univ := by
  have hS : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < ρ} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h1 := Measure.prod_apply (μ := (volume : Measure ℂ)) (ν := μ) hS
  have h2 := Measure.prod_apply_symm (μ := (volume : Measure ℂ)) (ν := μ) hS
  have e1 : ∀ x : ℂ, Prod.mk x ⁻¹' {q : ℂ × ℂ | dist q.2 q.1 < ρ} = ball x ρ := fun x => rfl
  have e2 : ∀ y : ℂ, (fun x : ℂ => (x, y)) ⁻¹' {q : ℂ × ℂ | dist q.2 q.1 < ρ} = ball y ρ := fun y => by
    ext x; simp [dist_comm]
  simp only [e1] at h1
  simp only [e2, Complex.volume_ball, lintegral_const] at h2
  rw [← h1, h2]

lemma integral_real_ball (μ : Measure ℂ) [IsFiniteMeasure μ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable (fun x => μ.real (ball x ρ)) ∧ ∫ x, μ.real (ball x ρ) = π * ρ ^ 2 * μ.real univ := by
  have h := lintegral_ball μ ρ
  have hm : AEMeasurable (fun x => μ (ball x ρ)) volume := by
    have hS : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < ρ} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    exact (measurable_measure_prodMk_left (ν := μ) hS).aemeasurable
  have hfin : ∫⁻ x, μ (ball x ρ) ≠ ⊤ := by
    rw [h]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (measure_ne_top _ _)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hfin, ?_⟩
  have := integral_toReal hm (Filter.Eventually.of_forall fun x => measure_lt_top μ (ball x ρ))
  simp only [Measure.real]
  rw [this, h]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]; ring

/-! ## The bump functions -/

/-- A bump: `1` on `B(0,1/4)`, supported in `closedBall 0 (1/2)`. -/
def bω : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The mass of the bump. -/
def I₀ : ℝ := ∫ z, bω z

lemma I₀_pos : 0 < I₀ := bω.integral_pos

lemma contDiff_bω {n : ℕ∞} : ContDiff ℝ n (bω : ℂ → ℝ) := bω.contDiff

lemma tsupport_bω : tsupport (bω : ℂ → ℝ) ⊆ ball 0 1 := by
  rw [bω.tsupport_eq]; exact closedBall_subset_ball (by norm_num [bω])

lemma exists_bound1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) : ∃ C : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ C :=
  (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hfc.fderiv ℝ)

/-- `C²_c` functions have bounded derivatives. -/
lemma exists_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ z, ‖fderiv ℝ f z‖ ≤ C) ∧ ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C := by
  obtain ⟨C1, h1⟩ := exists_bound1 (hf.of_le one_le_two) hfc
  obtain ⟨C2, h2⟩ := exists_bound1 (hf.fderiv_right (m := 1) (by norm_num)) (hfc.fderiv ℝ)
  have p1 := (norm_nonneg _).trans (h1 0)
  have p2 := (norm_nonneg _).trans (h2 0)
  refine ⟨1 + C1 + C2, by linarith, fun z => ?_, fun z => ?_⟩
  · linarith [h1 z]
  · rw [← norm_D2]; linarith [h2 z]

lemma exists_Cω : ∃ C : ℝ, 1 ≤ C ∧ (∀ z, ‖fderiv ℝ bω z‖ ≤ C) ∧ ∀ z, ‖iteratedFDeriv ℝ 2 bω z‖ ≤ C :=
  exists_bound (contDiff_bω (n := 2)) bω.hasCompactSupport

lemma integral_pd_eq_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (j : Fin 2) :
    ∫ z, pd j f z = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ f x (dirV j)) :=
    (continuous_pd hf j).integrable_of_hasCompactSupport (compactSupport_pd hfc j)
  have h2 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℝ))
    (g := f) (v := dirV j) (by simp)
    (by simpa using h1) (by simpa using h2)
    (by fun_prop) (fun x _ => hf.differentiable one_ne_zero x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, integral_zero, neg_zero] at h
  exact h

lemma integral_reflect (g : ℂ → ℝ) (y : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ x, g (s⁻¹ • (y - x)) = s ^ 2 * ∫ z, g z := by
  rw [integral_sub_left_eq_self (fun z : ℂ => g (s⁻¹ • z)) volume y, Measure.integral_comp_smul]
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (by positivity), smul_eq_mul]

/-! ## The partition -/

lemma pd_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin 2) (y : ℂ) :
    pd j (fun y => f y * g y) y = f y * pd j g y + g y * pd j f y := by
  unfold pd
  have := ((hf.differentiable one_ne_zero y).hasFDerivAt.mul (hg.differentiable one_ne_zero y).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y * g y) y = _ := this
  rw [h2]; simp

lemma norm_fderiv_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (y : ℂ) :
    ‖fderiv ℝ (fun y => f y * g y) y‖ ≤ |f y| * ‖fderiv ℝ g y‖ + |g y| * ‖fderiv ℝ f y‖ := by
  have := ((hf.differentiable one_ne_zero y).hasFDerivAt.mul (hg.differentiable one_ne_zero y).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y * g y) y = _ := this
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

lemma partition_TW {A : ℂ → ℂ} {Λ : ℝ} (hA : Measurable A) (hΛ : ∀ z, ‖A z‖ ≤ Λ) (j : Fin 2) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => TW A j (fun y => resc x s bω y * φ y)) ∧
      ∫ x, TW A j (fun y => resc x s bω y * φ y) = ((s ^ 2 * I₀ : ℝ) : ℂ) * TW A j φ := by
  have hω1 : ContDiff ℝ 1 (bω : ℂ → ℝ) := contDiff_bω (n := 1)
  set G : ℂ × ℂ → ℝ := fun q => bω (s⁻¹ • (q.2 - q.1)) * pd j φ q.2 +
    φ q.2 * (s⁻¹ * pd j bω (s⁻¹ • (q.2 - q.1))) with hG
  have hGpd : ∀ x y, pd j (fun y => resc x s bω y * φ y) y = G (x, y) := fun x y => by
    rw [pd_mul (contDiff_resc hω1) hφ, pd_resc (hω1.differentiable one_ne_zero)]; rfl
  have hGc : Continuous G := by
    have h1 := continuous_pd hφ j
    have h2 := continuous_pd hω1 j
    have h3 := hω1.continuous
    have h4 := hφ.continuous
    fun_prop
  obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) (r + s)).prod (isCompact_closedBall (0 : ℂ) r)) ?_
    rintro ⟨x, y⟩ hxy
    by_cases hy : y ∈ tsupport φ
    · have hy' := hr hy
      have hx : x ∉ closedBall (0 : ℂ) (r + s) := fun hx => hxy ⟨hx, ball_subset_closedBall hy'⟩
      have hz : s⁻¹ • (y - x) ∉ tsupport (bω : ℂ → ℝ) := fun hz => by
        have := tsupport_bω hz
        rw [mem_ball_zero_iff, norm_resc_arg hs, div_lt_one hs] at this
        refine hx ?_
        rw [mem_closedBall]; rw [mem_ball] at hy'
        linarith [dist_triangle_left x 0 y]
      have e1 : bω (s⁻¹ • (y - x)) = 0 := image_eq_zero_of_notMem_tsupport hz
      have e2 : pd j bω (s⁻¹ • (y - x)) = 0 := by unfold pd; rw [fderiv_eq_zero_off hz]; simp
      simp only [hG]; rw [e1, e2]; simp
    · have e1 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      have e2 : pd j φ y = 0 := by unfold pd; rw [fderiv_eq_zero_off hy]; simp
      simp only [hG]; rw [e1, e2]; simp
  have hI : Integrable (fun q : ℂ × ℂ => ((G q : ℝ) : ℂ) * A q.2) (volume.prod volume) := by
    refine Integrable.mul_bdd (c := Λ) ?_ (hA.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hΛ q.2)
    exact (hGc.integrable_of_hasCompactSupport hGs).ofReal
  have hT : ∀ x, TW A j (fun y => resc x s bω y * φ y) = ∫ y, ((G (x, y) : ℝ) : ℂ) * A y := fun x => by
    unfold TW; simp only [hGpd]
  simp only [hT]
  refine ⟨hI.integral_prod_left, ?_⟩
  rw [integral_integral_swap hI]
  unfold TW
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_mul_const, integral_complex_ofReal]
  have h1 : ∫ x, G (x, y) = s ^ 2 * I₀ * pd j φ y := by
    have hh : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → Integrable fun x => g (s⁻¹ • (y - x)) := by
      intro g hg hgc
      have := (hg.integrable_of_hasCompactSupport hgc (μ := volume)).comp_smul (R := s⁻¹) (inv_ne_zero hs.ne')
      exact this.comp_sub_left y
    simp only [hG]
    rw [integral_add ((hh _ hω1.continuous bω.hasCompactSupport).mul_const _)
      (((hh _ (continuous_pd hω1 j) (compactSupport_pd bω.hasCompactSupport j)).const_mul _).const_mul _),
      integral_mul_const, integral_const_mul, integral_const_mul, integral_reflect _ y hs, integral_reflect _ y hs,
      integral_pd_eq_zero hω1 bω.hasCompactSupport]
    simp [I₀]
  rw [h1]; push_cast; ring

/-! ## The equation at scale `s` -/

/-- The fields `δ_ij W - H_ij`. -/
def fldA (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (i j : Fin 2) (z : ℂ) : ℂ := (if j = i then W z else 0) - H i j z

section
variable {W : ℂ → ℂ} {H : Fin 2 → Fin 2 → ℂ → ℂ} {Λ : ℝ}

lemma measurable_fldA (hW : Measurable W) (hH : ∀ i j, Measurable (H i j)) (i j : Fin 2) :
    Measurable (fldA W H i j) := by
  unfold fldA; split_ifs
  · exact hW.sub (hH i j)
  · exact measurable_const.sub (hH i j)

lemma norm_fldA (hWb : ∀ z, ‖W z‖ ≤ Λ) (hHb : ∀ i j z, ‖H i j z‖ ≤ Λ) (i j : Fin 2) (z : ℂ) :
    ‖fldA W H i j z‖ ≤ 2 * Λ := by
  have h0 : 0 ≤ Λ := (norm_nonneg _).trans (hWb 0)
  unfold fldA
  refine (norm_sub_le _ _).trans ?_
  split_ifs
  · linarith [hWb z, hHb i j z]
  · simp; linarith [hHb i j z]

lemma defect_eq_sum (hW : Measurable W) (hH : ∀ i j, Measurable (H i j)) (hWb : ∀ z, ‖W z‖ ≤ Λ)
    (hHb : ∀ i j z, ‖H i j z‖ ≤ Λ) (i : Fin 2) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    defect W H i φ = ∑ j, TW (fldA W H i j) j φ := by
  unfold TW defect
  rw [← integral_finsetSum _ fun j _ => integrable_mul_field (measurable_fldA hW hH i j) (norm_fldA hWb hHb i j)
    (continuous_pd hφ j) (compactSupport_pd hφc j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [fldA, mul_sub, Finset.sum_sub_distrib]
  simp

/-- `∫ W ∂_iφ = defect + Σ_j ∫ H_ij ∂_jφ`. -/
lemma norm_TW_le_defect (hW : Measurable W) (hH : ∀ i j, Measurable (H i j)) (hWb : ∀ z, ‖W z‖ ≤ Λ)
    (hHb : ∀ i j z, ‖H i j z‖ ≤ Λ) (i : Fin 2) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ‖TW W i φ‖ ≤ ‖defect W H i φ‖ + ∑ j, ∫ z, ‖H i j z‖ * ‖fderiv ℝ φ z‖ := by
  have hint := fun j => integrable_mul_field (hH i j) (hHb i j) (continuous_pd hφ j) (compactSupport_pd hφc j)
  have e : TW W i φ = defect W H i φ + ∑ j, TW (H i j) j φ := by
    unfold TW defect
    have hs := integrable_finsetSum Finset.univ fun j _ => hint j
    have h0 := integrable_mul_field hW hWb (continuous_pd hφ i) (compactSupport_pd hφc i)
    rw [← integral_finsetSum _ fun j _ => hint j, integral_sub h0 hs]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun z => ?_)
  · have h := integrable_mul_field (hH i j) (hHb i j) (g := fun z => ‖fderiv ℝ φ z‖)
      (hφ.continuous_fderiv one_ne_zero).norm (hφc.fderiv ℝ).norm
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  · rw [norm_mul, mul_comm, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (abs_pd_le j φ z) (norm_nonneg _)

/-- **The equation at scale `s`.** -/
theorem defect_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {W : ℂ → ℂ} {H : Fin 2 → Fin 2 → ℂ → ℂ} {Λ : ℝ}
    (_ : Measurable W) (_ : ∀ i j, Measurable (H i j)) (_ : ∀ z, ‖W z‖ ≤ Λ)
    (_ : ∀ i j z, ‖H i j z‖ ≤ Λ) (e : Measure ℂ) [IsFiniteMeasure e] (S : Set ℂ) (_ : MeasurableSet S)
    (s M a b : ℝ) (_ : 0 < s) (_ : 0 ≤ M) (i : Fin 2) (φ : ℂ → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
    (_ : ∀ z, |φ z| ≤ a) (_ : ∀ z, ‖fderiv ℝ φ z‖ ≤ b)
    (_ : ∀ x, (∃ y ∈ tsupport φ, dist y x < s) → ball x (4 * s) ⊆ S ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ ball x s → ∀ ℓ : ℝ, (∀ z, ‖fderiv ℝ ψ z‖ ≤ ℓ) →
        ‖defect W H i ψ‖ ≤ M * ℓ * e.real (ball x (4 * s))),
    ‖defect W H i φ‖ ≤ C₀ * M * (a / s + b) * e.real S := by
  obtain ⟨Cω, hC1, hCω, -⟩ := exists_Cω
  refine ⟨I₀⁻¹ * (16 * π * Cω), by have := I₀_pos; positivity, ?_⟩
  intro W H Λ hW hH hWb hHb e _ S hS s M a b hs hM i φ hφ hφc ha hb hloc
  have hI := I₀_pos
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hω1 : ContDiff ℝ 1 (bω : ℂ → ℝ) := contDiff_bω (n := 1)
  have hχ : ∀ x, ContDiff ℝ 1 (fun y => resc x s bω y * φ y) := fun x => (contDiff_resc hω1).mul hφ
  have hχs : ∀ x, tsupport (fun y => resc x s bω y * φ y) ⊆ ball x s := fun x =>
    (tsupport_mono' (f := resc x s bω) fun z hz => by simp [hz]).trans (by simpa using tsupport_resc_ball (p := x) hs tsupport_bω)
  have hχφ : ∀ x, tsupport (fun y => resc x s bω y * φ y) ⊆ tsupport φ := fun x =>
    tsupport_mono' fun z hz => by simp [hz]
  have hpart := fun j => partition_TW (measurable_fldA hW hH i j) (norm_fldA hWb hHb i j) j hφ hφc hs
  have hdef : ∀ x, defect W H i (fun y => resc x s bω y * φ y) =
      ∑ j, TW (fldA W H i j) j (fun y => resc x s bω y * φ y) := fun x =>
    defect_eq_sum hW hH hWb hHb i (hχ x) (compactSupport_of_ball (hχs x))
  have hsum : ∫ x, defect W H i (fun y => resc x s bω y * φ y) = ((s ^ 2 * I₀ : ℝ) : ℂ) * defect W H i φ := by
    simp only [hdef]
    rw [integral_finsetSum _ fun j _ => (hpart j).1, defect_eq_sum hW hH hWb hHb i hφ hφc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hpart j).2
  have hpt : ∀ x, ‖defect W H i (fun y => resc x s bω y * φ y)‖ ≤
      M * (Cω * (a / s + b)) * (e.restrict S).real (ball x (4 * s)) := by
    intro x
    by_cases hx : ∃ y ∈ tsupport φ, dist y x < s
    · obtain ⟨h1, h2⟩ := hloc x hx
      have h3 : (e.restrict S).real (ball x (4 * s)) = e.real (ball x (4 * s)) := by
        rw [measureReal_restrict_apply measurableSet_ball, inter_eq_left.2 h1]
      rw [h3]
      refine h2 _ (hχ x) (hχs x) _ fun z => ?_
      refine (norm_fderiv_mul (contDiff_resc hω1) hφ z).trans ?_
      have e1 : |resc x s bω z| ≤ 1 := by
        unfold resc; rw [abs_of_nonneg bω.nonneg]; exact bω.le_one
      have e2 : ‖fderiv ℝ (resc x s bω) z‖ ≤ s⁻¹ * Cω := by
        rw [norm_fderiv_resc hs (hω1.differentiable one_ne_zero)]
        exact mul_le_mul_of_nonneg_left (hCω _) (by positivity)
      calc _ ≤ 1 * b + a * (s⁻¹ * Cω) :=
            add_le_add (mul_le_mul e1 (hb z) (norm_nonneg _) zero_le_one)
              (mul_le_mul (ha z) e2 (norm_nonneg _) ha0)
        _ ≤ Cω * b + a * (s⁻¹ * Cω) := by gcongr
        _ = Cω * (a / s + b) := by ring
    · have : (fun y => resc x s bω y * φ y) = fun _ => 0 := by
        funext y
        by_contra hne
        have hy : y ∈ tsupport fun y => resc x s bω y * φ y := subset_tsupport _ hne
        exact hx ⟨y, hχφ x hy, hχs x hy⟩
      rw [this]
      have : defect W H i (fun _ => 0) = 0 := by simp [defect, pd]
      rw [this, norm_zero]; positivity
  obtain ⟨hJ1, hJ2⟩ := integral_real_ball (e.restrict S) (ρ := 4 * s) (by positivity)
  have hfin := norm_integral_le_of_norm_le (hJ1.const_mul (M * (Cω * (a / s + b)))) (Filter.Eventually.of_forall hpt)
  rw [hsum, integral_const_mul, hJ2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hfin
  have h4 : (e.restrict S).real univ = e.real S := by simp [measureReal_def]
  rw [h4] at hfin
  have h5 : 0 < s ^ 2 * I₀ := by positivity
  refine le_of_mul_le_mul_left (hfin.trans (le_of_eq ?_)) h5
  field_simp; ring

end

end Paper3.SqrtLimit.G
