import SqrtLimit.X.Defs

/-!
# Node X: from the glued block to a `Block`

`block_of_pre`: the correction X5 on every rectangle and the energy identity X6 turn a `Pre` into a `Block` with
energy at most `Pre.budget`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X

open Paper3.SqrtUpper (eHex)

theorem measurableSet_recC (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (recC x₀ x₁ y₀ y₁) :=
  ((isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter <|
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)).measurableSet

theorem isOpen_boxC (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (boxC x₀ x₁ y₀ y₁) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter <|
    (isOpen_lt Complex.continuous_re continuous_const).inter <|
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)

theorem isBounded_recC (x₀ x₁ y₀ y₁ : ℝ) : Bornology.IsBounded (recC x₀ x₁ y₀ y₁) := by
  refine (isBounded_iff_forall_norm_le).2 ⟨(|x₀| + |x₁|) + (|y₀| + |y₁|), fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hre : |z.re| ≤ |x₀| + |x₁| := abs_le.2
    ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁], by linarith [le_abs_self x₁, abs_nonneg x₀]⟩
  have him : |z.im| ≤ |y₀| + |y₁| := abs_le.2
    ⟨by linarith [neg_abs_le y₀, abs_nonneg y₁], by linarith [le_abs_self y₁, abs_nonneg y₀]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

theorem boxC_subset_recC (x₀ x₁ y₀ y₁ : ℝ) : boxC x₀ x₁ y₀ y₁ ⊆ recC x₀ x₁ y₀ y₁ :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem continuous_gradientC {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- A bounded measurable function that vanishes off a bounded set, times a continuous one, is integrable. -/
theorem integrable_of_off {f : ℂ → ℝ} {B : Set ℂ} (hB : Bornology.IsBounded B) (hf : Measurable f)
    (hoff : ∀ w, w ∉ B → f w = 0) {M : ℝ} (hM : ∀ w ∈ B, |f w| ≤ M) : Integrable f := by
  have hsub : B ⊆ closure B := subset_closure
  have hc : IsCompact (closure B) := hB.isCompact_closure
  have h1 : IntegrableOn f (closure B) := by
    refine Measure.integrableOn_of_bounded (M := max M 0) hc.measure_ne_top hf.aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs]
    by_cases h : w ∈ B
    · exact (hM w h).trans (le_max_left _ _)
    · rw [hoff w h, abs_zero]; exact le_max_right _ _
  exact (integrableOn_iff_integrable_of_support_subset fun w hw => hsub (by
    by_contra h; exact hw (hoff w h))).1 h1

theorem integrable_pair {V : ℂ → ℂ} {B : Set ℂ} (hB : Bornology.IsBounded B) (hV : Measurable V)
    (hoff : ∀ w, w ∉ B → V w = 0) {M : ℝ} (hM : ∀ w, ‖V w‖ ≤ M) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Integrable fun w => ⟪V w, gradient φ w⟫_ℝ := by
  have hg := continuous_gradientC hφ
  obtain ⟨C, hC⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine integrable_of_off hB (hV.inner hg.measurable) (fun w hw => by rw [hoff w hw, inner_zero_left])
    (M := M * C) fun w hw => ?_
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hM w) (hC w (subset_closure hw)) (norm_nonneg _) ((norm_nonneg _).trans (hM w)))

theorem integrable_sq {V : ℂ → ℂ} {B : Set ℂ} (hB : Bornology.IsBounded B) (hV : Measurable V)
    (hoff : ∀ w, w ∉ B → V w = 0) {M : ℝ} (hM : ∀ w, ‖V w‖ ≤ M) : Integrable fun w => ‖V w‖ ^ 2 := by
  refine integrable_of_off hB (hV.norm.pow_const 2) (fun w hw => by simp [hoff w hw]) (M := M ^ 2) fun w _ => ?_
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM w) 2

theorem Shape.isBounded (G : Shape) : Bornology.IsBounded G.S :=
  (isBounded_recC (G.xl - 2) (G.xr + 2) 0 (G.win * G.R)).subset fun z hz => G.S_subset z hz

theorem Pre.isOpen_boxes (G : Pre) : IsOpen G.boxes := isOpen_iUnion fun _ => isOpen_boxC _ _ _ _

theorem Pre.boxes_sub (G : Pre) : G.boxes ⊆ G.S := iUnion_subset G.box_sub

/-- **From the glued block to a block** (X5 on every rectangle, then X6). -/
theorem block_of_pre (hC : CorrectionStatement) (hI : IdentityStatement) (G : Pre) :
    ∃ b : Block, b.pts = G.pts ∧ b.win = G.win ∧ b.R = G.R ∧ b.m = G.m ∧ b.βl = G.βl ∧ b.βr = G.βr ∧
      b.bad.card = G.bad.card ∧ b.xl = G.xl ∧ b.xr = G.xr ∧ b.W ≤ G.budget := by
  obtain ⟨Mf, hMf⟩ := G.bounded_f
  choose V hVm hVb hVoff hVdiv hVsq using fun j => hC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j) Mf (G.f j) (G.hx j) (G.hy j)
    (G.measurable_f j) (hMf j) (G.f_off j) (G.neutral j)
  choose MV hMV using hVb
  have hbox (j) : Bornology.IsBounded (boxC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j)) :=
    (isBounded_recC _ _ _ _).subset (boxC_subset_recC _ _ _ _)
  set U : ℂ → ℂ := fun w => ∑ j, V j w with hU
  have hUm : Measurable U := Finset.measurable_sum _ fun j _ => hVm j
  have hUb : ∀ w, ‖U w‖ ≤ ∑ j, MV j := fun w => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hMV j w)
  have hUoff : ∀ w, w ∉ G.boxes → U w = 0 := fun w hw =>
    Finset.sum_eq_zero fun j _ => hVoff j w fun h => hw (mem_iUnion.2 ⟨j, h⟩)
  have hSb := G.toShape.isBounded
  have hBb : Bornology.IsBounded G.boxes := hSb.subset G.boxes_sub
  have hBm : MeasurableSet G.boxes := G.isOpen_boxes.measurableSet
  have hUsq : Integrable fun w => ‖U w‖ ^ 2 := integrable_sq hBb hUm hUoff hUb
  set E : ℂ → ℂ := fun w => G.E₁ w + U w with hE
  -- the weak identity
  have hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
      ∫ z in G.S, ⟪E z, gradient φ z⟫_ℝ = 2 * π * ∑ p ∈ G.pts, φ p - 2 * π * ∫ z in G.S, φ z := by
    intro φ hφ
    have h1 := integrable_pair hBb hUm hUoff hUb hφ
    have h2 : ∫ z in G.S, ⟪U z, gradient φ z⟫_ℝ = -∑ j, ∫ w, G.f j w * φ w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [hUoff w fun h => hw (G.boxes_sub h), inner_zero_left]]
      simp only [hU, sum_inner]
      rw [integral_finsetSum _ fun j _ => integrable_pair (hbox j) (hVm j) (hVoff j) (hMV j) hφ,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hVdiv j φ hφ
    simp only [hE, inner_add_left]
    rw [integral_add (G.integrable φ hφ) h1.integrableOn, h2, G.weak φ hφ]
    ring
  have hEm : AEStronglyMeasurable E (volume.restrict G.S) := G.aesm.add hUm.aestronglyMeasurable
  have hsq : ∀ η > 0, IntegrableOn (fun z => ‖E z‖ ^ 2) (G.S \ ⋃ p ∈ G.pts, ball p η) := by
    intro η hη
    have h1 := ((G.sq_integrable η hη).const_mul 2).add (hUsq.integrableOn.const_mul 2)
    refine Integrable.mono' h1 ((hEm.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)).norm.pow 2)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := norm_add_le (G.E₁ w) (U w)
    simp only [hE, Pi.add_apply]
    nlinarith [sq_nonneg (‖G.E₁ w‖ - ‖U w‖), norm_nonneg (G.E₁ w + U w), norm_nonneg (G.E₁ w), norm_nonneg (U w)]
  have hpole : ∃ r > 0, ∃ M : ℝ, ∀ p ∈ G.pts, ∀ z ∈ G.S, z ≠ p → ‖z - p‖ < r →
      ‖E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M := by
    obtain ⟨r, hr, M, hM⟩ := G.pole_bound
    refine ⟨r, hr, M + ∑ j, MV j, fun p hp z hz h1 h2 => ?_⟩
    rw [show E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ) = (G.E₁ z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)) + U z by
      simp only [hE]; ring]
    exact (norm_add_le _ _).trans (add_le_add (hM p hp z hz h1 h2) (hUb z))
  have hen := hI G.S G.pts E G.Z G.M G.τ G.measurableSet_S hSb G.pts_interior hEm hsq hpole hweak G.lipschitz_Z
    G.hasTrial
  refine ⟨{ G.toShape with
      E := E
      W := G.τ + (∫ z in G.S, ‖E z - gradient (logPot G.pts G.Z) z‖ ^ 2) / (2 * π)
      aestronglyMeasurable_E := hEm
      sq_integrable := hsq
      pole_bound := hpole
      weak_div := hweak
      energy := hen }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  -- the energy
  change G.τ + (∫ z in G.S, ‖E z - gradient (logPot G.pts G.Z) z‖ ^ 2) / (2 * π) ≤ G.budget
  set g : ℂ → ℂ := gradient (logPot G.pts G.Z)
  have hmis : IntegrableOn G.mis G.S := G.sq_mismatch
  have hEg : AEStronglyMeasurable (fun z => E z - g z) (volume.restrict G.S) := by
    refine (G.aesm_mismatch.add hUm.aestronglyMeasurable).congr (Eventually.of_forall fun z => ?_)
    simp only [hE, Pi.add_apply]; ring
  have hpt : ∀ z, ‖E z - g z‖ ^ 2 ≤ 2 * G.mis z + 2 * ‖U z‖ ^ 2 := by
    intro z
    have h1 : E z - g z = (G.E₁ z - g z) + U z := by simp only [hE]; ring
    have h2 := norm_add_le (G.E₁ z - g z) (U z)
    rw [h1]
    change _ ≤ 2 * ‖G.E₁ z - g z‖ ^ 2 + _
    nlinarith [sq_nonneg (‖G.E₁ z - g z‖ - ‖U z‖), norm_nonneg (G.E₁ z - g z + U z), norm_nonneg (G.E₁ z - g z),
      norm_nonneg (U z)]
  have hint : IntegrableOn (fun z => ‖E z - g z‖ ^ 2) G.S := by
    refine Integrable.mono' ((hmis.const_mul 2).add (hUsq.integrableOn.const_mul 2)) (hEg.norm.pow 2)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt z
  have hsplit : ∫ z in G.S, ‖E z - g z‖ ^ 2 =
      (∫ z in G.S \ G.boxes, ‖E z - g z‖ ^ 2) + ∫ z in G.boxes, ‖E z - g z‖ ^ 2 := by
    have h := setIntegral_union (disjoint_sdiff_left (s := G.boxes) (t := G.S)) hBm
      (hint.mono_set sdiff_subset) (hint.mono_set G.boxes_sub)
    rwa [sdiff_union_of_subset G.boxes_sub] at h
  have hout : ∫ z in G.S \ G.boxes, ‖E z - g z‖ ^ 2 = ∫ z in G.S \ G.boxes, G.mis z := by
    refine setIntegral_congr_fun (G.measurableSet_S.diff hBm) fun z hz => ?_
    simp only [hE, hUoff z hz.2, add_zero]; rfl
  have hin : ∫ z in G.boxes, ‖E z - g z‖ ^ 2 ≤ 2 * (∫ z in G.boxes, G.mis z) + 2 * ∫ z, ‖U z‖ ^ 2 := by
    have h1 : ∫ z in G.boxes, ‖E z - g z‖ ^ 2 ≤ ∫ z in G.boxes, (2 * G.mis z + 2 * ‖U z‖ ^ 2) :=
      setIntegral_mono (hint.mono_set G.boxes_sub)
        (((hmis.mono_set G.boxes_sub).const_mul 2).add (hUsq.integrableOn.const_mul 2)) hpt
    have h2 : ∫ z in G.boxes, ‖U z‖ ^ 2 ≤ ∫ z, ‖U z‖ ^ 2 :=
      setIntegral_le_integral hUsq (Eventually.of_forall fun _ => by positivity)
    rw [integral_add ((hmis.mono_set G.boxes_sub).const_mul 2) (hUsq.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hUle : ∫ z, ‖U z‖ ^ 2 ≤
      16 * ∑ j, ((G.x₁ j - G.x₀ j) ^ 2 + (G.y₁ j - G.y₀ j) ^ 2) * ∫ w, G.f j w ^ 2 := by
    have hVi (j) := integrable_sq (hbox j) (hVm j) (hVoff j) (hMV j)
    have hp : ∀ z, ‖U z‖ ^ 2 ≤ 4 * ∑ j, ‖V j z‖ ^ 2 := by
      intro z
      set c : Fin G.k → ℝ := fun j => (boxC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j)).indicator (fun _ => (1 : ℝ)) z
      have h1 : ‖U z‖ ≤ ∑ j, c j * ‖V j z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        by_cases h : z ∈ boxC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j)
        · simp [c, h]
        · simp [hVoff j z h]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun j => ‖V j z‖
      have h3 : ∑ j, c j ^ 2 ≤ 4 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (G.overlap z)
        by_cases h : z ∈ boxC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j) <;> simp [c, h]
      calc ‖U z‖ ^ 2 ≤ (∑ j, c j * ‖V j z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => by positivity)
    calc ∫ z, ‖U z‖ ^ 2 ≤ ∫ z, 4 * ∑ j, ‖V j z‖ ^ 2 :=
          integral_mono hUsq ((integrable_finsetSum _ fun j _ => hVi j).const_mul 4) hp
      _ = 4 * ∑ j, ∫ z, ‖V j z‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hVi j]
      _ ≤ 4 * ∑ j, (4 * ((G.x₁ j - G.x₀ j) ^ 2 + (G.y₁ j - G.y₀ j) ^ 2) * ∫ w, G.f j w ^ 2) := by
          gcongr with j _; exact hVsq j
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hπ := pi_pos
  unfold Pre.budget
  rw [hsplit, hout]
  set A := ∫ z in G.S \ G.boxes, G.mis z
  set B := ∫ z in G.boxes, G.mis z
  set Q := ∑ j, ((G.x₁ j - G.x₀ j) ^ 2 + (G.y₁ j - G.y₀ j) ^ 2) * ∫ w, G.f j w ^ 2
  have h3 : (A + ∫ z in G.boxes, ‖E z - g z‖ ^ 2) / (2 * π) ≤ (A + (2 * B + 32 * Q)) / (2 * π) := by
    gcongr; linarith
  have h4 : (A + (2 * B + 32 * Q)) / (2 * π) = A / (2 * π) + B / π + 16 / π * Q := by field_simp; ring
  linarith

end Paper3.SqrtLimit.X
