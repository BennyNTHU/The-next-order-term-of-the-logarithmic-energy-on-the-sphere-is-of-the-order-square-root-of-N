import SqrtLower.Q.Radial

/-!
# Node Q: the quantised radial function

For `y₀ ∈ S²` let `𝓘 = r(W)` be the shadow of the bad faces,
`ν(B(s)) = (π/3) n(s) − σ(B(s))` with `n(s) ∈ ℤ`, and
`g(s) = sgn ν(B(s)) · 1[s ∉ 𝓘']`, `𝓘' ⊇ 𝓘` a measurable hull of `𝓘` of the same measure.
Then `Ψ = G ∘ r` (`radial`) is `1`-Lipschitz, constant on every bad region (its `r`-values form
an interval inside `𝓘`), and by the layer formula
`∫ Ψ dν = ∫_{(0,π] ∖ 𝓘'} |ν(B(s))| ds`.
For `s ∈ [1/5, 2/5]` the cap area `σ(B(s))` lies in `[π/100, 4π/25]`, so `|ν(B(s))| ≥ π/100`
whatever the integer `n(s)` is. Hence `∫ Ψ dν ≥ (π/100)(1/5 − |𝓘|)`:
`QuantBound (π/500) (π/100)`.
-/

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

local notation "∠" => InnerProductGeometry.angle

/-! ## 1. Quantisation: `n(s) ∈ ℤ` and the cap area for `s ∈ [1/5, 2/5]` -/

theorem nAt_int (Z : Fin N → Space) (y₀ : Space) (s : ℝ) : ∃ k : ℤ, nAt Z y₀ s = k := by
  refine ⟨∑ v, ((6 : ℤ) - deg Z v) * if ∠ (Z v) y₀ < s then 1 else 0, ?_⟩
  push_cast [nAt, charge]
  rfl

theorem quant_abs {k : ℤ} {a : ℝ} (h0 : π / 100 ≤ a) (h1 : a ≤ 4 * π / 25) :
    π / 100 ≤ |π / 3 * k - a| := by
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have : π / 3 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    rw [abs_of_neg (by linarith [pi_pos])]; linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : π / 3 ≤ π / 3 * k := le_mul_of_one_le_right (by positivity) this
    rw [abs_of_pos (by linarith [pi_pos])]; linarith [pi_pos]

/-- `y₀` as a point of `S²`. -/
def ptOf (y₀ : Space) (hy : ‖y₀‖ = 1) : Point := ⟨y₀, mem_sphere_zero_iff_norm.mpr hy⟩

theorem dist_ptOf {y₀ : Space} (hy : ‖y₀‖ = 1) (x : Point) :
    dist x (ptOf y₀ hy) = ‖(x : Space) - y₀‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]; rfl

theorem capA_ge {y₀ : Space} (hy : ‖y₀‖ = 1) {s : ℝ} (hs : 1 / 5 ≤ s) : π / 100 ≤ capA y₀ s := by
  have hb := sphereArea_ball pole (ptOf y₀ hy) (c := 1 / 10) (by norm_num) (by norm_num)
  calc π / 100 = areaS.real (Metric.ball (ptOf y₀ hy) (1 / 10)) := by
        rw [areaS, hb]; ring
    _ ≤ capA y₀ s := by
        refine measureReal_mono fun x hx => ?_
        rw [Metric.mem_ball, dist_ptOf] at hx
        have h := angle_le_chord (norm_point x) hy
        show ∠ (x : Space) y₀ < s
        nlinarith [pi_le_four, pi_pos]

theorem capA_le {y₀ : Space} (hy : ‖y₀‖ = 1) {s : ℝ} (hs : s ≤ 2 / 5) :
    capA y₀ s ≤ 4 * π / 25 := by
  have hb := sphereArea_ball pole (ptOf y₀ hy) (c := 2 / 5) (by norm_num) (by norm_num)
  calc capA y₀ s ≤ areaS.real (Metric.ball (ptOf y₀ hy) (2 / 5)) := by
        refine measureReal_mono fun x (hx : ∠ (x : Space) y₀ < s) => ?_
        rw [Metric.mem_ball, dist_ptOf]
        by_contra hc
        rw [not_lt] at hc
        have hcos := one_sub_sq_div_two_le_cos (x := (2 / 5 : ℝ))
        have h := le_angle_of_chord (norm_point x) hy (s := 2 / 5) (by linarith [pi_gt_three])
          (by nlinarith)
        linarith
    _ = 4 * π / 25 := by rw [areaS, hb]; ring

theorem abs_nuAt_ge (Z : Fin N → Space) {y₀ : Space} (hy : ‖y₀‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) : π / 100 ≤ |nuAt Z y₀ s| := by
  obtain ⟨k, hk⟩ := nAt_int Z y₀ s
  rw [nuAt, hk]
  exact quant_abs (capA_ge hy hs.1) (capA_le hy hs.2)

theorem nuAt_bound (Z : Fin N → Space) (y₀ : Space) (s : ℝ) :
    |nuAt Z y₀ s| ≤ π / 3 * ∑ v, |charge Z v| + 4 * π := by
  rw [nuAt]
  refine (abs_sub _ _).trans (add_le_add ?_ (capA_bound y₀ s))
  rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (nAt_bound Z y₀ s) (by positivity)

/-! ## 2. The profile `g` -/

/-- `g(s) = sgn ν(B(s)) · 1[s ∉ 𝓘']`, `𝓘' = toMeasurable 𝓘`. -/
noncomputable def gQ (Z : Fin N → Space) (y₀ : Space) : ℝ → ℝ :=
  (toMeasurable volume (shadow Z y₀))ᶜ.indicator fun s => if nuAt Z y₀ s < 0 then -1 else 1

theorem measurable_gQ (Z : Fin N → Space) (y₀ : Space) : Measurable (gQ Z y₀) :=
  (Measurable.ite (measurableSet_lt (measurable_nuAt Z y₀) measurable_const) measurable_const
      measurable_const).indicator (measurableSet_toMeasurable _ _).compl

theorem gQ_of_mem {Z : Fin N → Space} {y₀ : Space} {s : ℝ}
    (h : s ∈ toMeasurable volume (shadow Z y₀)) : gQ Z y₀ s = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h) _

theorem gQ_mul (Z : Fin N → Space) (y₀ : Space) (s : ℝ) :
    gQ Z y₀ s * nuAt Z y₀ s =
      (toMeasurable volume (shadow Z y₀))ᶜ.indicator (fun s => |nuAt Z y₀ s|) s := by
  by_cases h : s ∈ toMeasurable volume (shadow Z y₀)
  · rw [gQ_of_mem h, zero_mul, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
  · rw [gQ, Set.indicator_of_mem h, Set.indicator_of_mem h]
    split_ifs with h2
    · rw [abs_of_neg h2]; ring
    · rw [abs_of_nonneg (not_lt.mp h2)]; ring

theorem gQ_bound (Z : Fin N → Space) (y₀ : Space) (s : ℝ) : |gQ Z y₀ s| ≤ 1 := by
  by_cases h : s ∈ toMeasurable volume (shadow Z y₀)
  · rw [gQ_of_mem h]; simp
  · rw [gQ, Set.indicator_of_mem h]; split_ifs <;> simp

/-! ## 3. Node Q -/

theorem quantBound : QuantBound (π / 500) (π / 100) := by
  intro N Z hZ y₀ hy
  have hy0 : y₀ ≠ 0 := by rintro rfl; simp at hy
  set M := toMeasurable volume (shadow Z y₀) with hMdef
  refine ⟨radial (gQ Z y₀) y₀,
    fun x y _ _ => radial_lip (measurable_gQ Z y₀) (gQ_bound Z y₀) y₀ x y, ?_, ?_⟩
  · -- constant on the bad regions
    intro t ht x hx
    have htT : t ∈ T Z := (Finset.mem_filter.mp ht).1
    refine radial_eq_of_uIcc (measurable_gQ Z y₀) (gQ_bound Z y₀) fun s hs => ?_
    obtain ⟨p, hp, rfl⟩ := uIcc_angle_subset hZ htT hy0 hx hs
    have hM : ∠ p y₀ ∈ M :=
      subset_toMeasurable _ _ ⟨p, Set.mem_iUnion₂.mpr ⟨t, ht, hp⟩, rfl⟩
    exact gQ_of_mem hM
  · -- the lower bound
    rw [nuInt_radial Z y₀ (measurable_gQ Z y₀) (gQ_bound Z y₀)]
    set A : Set ℝ := Set.Icc (1 / 5 : ℝ) (2 / 5) \ M with hAdef
    have hA : MeasurableSet A := measurableSet_Icc.diff (measurableSet_toMeasurable _ _)
    have hsh : shadow Z y₀ ⊆ Set.Icc 0 π := by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hMfin : volume M < ⊤ := by
      rw [hMdef, measure_toMeasurable]; exact (measure_mono hsh).trans_lt measure_Icc_lt_top
    have hAfin : volume A < ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top
    have hMr : volume.real M = volume.real (shadow Z y₀) := by
      simp only [Measure.real, hMdef, measure_toMeasurable]
    -- `|A| ≥ 1/5 − |𝓘|`
    have hvol : 1 / 5 - volume.real (shadow Z y₀) ≤ volume.real A := by
      have hcov : Set.Icc (1 / 5 : ℝ) (2 / 5) ⊆ A ∪ M := by
        intro s hs
        by_cases h : s ∈ M
        · exact Or.inr h
        · exact Or.inl ⟨hs, h⟩
      have h1 := measureReal_mono hcov (measure_union_lt_top hAfin hMfin).ne
      have h2 := measureReal_union_le (μ := volume) A M
      rw [Real.volume_real_Icc_of_le (by norm_num)] at h1
      linarith
    -- the pointwise bound
    have hle : ∀ s, A.indicator (fun _ => π / 100) s ≤ gQ Z y₀ s * nuAt Z y₀ s := by
      intro s
      rw [gQ_mul]
      by_cases hs : s ∈ A
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs.2]
        exact abs_nuAt_ge Z hy hs.1
      · rw [Set.indicator_of_notMem hs]
        exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hAsub : A ⊆ Set.Ioc 0 π := fun s hs =>
      ⟨by linarith [hs.1.1], by linarith [hs.1.2, pi_gt_three]⟩
    have hint : ∫ s in Set.Ioc 0 π, A.indicator (fun _ => π / 100) s =
        volume.real A * (π / 100) := by
      rw [integral_indicator_const _ hA, measureReal_restrict_apply hA,
        Set.inter_eq_left.mpr hAsub, smul_eq_mul]
    have hmono := setIntegral_mono
      (intOn_of_bdd (measurable_const.indicator hA) (π / 100) fun s => by
        by_cases hs : s ∈ A
        · rw [Set.indicator_of_mem hs, abs_of_pos (by positivity)]
        · rw [Set.indicator_of_notMem hs]; simp; positivity)
      (intOn_of_bdd ((measurable_gQ Z y₀).mul (measurable_nuAt Z y₀)) _ fun s => by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (gQ_bound Z y₀ s)).trans (nuAt_bound Z y₀ s))
      hle
    rw [hint] at hmono
    simp only [Pi.mul_apply] at hmono
    have := mul_le_mul_of_nonneg_right hvol (by positivity : (0 : ℝ) ≤ π / 100)
    linarith

/-- **Node Q**, with `c_Q = π/500`, `c_I = π/100`. -/
theorem nodeQ : NodeQ := ⟨π / 500, π / 100, by positivity, by positivity, quantBound⟩

end SphericalLogEnergy.Strain.SqrtLower
