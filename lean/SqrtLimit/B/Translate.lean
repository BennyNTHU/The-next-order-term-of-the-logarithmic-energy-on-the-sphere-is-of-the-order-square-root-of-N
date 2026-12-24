import SqrtLimit.B.Compact

/-!
# Node B, step 4: translations

A function that is close to a constant in every cell and on the sides of every cell changes little in `L¹` under
translations: `∫_{[l,1-l]²} |u(z - h) - u(z)| ≤ 2 T (1/n + l)` for `|h| < l`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

/-- Extension by zero of a matrix. -/
def ext0 {n : ℕ} (c : Fin n → Fin n → ℂ) (i j : ℕ) : ℂ :=
  if h : i < n ∧ j < n then c ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma ext0_fin {n : ℕ} (c : Fin n → Fin n → ℂ) (a b : Fin n) : ext0 c a b = c a b := by
  simp [ext0]

/-- The step function with the value `c a b` on the cell `(a, b)`. -/
def stepF {n : ℕ} (c : Fin n → Fin n → ℂ) (z : ℂ) : ℂ := ext0 c ⌊n * z.re⌋₊ ⌊n * z.im⌋₊

lemma measurable_stepF {n : ℕ} (c : Fin n → Fin n → ℂ) : Measurable (stepF c) := by
  have h : Measurable fun p : ℕ × ℕ => ext0 c p.1 p.2 := Measurable.of_discrete
  exact h.comp ((Nat.measurable_floor.comp (by fun_prop)).prodMk (Nat.measurable_floor.comp (by fun_prop)))

lemma norm_stepF_le {n : ℕ} (c : Fin n → Fin n → ℂ) (z : ℂ) : ‖stepF c z‖ ≤ ∑ a, ∑ b, ‖c a b‖ := by
  unfold stepF ext0
  split_ifs with h
  · exact (Finset.single_le_sum (f := fun b => ‖c ⟨_, h.1⟩ b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖c a b‖) (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _)
        (Finset.mem_univ _))
  · rw [norm_zero]; positivity

/-- A sequence evaluated at two integer parts: only the jumps between them count. -/
lemma jump_bound {m : ℕ} {n : ℕ} (hn : 1 ≤ n) (hnm : n = m + 1) (c : ℕ → ℂ) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) :
    ‖c ⌊n * x⌋₊ - c ⌊n * y⌋₊‖ ≤ ∑ i ∈ Finset.range m,
      ‖c (i + 1) - c i‖ * (Ioc (min x y) (max x y)).indicator 1 (((i : ℝ) + 1) / n) := by
  wlog hxy : y ≤ x generalizing x y
  · rw [norm_sub_rev, min_comm, max_comm]; exact this hy hx (le_of_not_ge hxy)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [min_eq_right hxy, max_eq_left hxy]
  have hle : ⌊n * y⌋₊ ≤ ⌊n * x⌋₊ := Nat.floor_le_floor (by gcongr)
  have hlt := floor_lt hn hx
  rw [← dist_eq_norm, dist_comm]
  refine (dist_le_Ico_sum_dist c hle).trans ?_
  have hsub : Finset.Ico ⌊n * y⌋₊ ⌊n * x⌋₊ ⊆ Finset.range m := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]; omega
  refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ?_)
  · rw [Finset.mem_Ico] at hi
    have h1 : n * y < i + 1 := by exact_mod_cast (Nat.floor_lt' (Nat.succ_ne_zero i)).1 (Nat.lt_succ_of_le hi.1)
    have h2 : ((i : ℝ) + 1) ≤ n * x := by
      have := (Nat.le_floor_iff (by have := hx.1; positivity)).1 (Nat.succ_le_of_lt hi.2)
      exact_mod_cast this
    rw [indicator_of_mem, Pi.one_apply, mul_one, dist_comm, dist_eq_norm]
    constructor
    · rw [lt_div_iff₀ hn']; linarith
    · rw [div_le_iff₀ hn']; linarith
  · exact mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Sum of the jumps along a line, given the distances to a common value on the two sides. -/
lemma sum_jumps {m : ℕ} {c : ℕ → ℂ} {L R : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (h : ∀ i, ‖c (i + 1) - c i‖ ≤ K * (L (i + 1) + R i)) :
    ∑ i ∈ Finset.range m, ‖c (i + 1) - c i‖ ≤ K * ∑ i ∈ Finset.range (m + 1), (L i + R i) := by
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_range_succ' L]; linarith [hL 0]
  · rw [Finset.sum_range_succ R]; linarith [hR m]

/-- Two constants near the same function on an interval. -/
lemma const_near {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ} (hg : Continuous g) (c c' : ℂ) (j : ℕ) :
    ‖c' - c‖ ≤ n * ((∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖g t - c'‖) +
      ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖g t - c‖) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := by gcongr; linarith
  have h1 : ∀ c, IntervalIntegrable (fun t => ‖g t - c‖) volume ((j : ℝ) / n) (((j : ℝ) + 1) / n) := fun c =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_add (h1 _) (h1 _)]
  have h2 := intervalIntegral.integral_mono_on hle (f := fun _ => ‖c' - c‖) (by simp) ((h1 c').add (h1 c))
    fun t _ => by
      calc ‖c' - c‖ = ‖(g t - c) - (g t - c')‖ := by congr 1; ring
        _ ≤ ‖g t - c‖ + ‖g t - c'‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have e : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / n := by ring
  rw [e, one_div, inv_mul_le_iff₀ hn'] at h2
  exact h2

section
variable {n : ℕ} {u : ℂ → ℂ} {c : Fin n → Fin n → ℂ} {T : ℝ}

lemma cell_nonneg (u : ℂ → ℂ) (n : ℕ) (a b : Fin n) (c : ℂ) : 0 ≤ n * ∫ z in cellQ n a b, ‖u z - c‖ :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

lemma bdry_nonneg (u : ℂ → ℂ) (n : ℕ) (a b : Fin n) (c : ℂ) : 0 ≤ bdryDist u n a b c := by
  unfold bdryDist
  have h : ∀ a : Fin n, (a : ℝ) / n ≤ ((a : ℝ) + 1) / n := fun a => by gcongr; linarith
  exact add_nonneg (intervalIntegral.integral_nonneg (h a) fun _ _ => by positivity)
    (intervalIntegral.integral_nonneg (h b) fun _ _ => by positivity)

variable (hn : 1 ≤ n) (hu : Continuous u)
  (hT : ∑ a : Fin n, ∑ b : Fin n, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) ≤ T)
include hn hu hT

/-- `u` is close to the step function. -/
lemma step_close : ∫ z in unitQ, ‖u z - stepF c z‖ ≤ T / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : IntegrableOn (fun z => ‖u z - stepF c z‖) unitQ := by
    have h1 : IntegrableOn (stepF c) unitQ := Measure.integrableOn_of_bounded isCompact_unitQ.measure_lt_top.ne
      (measurable_stepF c).aestronglyMeasurable (Eventually.of_forall fun z => norm_stepF_le c z)
    exact ((hu.continuousOn.integrableOn_compact isCompact_unitQ).sub h1).norm
  rw [le_div_iff₀ hn', sum_cells hn hint, mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) hT
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have : ∫ z in cellQ n a b, ‖u z - stepF c z‖ = ∫ z in cellQ n a b, ‖u z - c a b‖ := by
    rw [← setIntegral_congr_set (cellO_ae n a b), ← setIntegral_congr_set (cellO_ae n a b)]
    refine setIntegral_congr_fun (measurable_cellO _ _ _) fun z hz => ?_
    have := (mem_cellO hn a b (cellO_subset _ _ hz)).1 hz
    simp only [stepF, this.1, this.2, ext0_fin]
  rw [this]
  linarith [bdry_nonneg u n a b (c a b)]

lemma jumps_le {m : ℕ} (hm : n = m + 1) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, ‖ext0 c (i + 1) j - ext0 c i j‖ +
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, ‖ext0 c i (j + 1) - ext0 c i j‖ ≤ n * T := by
  have hle : ∀ j : ℕ, (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := fun a => by gcongr; linarith
  have hu' : ∀ x : ℝ, Continuous fun t : ℝ => u ⟨x, t⟩ := fun x => by
    have : (fun t : ℝ => u ⟨x, t⟩) = fun t : ℝ => u (x + t * Complex.I) := by
      ext t; congr 1; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hu'' : ∀ x : ℝ, Continuous fun t : ℝ => u ⟨t, x⟩ := fun x => by
    have : (fun t : ℝ => u ⟨t, x⟩) = fun t : ℝ => u (t + x * Complex.I) := by
      ext t; congr 1; apply Complex.ext <;> simp
    rw [this]; fun_prop
  let Lf : ℕ → ℕ → ℝ := fun i j => ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖u ⟨(i : ℝ) / n, t⟩ - ext0 c i j‖
  let Rt : ℕ → ℕ → ℝ := fun i j => ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖u ⟨((i : ℝ) + 1) / n, t⟩ - ext0 c i j‖
  let Bt : ℕ → ℕ → ℝ := fun i j => ∫ t in (i : ℝ) / n..((i : ℝ) + 1) / n, ‖u ⟨t, (j : ℝ) / n⟩ - ext0 c i j‖
  let Tp : ℕ → ℕ → ℝ := fun i j => ∫ t in (i : ℝ) / n..((i : ℝ) + 1) / n, ‖u ⟨t, ((j : ℝ) + 1) / n⟩ - ext0 c i j‖
  have nn : ∀ (g : ℝ → ℂ) (w : ℂ) (j : ℕ), 0 ≤ ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, ‖g t - w‖ :=
    fun g w j => intervalIntegral.integral_nonneg (hle j) fun _ _ => norm_nonneg _
  have h1 : ∀ j, ∑ i ∈ Finset.range m, ‖ext0 c (i + 1) j - ext0 c i j‖ ≤
      n * ∑ i ∈ Finset.range n, (Lf i j + Rt i j) := by
    intro j
    rw [show Finset.range n = Finset.range (m + 1) by rw [hm]]
    refine sum_jumps (c := fun i => ext0 c i j) (L := fun i => Lf i j) (R := fun i => Rt i j) (Nat.cast_nonneg n)
      (fun i => nn _ _ _) (fun i => nn _ _ _) fun i => ?_
    have := const_near hn (hu' (((i : ℝ) + 1) / n)) (ext0 c i j) (ext0 c (i + 1) j) j
    simpa only [Lf, Rt, Nat.cast_add, Nat.cast_one] using this
  have h2 : ∀ i, ∑ j ∈ Finset.range m, ‖ext0 c i (j + 1) - ext0 c i j‖ ≤
      n * ∑ j ∈ Finset.range n, (Bt i j + Tp i j) := by
    intro i
    rw [show Finset.range n = Finset.range (m + 1) by rw [hm]]
    refine sum_jumps (c := fun j => ext0 c i j) (L := fun j => Bt i j) (R := fun j => Tp i j) (Nat.cast_nonneg n)
      (fun i => nn _ _ _) (fun i => nn _ _ _) fun j => ?_
    have := const_near hn (hu'' (((j : ℝ) + 1) / n)) (ext0 c i j) (ext0 c i (j + 1)) i
    simpa only [Bt, Tp, Nat.cast_add, Nat.cast_one] using this
  have h3 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((Bt i j + Tp i j) + (Lf i j + Rt i j)) ≤ T := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, ((Bt i j + Tp i j) + (Lf i j + Rt i j)))]
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hT
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((Bt a j + Tp a j) + (Lf a j + Rt a j)))]
    refine Finset.sum_le_sum fun b _ => ?_
    have h4 := cell_nonneg u n a b (c a b)
    have h5 : bdryDist u n a b (c a b) = (Bt a b + Tp a b) + (Lf a b + Rt a b) := by
      simp only [bdryDist, Bt, Tp, Lf, Rt, ext0_fin]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · exact (((hu' _).sub continuous_const).norm).intervalIntegrable _ _
      · exact (((hu' _).sub continuous_const).norm).intervalIntegrable _ _
      · exact (((hu'' _).sub continuous_const).norm).intervalIntegrable _ _
      · exact (((hu'' _).sub continuous_const).norm).intervalIntegrable _ _
    linarith
  refine (add_le_add (Finset.sum_le_sum fun j _ => h1 j) (Finset.sum_le_sum fun i _ => h2 i)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h3) (Nat.cast_nonneg n)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

end

/-- `x` and `x - s` lie on different sides of `t` exactly on an interval of length `|s|`. -/
lemma cross_iff (s t x : ℝ) : t ∈ Ioc (min (x - s) x) (max (x - s) x) ↔ x ∈ Ico (min t (t + s)) (max t (t + s)) := by
  rcases le_total 0 s with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma volume_cross (s t : ℝ) (a b η : ℝ) (hab : a ≤ b) :
    volume.real (Ico (min t (t + s)) (max t (t + s)) ×ℂ Ico (a + η) (b + η)) = |s| * (b - a) ∧
    volume.real (Ico (a + η) (b + η) ×ℂ Ico (min t (t + s)) (max t (t + s))) = |s| * (b - a) := by
  have e : max t (t + s) - min t (t + s) = |s| := by
    rw [max_sub_min_eq_abs]; congr 1; ring
  constructor <;>
  · rw [Measure.real, volume_reProdIm, Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_mul, e,
      ENNReal.toReal_ofReal (by first | exact abs_nonneg s | linarith),
      ENNReal.toReal_ofReal (by first | exact abs_nonneg s | linarith)]
    ring

/-- **Translation estimate.** -/
theorem translate_bound {n : ℕ} (hn : 1 ≤ n) {u : ℂ → ℂ} (hu : Continuous u) {c : Fin n → Fin n → ℂ} {T : ℝ}
    (hT : ∑ a : Fin n, ∑ b : Fin n, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) ≤ T)
    {l : ℝ} {h : ℂ} (hl : ‖h‖ < l) :
    ∫ z in sq l, ‖u (z - h) - u z‖ ≤ 2 * T / n + T * l := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hre : |h.re| < l := (Complex.abs_re_le_norm h).trans_lt hl
  have him : |h.im| < l := (Complex.abs_im_le_norm h).trans_lt hl
  have hl0 : 0 < l := (norm_nonneg h).trans_lt hl
  have hS : ∀ z ∈ sq l, z ∈ unitO ∧ (z - h) ∈ unitO := by
    intro z hz
    rw [sq, mem_rect] at hz
    rw [abs_lt] at hre him
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      (try simp only [Complex.sub_re, Complex.sub_im]) <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have hSQ : sq l ⊆ unitQ := fun z hz => by
    have := (hS z hz).1
    exact ⟨this.1.1, this.1.2.le, this.2.1, this.2.2.le⟩
  have hSm : MeasurableSet (sq l) := measurable_rect _ _ _ _
  set v := stepF c
  -- the two families of rectangles
  let X : ℕ → ℕ → Set ℂ := fun i j => Ico (min (((i : ℝ) + 1) / n) (((i : ℝ) + 1) / n + h.re))
    (max (((i : ℝ) + 1) / n) (((i : ℝ) + 1) / n + h.re)) ×ℂ Ico ((j : ℝ) / n + h.im) (((j : ℝ) + 1) / n + h.im)
  let Y : ℕ → ℕ → Set ℂ := fun i j => Ico ((i : ℝ) / n + 0) (((i : ℝ) + 1) / n + 0) ×ℂ
    Ico (min (((j : ℝ) + 1) / n) (((j : ℝ) + 1) / n + h.im)) (max (((j : ℝ) + 1) / n) (((j : ℝ) + 1) / n + h.im))
  let dh : ℕ → ℕ → ℝ := fun i j => ‖ext0 c (i + 1) j - ext0 c i j‖
  let dv : ℕ → ℕ → ℝ := fun i j => ‖ext0 c i (j + 1) - ext0 c i j‖
  let F₁ : ℂ → ℝ := fun z => ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, dh i j * (X i j).indicator 1 z
  let F₂ : ℂ → ℝ := fun z => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, dv i j * (Y i j).indicator 1 z
  have hle : ∀ j : ℕ, (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := fun a => by gcongr; linarith
  have hlen : ∀ j : ℕ, ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / n := fun j => by ring
  have hXm : ∀ i j, MeasurableSet (X i j) := fun i j => measurable_reProdIm measurableSet_Ico measurableSet_Ico
  have hYm : ∀ i j, MeasurableSet (Y i j) := fun i j => measurable_reProdIm measurableSet_Ico measurableSet_Ico
  have hXv : ∀ i j, volume.real (X i j) = |h.re| * (1 / n) := fun i j => by
    rw [(volume_cross _ _ _ _ _ (hle j)).1, hlen]
  have hYv : ∀ i j, volume.real (Y i j) = |h.im| * (1 / n) := fun i j => by
    rw [(volume_cross _ _ _ _ _ (hle i)).2, hlen]
  have hXf : ∀ i j, volume (X i j) ≠ ⊤ := fun i j => by
    simp only [X, volume_reProdIm, Real.volume_Ico]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hYf : ∀ i j, volume (Y i j) ≠ ⊤ := fun i j => by
    simp only [Y, volume_reProdIm, Real.volume_Ico]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have iX : ∀ i j, Integrable (fun z => dh i j * (X i j).indicator (1 : ℂ → ℝ) z) := fun i j =>
    ((integrable_indicator_iff (hXm i j)).2 (integrableOn_const (hXf i j))).const_mul _
  have iY : ∀ i j, Integrable (fun z => dv i j * (Y i j).indicator (1 : ℂ → ℝ) z) := fun i j =>
    ((integrable_indicator_iff (hYm i j)).2 (integrableOn_const (hYf i j))).const_mul _
  have iF₁ : Integrable F₁ := integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iX i j
  have iF₂ : Integrable F₂ := integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iY j i
  have eF₁ : ∫ z, F₁ z = (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, dh i j) * (|h.re| * (1 / n)) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iX i j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => iX i j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (hXm i j), hXv]
  have eF₂ : ∫ z, F₂ z = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, dv i j) * (|h.im| * (1 / n)) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iY j i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => iY j i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (hYm j i), hYv]
  have nF₁ : ∀ z, 0 ≤ F₁ z := fun z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have nF₂ : ∀ z, 0 ≤ F₂ z := fun z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  -- pointwise estimate
  have b₁ : ∀ z ∈ sq l, ‖v (z - h) - ext0 c ⌊n * z.re⌋₊ ⌊n * (z - h).im⌋₊‖ ≤ F₁ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hj := floor_lt hn h2.2
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range m, dh i j * (X i j).indicator 1 z)
      (fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_range.2 hj))
    refine (jump_bound hn hm (fun i => ext0 c i ⌊n * (z - h).im⌋₊) h2.1 h1.1).trans
      (Finset.sum_le_sum fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine indicator_le_indicator_of_subset (s := _) (f := (1 : ℝ → ℝ)) subset_rfl (fun _ => zero_le_one) _ |>.trans ?_
    by_cases hmem : ((i : ℝ) + 1) / n ∈ Ioc (min (z - h).re z.re) (max (z - h).re z.re)
    · rw [indicator_of_mem hmem, indicator_of_mem]
      · simp
      · refine ⟨(cross_iff _ _ _).1 (by simpa using hmem), ?_⟩
        have := (mem_Ico_iff hn ⌊n * (z - h).im⌋₊ h2.2.1).2 rfl
        have e : (z - h).im = z.im - h.im := rfl
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [indicator_of_notMem hmem]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have b₂ : ∀ z ∈ sq l, ‖ext0 c ⌊n * z.re⌋₊ ⌊n * (z - h).im⌋₊ - v z‖ ≤ F₂ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hj := floor_lt hn h1.1
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range m, dv i j * (Y i j).indicator 1 z)
      (fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_range.2 hj))
    refine (jump_bound hn hm (fun j => ext0 c ⌊n * z.re⌋₊ j) h2.2 h1.2).trans
      (Finset.sum_le_sum fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hmem : ((i : ℝ) + 1) / n ∈ Ioc (min (z - h).im z.im) (max (z - h).im z.im)
    · rw [indicator_of_mem hmem, indicator_of_mem]
      · simp
      · refine ⟨?_, (cross_iff _ _ _).1 (by simpa using hmem)⟩
        have := (mem_Ico_iff hn ⌊n * z.re⌋₊ h1.1.1).2 rfl
        simpa using this
    · rw [indicator_of_notMem hmem]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hsc := step_close hn hu hT
  have iuv : IntegrableOn (fun z => ‖u z - v z‖) unitQ := by
    have h1 : IntegrableOn (stepF c) unitQ := Measure.integrableOn_of_bounded isCompact_unitQ.measure_lt_top.ne
      (measurable_stepF c).aestronglyMeasurable (Eventually.of_forall fun z => norm_stepF_le c z)
    exact ((hu.continuousOn.integrableOn_compact isCompact_unitQ).sub h1).norm
  have hQm : MeasurableSet unitQ := isCompact_unitQ.isClosed.measurableSet
  let g : ℂ → ℝ := unitQ.indicator fun z => ‖u z - v z‖
  have ig : Integrable g := (integrable_indicator_iff hQm).2 iuv
  have eg : ∫ z, g z = ∫ z in unitQ, ‖u z - v z‖ := integral_indicator hQm
  have ng : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun _ _ => norm_nonneg _) _
  have itot : Integrable fun z => (g (z - h) + g z) + (F₁ z + F₂ z) :=
    ((ig.comp_sub_right h).add ig).add (iF₁.add iF₂)
  have ntot : ∀ z, 0 ≤ (g (z - h) + g z) + (F₁ z + F₂ z) := fun z =>
    add_nonneg (add_nonneg (ng _) (ng _)) (add_nonneg (nF₁ z) (nF₂ z))
  have step1 : ∫ z in sq l, ‖u (z - h) - u z‖ ≤ ∫ z in sq l, ((g (z - h) + g z) + (F₁ z + F₂ z)) := by
    refine setIntegral_mono_on ?_ itot.integrableOn hSm fun z hz => ?_
    · exact ContinuousOn.integrableOn_compact (isCompact_rect _ _ _ _) (Continuous.continuousOn (by fun_prop))
    · obtain ⟨h1, h2⟩ := hS z hz
      have q1 : g (z - h) = ‖u (z - h) - v (z - h)‖ :=
        indicator_of_mem (show z - h ∈ unitQ from ⟨h2.1.1, h2.1.2.le, h2.2.1, h2.2.2.le⟩) _
      have q2 : g z = ‖u z - v z‖ := indicator_of_mem (hSQ hz) _
      rw [q1, q2]
      set w := ext0 c ⌊n * z.re⌋₊ ⌊n * (z - h).im⌋₊
      calc ‖u (z - h) - u z‖ = ‖(u (z - h) - v (z - h)) - (u z - v z) + ((v (z - h) - w) + (w - v z))‖ := by
            congr 1; ring
        _ ≤ (‖u (z - h) - v (z - h)‖ + ‖u z - v z‖) + (‖v (z - h) - w‖ + ‖w - v z‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
        _ ≤ _ := by linarith [b₁ z hz, b₂ z hz]
  refine step1.trans ((setIntegral_le_integral itot (Eventually.of_forall ntot)).trans ?_)
  have a1 : ∫ z, ((g (z - h) + g z) + (F₁ z + F₂ z)) = (∫ z, (g (z - h) + g z)) + ∫ z, (F₁ z + F₂ z) :=
    integral_add ((ig.comp_sub_right h).add ig) (iF₁.add iF₂)
  have a2 : ∫ z, (g (z - h) + g z) = (∫ z, g (z - h)) + ∫ z, g z := integral_add (ig.comp_sub_right h) ig
  have a3 : ∫ z, (F₁ z + F₂ z) = (∫ z, F₁ z) + ∫ z, F₂ z := integral_add iF₁ iF₂
  rw [a1, a2, a3, integral_sub_right_eq_self g h, eg, eF₁, eF₂]
  have hj := jumps_le hn hu hT hm
  set S₁ := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, dh i j
  set S₂ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, dv i j
  have p1 : 0 ≤ S₁ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  have p2 : 0 ≤ S₂ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hj' : S₁ + S₂ ≤ n * T := hj
  have : S₁ * (|h.re| * (1 / n)) + S₂ * (|h.im| * (1 / n)) ≤ T * l := by
    calc _ ≤ S₁ * (l * (1 / n)) + S₂ * (l * (1 / n)) := by gcongr
      _ = (S₁ + S₂) * (l * (1 / n)) := by ring
      _ ≤ (n * T) * (l * (1 / n)) := by gcongr
      _ = T * l := by field_simp
  have e2 : 2 * T / n = T / n + T / n := by ring
  rw [e2]
  linarith

end Paper3.SqrtLimit.B
