/-
Node C, the cell: the energy limit (condition (d)).

With `Xs η` (points of the hexagon at spherical distance `≥ η` from `x`), `Ys t` (points with
`‖L(z − p)‖ ≥ t`, `L = DΨ(p)`), `qq = ‖L F‖²` and `ee = ‖DΨ F‖² − ‖L F‖²`:
* `energy_split`: `∫_{D∖B(x,η)} ‖E‖² = ∫_{Xs η} qq + ∫_{Xs η} ee`;
* `sandwich`: `Ys (η(1+Mη)) ⊆ Xs η ⊆ Ys (η(1−Mη))` for small `η`;
* `Ys_planar`: `(∫_{Ys t} qq)/(2π) + log t = planarEnergy α β (t/√A) + log √A`;
* `tendsto_ee`: `∫_{Xs η} ee → ∫_{hex} ee` (dominated convergence, `|ee| ≤ B/|z − p|`).
-/
import SqrtUpper.C.CellWeak

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace ComplexConjugate

variable {A : ℝ}

/-- Points of the hexagon at spherical distance `≥ η` from the centre. -/
def Xs (c : CellChart A) (η : ℝ) : Set ℂ :=
  hexAt A c.p ∩ toPoint c ⁻¹' (ball (toPoint c c.p) η)ᶜ

/-- Points of the hexagon with `‖L(z − p)‖ ≥ t`. -/
def Ys (c : CellChart A) (t : ℝ) : Set ℂ :=
  hexAt A c.p ∩ {z | t ^ 2 ≤ ‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2}

/-- `‖L F‖²`. -/
def qq (c : CellChart A) (z : ℂ) : ℝ := ‖fderiv ℝ c.Ψ c.p (cellF c z)‖ ^ 2

/-- `‖DΨ F‖² − ‖L F‖²`. -/
def ee (c : CellChart A) (z : ℂ) : ℝ := ‖fderiv ℝ c.Ψ z (cellF c z)‖ ^ 2 - qq c z

theorem mem_Xs {c : CellChart A} {η : ℝ} {z : ℂ} :
    z ∈ Xs c η ↔ z ∈ hexAt A c.p ∧ η ≤ dist (toPoint c z) (toPoint c c.p) := by
  simp [Xs, mem_ball, not_lt]

theorem measurableSet_Xs (c : CellChart A) (η : ℝ) : MeasurableSet (Xs c η) :=
  measurableSet_preimage c measurableSet_ball.compl

theorem measurableSet_Ys (c : CellChart A) (t : ℝ) : MeasurableSet (Ys c t) := by
  refine (hexAt_isClosed A c.p).measurableSet.inter (IsClosed.measurableSet ?_)
  exact isClosed_le continuous_const
    (((fderiv ℝ c.Ψ c.p).continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)

theorem measurable_qq (c : CellChart A) : Measurable (qq c) :=
  (((fderiv ℝ c.Ψ c.p).continuous.measurable.comp (measurable_cellF c)).norm.pow_const 2)

theorem measurable_ee (c : CellChart A) : Measurable (ee c) :=
  ((measurable_DF c).norm.pow_const 2).sub (measurable_qq c)

theorem qq_nonneg (c : CellChart A) (z : ℂ) : 0 ≤ qq c z := by unfold qq; positivity

theorem integrableOn_of_bound (hA : 0 < A) (c : CellChart A) {S : Set ℂ} (hS : MeasurableSet S)
    (hsub : S ⊆ hexAt A c.p) {f : ℂ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ z ∈ S, ‖f z‖ ≤ M) :
    IntegrableOn f S :=
  Measure.integrableOn_of_bounded
    (ne_top_of_le_ne_top (hexAt_compact hA c.p).measure_lt_top.ne (measure_mono hsub))
    hf.aestronglyMeasurable ((ae_restrict_iff' hS).mpr (Eventually.of_forall hb))

section bounds
variable (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40) (hadm : Adm (alphaOf c) (betaOf c))
  {Cf : ℝ} (hCf : 0 ≤ Cf)
  (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
include hA hs hadm hCf hfb

omit hs in
theorem cellF_bound' {z : ℂ} (hz : z ∈ hexAt A c.p) {r : ℝ} (hr : 0 < r) (hrz : r ≤ ‖z - c.p‖) :
    ‖cellF c z‖ ≤ Cf / r := by
  have hzp : z ≠ c.p := fun h => by rw [h, sub_self, norm_zero] at hrz; linarith
  exact (cellF_bound hA c hadm hfb hz hzp).trans (div_le_div_of_nonneg_left hCf hr hrz)

theorem qq_ee_bound {z : ℂ} (hz : z ∈ hexAt A c.p) {r : ℝ} (hr : 0 < r) (hrz : r ≤ ‖z - c.p‖) :
    ‖qq c z‖ ≤ 4 * (Cf / r) ^ 2 ∧ ‖ee c z‖ ≤ 8 * (Cf / r) ^ 2 := by
  have hF := cellF_bound' hA c hadm hCf hfb hz hr hrz
  have hF0 := norm_nonneg (cellF c z)
  have h1 := norm_fderiv_apply_le c (by linarith) (center_mem_hexAt c.p) (cellF c z)
  have h2 := norm_fderiv_apply_le c (by linarith) hz (cellF c z)
  have hq : qq c z ≤ 4 * (Cf / r) ^ 2 := by
    unfold qq
    calc ‖fderiv ℝ c.Ψ c.p (cellF c z)‖ ^ 2 ≤ (2 * ‖cellF c z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (2 * (Cf / r)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hd : ‖fderiv ℝ c.Ψ z (cellF c z)‖ ^ 2 ≤ 4 * (Cf / r) ^ 2 :=
    calc ‖fderiv ℝ c.Ψ z (cellF c z)‖ ^ 2 ≤ (2 * ‖cellF c z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ (2 * (Cf / r)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hq0 := qq_nonneg c z
  refine ⟨by rw [Real.norm_of_nonneg hq0]; exact hq, ?_⟩
  rw [Real.norm_eq_abs, ee, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖fderiv ℝ c.Ψ z (cellF c z)‖]

theorem integrableOn_Xs {η : ℝ} (hη : 0 < η) :
    IntegrableOn (qq c) (Xs c η) ∧ IntegrableOn (ee c) (Xs c η) := by
  have hb : ∀ z ∈ Xs c η, ‖qq c z‖ ≤ 4 * (Cf / (η / 2)) ^ 2 ∧ ‖ee c z‖ ≤ 8 * (Cf / (η / 2)) ^ 2 :=
    fun z hz => qq_ee_bound hA c hs hadm hCf hfb hz.1 (by positivity)
      (far_of_dist hA c (by linarith) hz.1 (mem_Xs.mp hz).2)
  exact ⟨integrableOn_of_bound hA c (measurableSet_Xs c η) inter_subset_left (measurable_qq c)
      (fun z hz => (hb z hz).1),
    integrableOn_of_bound hA c (measurableSet_Xs c η) inter_subset_left (measurable_ee c)
      (fun z hz => (hb z hz).2)⟩

theorem integrableOn_Ys {t : ℝ} (ht : 0 < t) : IntegrableOn (qq c) (Ys c t) := by
  refine integrableOn_of_bound hA c (measurableSet_Ys c t) inter_subset_left (measurable_qq c)
    (M := 4 * (Cf / (t / 2)) ^ 2) (fun z hz => ?_)
  have h1 := norm_fderiv_apply_le c (by linarith) (center_mem_hexAt c.p) (z - c.p)
  have h2 : t ^ 2 ≤ ‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2 := hz.2
  have h3 : t / 2 ≤ ‖z - c.p‖ := by
    have h4 : ‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2 ≤ (2 * ‖z - c.p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [norm_nonneg (z - c.p)]
  exact (qq_ee_bound hA c hs hadm hCf hfb hz.1 (by positivity) h3).1

/-- `∫_{D∖B(x,η)} ‖E‖² = ∫_{Xs η} qq + ∫_{Xs η} ee`. -/
theorem energy_split {η : ℝ} (hη : 0 < η) :
    ∫ y in c.image \ ball (toPoint c c.p) η, ‖pushField c (cellF c) y‖ ^ 2 ∂σ =
      (∫ z in Xs c η, qq c z) + ∫ z in Xs c η, ee c z := by
  have hmE := measurable_pushField hA c (measurable_cellF c)
  rw [sdiff_eq, integral_image_inter hA c measurableSet_ball.compl _
    (hmE.norm.pow_const 2).aestronglyMeasurable]
  obtain ⟨h1, h2⟩ := integrableOn_Xs hA c hs hadm hCf hfb hη
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun (measurableSet_Xs c η) (fun z hz => ?_)
  simp only [ee, pushField_apply c _ hz.1]
  ring

end bounds

/-! ### The sandwich -/

theorem aux_a {K η w d Q : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hw : 0 ≤ w) (hw2 : w < 2 * η)
    (hd : d < η ^ 2) (hQ : Q ≤ d + K * w ^ 3) (hQ2 : (η * (1 + 8 * K * η)) ^ 2 ≤ Q) : False := by
  have h3 : w ^ 3 ≤ (2 * η) ^ 3 := pow_le_pow_left₀ hw hw2.le 3
  have h4 : K * w ^ 3 ≤ K * (2 * η) ^ 3 := mul_le_mul_of_nonneg_left h3 hK
  nlinarith [mul_nonneg hK (pow_pos hη 3).le, mul_nonneg (mul_nonneg hK hK) (pow_pos hη 4).le]

theorem aux_b {K η w d Q : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hw : 0 ≤ w) (hw2 : w < 2 * η)
    (hKη : 8 * K * η ≤ 1) (hd : η ^ 2 ≤ d) (hQd : d ≤ Q + K * w ^ 3)
    (hQ : Q < (η * (1 - 8 * K * η)) ^ 2) : False := by
  have h3 : w ^ 3 ≤ (2 * η) ^ 3 := pow_le_pow_left₀ hw hw2.le 3
  have h4 : K * w ^ 3 ≤ K * (2 * η) ^ 3 := mul_le_mul_of_nonneg_left h3 hK
  have h5 : 0 ≤ K * η ^ 3 * (1 - 8 * K * η) :=
    mul_nonneg (mul_nonneg hK (pow_pos hη 3).le) (by linarith)
  nlinarith

theorem sandwich (hA : 0 < A) (c : CellChart A)
    (hadm : Adm (alphaOf c) (betaOf c)) :
    ∃ η₀ > 0, ∃ M ≥ 0, ∀ η, 0 < η → η < η₀ → 0 < 1 - M * η ∧
      Ys c (η * (1 + M * η)) ⊆ Xs c η ∧ Xs c η ⊆ Ys c (η * (1 - M * η)) := by
  obtain ⟨K, δ, hK, hδ, hT⟩ := taylor_sq c
  set δ' := min δ (1 / (2 * K + 2)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hKδ : K * δ' ≤ 1 / 2 := by
    have : δ' ≤ 1 / (2 * K + 2) := min_le_right _ _
    calc K * δ' ≤ K * (1 / (2 * K + 2)) := mul_le_mul_of_nonneg_left this hK
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  set L := fderiv ℝ c.Ψ c.p
  have hQ : ∀ w : ℂ, 9 / 10 * ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2 := fun w => by
    rw [normSq_L]; exact Qf_ge hadm w
  have hpH : c.p ∈ hexAt A c.p := center_mem_hexAt c.p
  have hdist : ∀ z ∈ hexAt A c.p, dist (toPoint c z) (toPoint c c.p) = ‖c.Ψ z - c.Ψ c.p‖ :=
    fun z hz => dist_toPoint c (c.hex_subset hz) (c.hex_subset hpH)
  -- a positive lower bound away from `p`
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, ∀ z ∈ hexAt A c.p, δ' ≤ ‖z - c.p‖ → m ≤ ‖c.Ψ z - c.Ψ c.p‖ := by
    set Kc := hexAt A c.p ∩ {z | δ' ≤ ‖z - c.p‖}
    have hKc : IsCompact Kc := (hexAt_compact hA c.p).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hcont : ContinuousOn (fun z => ‖c.Ψ z - c.Ψ c.p‖) Kc :=
      (((continuousOn_Ψ c).mono (fun z hz => c.hex_subset hz.1)).sub continuousOn_const).norm
    rcases Kc.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z hz hzδ => ?_⟩
      have : z ∈ Kc := ⟨hz, hzδ⟩
      rw [he] at this; exact absurd this (notMem_empty z)
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne hcont
    refine ⟨‖c.Ψ z₀ - c.Ψ c.p‖, ?_, fun z hz hzδ => hmin ⟨hz, hzδ⟩⟩
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
    have : z₀ = c.p := c.injOn (c.hex_subset hz₀.1) (c.hex_subset hpH) h
    have h2 := hz₀.2; simp only [mem_setOf_eq] at h2
    rw [this, sub_self, norm_zero] at h2; linarith
  -- small `w` facts
  have hsmall : ∀ z, ‖z - c.p‖ < δ' → ‖z - c.p‖ ^ 2 / 4 ≤ ‖c.Ψ z - c.Ψ c.p‖ ^ 2 ∧
      |‖c.Ψ z - c.Ψ c.p‖ ^ 2 - ‖L (z - c.p)‖ ^ 2| ≤ K * ‖z - c.p‖ ^ 3 := by
    intro z hz
    have h := (hT z (lt_of_lt_of_le hz hδ'δ)).2
    refine ⟨?_, h⟩
    have h1 := (abs_le.mp h).1
    have h2 := hQ (z - c.p)
    have hw := norm_nonneg (z - c.p)
    have h3 : K * ‖z - c.p‖ ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hz.le hK) hKδ
    have h4 : K * ‖z - c.p‖ ^ 3 ≤ 1 / 2 * ‖z - c.p‖ ^ 2 := by
      have : K * ‖z - c.p‖ ^ 3 = (K * ‖z - c.p‖) * ‖z - c.p‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  set η₀ := min m (min (δ' / 2) (1 / (16 * K + 1))) with hη₀
  have hη₀m : η₀ ≤ m := min_le_left _ _
  have hη₀δ : η₀ ≤ δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀K : η₀ ≤ 1 / (16 * K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₀, lt_min hm (lt_min (by linarith) (by positivity)), 8 * K, by positivity,
    fun η hη hηη₀ => ?_⟩
  have hKη : 16 * K * η ≤ 1 := by
    have : η ≤ 1 / (16 * K + 1) := hηη₀.le.trans hη₀K
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · -- `Ys η₂ ⊆ Xs η`
    rintro z ⟨hz, hzQ⟩
    simp only [mem_setOf_eq] at hzQ
    refine mem_Xs.mpr ⟨hz, ?_⟩
    rw [hdist z hz]
    by_contra hlt
    rw [not_le] at hlt
    by_cases hw : δ' ≤ ‖z - c.p‖
    · have := hmb z hz hw; linarith
    rw [not_le] at hw
    obtain ⟨h1, h2⟩ := hsmall z hw
    have hw2 : ‖z - c.p‖ < 2 * η := by
      have : ‖z - c.p‖ ^ 2 < (2 * η) ^ 2 := by
        nlinarith [norm_nonneg (c.Ψ z - c.Ψ c.p)]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have hd : ‖c.Ψ z - c.Ψ c.p‖ ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    exact aux_a (Q := ‖L (z - c.p)‖ ^ 2) hK hη (norm_nonneg _) hw2 hd (by linarith [(abs_le.mp h2).1]) hzQ
  · -- `Xs η ⊆ Ys η₁`
    intro z hzX
    obtain ⟨hz, hd⟩ := mem_Xs.mp hzX
    rw [hdist z hz] at hd
    refine ⟨hz, ?_⟩
    simp only [mem_setOf_eq]
    by_contra hlt
    rw [not_le] at hlt
    have hη1 : (η * (1 - 8 * K * η)) ^ 2 ≤ η ^ 2 := by
      apply pow_le_pow_left₀ (by nlinarith) (by nlinarith [mul_nonneg (mul_nonneg hK hη.le) hη.le])
    have hw2 : ‖z - c.p‖ < 2 * η := by
      have h5 := hQ (z - c.p)
      have : ‖z - c.p‖ ^ 2 < (2 * η) ^ 2 := by
        have : ‖L (z - c.p)‖ ^ 2 < η ^ 2 := by
          calc _ < _ := hlt
            _ = (η * (1 - 8 * K * η)) ^ 2 := by ring
            _ ≤ _ := hη1
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have hwδ : ‖z - c.p‖ < δ' := by linarith
    obtain ⟨-, h2⟩ := hsmall z hwδ
    have hd2 : η ^ 2 ≤ ‖c.Ψ z - c.Ψ c.p‖ ^ 2 := pow_le_pow_left₀ hη.le hd 2
    exact aux_b (Q := ‖L (z - c.p)‖ ^ 2) hK hη (norm_nonneg _) hw2 (by linarith) hd2
      (by linarith [(abs_le.mp h2).2]) hlt

/-! ### The planar energy on `Ys` -/

theorem Ys_planar (hA : 0 < A) (c : CellChart A) {t : ℝ} (ht : 0 < t) :
    (∫ z in Ys c t, qq c z) / (2 * π) + log t =
      planarEnergy (alphaOf c) (betaOf c) (t / √A) + log √A := by
  have hsA := Real.sqrt_pos.mpr hA
  set L := fderiv ℝ c.Ψ c.p
  set T : Set ℂ := {z | t ^ 2 ≤ ‖L (z - c.p)‖ ^ 2}
  set T' : Set ℂ := {u | (t / √A) ^ 2 ≤ Qf (alphaOf c) (betaOf c) u}
  have hT : MeasurableSet T := IsClosed.measurableSet (isClosed_le continuous_const
    ((L.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2))
  have hT' : MeasurableSet T' := IsClosed.measurableSet (isClosed_le continuous_const (by
    unfold Qf; fun_prop))
  have e1 : ∫ z in Ys c t, qq c z = ∫ z in hexAt A c.p, T.indicator (qq c) z := by
    rw [integral_indicator hT, Measure.restrict_restrict hT, Ys, inter_comm]
  have hfun : (fun u => T.indicator (qq c) (c.p + (√A : ℂ) * u)) =
      T'.indicator (fun u => A⁻¹ * Qf (alphaOf c) (betaOf c) (field (alphaOf c) (betaOf c) u)) := by
    funext u
    have hmem : c.p + (√A : ℂ) * u ∈ T ↔ u ∈ T' := by
      simp only [T, T', mem_setOf_eq, add_sub_cancel_left]
      rw [show (√A : ℂ) * u = (√A : ℝ) • u from (Complex.real_smul).symm, map_smul, norm_smul,
        mul_pow, Real.norm_of_nonneg hsA.le, sq_sqrt hA.le, normSq_L, div_pow, sq_sqrt hA.le,
        div_le_iff₀ hA, mul_comm]
    by_cases hu : u ∈ T'
    · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, qq, cellF_affine hA c u, map_smul,
        norm_smul, mul_pow, normSq_L, Real.norm_of_nonneg (inv_nonneg.mpr hsA.le), inv_pow,
        sq_sqrt hA.le]
    · rw [indicator_of_notMem (fun h => hu (hmem.mp h)), indicator_of_notMem hu]
  rw [e1, integral_hexAt hA, hfun, integral_indicator hT', Measure.restrict_restrict hT',
    integral_const_mul]
  have hset : T' ∩ referenceHexagon =
      referenceHexagon \ {u | Qf (alphaOf c) (betaOf c) u < (t / √A) ^ 2} := by
    ext u; simp [T', not_lt, and_comm]
  rw [hset, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul, planarEnergy,
    Real.log_div ht.ne' hsA.ne']
  ring

/-! ### The strain-gradient error -/

theorem integrableOn_inv_norm (hA : 0 < A) (p : ℂ) :
    IntegrableOn (fun z => ‖z - p‖⁻¹) (hexAt A p) := by
  obtain ⟨R, hR⟩ := (hexAt_compact hA p).isBounded.subset_ball p
  have h0 : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball (0 : ℂ) R) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · refine Eventually.of_forall fun w => ?_
      rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]
    · exact (continuous_norm.measurable.inv).aestronglyMeasurable
  rw [← integrable_indicator_iff measurableSet_ball] at h0
  have h1 := h0.comp_sub_right p
  have h2 : (fun z => (ball (0 : ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹) (z - p)) =
      (ball p R).indicator (fun z => ‖z - p‖⁻¹) := by
    funext z
    by_cases hz : z ∈ ball p R
    · rw [indicator_of_mem hz, indicator_of_mem (by rwa [mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm])]
    · rw [indicator_of_notMem hz, indicator_of_notMem (by rwa [mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm])]
  rw [h2, integrable_indicator_iff measurableSet_ball] at h1
  exact h1.mono_set hR

theorem integral_inv_norm (hA : 0 < A) (p : ℂ) :
    ∫ z in hexAt A p, ‖z - p‖⁻¹ = √A * ∫ u in referenceHexagon, ‖u‖⁻¹ := by
  have hsA := Real.sqrt_pos.mpr hA
  rw [integral_hexAt hA]
  have : (fun u : ℂ => ‖p + (√A : ℂ) * u - p‖⁻¹) = fun u => (√A)⁻¹ * ‖u‖⁻¹ := by
    funext u
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsA.le, mul_inv]
  rw [this, integral_const_mul, ← mul_assoc]
  congr 1
  have := mul_self_sqrt hA.le
  field_simp
  linarith

theorem ee_le (hA : 0 < A) (c : CellChart A) (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ}
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
    {z : ℂ} (hz : z ∈ hexAt A c.p) (hzp : z ≠ c.p) :
    ‖ee c z‖ ≤ c.o / rhoOf A * Cf ^ 2 * ‖z - c.p‖⁻¹ := by
  have hw : 0 < ‖z - c.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hl := c.strain_lip z hz c.p (center_mem_hexAt c.p) (cellF c z)
  have hF := cellF_bound hA c hadm hfb hz hzp
  have hor : 0 ≤ c.o / rhoOf A := div_nonneg c.o_nonneg (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, ee, qq]
  refine hl.trans ?_
  have hF2 : ‖cellF c z‖ ^ 2 ≤ (Cf / ‖z - c.p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
  calc c.o / rhoOf A * ‖z - c.p‖ * ‖cellF c z‖ ^ 2
      ≤ c.o / rhoOf A * ‖z - c.p‖ * (Cf / ‖z - c.p‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hF2 (mul_nonneg hor hw.le)
    _ = c.o / rhoOf A * Cf ^ 2 * ‖z - c.p‖⁻¹ := by field_simp

/-- `∫_{Xs η} ee → ∫_{hex} ee`. -/
theorem tendsto_ee (hA : 0 < A) (c : CellChart A) (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ}
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖) :
    Tendsto (fun η => ∫ z in Xs c η, ee c z) (𝓝[>] 0) (𝓝 (∫ z in hexAt A c.p, ee c z)) := by
  have hH := (hexAt_isClosed A c.p).measurableSet
  have hpH : c.p ∈ hexAt A c.p := center_mem_hexAt c.p
  have hX : ∀ η, ∫ z in Xs c η, ee c z = ∫ z in hexAt A c.p, (Xs c η).indicator (ee c) z := by
    intro η
    rw [integral_indicator (measurableSet_Xs c η), Measure.restrict_restrict (measurableSet_Xs c η),
      inter_eq_left.mpr (show Xs c η ⊆ hexAt A c.p from inter_subset_left)]
  simp_rw [hX]
  have hgood : ∀ᵐ z ∂(volume.restrict (hexAt A c.p)), z ∈ hexAt A c.p ∧ z ≠ c.p := by
    filter_upwards [ae_restrict_mem hH, ae_restrict_of_ae (Measure.ae_ne volume c.p)] with z h1 h2
    exact ⟨h1, h2⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => c.o / rhoOf A * Cf ^ 2 * ‖z - c.p‖⁻¹)
    (Eventually.of_forall fun η =>
      ((measurable_ee c).indicator (measurableSet_Xs c η)).aestronglyMeasurable)
    (Eventually.of_forall fun η => ?_) ((integrableOn_inv_norm hA c.p).const_mul _) ?_
  · filter_upwards [hgood] with z hz
    exact (norm_indicator_le_norm_self _ _).trans (ee_le hA c hadm hfb hz.1 hz.2)
  · filter_upwards [hgood] with z hz
    have hne : toPoint c z ≠ toPoint c c.p := fun h =>
      hz.2 (toPoint_injOn c (c.hex_subset hz.1) (c.hex_subset hpH) h)
    have hd : 0 < dist (toPoint c z) (toPoint c c.p) := dist_pos.mpr hne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hd)] with η hη
    rw [indicator_of_mem (mem_Xs.mpr ⟨hz.1, hη.le⟩)]

/-- `|∫_{hex} ee| ≤ o Cf² J` with `J = ∫_{hex₀} |u|⁻¹`. -/
theorem integral_ee_le (hA : 0 < A) (c : CellChart A) (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ}
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖) :
    ∫ z in hexAt A c.p, ee c z ≤ c.o * Cf ^ 2 * ∫ u in referenceHexagon, ‖u‖⁻¹ := by
  have hH := (hexAt_isClosed A c.p).measurableSet
  have hsA := Real.sqrt_pos.mpr hA
  have hJ : 0 ≤ ∫ u in referenceHexagon, ‖u‖⁻¹ := setIntegral_nonneg
    referenceHexagon_closed.measurableSet (fun u _ => inv_nonneg.mpr (norm_nonneg u))
  have h1 : ‖∫ z in hexAt A c.p, ee c z‖ ≤ ∫ z in hexAt A c.p, c.o / rhoOf A * Cf ^ 2 * ‖z - c.p‖⁻¹ := by
    refine norm_integral_le_of_norm_le ((integrableOn_inv_norm hA c.p).const_mul _) ?_
    filter_upwards [ae_restrict_mem hH, ae_restrict_of_ae (Measure.ae_ne volume c.p)] with z h1 h2
    exact ee_le hA c hadm hfb h1 h2
  rw [integral_const_mul, integral_inv_norm hA] at h1
  have hρ : √A ≤ rhoOf A := by
    unfold rhoOf
    apply Real.sqrt_le_sqrt
    have h3 : √3 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h3' : 0 < √3 := by positivity
    rw [le_div_iff₀ h3']; nlinarith
  have hρ0 : 0 < rhoOf A := lt_of_lt_of_le hsA hρ
  have h4 : c.o / rhoOf A * Cf ^ 2 * (√A * ∫ u in referenceHexagon, ‖u‖⁻¹) ≤
      c.o * Cf ^ 2 * ∫ u in referenceHexagon, ‖u‖⁻¹ := by
    have h5 : √A / rhoOf A ≤ 1 := (div_le_one hρ0).mpr hρ
    have : c.o / rhoOf A * Cf ^ 2 * (√A * ∫ u in referenceHexagon, ‖u‖⁻¹) =
        (√A / rhoOf A) * (c.o * Cf ^ 2 * ∫ u in referenceHexagon, ‖u‖⁻¹) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by have := c.o_nonneg; positivity) h5
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h1).trans h4)

end Paper3.SqrtUpper.C
