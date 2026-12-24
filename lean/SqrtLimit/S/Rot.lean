import SqrtLimit.S.Defs
import SqrtUpper.A.Rotation
import LowerBound.S3Caps

/-!
# Node S, sub-node (H): the choice of the rotation

`ν` is the Haar probability on `SO(3)` (matrices). For unit vectors `x`, `y` the number `ν {A | ‖y − A x‖ ≤ a}` does not
depend on `y` (left invariance, transitivity); its mean over `y` is the area of a cap, so it is `≤ a²` (`prob_cap`).
Integrating in `x` bounds the mean of the mass of the ball around `A⁻¹ y`; the rest is Markov's inequality.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ENNReal

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (σ)
open Paper3.SqrtUpper.P1 (Frame inner3 ext3)

/-- `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace Rot3

/-- The action on `R³`. -/
def app (A : SO3) (x : Space) : Space := WithLp.toLp 2 (Matrix.mulVec A.1 x.ofLp)

theorem app_apply (A : SO3) (x : Space) (i : Fin 3) : app A x i = A.1 i 0 * x 0 + A.1 i 1 * x 1 + A.1 i 2 * x 2 := by
  simp [app, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem app_mul (A B : SO3) (x : Space) : app (A * B) x = app A (app B x) := by
  simp [app, Matrix.mulVec_mulVec]

theorem app_one (x : Space) : app 1 x = x := by simp [app]

theorem orth (A : SO3) (j k : Fin 3) : ∑ i, A.1 i j * A.1 i k = if j = k then 1 else 0 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  have h2 := Matrix.mem_unitaryGroup_iff'.1 h
  have h3 := congrFun (congrFun h2 j) k
  rw [Matrix.mul_apply] at h3
  simpa [Matrix.star_apply, Matrix.one_apply] using h3

theorem det_eq (A : SO3) : A.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).2

/-- The columns of `A`. -/
def colV (A : SO3) (j : Fin 3) : Space := WithLp.toLp 2 fun i => A.1 i j

theorem inner_colV (A : SO3) (j k : Fin 3) : ⟪colV A j, colV A k⟫_ℝ = if j = k then 1 else 0 := by
  rw [← orth A j k, inner3, Fin.sum_univ_three]; rfl

/-- The frame of the columns. -/
def fr (A : SO3) : Frame :=
  Paper3.SqrtUpper.A.Frame.ofOrtho (colV A 0) (colV A 1) (colV A 2) (by rw [inner_colV]; simp) (by rw [inner_colV]; simp)
    (by rw [inner_colV]; simp) (by rw [inner_colV]; simp) (by rw [inner_colV]; simp) (by rw [inner_colV]; simp) (by
      have h := det_eq A
      rw [Matrix.det_fin_three] at h
      unfold Paper3.SqrtUpper.tripleProduct
      simp only [colV]
      linarith)

theorem act_fr (A : SO3) (x : Space) : act (fr A) x = app A x := by
  have key : ∀ i, act (fr A) x i = app A x i := by
    intro i
    rw [app_apply]
    change (x 0 • colV A 0 + x 1 • colV A 1 + x 2 • colV A 2 : Space) i = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, colV]
    ring
  exact ext3 (key 0) (key 1) (key 2)

theorem norm_app_sub (A : SO3) (x y : Space) : ‖app A x - app A y‖ = ‖x - y‖ := by
  have e : app A x - app A y = act (fr A) (x - y) := by
    rw [act_fr]; simp [app, Matrix.mulVec_sub]
  have h := inner_act (fr A) (x - y) (x - y)
  rw [← e, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The matrix of a frame. -/
def ofFrame (F : Frame) : SO3 :=
  ⟨Matrix.of fun i j => (![F.u, F.v, F.w] j : Space) i, by
    have h1 := F.uu; have h2 := F.vv; have h3 := F.ww; have h4 := F.uv; have h5 := F.uw; have h6 := F.vw
    rw [inner3] at h1 h2 h3 h4 h5 h6
    have hd := F.det
    unfold Paper3.SqrtUpper.tripleProduct at hd
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
    · ext j k
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases j <;> fin_cases k <;> simp [Matrix.star_apply] <;> linarith
    · rw [Matrix.det_fin_three]; simp; linarith⟩

theorem app_ofFrame (F : Frame) : app (ofFrame F) !₂[1, 0, 0] = F.u := by
  have key : ∀ i, app (ofFrame F) !₂[1, 0, 0] i = F.u i := by
    intro i; rw [app_apply]; simp [ofFrame]
  exact ext3 (key 0) (key 1) (key 2)

theorem transitive {y y' : Space} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) : ∃ B : SO3, app B y = y' := by
  obtain ⟨F, hF⟩ := Paper3.SqrtUpper.P1.exists_frame y hy
  obtain ⟨F', hF'⟩ := Paper3.SqrtUpper.P1.exists_frame y' hy'
  refine ⟨ofFrame F' * (ofFrame F)⁻¹, ?_⟩
  rw [app_mul, ← hF, ← app_ofFrame F, ← app_mul (ofFrame F)⁻¹, inv_mul_cancel, app_one, app_ofFrame, hF']

/-! ### Topology -/

instance : IsTopologicalGroup SO3 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

instance : CompactSpace SO3 := by
  refine isCompact_iff_compactSpace.1 ?_
  have hsub : ((Matrix.specialOrthogonalGroup (Fin 3) ℝ : Submonoid _) : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆
      Set.pi univ fun _ => Set.pi univ fun _ => Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have h := orth ⟨A, hA⟩ j j
    rw [if_pos rfl] at h
    have h1 : A i j * A i j ≤ ∑ i, A i j * A i j :=
      Finset.single_le_sum (f := fun i => A i j * A i j) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : A i j * A i j ≤ 1 := h1.trans h.le
    exact ⟨by nlinarith, by nlinarith⟩
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc) ?_ hsub
  have e : ((Matrix.specialOrthogonalGroup (Fin 3) ℝ : Submonoid _) : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
      {A | star A * A = 1} ∩ {A | A.det = 1} := by
    ext A
    rw [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff]
    exact and_congr Matrix.mem_unitaryGroup_iff' Iff.rfl
  rw [e]
  refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  exact continuous_star.mul continuous_id

instance : MeasurableSpace SO3 := borel _
instance : BorelSpace SO3 := ⟨rfl⟩

/-- The Haar probability. -/
def ν : Measure SO3 := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure ν := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SO3))
  simpa [ν] using this⟩

instance : ν.IsMulLeftInvariant := by unfold ν; infer_instance

theorem continuous_app : Continuous fun p : SO3 × Space => app p.1 p.2 := by
  unfold app
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-! ### The probability of a cap -/

theorem indep {x y y' : Space} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (a : ℝ) :
    ν {A | ‖y' - app A x‖ ≤ a} = ν {A | ‖y - app A x‖ ≤ a} := by
  obtain ⟨B, rfl⟩ := transitive hy hy'
  rw [← measure_preimage_mul ν B⁻¹ {A | ‖y - app A x‖ ≤ a}]
  congr 1
  ext A
  simp only [mem_setOf_eq, mem_preimage]
  rw [← norm_app_sub B y, app_mul, ← app_mul B, mul_inv_cancel, app_one]

theorem prob_cap_lt {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {a c : ℝ} (ha : a < c) (hc0 : 0 < c) (hc : c ≤ 2) :
    ν {A | ‖y - app A x‖ ≤ a} ≤ ENNReal.ofReal (c ^ 2 / 4) := by
  have hset : MeasurableSet {p : SO3 × Point | ‖(p.2 : Space) - app p.1 x‖ ≤ a} := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    exact ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_app.comp (continuous_fst.prodMk continuous_const))).norm
  have h4 : σ univ = ENNReal.ofReal (4 * π) := by
    rw [← ofReal_measureReal (by exact measure_ne_top _ _)]
    congr 1; exact sphereArea_total _
  haveI : IsFiniteMeasure σ := ⟨by rw [h4]; exact ENNReal.ofReal_lt_top⟩
  -- mean over `y`
  have h1 : ∫⁻ z : Point, ν {A | ‖(z : Space) - app A x‖ ≤ a} ∂σ =
      ν {A | ‖y - app A x‖ ≤ a} * ENNReal.ofReal (4 * π) := by
    rw [lintegral_congr fun z : Point => indep hy (norm_eq_of_mem_sphere z) a, lintegral_const, h4]
  have h2 : ∫⁻ z : Point, ν {A | ‖(z : Space) - app A x‖ ≤ a} ∂σ =
      ∫⁻ A, σ {z : Point | ‖(z : Space) - app A x‖ ≤ a} ∂ν := by
    have e1 := Measure.prod_apply (μ := ν) (ν := σ) hset
    have e2 := Measure.prod_apply_symm (μ := ν) (ν := σ) hset
    exact e2.symm.trans e1
  have h3 : ∫⁻ A, σ {z : Point | ‖(z : Space) - app A x‖ ≤ a} ∂ν ≤ ENNReal.ofReal (π * c ^ 2) := by
    calc _ ≤ ∫⁻ _ : SO3, ENNReal.ofReal (π * c ^ 2) ∂ν := by
          refine lintegral_mono fun A => ?_
          have hn : ‖app A x‖ = 1 := by
            have := norm_app_sub A x 0
            rw [show app A 0 = 0 by simp [app], sub_zero, sub_zero, hx] at this
            exact this
          let w : Point := ⟨app A x, mem_sphere_zero_iff_norm.2 hn⟩
          have hsub : {z : Point | ‖(z : Space) - app A x‖ ≤ a} ⊆ ball w c := by
            intro z hz
            rw [mem_ball, Subtype.dist_eq, dist_eq_norm]; exact lt_of_le_of_lt hz ha
          refine (measure_mono hsub).trans ?_
          rw [← SphericalLogEnergy.Strain.sphereArea_ball SqrtUpper.pole w hc0 hc]
          exact (ofReal_measureReal (by exact measure_ne_top σ _)).ge
      _ = _ := by simp
  rw [← h2, h1] at h3
  have h5 : ENNReal.ofReal (π * c ^ 2) = ENNReal.ofReal (c ^ 2 / 4) * ENNReal.ofReal (4 * π) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h5] at h3
  exact (ENNReal.mul_le_mul_iff_left (by simp [pi_pos]) ENNReal.ofReal_ne_top).1 h3

theorem prob_cap {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    ν {A | ‖y - app A x‖ ≤ a} ≤ ENNReal.ofReal (a ^ 2) := by
  rcases ha.eq_or_lt with rfl | h0
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨c, hc, h1, h2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ ε :=
      ⟨min 1 (ε : ℝ), lt_min one_pos hε', min_le_left _ _, min_le_right _ _⟩
    refine (prob_cap_lt hx hy hc hc (h1.trans (by norm_num))).trans (le_add_left ?_)
    rw [← ENNReal.ofReal_coe_nnreal (p := ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  · rcases le_or_gt a 1 with h1 | h1
    · refine (prob_cap_lt hx hy (c := 2 * a) (by linarith) (by linarith) (by linarith)).trans (le_of_eq ?_)
      congr 1; ring
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### The mass of a ball around a random point -/

theorem act_inv (A : SO3) (p y : Space) : ‖p - act (fr A⁻¹) y‖ = ‖y - app A p‖ := by
  rw [act_fr, ← norm_app_sub A, ← app_mul, mul_inv_cancel, app_one, norm_sub_rev]

variable (μ : Measure Point) [IsFiniteMeasure μ]

/-- The mass of the ball. -/
def mass (y : Space) (a : ℝ) (A : SO3) : ℝ := μ.real {p : Point | ‖(p : Space) - act (fr A⁻¹) y‖ ≤ a}

omit [IsFiniteMeasure μ] in
theorem mass_nonneg (y : Space) (a : ℝ) (A : SO3) : 0 ≤ mass μ y a A := measureReal_nonneg

theorem mass_spec {y : Space} (hy : ‖y‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (mass μ y a) ν ∧ ∫ A, mass μ y a A ∂ν ≤ a ^ 2 * μ.real univ := by
  have hset : MeasurableSet {q : SO3 × Point | ‖y - app q.1 (q.2 : Space)‖ ≤ a} := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    exact (continuous_const.sub
      (continuous_app.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).norm
  have e : mass μ y a = fun A => (μ (Prod.mk A ⁻¹' {q : SO3 × Point | ‖y - app q.1 (q.2 : Space)‖ ≤ a})).toReal := by
    funext A
    simp only [mass, act_inv, measureReal_def]; rfl
  have hm : Measurable fun A => μ (Prod.mk A ⁻¹' {q : SO3 × Point | ‖y - app q.1 (q.2 : Space)‖ ≤ a}) :=
    measurable_measure_prodMk_left hset
  constructor
  · rw [e]
    refine Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable (μ.real univ) (Eventually.of_forall fun A => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · rw [e, integral_toReal hm.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)]
    have h : ∫⁻ A, μ (Prod.mk A ⁻¹' {q : SO3 × Point | ‖y - app q.1 (q.2 : Space)‖ ≤ a}) ∂ν ≤
        ENNReal.ofReal (a ^ 2) * μ univ := by
      rw [← Measure.prod_apply (μ := ν) (ν := μ) hset, Measure.prod_apply_symm hset]
      calc _ ≤ ∫⁻ _ : Point, ENNReal.ofReal (a ^ 2) ∂μ :=
            lintegral_mono fun p => prob_cap (norm_eq_of_mem_sphere p) hy ha
        _ = _ := by simp
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

theorem markov {Z : SO3 → ℝ} (hZ : Integrable Z ν) (h0 : ∀ A, 0 ≤ Z A) {e c : ℝ} (he : ∫ A, Z A ∂ν ≤ e) (hc : 0 < c) :
    ν.real {A | c * e < Z A} ≤ 1 / c := by
  have he0 : 0 ≤ e := (integral_nonneg h0).trans he
  rcases he0.eq_or_lt with rfl | he1
  · have h1 : ∫ A, Z A ∂ν = 0 := le_antisymm he (integral_nonneg h0)
    rw [integral_eq_zero_iff_of_nonneg h0 hZ] at h1
    have h2 : ν {A | c * 0 < Z A} = 0 := by
      refine measure_mono_null (fun A hA => ?_) (ae_iff.1 h1)
      simp only [mul_zero, mem_setOf_eq] at hA
      simpa using hA.ne'
    rw [measureReal_def, h2]; simp [hc.le]
  · have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hZ (c * e)
    have h2 : ν.real {A | c * e < Z A} ≤ ν.real {A | c * e ≤ Z A} := measureReal_mono fun A hA => (le_of_lt hA : c * e ≤ Z A)
    have h3 : c * e * ν.real {A | c * e < Z A} ≤ e := by
      calc _ ≤ c * e * ν.real {A | c * e ≤ Z A} := by gcongr
        _ ≤ e := h1.trans he
    rw [le_div_iff₀ hc]
    nlinarith

theorem sum_mass_spec {ι : Type*} [Fintype ι] {y : ι → Space} (hy : ∀ i, ‖y i‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun A => ∑ i, mass μ (y i) a A) ν ∧
      ∫ A, ∑ i, mass μ (y i) a A ∂ν ≤ Fintype.card ι * a ^ 2 * μ.real univ := by
  refine ⟨integrable_finsetSum _ fun i _ => (mass_spec μ (hy i) ha).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (mass_spec μ (hy i) ha).1]
  calc _ ≤ ∑ _i : ι, a ^ 2 * μ.real univ := Finset.sum_le_sum fun i _ => (mass_spec μ (hy i) ha).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Rot3

open Rot3 in
theorem rotStatement : RotStatement := by
  classical
  intro μ _ ι₀ _ y₀ a₀ 𝒥 n ι _ y a hy₀ hy ha₀ ha
  obtain ⟨i0, m0⟩ := sum_mass_spec μ hy₀ ha₀
  have hs := fun J k => sum_mass_spec μ (hy J k) (ha J k)
  let bad : ℕ → SO3 → Prop := fun J A => ∃ k < n, 2 ^ (k + 3) * (Fintype.card (ι J k) * a J k ^ 2 * μ.real univ) <
    ∑ i, mass μ (y J k i) (a J k) A
  have hmeas : ∀ J, NullMeasurableSet {A | bad J A} ν := by
    intro J
    have e : {A | bad J A} = ⋃ k, ⋃ (_ : k < n), {A | 2 ^ (k + 3) * (Fintype.card (ι J k) * a J k ^ 2 * μ.real univ) <
        ∑ i, mass μ (y J k i) (a J k) A} := by ext A; simp [bad]
    rw [e]
    refine NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ => ?_
    exact nullMeasurableSet_lt aemeasurable_const (hs J k).1.aestronglyMeasurable.aemeasurable
  have hbad : ∀ J, ν.real {A | bad J A} ≤ 1 / 4 := by
    intro J
    have e : {A | bad J A} ⊆ ⋃ k ∈ Finset.range n, {A | 2 ^ (k + 3) * (Fintype.card (ι J k) * a J k ^ 2 * μ.real univ) <
        ∑ i, mass μ (y J k i) (a J k) A} := by
      rintro A ⟨k, hk, h⟩
      exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
    refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc _ ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (1 / 8) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (markov (hs J k).1 (fun A => Finset.sum_nonneg fun i _ => mass_nonneg μ _ _ A) (hs J k).2
            (by positivity)).trans (le_of_eq ?_)
          rw [pow_add, one_div_pow]; field_simp; norm_num
      _ ≤ 2 * (1 / 8) := by
          rw [← Finset.sum_mul]
          gcongr
          exact sum_geometric_two_le n
      _ = _ := by norm_num
  have hb0 := markov i0 (fun A => Finset.sum_nonneg fun i _ => mass_nonneg μ _ _ A) m0 (show (0 : ℝ) < 8 by norm_num)
  -- the number of bad levels
  let cnt : SO3 → ℝ := fun A => ∑ J ∈ 𝒥, {A | bad J A}.indicator 1 A
  have hi : ∀ J, Integrable ({A | bad J A}.indicator (1 : SO3 → ℝ)) ν := fun J =>
    (integrable_const (1 : ℝ)).indicator₀ (hmeas J)
  have hci : Integrable cnt ν := integrable_finsetSum _ fun J _ => hi J
  have hc0 : ∀ A, 0 ≤ cnt A := fun A => Finset.sum_nonneg fun J _ => indicator_nonneg (fun _ _ => zero_le_one) A
  have hcm : ∫ A, cnt A ∂ν ≤ 𝒥.card * (1 / 4) := by
    rw [integral_finsetSum _ fun J _ => hi J]
    calc _ = ∑ J ∈ 𝒥, ν.real {A | bad J A} := Finset.sum_congr rfl fun J _ => by
          rw [integral_indicator₀ (hmeas J)]; simp
      _ ≤ ∑ _J ∈ 𝒥, (1 / 4 : ℝ) := Finset.sum_le_sum fun J _ => hbad J
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hb1 := markov hci hc0 hcm (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A ∉ {A | 8 * (Fintype.card ι₀ * a₀ ^ 2 * μ.real univ) < ∑ i, mass μ (y₀ i) a₀ A} ∪
      {A | 2 * (𝒥.card * (1 / 4)) < cnt A} := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Set SO3) ⊆ {A | 8 * (Fintype.card ι₀ * a₀ ^ 2 * μ.real univ) < ∑ i, mass μ (y₀ i) a₀ A} ∪
      {A | 2 * (𝒥.card * (1 / 4)) < cnt A} := fun A _ => hcon A
    have h2 := (measureReal_mono (μ := ν) h1).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h2
    linarith
  rw [mem_union, not_or, mem_setOf_eq, mem_setOf_eq, not_lt, not_lt] at hA
  refine ⟨fr A⁻¹, hA.1, ?_⟩
  have e : cnt A = ((𝒥.filter fun J => bad J A).card : ℝ) := by
    simp only [cnt, indicator_apply, mem_setOf_eq, Pi.one_apply, Finset.card_filter]
    push_cast; rfl
  have h1 := hA.2
  rw [e] at h1
  have h2 : (2 : ℝ) * (𝒥.filter fun J => bad J A).card ≤ 𝒥.card := by linarith
  have h3 : 2 * (𝒥.filter fun J => bad J A).card ≤ 𝒥.card := by exact_mod_cast h2
  convert h3 using 3
  ext J; simp [bad, mass]

end Paper3.SqrtLimit.S
