import SqrtLimit.B.Rect
import SqrtLimit.S.WriteGeom
import SqrtLimit.S.Light

/-!
# Node S, sub-node (A), part 1: averages of gradients over the levels of the grid

* `gradNorm_cells`: subadditivity of `gradNorm`; `gradNorm_sub`: a cell of the unit square, rescaled;
* `par q`: the affine map of the unit square onto `sqBox q`; `child`, `sum_child`, `par_child`;
* `lev`: `V_J = 2^{−J} Σ_q |∫ ∇(u ∘ par q)|` for one function `u` on every square of level `J₀`; `lev_succ`, `lev_le`;
* `pigeon`: a bounded nondecreasing sequence has few large steps.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.S.Al

open Paper3.SqrtLimit.B
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat

/-! ## The gradient norm -/

theorem gradNorm_eq (u : ℂ → ℂ) (Q : Set ℂ) :
    gradNorm u Q = ‖WithLp.toLp 2 ((∫ z in Q, pd 0 u z), (∫ z in Q, pd 1 u z))‖ := by
  rw [WithLp.prod_norm_eq_of_L2]; rfl

theorem gradNorm_nonneg (u : ℂ → ℂ) (Q : Set ℂ) : 0 ≤ gradNorm u Q := Real.sqrt_nonneg _

theorem continuous_pd {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (i : Fin 2) : Continuous (pd i u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem gradNorm_cells {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) {n : ℕ} (hn : 1 ≤ n) :
    gradNorm u unitQ ≤ ∑ a : Fin n, ∑ b : Fin n, gradNorm u (cellQ n a b) := by
  have hi : ∀ i, ∫ z in unitQ, pd i u z = ∑ a : Fin n, ∑ b : Fin n, ∫ z in cellQ n a b, pd i u z := fun i =>
    sum_cells hn ((continuous_pd hu i).continuousOn.integrableOn_compact (by rw [unitQ_eq]; exact isCompact_rect _ _ _ _))
  simp only [gradNorm_eq, hi]
  rw [show (WithLp.toLp 2 ((∑ a : Fin n, ∑ b : Fin n, ∫ z in cellQ n a b, pd 0 u z),
      (∑ a : Fin n, ∑ b : Fin n, ∫ z in cellQ n a b, pd 1 u z)) : WithLp 2 (ℂ × ℂ)) =
      ∑ a : Fin n, ∑ b : Fin n, WithLp.toLp 2 ((∫ z in cellQ n a b, pd 0 u z), (∫ z in cellQ n a b, pd 1 u z)) by
    simp only [← WithLp.toLp_sum]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)

theorem norm_dirV (i : Fin 2) : ‖dirV i‖ = 1 := by unfold dirV; split_ifs <;> simp

theorem norm_pd_le (u : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ‖pd i u z‖ ≤ ‖fderiv ℝ u z‖ := by
  have := (fderiv ℝ u z).le_opNorm (dirV i)
  rwa [norm_dirV, mul_one] at this

theorem gradNorm_le {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) {Q : Set ℂ} (hQ : IsCompact Q) :
    gradNorm u Q ≤ 2 * ∫ z in Q, ‖fderiv ℝ u z‖ := by
  have h : ∀ i, ‖∫ z in Q, pd i u z‖ ≤ ∫ z in Q, ‖fderiv ℝ u z‖ := fun i =>
    (norm_integral_le_integral_norm _).trans (integral_mono
      ((continuous_pd hu i).norm.continuousOn.integrableOn_compact hQ)
      ((hu.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact hQ) fun z => norm_pd_le u i z)
  have h0 := h 0
  have h1 := h 1
  have hp : 0 ≤ ∫ z in Q, ‖fderiv ℝ u z‖ := (norm_nonneg _).trans h0
  unfold gradNorm
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg (∫ z in Q, pd 0 u z), norm_nonneg (∫ z in Q, pd 1 u z)]

/-! ## Affine maps -/

/-- `∫_{c + t S} f = t² ∫_S f(c + t z) dz`. -/
theorem integral_aff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) {t : ℝ} (ht : 0 < t)
    {S S' : Set ℂ} (hS : MeasurableSet S) (hS' : MeasurableSet S') (h : ∀ z, c + (t : ℂ) * z ∈ S' ↔ z ∈ S) :
    ∫ z in S', f z = t ^ 2 • ∫ z in S, f (c + (t : ℂ) * z) := by
  rw [← integral_indicator hS', ← integral_indicator hS]
  have e : S.indicator (fun z => f (c + (t : ℂ) * z)) = fun z => (fun w => S'.indicator f (c + w)) (t • z) := by
    funext z
    simp only [Complex.real_smul]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem ((h z).2 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz ((h z).1 h'))]
  rw [e, Measure.integral_comp_smul volume (fun w => S'.indicator f (c + w)) t, Complex.finrank_real_complex,
    integral_add_left_eq_self (fun w => S'.indicator f w) c, abs_of_pos (by positivity), smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem fderiv_aff {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (c : ℂ) (t : ℝ) (z : ℂ) :
    fderiv ℝ (fun z => u (c + (t : ℂ) * z)) z = t • fderiv ℝ u (c + (t : ℂ) * z) := by
  have h1 : HasFDerivAt (fun z : ℂ => c + (t : ℂ) * z) (t • ContinuousLinearMap.id ℝ ℂ) z := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add c
  have h2 := ((hu.differentiable one_ne_zero (c + (t : ℂ) * z)).hasFDerivAt.comp z h1).fderiv
  rw [show (fun z => u (c + (t : ℂ) * z)) = u ∘ fun z => c + (t : ℂ) * z from rfl, h2]
  ext; simp

theorem contDiff_aff {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (c : ℂ) (t : ℝ) : ContDiff ℝ 1 fun z => u (c + (t : ℂ) * z) :=
  hu.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem measurableSet_unitQ : MeasurableSet unitQ := by rw [unitQ_eq]; exact measurable_rect _ _ _ _

theorem isCompact_unitQ : IsCompact unitQ := by rw [unitQ_eq]; exact isCompact_rect _ _ _ _

theorem gradNorm_aff {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (c : ℂ) {t : ℝ} (ht : 0 < t)
    {S S' : Set ℂ} (hS : MeasurableSet S) (hS' : MeasurableSet S') (h : ∀ z, c + (t : ℂ) * z ∈ S' ↔ z ∈ S) :
    gradNorm u S' = t * gradNorm (fun z => u (c + (t : ℂ) * z)) S := by
  have key : ∀ i, ∫ z in S', pd i u z = t • ∫ z in S, pd i (fun z => u (c + (t : ℂ) * z)) z := by
    intro i
    have e : ∀ z, pd i (fun z => u (c + (t : ℂ) * z)) z = t • pd i u (c + (t : ℂ) * z) := fun z => by
      rw [pd, fderiv_aff hu]; rfl
    simp only [e]
    rw [integral_smul, smul_smul, ← sq, ← integral_aff _ c ht hS hS' h]
  unfold gradNorm
  rw [key, key, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

/-! ## The squares of the grid -/

variable {J J' : ℕ}

/-- The lower left corner of `sqBox q`. -/
def corner (q : Sq J) : ℂ := centre q - (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * ⟨1, 1⟩

/-- The affine map of the unit square onto `sqBox q`. -/
def par (q : Sq J) (z : ℂ) : ℂ := corner q + ((2 * (1 / 2 : ℝ) ^ J : ℝ) : ℂ) * z

theorem par_mem (q : Sq J) (z : ℂ) : par q z ∈ sqBox q ↔ z ∈ unitQ := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have e : (1 : ℝ) / 2 ^ J = (1 / 2) ^ J := by rw [div_pow, one_pow]
  have key : ∀ x : ℝ, |x * (2 * (1 / 2) ^ J) - (1 / 2) ^ J| ≤ (1 / 2) ^ J ↔ 0 ≤ x ∧ x ≤ 1 := by
    intro x
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra h; push Not at h; nlinarith
      · by_contra h; push Not at h; nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  have e1 : (par q z).re - (centre q).re = z.re * (2 * (1 / 2) ^ J) - (1 / 2) ^ J := by
    simp only [par, corner, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]; ring
  have e2 : (par q z).im - (centre q).im = z.im * (2 * (1 / 2) ^ J) - (1 / 2) ^ J := by
    simp only [par, corner, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]; ring
  simp only [sqBox, mem_setOf_eq, e1, e2, e, key, unitQ, and_assoc]

/-- The square `(a, b)` of level `J + j` in `q`. -/
def child (j : ℕ) (q : Sq J) (a b : Fin (2 ^ j)) : Sq (J + j) :=
  (q.1, ⟨2 ^ j * q.2.1 + a, by
      have h1 := q.2.1.isLt; have h2 := a.isLt
      have h3 : 2 ^ j * ((q.2.1 : ℕ) + 1) ≤ 2 ^ j * 2 ^ J := Nat.mul_le_mul_left _ h1
      rw [pow_add, mul_comm (2 ^ J)]; rw [mul_add] at h3; omega⟩,
    ⟨2 ^ j * q.2.2 + b, by
      have h1 := q.2.2.isLt; have h2 := b.isLt
      have h3 : 2 ^ j * ((q.2.2 : ℕ) + 1) ≤ 2 ^ j * 2 ^ J := Nat.mul_le_mul_left _ h1
      rw [pow_add, mul_comm (2 ^ J)]; rw [mul_add] at h3; omega⟩)

theorem child_bij (j : ℕ) : Function.Bijective fun p : Sq J × Fin (2 ^ j) × Fin (2 ^ j) => child j p.1 p.2.1 p.2.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨f, k, l⟩, a, b⟩ ⟨⟨f', k', l'⟩, a', b'⟩ h
    simp only [child, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    have hp : 0 < 2 ^ j := by positivity
    have key : ∀ (x x' : ℕ) (c c' : Fin (2 ^ j)), 2 ^ j * x + c = 2 ^ j * x' + c' → x = x' ∧ (c : ℕ) = c' := by
      intro x x' c c' h
      have e1 := congrArg (· / 2 ^ j) h
      have e2 := congrArg (· % 2 ^ j) h
      simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt c.isLt, Nat.div_eq_of_lt c'.isLt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt c'.isLt, add_zero] at e1 e2
      exact ⟨e1, e2⟩
    obtain ⟨k1, k2⟩ := key _ _ _ _ h1
    obtain ⟨k3, k4⟩ := key _ _ _ _ h2
    simp only [Fin.ext k1, Fin.ext k2, Fin.ext k3, Fin.ext k4]
  · simp only [Fintype.card_prod, Fintype.card_fin, pow_add]; ring

theorem sum_child (j : ℕ) (g : Sq (J + j) → ℝ) :
    ∑ q, g q = ∑ q : Sq J, ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j), g (child j q a b) := by
  rw [← (Equiv.ofBijective _ (child_bij (J := J) j)).sum_comp g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem par_child (j : ℕ) (q : Sq J) (a b : Fin (2 ^ j)) (z : ℂ) :
    par (child j q a b) z = par q (⟨(a : ℝ) / (2 ^ j : ℕ), (b : ℝ) / (2 ^ j : ℕ)⟩ + ((1 / (2 ^ j : ℕ) : ℝ) : ℂ) * z) := by
  have e : (1 / 2 : ℝ) ^ (J + j) * 2 ^ j = (1 / 2) ^ J := by rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  have e' : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ J ≠ 0 := by positivity
  have h4 : (1 / 2 : ℝ) ^ J = 1 / 2 ^ J := by rw [div_pow, one_pow]
  have h5 : (1 / 2 : ℝ) ^ (J + j) = 1 / (2 ^ J * 2 ^ j) := by rw [div_pow, one_pow, pow_add]
  apply Complex.ext
  · simp only [par, corner, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, centre_re, child, h4, h5]
    push_cast; rw [pow_add]; field_simp; ring
  · simp only [par, corner, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, centre_im, child, h4, h5]
    push_cast; rw [pow_add]; field_simp; ring

theorem up_child (j : ℕ) {J₀ : ℕ} (h : J₀ ≤ J) (q : Sq J) (a b : Fin (2 ^ j)) :
    up J₀ (h.trans (Nat.le_add_right J j)) (child j q a b) = up J₀ h q := by
  have key : ∀ (x : ℕ) (c : Fin (2 ^ j)), (2 ^ j * x + c) / 2 ^ (J + j - J₀) = x / 2 ^ (J - J₀) := by
    intro x c
    rw [show J + j - J₀ = j + (J - J₀) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt c.isLt, add_zero]
  simp only [up, child, key]

/-- The cells of the unit square. -/
theorem cell_mem (n : ℕ) (hn : 0 < n) (a b : Fin n) (z : ℂ) :
    (⟨(a : ℝ) / n, (b : ℝ) / n⟩ : ℂ) + ((1 / n : ℝ) : ℂ) * z ∈ cellQ n a b ↔ z ∈ unitQ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [cellQ, unitQ, mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have key : ∀ c x : ℝ, (c / n ≤ c / n + 1 / n * x ↔ 0 ≤ x) ∧ (c / n + 1 / n * x ≤ (c + 1) / n ↔ x ≤ 1) := by
    intro c x
    constructor
    · rw [le_add_iff_nonneg_right]; exact mul_nonneg_iff_of_pos_left (by positivity)
    · rw [add_div, add_le_add_iff_left]; exact mul_le_iff_le_one_right (by positivity)
  rw [(key a z.re).1, (key a z.re).2, (key b z.im).1, (key b z.im).2]

theorem gradNorm_child {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (j : ℕ) (q : Sq J) (a b : Fin (2 ^ j)) :
    gradNorm (fun z => u (par (child j q a b) z)) unitQ =
      2 ^ j * gradNorm (fun z => u (par q z)) (cellQ (2 ^ j) a b) := by
  have h2 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  rw [gradNorm_aff (u := fun z => u (par q z)) (contDiff_aff hu _ _) ⟨(a : ℝ) / (2 ^ j : ℕ), (b : ℝ) / (2 ^ j : ℕ)⟩ (one_div_pos.2 h2)
    measurableSet_unitQ (by rw [cellQ_eq]; exact measurable_rect _ _ _ _) (cell_mem _ (by positivity) a b)]
  simp only [par_child]
  rw [← mul_assoc, show (2 : ℝ) ^ j * (1 / ((2 ^ j : ℕ) : ℝ)) = 1 by push_cast; field_simp, one_mul]

/-! ## The sums over the levels -/

variable {J₀ : ℕ}

/-- `V_J`. -/
def lev (u : Sq J₀ → ℂ → ℂ) (J : ℕ) (h : J₀ ≤ J) : ℝ :=
  (1 / 2) ^ J * ∑ q : Sq J, gradNorm (fun z => u (up J₀ h q) (par q z)) unitQ

theorem lev_nonneg (u : Sq J₀ → ℂ → ℂ) (J : ℕ) (h : J₀ ≤ J) : 0 ≤ lev u J h :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => gradNorm_nonneg _ _)

theorem lev_add {u : Sq J₀ → ℂ → ℂ} (hu : ∀ q, ContDiff ℝ 1 (u q)) (h : J₀ ≤ J) (j : ℕ) :
    lev u (J + j) (h.trans (Nat.le_add_right J j)) = (1 / 2) ^ J * ∑ q : Sq J, ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
      gradNorm (fun z => u (up J₀ h q) (par q z)) (cellQ (2 ^ j) a b) := by
  have e : (1 / 2 : ℝ) ^ (J + j) * 2 ^ j = (1 / 2) ^ J := by rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [lev, sum_child, ← e, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [up_child, gradNorm_child (hu _)]

/-- The squares of level `J` on which the gradient cancels between the levels `J` and `J + j`. -/
theorem bad_card {u : Sq J₀ → ℂ → ℂ} (hu : ∀ q, ContDiff ℝ 1 (u q)) (h : J₀ ≤ J) (j : ℕ) {ε : ℝ} (𝒳 : Finset (Sq J))
    (h𝒳 : ∀ q ∈ 𝒳, gradNorm (fun z => u (up J₀ h q) (par q z)) unitQ + ε ≤
      ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j), gradNorm (fun z => u (up J₀ h q) (par q z)) (cellQ (2 ^ j) a b)) :
    ε * (𝒳.card * (1 / 2) ^ J) ≤ lev u (J + j) (h.trans (Nat.le_add_right J j)) - lev u J h := by
  rw [lev_add hu h, lev, ← mul_sub, ← Finset.sum_sub_distrib]
  have h1 : (𝒳.card : ℝ) * ε ≤ ∑ q : Sq J, ((∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
      gradNorm (fun z => u (up J₀ h q) (par q z)) (cellQ (2 ^ j) a b)) - gradNorm (fun z => u (up J₀ h q) (par q z)) unitQ) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum 𝒳 _ ε fun q hq => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun q => ?_)
    · exact le_sub_iff_add_le'.2 (h𝒳 q hq)
    · exact sub_nonneg.2 (gradNorm_cells (contDiff_aff (hu _) _ _) Nat.one_le_two_pow)
  calc _ = (1 / 2) ^ J * (𝒳.card * ε) := by ring
    _ ≤ _ := by gcongr

theorem lev_mono {u : Sq J₀ → ℂ → ℂ} (hu : ∀ q, ContDiff ℝ 1 (u q)) (h : J₀ ≤ J) (j : ℕ) :
    lev u J h ≤ lev u (J + j) (h.trans (Nat.le_add_right J j)) := by
  have := bad_card hu h j (ε := 0) ∅ (by simp)
  simpa using this

/-- All the sums are bounded by the total variation at the level `J₀`. -/
theorem lev_le {u : Sq J₀ → ℂ → ℂ} (hu : ∀ q, ContDiff ℝ 1 (u q)) (j : ℕ) :
    lev u (J₀ + j) (Nat.le_add_right J₀ j) ≤ ∑ q : Sq J₀, ∫ z in sqBox q, ‖fderiv ℝ (u q) z‖ := by
  have e := lev_add hu (le_refl J₀) j
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hq : up J₀ le_rfl q = q := by simp [up]
  rw [hq]
  have hc : ContDiff ℝ 1 fun z => u q (par q z) := contDiff_aff (hu q) (corner q) (2 * (1 / 2) ^ J₀)
  have h0 : (0 : ℝ) < 2 * (1 / 2) ^ J₀ := by positivity
  have h1 : ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j), gradNorm (fun z => u q (par q z)) (cellQ (2 ^ j) a b) ≤
      2 * ∫ z in unitQ, ‖fderiv ℝ (fun z => u q (par q z)) z‖ := by
    rw [sum_cells (n := 2 ^ j) Nat.one_le_two_pow
      ((hc.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact isCompact_unitQ), Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => gradNorm_le hc (by rw [cellQ_eq]; exact isCompact_rect _ _ _ _)
  have h2 := integral_aff (fun z => ‖fderiv ℝ (u q) z‖) (corner q) h0 measurableSet_unitQ
    (measurableSet_sqBox q) (par_mem q)
  have h3 : ∫ z in unitQ, ‖fderiv ℝ (fun z => u q (par q z)) z‖ =
      2 * (1 / 2) ^ J₀ * ∫ z in unitQ, ‖fderiv ℝ (u q) (corner q + ((2 * (1 / 2) ^ J₀ : ℝ) : ℂ) * z)‖ := by
    rw [← integral_const_mul]
    congr 1; funext z
    rw [show (fun z => u q (par q z)) = fun z => u q (corner q + ((2 * (1 / 2) ^ J₀ : ℝ) : ℂ) * z) from rfl,
      fderiv_aff (hu q), norm_smul, Real.norm_of_nonneg h0.le]
  rw [h3] at h1
  rw [h2, smul_eq_mul]
  calc _ ≤ (1 / 2) ^ J₀ * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **Few large steps.** -/
theorem pigeon {v : ℕ → ℝ} (h0 : 0 ≤ v 0) (hv : ∀ i, v i ≤ v (i + 1)) {B d : ℝ} (hB : ∀ i, v i ≤ B) (hd : 0 < d) {m : ℕ}
    (hm : 4 * B ≤ d * m) (S : Finset ℕ) (hS : ∀ i ∈ S, i < m ∧ d < v (i + 1) - v i) : 4 * S.card ≤ m := by
  have h1 : (S.card : ℝ) * d ≤ v m - v 0 := by
    rw [← Finset.sum_range_sub, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum S _ d fun i hi => (hS i hi).2.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (hS i hi).1) fun i _ _ => sub_nonneg.2 (hv i))
  have h2 : d * (4 * S.card) ≤ d * m := by linarith [hB m]
  exact_mod_cast le_of_mul_le_mul_left h2 hd

end Paper3.SqrtLimit.S.Al
