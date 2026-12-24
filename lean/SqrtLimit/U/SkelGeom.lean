import SqrtLimit.U.CubeMis
import SqrtLimit.U.SkelRaw
import SqrtUpper.A.CompatGeom

/-!
# Node U, (K), part 2: the squares of the cube grid, their sides and neighbours

* `E f k`: the frame of the face `f`, turned so that the side `k` of a square of `f` lies in the direction `E.v`
  (`k = 0, 1, 2, 3`: right, left, top, bottom). In its gnomonic coordinates the side is `re = sc q k`,
  `|im − dc q k| ≤ 2^{−J}`.
* `S q k`: the frame of the great circle of the side `k`; `(S q k).w` is the unit normal pointing out of `q`, so `q` is
  on the right side of `arc (S q k)`.
* The open square is `sqo q = {⟨x, (S q k).w⟩ < 0 ∀ k}` (`mem_sqo_iff`), `OpenSide q k` the open side.
* `sPt q k t = Pattern.sidePt`: `sPt q k t = arc (S q k) (par q k t)`, `par` is `2^{−J}`-Lipschitz (`sPt_eq_arc`, `par_lip`).
* `exists_nb`: across every side lies exactly one other square, also across an edge of the cube (`Nb`).
* `exists_closed`: the closed squares cover the sphere.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Skel

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat

variable {J : ℕ}

/-! ## Frames of the faces and of the sides -/

/-- The frame of the face `f`, turned towards the side `k`. -/
def E (f : Fin 6) (k : Fin 4) : Frame :=
  Frame.ofOrtho (face f).u (![(face f).v, -(face f).v, (face f).w, -(face f).w] k)
    (![(face f).w, -(face f).w, -(face f).v, (face f).v] k) (face f).uu
    (by fin_cases k <;> simp [CubeMis.norm_v, CubeMis.norm_w])
    (by fin_cases k <;> simp [CubeMis.norm_v, CubeMis.norm_w])
    (by fin_cases k <;> simp [(face f).uv, (face f).uw])
    (by fin_cases k <;> simp [(face f).uv, (face f).uw])
    (by fin_cases k <;> simp [(face f).vw, real_inner_comm (face f).v (face f).w])
    (by
      have h := (face f).det
      unfold Paper3.SqrtUpper.tripleProduct at *
      fin_cases k <;> simp <;> linear_combination h)

theorem E_u (f : Fin 6) (k : Fin 4) : (E f k).u = (face f).u := rfl

/-- The frame of the great circle `re = l` of the gnomonic chart of `F`: `u` = the point nearest to `F.u`, `w` = the unit
normal on the side `re > l`. -/
def mkF (F : Frame) (l : ℝ) : Frame :=
  Frame.ofOrtho ((√(1 + l ^ 2))⁻¹ • F.u + ((√(1 + l ^ 2))⁻¹ * l) • F.v + (0 : ℝ) • F.w)
    ((0 : ℝ) • F.u + (0 : ℝ) • F.v + (-1 : ℝ) • F.w)
    ((-((√(1 + l ^ 2))⁻¹ * l)) • F.u + (√(1 + l ^ 2))⁻¹ • F.v + (0 : ℝ) • F.w)
    (by rw [Frame.inner_comb2]; have : (√(1 + l ^ 2))⁻¹ ^ 2 * (1 + l ^ 2) = 1 := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
        linear_combination this)
    (by rw [Frame.inner_comb2]; ring)
    (by rw [Frame.inner_comb2]; have : (√(1 + l ^ 2))⁻¹ ^ 2 * (1 + l ^ 2) = 1 := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
        linear_combination this)
    (by rw [Frame.inner_comb2]; ring)
    (by rw [Frame.inner_comb2]; ring)
    (by rw [Frame.inner_comb2]; ring)
    (by rw [F.triple_comb]; have : (√(1 + l ^ 2))⁻¹ ^ 2 * (1 + l ^ 2) = 1 := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
        linear_combination this)

theorem rt_pos (l : ℝ) : 0 < (√(1 + l ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem rt_le (l : ℝ) : (√(1 + l ^ 2))⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.le_sqrt' one_pos]; nlinarith [sq_nonneg l]

theorem mkF_w (F : Frame) (l : ℝ) :
    (mkF F l).w = (-((√(1 + l ^ 2))⁻¹ * l)) • F.u + (√(1 + l ^ 2))⁻¹ • F.v + (0 : ℝ) • F.w := rfl

theorem inner_mkF_w (F : Frame) (l : ℝ) (x : Space) :
    ⟪x, (mkF F l).w⟫_ℝ = (√(1 + l ^ 2))⁻¹ * (⟪x, F.v⟫_ℝ - l * ⟪x, F.u⟫_ℝ) := by
  rw [mkF_w, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]; ring

/-- The line `re = l` as an arc. -/
theorem gnomF_eq_arc (F : Frame) (l y : ℝ) :
    gnomF F ⟨l, y⟩ = arc (mkF F l) (-arctan ((√(1 + l ^ 2))⁻¹ * y)) := by
  have h0 : 0 < 1 + l ^ 2 := by positivity
  have hs : √(1 + ‖(⟨l, y⟩ : ℂ)‖ ^ 2) = √(1 + l ^ 2) * √(1 + ((√(1 + l ^ 2))⁻¹ * y) ^ 2) := by
    rw [← Real.sqrt_mul h0.le, normSq_eq, mul_pow, inv_pow, Real.sq_sqrt h0.le]
    congr 1; field_simp; ring
  have hu : (mkF F l).u = (√(1 + l ^ 2))⁻¹ • F.u + ((√(1 + l ^ 2))⁻¹ * l) • F.v + (0 : ℝ) • F.w := rfl
  have hv : (mkF F l).v = (0 : ℝ) • F.u + (0 : ℝ) • F.v + (-1 : ℝ) • F.w := rfl
  rw [arc_eq, cos_neg, sin_neg, Real.cos_arctan, Real.sin_arctan, gnomF, hs, hu, hv, mul_inv]
  simp only [smul_add, smul_smul, zero_smul, add_zero, zero_add]
  congr 1
  · congr 1 <;> · congr 1; ring
  · congr 1; field_simp

/-- The coordinate of the side `k` in `E`. -/
def sc (q : Sq J) (k : Fin 4) : ℝ :=
  ![(centre q).re + eps J, -(centre q).re + eps J, (centre q).im + eps J, -(centre q).im + eps J] k

/-- The other coordinate of the centre in `E`. -/
def dc (q : Sq J) (k : Fin 4) : ℝ := ![(centre q).im, -(centre q).im, -(centre q).re, (centre q).re] k

/-- The orientation of the parameter of `Pattern.sidePt`. -/
def sg (k : Fin 4) : ℝ := ![1, -1, -1, 1] k

theorem sg_sq (k : Fin 4) : sg k * sg k = 1 := by fin_cases k <;> simp [sg]

theorem abs_sg (k : Fin 4) : |sg k| = 1 := by fin_cases k <;> simp [sg]

/-- The frame of the side `k` of `q`. -/
def S (q : Sq J) (k : Fin 4) : Frame := mkF (E q.1 k) (sc q k)

/-- `Pattern.sidePt` without the pattern. -/
def sPt (q : Sq J) (k : Fin 4) (t : ℝ) : Space :=
  gnom q.1 (centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k)

theorem sidePt_eq (P : Pattern) (q : Sq P.J) (k : Fin 4) (t : ℝ) : P.sidePt q k t = sPt q k t := rfl

theorem sPt_eq (q : Sq J) (k : Fin 4) (t : ℝ) :
    sPt q k t = gnomF (E q.1 k) ⟨sc q k, dc q k + sg k * eps J * t⟩ := by
  have he : ((1 / 2 : ℝ) ^ J : ℝ) = eps J := rfl
  rw [sPt, gnom, gnomF, gnomF, E_u, he]
  have hn : ‖centre q + ((eps J : ℝ) : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k‖ ^ 2 =
      ‖(⟨sc q k, dc q k + sg k * eps J * t⟩ : ℂ)‖ ^ 2 := by
    rw [normSq_eq, normSq_eq]
    fin_cases k <;> simp [sc, dc, sg] <;> ring
  rw [hn]
  fin_cases k <;> simp [sc, dc, sg, E] <;> module

/-- The parameter on the arc of the side. -/
def par (q : Sq J) (k : Fin 4) (t : ℝ) : ℝ :=
  -arctan ((√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * t))

theorem sPt_eq_arc (q : Sq J) (k : Fin 4) (t : ℝ) : sPt q k t = arc (S q k) (par q k t) := by
  rw [sPt_eq, gnomF_eq_arc]; rfl

theorem par_lip (q : Sq J) (k : Fin 4) (s t : ℝ) : |par q k s - par q k t| ≤ eps J * |s - t| := by
  have h := Defect.arctan_lip ((√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * t))
    ((√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * s))
  rw [par, par, show ∀ a b : ℝ, -a - -b = b - a by intros; ring]
  refine h.trans ?_
  rw [show (√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * t) - (√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * s) =
    (√(1 + sc q k ^ 2))⁻¹ * (sg k * eps J * (t - s)) by ring, abs_mul, abs_mul, abs_mul, abs_sg,
    abs_of_pos (rt_pos _), abs_of_pos (eps_pos J), abs_sub_comm t s, one_mul]
  exact mul_le_of_le_one_left (by have := eps_pos J; positivity) (rt_le _)

theorem dc_abs (q : Sq J) (k : Fin 4) : |dc q k| ≤ 1 - eps J := by
  have h1 := odd_abs (J := J) q.2.1.isLt
  have h2 := odd_abs (J := J) q.2.2.isLt
  rw [← centre_re' q] at h1
  rw [← centre_im' q] at h2
  fin_cases k <;> simp [dc] <;> assumption

theorem par_abs (q : Sq J) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : |par q k t| < 1 := by
  have hy : |dc q k + sg k * eps J * t| ≤ 1 := by
    have h1 := dc_abs q k
    have h2 : |sg k * eps J * t| ≤ eps J := by
      rw [abs_mul, abs_mul, abs_sg, one_mul, abs_of_pos (eps_pos J)]
      exact mul_le_of_le_one_right (eps_pos J).le (abs_le.mpr ht)
    exact (abs_add_le _ _).trans (by linarith)
  have hy' : |(√(1 + sc q k ^ 2))⁻¹ * (dc q k + sg k * eps J * t)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (rt_pos _)]
    exact mul_le_one₀ (rt_le _) (abs_nonneg _) hy
  rw [par, abs_neg]
  have h1 := Real.arctan_strictMono.monotone (abs_le.mp hy').1
  have h2 := Real.arctan_strictMono.monotone (abs_le.mp hy').2
  rw [Real.arctan_neg, Real.arctan_one] at h1
  rw [Real.arctan_one] at h2
  have := pi_lt_four
  rw [abs_lt]; constructor <;> linarith

theorem continuous_par (q : Sq J) (k : Fin 4) : Continuous (par q k) := by
  unfold par; exact (Real.continuous_arctan.comp (by fun_prop)).neg

theorem continuous_arc (F : Frame) : Continuous (arc F) := by
  have : arc F = fun t => cos t • F.u + sin t • F.v := funext (arc_eq F)
  rw [this]; fun_prop

theorem arc_inj {F : Frame} {t t' : ℝ} (ht : |t| < 1) (ht' : |t'| < 1) (h : arc F t = arc F t') : t = t' := by
  have h1 : sin t = sin t' := by
    have := congrArg (fun x => ⟪x, F.v⟫_ℝ) h
    simpa only [arc_eq, inner_add_left, inner_smul_left, F.uv, F.vv, mul_zero, zero_add, mul_one,
      RCLike.conj_to_real] using this
  have := pi_gt_three
  rw [abs_lt] at ht ht'
  exact Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1

theorem norm_arc (F : Frame) (t : ℝ) : ‖arc F t‖ = 1 := norm_wall F (by simp)

theorem inner_arc_w (F : Frame) (t : ℝ) : ⟪arc F t, F.w⟫_ℝ = 0 := by
  have := inner_wall_w F ((t : ℂ) * Complex.I)
  simpa [arc] using this

/-! ## Squares by inequalities -/

theorem inner_S_w (q : Sq J) (k : Fin 4) (x : Space) : ⟪x, (S q k).w⟫_ℝ =
    (√(1 + sc q k ^ 2))⁻¹ * (⟪x, (E q.1 k).v⟫_ℝ - sc q k * ⟪x, (E q.1 k).u⟫_ℝ) := inner_mkF_w _ _ _

theorem inner_neg_iff (q : Sq J) (k : Fin 4) (x : Space) : ⟪x, (S q k).w⟫_ℝ < 0 ↔
    ⟪x, (E q.1 k).v⟫_ℝ < sc q k * ⟪x, (E q.1 k).u⟫_ℝ := by
  rw [inner_S_w, mul_neg_iff]
  have := rt_pos (sc q k)
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h; exact Or.inl ⟨this, by linarith⟩

theorem inner_nonpos_iff (q : Sq J) (k : Fin 4) (x : Space) : ⟪x, (S q k).w⟫_ℝ ≤ 0 ↔
    ⟪x, (E q.1 k).v⟫_ℝ ≤ sc q k * ⟪x, (E q.1 k).u⟫_ℝ := by
  rw [inner_S_w, mul_nonpos_iff]
  have := rt_pos (sc q k)
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h; exact Or.inl ⟨this.le, by linarith⟩

theorem inner_zero_iff (q : Sq J) (k : Fin 4) (x : Space) : ⟪x, (S q k).w⟫_ℝ = 0 ↔
    ⟪x, (E q.1 k).v⟫_ℝ = sc q k * ⟪x, (E q.1 k).u⟫_ℝ := by
  rw [inner_S_w, mul_eq_zero]
  have := rt_pos (sc q k)
  constructor
  · rintro (h | h) <;> linarith
  · intro h; right; linarith

/-- The open square is the intersection of four half spaces. -/
theorem mem_sqo_iff (q : Sq J) (x : Space) : x ∈ sqo q ↔ ∀ k, ⟪x, (S q k).w⟫_ℝ < 0 := by
  have hε := eps_pos J
  simp only [inner_neg_iff, Fin.forall_fin_succ, sqo, mem_setOf_eq, abs_lt]
  simp [E, sc]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    have : 0 < eps J * ⟪x, (face q.1).u⟫_ℝ := by linarith
    refine ⟨pos_of_mul_pos_right this hε.le, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The closed cone over a square. -/
def Closed (q : Sq J) (x : Space) : Prop := ∀ k, ⟪x, (S q k).w⟫_ℝ ≤ 0

theorem closed_iff (q : Sq J) (x : Space) : Closed q x ↔
    |⟪x, (face q.1).v⟫_ℝ - (centre q).re * ⟪x, (face q.1).u⟫_ℝ| ≤ eps J * ⟪x, (face q.1).u⟫_ℝ ∧
    |⟪x, (face q.1).w⟫_ℝ - (centre q).im * ⟪x, (face q.1).u⟫_ℝ| ≤ eps J * ⟪x, (face q.1).u⟫_ℝ := by
  simp only [Closed, inner_nonpos_iff, Fin.forall_fin_succ, abs_le]
  simp [E, sc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem closed_u_pos {q : Sq J} {x : Space} (hx : ‖x‖ = 1) (h : Closed q x) : 0 < ⟪x, (face q.1).u⟫_ℝ := by
  obtain ⟨h1, h2⟩ := (closed_iff q x).mp h
  have hε := eps_pos J
  have h0 : 0 ≤ ⟪x, (face q.1).u⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) hε
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  rw [← h0] at h1 h2
  simp only [mul_zero, sub_zero, abs_nonpos_iff] at h1 h2
  have := Defect.frame_sq (face q.1) hx
  rw [← h0, h1, h2] at this
  norm_num at this

/-- The closed square on the sphere, by inequalities. -/
theorem mem_cellS_iff (q : Sq J) {x : Space} (hx : ‖x‖ = 1) : x ∈ cellS q ↔ Closed q x := by
  rw [closed_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [← eps_eq] at h1 h2
    have e1 : ⟪gnom q.1 z, (face q.1).u⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ := inner_gnomF_u _ _
    have e2 : ⟪gnom q.1 z, (face q.1).v⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * z.re := inner_gnomF_v _ _
    have e3 : ⟪gnom q.1 z, (face q.1).w⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * z.im := inner_gnomF_w _ _
    have h0 : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [show (√(1 + ‖z‖ ^ 2))⁻¹ * z.re - (centre q).re * (√(1 + ‖z‖ ^ 2))⁻¹ =
        (z.re - (centre q).re) * (√(1 + ‖z‖ ^ 2))⁻¹ by ring, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_right h1 h0.le
    · rw [show (√(1 + ‖z‖ ^ 2))⁻¹ * z.im - (centre q).im * (√(1 + ‖z‖ ^ 2))⁻¹ =
        (z.im - (centre q).im) * (√(1 + ‖z‖ ^ 2))⁻¹ by ring, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_right h2 h0.le
  · intro h
    have h0 := closed_u_pos hx ((closed_iff q x).mpr h)
    refine ⟨_, ⟨?_, ?_⟩, (Defect.eq_gnomF (face q.1) hx h0).symm⟩
    · rw [← eps_eq, div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm ⟪x, (face q.1).u⟫_ℝ]
      exact h.1
    · rw [← eps_eq, div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm ⟪x, (face q.1).u⟫_ℝ]
      exact h.2

theorem isClosed_closed (q : Sq J) : IsClosed {x | Closed q x} := by
  simp only [Closed, setOf_forall]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

theorem isOpen_sqo (q : Sq J) : IsOpen (sqo q) := by
  have : sqo q = ⋂ k, {x | ⟪x, (S q k).w⟫_ℝ < 0} := by
    ext x; rw [mem_sqo_iff]; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

theorem closed_of_sqo {q : Sq J} {x : Space} (h : x ∈ sqo q) : Closed q x :=
  fun k => ((mem_sqo_iff q x).mp h k).le

/-! ## Sides -/

/-- The open side `k` (as a cone). -/
def OpenSide (q : Sq J) (k : Fin 4) (x : Space) : Prop :=
  ⟪x, (S q k).w⟫_ℝ = 0 ∧ ∀ j, j ≠ k → ⟪x, (S q j).w⟫_ℝ < 0

theorem openSide_iff (q : Sq J) (k : Fin 4) (x : Space) : OpenSide q k x ↔
    ⟪x, (E q.1 k).v⟫_ℝ = sc q k * ⟪x, (E q.1 k).u⟫_ℝ ∧
      |⟪x, (E q.1 k).w⟫_ℝ - dc q k * ⟪x, (E q.1 k).u⟫_ℝ| < eps J * ⟪x, (E q.1 k).u⟫_ℝ := by
  have hε := eps_pos J
  simp only [OpenSide, inner_neg_iff, inner_zero_iff, Fin.forall_fin_succ, abs_lt]
  fin_cases k <;> simp [E, sc, dc] <;> intro h0 <;> constructor <;> intro h <;>
    (repeat' apply And.intro) <;> (try rcases h with ⟨h1, h2, h3⟩) <;> (try rcases h with ⟨h1, h2⟩) <;> nlinarith

theorem closedSide_iff (q : Sq J) (k : Fin 4) (x : Space) : (⟪x, (S q k).w⟫_ℝ = 0 ∧ Closed q x) ↔
    ⟪x, (E q.1 k).v⟫_ℝ = sc q k * ⟪x, (E q.1 k).u⟫_ℝ ∧
      |⟪x, (E q.1 k).w⟫_ℝ - dc q k * ⟪x, (E q.1 k).u⟫_ℝ| ≤ eps J * ⟪x, (E q.1 k).u⟫_ℝ := by
  have hε := eps_pos J
  simp only [Closed, inner_nonpos_iff, inner_zero_iff, Fin.forall_fin_succ, abs_le]
  fin_cases k <;> simp [E, sc, dc] <;> intro h0 <;> constructor <;> intro h <;>
    (repeat' apply And.intro) <;> (try rcases h with ⟨h1, h2, h3, h4⟩) <;> (try rcases h with ⟨h1, h2⟩) <;> nlinarith

theorem norm_sPt (q : Sq J) (k : Fin 4) (t : ℝ) : ‖sPt q k t‖ = 1 := by
  rw [sPt_eq_arc]; exact norm_arc _ _

theorem sPt_coord (q : Sq J) (k : Fin 4) (t : ℝ) : 0 < ⟪sPt q k t, (E q.1 k).u⟫_ℝ ∧
    ⟪sPt q k t, (E q.1 k).v⟫_ℝ = sc q k * ⟪sPt q k t, (E q.1 k).u⟫_ℝ ∧
    ⟪sPt q k t, (E q.1 k).w⟫_ℝ - dc q k * ⟪sPt q k t, (E q.1 k).u⟫_ℝ =
      sg k * t * (eps J * ⟪sPt q k t, (E q.1 k).u⟫_ℝ) := by
  rw [sPt_eq, inner_gnomF_u, inner_gnomF_v, inner_gnomF_w]
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), mul_comm _ _, by ring⟩

theorem sPt_open (q : Sq J) (k : Fin 4) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : OpenSide q k (sPt q k t) := by
  obtain ⟨h0, h1, h2⟩ := sPt_coord q k t
  rw [openSide_iff]
  have hp := mul_pos (eps_pos J) h0
  refine ⟨h1, ?_⟩
  rw [h2, abs_mul, abs_mul, abs_sg, one_mul, abs_of_pos hp]
  exact mul_lt_of_lt_one_left hp (abs_lt.mpr ht)

theorem sPt_closed (q : Sq J) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : Closed q (sPt q k t) := by
  obtain ⟨h0, h1, h2⟩ := sPt_coord q k t
  refine ((closedSide_iff q k _).mpr ⟨h1, ?_⟩).2
  have hp := mul_pos (eps_pos J) h0
  rw [h2, abs_mul, abs_mul, abs_sg, one_mul, abs_of_pos hp]
  exact mul_le_of_le_one_left hp.le (abs_le.mpr ht)

theorem exists_param (q : Sq J) (k : Fin 4) {x : Space} (hx : ‖x‖ = 1) (h0 : 0 < ⟪x, (E q.1 k).u⟫_ℝ)
    (h1 : ⟪x, (E q.1 k).v⟫_ℝ = sc q k * ⟪x, (E q.1 k).u⟫_ℝ) :
    ∃ t, x = sPt q k t ∧ |t| * (eps J * ⟪x, (E q.1 k).u⟫_ℝ) =
      |⟪x, (E q.1 k).w⟫_ℝ - dc q k * ⟪x, (E q.1 k).u⟫_ℝ| := by
  have hε := eps_pos J
  have hs := sg_sq k
  set a := ⟪x, (E q.1 k).u⟫_ℝ with ha
  set c := ⟪x, (E q.1 k).w⟫_ℝ with hc
  refine ⟨sg k * ((c / a - dc q k) / eps J), ?_, ?_⟩
  · rw [sPt_eq]
    conv_lhs => rw [Defect.eq_gnomF (E q.1 k) hx h0]
    congr 1
    apply Complex.ext
    · simp only; rw [h1, ← ha, mul_div_cancel_right₀ _ h0.ne']
    · simp only
      rw [show sg k * eps J * (sg k * ((c / a - dc q k) / eps J)) =
        (sg k * sg k) * (eps J * ((c / a - dc q k) / eps J)) by ring, hs, mul_div_cancel₀ _ hε.ne']
      ring
  · rw [abs_mul, abs_sg, one_mul, abs_div, abs_of_pos hε, ← abs_of_pos h0, ← abs_of_pos hε, abs_of_pos hε]
    have hne := h0.ne'
    rw [abs_of_pos h0, show |c / a - dc q k| / eps J * (eps J * a) = |c / a - dc q k| * |a| by
      rw [abs_of_pos h0]; field_simp, ← abs_mul]
    congr 1; field_simp

/-- The open side, parametrised. -/
theorem openSide_param {q : Sq J} {k : Fin 4} {x : Space} (hx : ‖x‖ = 1) (h : OpenSide q k x) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, x = sPt q k t := by
  obtain ⟨h1, h2⟩ := (openSide_iff q k x).mp h
  have hε := eps_pos J
  have hp : 0 < eps J * ⟪x, (E q.1 k).u⟫_ℝ := (abs_nonneg _).trans_lt h2
  have h0 := pos_of_mul_pos_right hp hε.le
  obtain ⟨t, ht, ht'⟩ := exists_param q k hx h0 h1
  refine ⟨t, abs_lt.mp ?_, ht⟩
  rw [← ht'] at h2
  exact lt_of_mul_lt_mul_right (by linarith) hp.le

/-- The closed side, parametrised. -/
theorem closedSide_param {q : Sq J} {k : Fin 4} {x : Space} (hx : ‖x‖ = 1) (h : Closed q x)
    (hk : ⟪x, (S q k).w⟫_ℝ = 0) : ∃ t ∈ Icc (-1 : ℝ) 1, x = sPt q k t := by
  obtain ⟨h1, h2⟩ := (closedSide_iff q k x).mp ⟨hk, h⟩
  have h0 : 0 < ⟪x, (E q.1 k).u⟫_ℝ := closed_u_pos hx h
  have hp : 0 < eps J * ⟪x, (E q.1 k).u⟫_ℝ := mul_pos (eps_pos J) h0
  obtain ⟨t, ht, ht'⟩ := exists_param q k hx h0 h1
  refine ⟨t, abs_le.mp ?_, ht⟩
  rw [← ht'] at h2
  exact le_of_mul_le_mul_right (by linarith) hp

/-! ## The neighbour across a side -/

/-- `p'` is the same side as `p`, seen from the other square. -/
def Nb (p p' : Sq J × Fin 4) : Prop :=
  p'.1 ≠ p.1 ∧ (S p'.1 p'.2).w = -(S p.1 p.2).w ∧
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ t, sPt p'.1 p'.2 t = sPt p.1 p.2 (ς * t)

def adjF : Fin 6 → Fin 4 → Fin 6 :=
  ![![2, 3, 4, 5], ![4, 5, 2, 3], ![4, 5, 0, 1], ![0, 1, 4, 5], ![0, 1, 2, 3], ![2, 3, 0, 1]]

def adjK : Fin 6 → Fin 4 → Fin 4 :=
  ![![2, 0, 0, 2], ![1, 3, 3, 1], ![2, 0, 0, 2], ![1, 3, 3, 1], ![2, 0, 0, 2], ![1, 3, 3, 1]]

/-- The faces around a face: across the edge in the direction `E.v` lies the face with centre `E.v`. -/
theorem adj_spec (f : Fin 6) (k : Fin 4) : (E (adjF f k) (adjK f k)).u = (E f k).v ∧
    (E (adjF f k) (adjK f k)).v = (E f k).u ∧ (E (adjF f k) (adjK f k)).w = -(E f k).w := by
  have key : ∀ f, (face f).u = faceU f ∧ (face f).v = Paper3.SqrtUpper.P1.cross (faceW f) (faceU f) ∧
      (face f).w = faceW f := fun f => ⟨rfl, rfl, rfl⟩
  simp only [E, Frame.ofOrtho_u, Frame.ofOrtho_v, Frame.ofOrtho_w, (key _).1, (key _).2.1, (key _).2.2]
  fin_cases f <;> fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;>
    (apply Paper3.SqrtUpper.P1.ext3 <;> simp [adjF, adjK, faceU, faceW, e0, e1, e2])

/-- The coordinates of the centres. -/
def Grid (J : ℕ) (x : ℝ) : Prop := ∃ j : ℕ, j < 2 ^ J ∧ x = -1 + (2 * (j : ℝ) + 1) * eps J

theorem Grid.neg {x : ℝ} (h : Grid J x) : Grid J (-x) := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨2 ^ J - 1 - j, by omega, ?_⟩
  have h1 : ((2 ^ J - 1 - j : ℕ) : ℝ) = 2 ^ J - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  rw [h1]
  linear_combination (-2 : ℝ) * eps_mul J

theorem grid_re (q : Sq J) : Grid J (centre q).re := ⟨_, q.2.1.isLt, centre_re' q⟩

theorem grid_im (q : Sq J) : Grid J (centre q).im := ⟨_, q.2.2.isLt, centre_im' q⟩

theorem grid_sc (q : Sq J) (k : Fin 4) : Grid J (sc q k - eps J) := by
  fin_cases k <;> simp only [sc] <;> simp
  exacts [grid_re q, (grid_re q).neg, grid_im q, (grid_im q).neg]

theorem grid_dc (q : Sq J) (k : Fin 4) : Grid J (dc q k) := by
  fin_cases k <;> simp only [dc] <;> simp
  exacts [grid_im q, (grid_im q).neg, (grid_re q).neg, grid_re q]

theorem exists_centre (f : Fin 6) {a b : ℝ} (ha : Grid J a) (hb : Grid J b) :
    ∃ q : Sq J, q.1 = f ∧ (centre q).re = a ∧ (centre q).im = b := by
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨l, hl, rfl⟩ := hb
  exact ⟨(f, ⟨j, hj⟩, ⟨l, hl⟩), rfl, centre_re' _, centre_im' _⟩

theorem exists_sq (f : Fin 6) (k : Fin 4) {a b : ℝ} (ha : Grid J a) (hb : Grid J b) :
    ∃ q : Sq J, q.1 = f ∧ sc q k = a + eps J ∧ dc q k = b := by
  fin_cases k
  · obtain ⟨q, h, h1, h2⟩ := exists_centre f ha hb
    exact ⟨q, h, by simp [sc, h1], by simp [dc, h2]⟩
  · obtain ⟨q, h, h1, h2⟩ := exists_centre f ha.neg hb.neg
    exact ⟨q, h, by simp [sc, h1], by simp [dc, h2]⟩
  · obtain ⟨q, h, h1, h2⟩ := exists_centre f hb.neg ha
    exact ⟨q, h, by simp [sc, h2], by simp [dc, h1]⟩
  · obtain ⟨q, h, h1, h2⟩ := exists_centre f hb ha.neg
    exact ⟨q, h, by simp [sc, h2], by simp [dc, h1]⟩

theorem nb_of {q q' : Sq J} {k k' : Fin 4} (hne : q' ≠ q) (hw : (S q' k').w = -(S q k).w) (hd : dc q' k' = -dc q k)
    (hg : ∀ y, gnomF (E q'.1 k') ⟨sc q' k', -y⟩ = gnomF (E q.1 k) ⟨sc q k, y⟩) : Nb (q, k) (q', k') := by
  refine ⟨hne, hw, -(sg k * sg k'), ?_, fun t => ?_⟩
  · fin_cases k <;> fin_cases k' <;> simp [sg]
  · simp only
    rw [sPt_eq, sPt_eq, ← hg, hd]
    congr 2
    linear_combination (-(sg k' * eps J * t)) * sg_sq k

/-- **Every side has a neighbour**, also on the edges of the cube. -/
theorem exists_nb (p : Sq J × Fin 4) : ∃ p', Nb p p' := by
  obtain ⟨q, k⟩ := p
  have hε := eps_pos J
  obtain ⟨j, hj, hs⟩ := grid_sc q k
  by_cases h1 : j + 1 < 2 ^ J
  · -- the neighbour lies on the same face
    obtain ⟨kk, hv, hw, hop⟩ : ∃ kk : Fin 4, (E q.1 kk).v = -(E q.1 k).v ∧ (E q.1 kk).w = -(E q.1 k).w ∧
        sc q kk = -sc q k + 2 * eps J := by
      refine ⟨![1, 0, 3, 2] k, ?_⟩
      fin_cases k <;> simp [E, sc] <;> ring
    have hG : Grid J (-(sc q k + eps J)) := by
      apply Grid.neg
      refine ⟨j + 1, h1, ?_⟩
      push_cast; linear_combination hs
    obtain ⟨q', hf, h2, h3⟩ := exists_sq q.1 kk hG (grid_dc q k).neg
    have h2' : sc q' kk = -sc q k := by rw [h2]; ring
    refine ⟨(q', kk), nb_of ?_ ?_ h3 ?_⟩
    · intro h
      rw [h, hop] at h2'
      linarith
    · rw [S, S, mkF_w, mkF_w, h2', hf, hv, hw, E_u, E_u, neg_sq]; module
    · intro y
      rw [gnomF, gnomF, normSq_eq, normSq_eq, h2', hf, hv, hw, E_u, E_u]
      simp only [neg_sq]
      module
  · -- across an edge of the cube
    have hj1 : ((j : ℝ) + 1) = 2 ^ J := by exact_mod_cast (by omega : j + 1 = 2 ^ J)
    have h1' : sc q k = 1 := by linear_combination hs + 2 * eps_mul J + 2 * eps J * hj1
    obtain ⟨a1, a2, a3⟩ := adj_spec q.1 k
    obtain ⟨q', hf, h2, h3⟩ := exists_sq (adjF q.1 k) (adjK q.1 k) (grid_sc q k) (grid_dc q k).neg
    have h2' : sc q' (adjK q.1 k) = 1 := by rw [h2, h1']; ring
    refine ⟨(q', adjK q.1 k), nb_of ?_ ?_ h3 ?_⟩
    · intro h
      rw [h] at hf
      rw [← hf, E_u, ← E_u q.1 k] at a1
      have := (E q.1 k).uv
      rw [← a1, (E q.1 k).uu] at this
      norm_num at this
    · rw [S, S, mkF_w, mkF_w, h2', h1', hf, a1, a2, a3]; module
    · intro y
      rw [gnomF, gnomF, normSq_eq, normSq_eq, h2', h1', hf, a1, a2, a3]
      simp only [neg_sq]
      module

/-- The other side of `p`. -/
def nb (p : Sq J × Fin 4) : Sq J × Fin 4 := (exists_nb p).choose

theorem nb_spec (p : Sq J × Fin 4) : Nb p (nb p) := (exists_nb p).choose_spec

theorem nb_openSide {p : Sq J × Fin 4} {x : Space} (hx : ‖x‖ = 1) (h : OpenSide p.1 p.2 x) :
    OpenSide (nb p).1 (nb p).2 x := by
  obtain ⟨t, ht, rfl⟩ := openSide_param hx h
  obtain ⟨-, -, ς, hς, hs⟩ := nb_spec p
  have : sPt p.1 p.2 t = sPt (nb p).1 (nb p).2 (ς * t) := by
    rw [hs]; congr 1; rcases hς with rfl | rfl <;> ring
  rw [this]
  refine sPt_open _ _ ?_
  rcases hς with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]

theorem nb_sPt (p : Sq J × Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ t' ∈ Icc (-1 : ℝ) 1, sPt p.1 p.2 t = sPt (nb p).1 (nb p).2 t' := by
  obtain ⟨-, -, ς, hς, hs⟩ := nb_spec p
  refine ⟨ς * t, ?_, ?_⟩
  · rcases hς with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  · rw [hs]; congr 1; rcases hς with rfl | rfl <;> ring

/-! ## Uniqueness -/

/-- Going inward from an open side one enters the square. -/
theorem inward {q : Sq J} {k : Fin 4} {x d : Space} (h : OpenSide q k x) (hd : ⟪d, (S q k).w⟫_ℝ < 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • d ∈ sqo q := by
  simp only [mem_sqo_iff]
  rw [eventually_all]
  intro j
  by_cases hj : j = k
  · subst hj
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [inner_add_left, h.1, inner_smul_left, zero_add]
    exact mul_neg_of_pos_of_neg he hd
  · have hc : Tendsto (fun e : ℝ => ⟪x + e • d, (S q j).w⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪x + (0 : ℝ) • d, (S q j).w⟫_ℝ) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact hc.eventually_lt_const (by simpa using h.2 j hj)

theorem inner_self_w (q : Sq J) (k : Fin 4) : ⟪(S q k).w, (S q k).w⟫_ℝ = 1 := (S q k).ww

/-- An open square does not meet an open side. -/
theorem sqo_openSide {q q' : Sq J} {k : Fin 4} {x : Space} (h : x ∈ sqo q') (h' : OpenSide q k x) : False := by
  have e1 := inward h' (d := -(S q k).w) (by rw [inner_neg_left, inner_self_w]; norm_num)
  have hc : Tendsto (fun e : ℝ => x + e • (-(S q k).w)) (𝓝[>] 0) (𝓝 (x + (0 : ℝ) • (-(S q k).w))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have e2 := hc.eventually_mem ((isOpen_sqo q').mem_nhds (by simpa using h))
  obtain ⟨e, h1, h2⟩ := (e1.and e2).exists
  have := sqo_unique h1 h2
  subst this
  have := (mem_sqo_iff q x).mp h k
  rw [h'.1] at this
  exact lt_irrefl _ this

theorem openSide_same {q : Sq J} {k k' : Fin 4} {x : Space} (h : OpenSide q k x) (h' : OpenSide q k' x) : k = k' := by
  by_contra hne
  have := h'.2 k hne
  rw [h.1] at this
  exact lt_irrefl _ this

theorem openSide_aux {p p' : Sq J × Fin 4} {x : Space} (h : OpenSide p.1 p.2 x) (h' : OpenSide p'.1 p'.2 x)
    (hc : 0 ≤ ⟪(S p.1 p.2).w, (S p'.1 p'.2).w⟫_ℝ) : p = p' := by
  have e1 := inward h (d := -((S p.1 p.2).w + (S p'.1 p'.2).w))
    (by rw [inner_neg_left, inner_add_left, inner_self_w, real_inner_comm]; linarith)
  have e2 := inward h' (d := -((S p.1 p.2).w + (S p'.1 p'.2).w))
    (by rw [inner_neg_left, inner_add_left, inner_self_w]; linarith)
  obtain ⟨e, h1, h2⟩ := (e1.and e2).exists
  have hq := sqo_unique h1 h2
  obtain ⟨q, k⟩ := p
  obtain ⟨q', k'⟩ := p'
  simp only at hq h h'
  subst hq
  rw [openSide_same h h']

/-- Two open sides with a common point are equal or neighbours. -/
theorem openSide_unique {p p' : Sq J × Fin 4} {x : Space} (hx : ‖x‖ = 1) (h : OpenSide p.1 p.2 x)
    (h' : OpenSide p'.1 p'.2 x) : p' = p ∨ p' = nb p := by
  rcases le_total 0 ⟪(S p.1 p.2).w, (S p'.1 p'.2).w⟫_ℝ with hc | hc
  · exact Or.inl (openSide_aux h h' hc).symm
  · refine Or.inr (openSide_aux (nb_openSide hx h) h' ?_).symm
    rw [(nb_spec p).2.1, inner_neg_left]; linarith

theorem nb_nb (p : Sq J × Fin 4) : nb (nb p) = p := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have h1 := sPt_open p.1 p.2 h0
  have hx := norm_sPt p.1 p.2 0
  have h2 := nb_openSide hx h1
  have h3 := nb_openSide hx h2
  rcases openSide_unique hx h1 h3 with h | h
  · exact h
  · exact absurd (congrArg Prod.fst h) (nb_spec (nb p)).1

/-! ## The closed squares cover the sphere -/

theorem exists_grid {a : ℝ} (ha : |a| ≤ 1) : ∃ x, Grid J x ∧ |a - x| ≤ eps J := by
  have hε := eps_pos J
  have hm := eps_mul J
  rw [abs_le] at ha
  have hN : (1 : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.one_le_two_pow
  set y := (a + 1) / (2 * eps J) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hya : a = -1 + 2 * eps J * y := by rw [hy]; field_simp; ring
  rcases Nat.lt_or_ge ⌊y⌋₊ (2 ^ J) with h | h
  · refine ⟨_, ⟨⌊y⌋₊, h, rfl⟩, ?_⟩
    have h1 := Nat.floor_le hy0
    have h2 := Nat.lt_floor_add_one y
    rw [hya, abs_le]
    constructor <;> nlinarith
  · refine ⟨_, ⟨2 ^ J - 1, by have : 0 < 2 ^ J := by positivity
                              omega, rfl⟩, ?_⟩
    have h1 : (2 : ℝ) ^ J ≤ y := by
      have := (Nat.le_floor_iff hy0).mp h; exact_mod_cast this
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    have h3 : a = 1 := le_antisymm ha.2 (by rw [hya]; nlinarith)
    rw [h3, abs_le]
    constructor <;> nlinarith

theorem exists_closed {x : Space} (hx : ‖x‖ = 1) : ∃ q : Sq J, Closed q x := by
  obtain ⟨f, h1, h2⟩ := Defect.exists_face x
  have h0 : 0 < ⟪x, (face f).u⟫_ℝ := by
    rcases ((abs_nonneg _).trans h1).lt_or_eq with h | h
    · exact h
    rw [← h, abs_nonpos_iff] at h1 h2
    have := Defect.frame_sq (face f) hx
    rw [← h, h1, h2] at this
    norm_num at this
  have key : ∀ b, |b| ≤ ⟪x, (face f).u⟫_ℝ → |b / ⟪x, (face f).u⟫_ℝ| ≤ 1 := by
    intro b hb; rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hb
  obtain ⟨a, ha, ha'⟩ := exists_grid (J := J) (key _ h1)
  obtain ⟨b, hb, hb'⟩ := exists_grid (J := J) (key _ h2)
  obtain ⟨q, rfl, e1, e2⟩ := exists_centre f ha hb
  refine ⟨q, (closed_iff q x).mpr ?_⟩
  rw [e1, e2]
  have key2 : ∀ b c, |b / ⟪x, (face q.1).u⟫_ℝ - c| ≤ eps J →
      |b - c * ⟪x, (face q.1).u⟫_ℝ| ≤ eps J * ⟪x, (face q.1).u⟫_ℝ := by
    intro b c h
    rw [show b - c * ⟪x, (face q.1).u⟫_ℝ = (b / ⟪x, (face q.1).u⟫_ℝ - c) * ⟪x, (face q.1).u⟫_ℝ by
      field_simp, abs_mul, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_right h h0.le
  exact ⟨key2 _ _ ha', key2 _ _ hb'⟩

/-- A point of a closed square is in the open square or on a side. -/
theorem closed_cases {q : Sq J} {x : Space} (h : Closed q x) : x ∈ sqo q ∨ ∃ k, ⟪x, (S q k).w⟫_ℝ = 0 := by
  by_cases h' : ∃ k, ⟪x, (S q k).w⟫_ℝ = 0
  · exact Or.inr h'
  · push Not at h'
    exact Or.inl ((mem_sqo_iff q x).mpr fun k => lt_of_le_of_ne (h k) (h' k))

/-- The centre is in the open half space of every point of the square: `⟨x, u_q⟩ > 0`. -/
theorem inner_centre_pos {q : Sq J} {x : Space} (hx : ‖x‖ = 1) (h : Closed q x) : 0 < ⟪x, (frameQ q).u⟫_ℝ := by
  obtain ⟨h1, h2⟩ := (closed_iff q x).mp h
  have h0 := closed_u_pos hx h
  have hu : (frameQ q).u = gnom q.1 (centre q) := frameOf_u 1 J q
  rw [hu, gnom, gnomF, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
  have hs : 0 < (√(1 + ‖centre q‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have key : ∀ a c : ℝ, |a - c * ⟪x, (face q.1).u⟫_ℝ| ≤ eps J * ⟪x, (face q.1).u⟫_ℝ → |c| ≤ 1 - eps J →
      -(⟪x, (face q.1).u⟫_ℝ / 4) ≤ c * a := by
    intro a c h hc
    set U := ⟪x, (face q.1).u⟫_ℝ
    have hε := eps_pos J
    have e : c * a = c ^ 2 * U + c * (a - c * U) := by ring
    have h3 : |c * (a - c * U)| ≤ |c| * (eps J * U) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have h4 := neg_abs_le (c * (a - c * U))
    have h5 : |c| * (eps J * U) ≤ |c| * ((1 - |c|) * U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h0.le) (abs_nonneg _)
    rw [e, ← sq_abs c]
    nlinarith [mul_nonneg (sq_nonneg (|c| - 1 / 4)) h0.le]
  have k1 := key _ _ h1 (by simpa [dc] using dc_abs q 3)
  have k2 := key _ _ h2 (by simpa [dc] using dc_abs q 0)
  have : 0 < (√(1 + ‖centre q‖ ^ 2))⁻¹ * (⟪x, (face q.1).u⟫_ℝ + (centre q).re * ⟪x, (face q.1).v⟫_ℝ +
      (centre q).im * ⟪x, (face q.1).w⟫_ℝ) := mul_pos hs (by linarith)
  linarith

end Paper3.SqrtLimit.U.Skel
