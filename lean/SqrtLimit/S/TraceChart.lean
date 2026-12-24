import SqrtLimit.S.TraceFlat
import SqrtLimit.S.Turn
import SqrtLimit.S.Light
import SqrtLimit.S.Grid

/-!
# Node S, sub-node (T), part 2: the mollified field in the coordinates of a square

`U` is the field of `BVStatement` in the chart of `F' = rot R (frameQ q')`, `P` a square that meets `q'`. The function
`pull R q' P U z = U (coo F' (act R (gnom P.1 z)))` on `sqBox P` is `C¹` (`pull_contDiffAt`) and close to `dir6 X F'` in `L¹`
(`pull_dir6`); its gradient is bounded in `L¹` by the energy, on the whole square (`pull_grad_all`) and on the collar
(`pull_grad_coll`). The chart is `21/10`-Lipschitz near its centre (`coo_lip2`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.S.Tr

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A
open Poin (sq mem_sq sqBox_eq)

variable {N J : ℕ} {X : Configuration N}

/-! ## The chart near its centre -/

theorem coo_eq (F : Frame) (x : Space) : coo F x = Hol.zE F ((⟪x, F.u⟫_ℝ)⁻¹ • x) := by
  apply Complex.ext <;> simp [coo, Hol.zE, inner_smul_left, div_eq_inv_mul]

theorem coo_lip2 {F : Frame} {x y : Space} (hy : ‖y‖ = 1) (h1 : 49 / 50 ≤ ⟪x, F.u⟫_ℝ) (h2 : 49 / 50 ≤ ⟪y, F.u⟫_ℝ) :
    ‖coo F x - coo F y‖ ≤ 21 / 10 * ‖x - y‖ := by
  set a := ⟪x, F.u⟫_ℝ with ha
  set b := ⟪y, F.u⟫_ℝ with hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e : coo F x - coo F y = Hol.zE F (a⁻¹ • x - b⁻¹ • y) := by
    rw [coo_eq, coo_eq, sub_eq_add_neg (a⁻¹ • x), ← neg_smul, Hol.zE_add, Hol.zE_smul, Hol.zE_smul, Hol.zE_smul]
    push_cast; ring
  have hab : |a - b| ≤ ‖x - y‖ := by
    rw [ha, hb, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [U.CubeMis.norm_u, mul_one]
  have ia : a⁻¹ ≤ 50 / 49 := by rw [inv_le_comm₀ ha0 (by norm_num)]; norm_num; linarith
  have ib : b⁻¹ ≤ 50 / 49 := by rw [inv_le_comm₀ hb0 (by norm_num)]; norm_num; linarith
  have e2 : a⁻¹ • x - b⁻¹ • y = a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by module
  have e3 : a⁻¹ - b⁻¹ = -((a - b) * (a⁻¹ * b⁻¹)) := by field_simp; ring
  rw [e]
  refine (Hol.norm_zE_le _ _).trans ?_
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hy, mul_one, e3, norm_neg, norm_mul, Real.norm_eq_abs (a - b),
    Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹ * b⁻¹)]
  calc _ ≤ 50 / 49 * ‖x - y‖ + ‖x - y‖ * (50 / 49 * (50 / 49)) := by gcongr
    _ ≤ _ := by nlinarith [norm_nonneg (x - y)]

theorem inner_u_of_dist {F : Frame} {x : Space} {r : ℝ} (hx : ‖x‖ = 1) (h : ‖x - F.u‖ ≤ r) (hr : r ≤ 1 / 6) :
    49 / 50 < ⟪x, F.u⟫_ℝ := by
  have e : ‖x - F.u‖ ^ 2 = 2 - 2 * ⟪x, F.u⟫_ℝ := by
    rw [norm_sub_sq_real, hx, U.CubeMis.norm_u]; ring
  have := pow_le_pow_left₀ (norm_nonneg _) (h.trans hr) 2
  linarith

theorem coo_u (F : Frame) : coo F F.u = 0 := by
  apply Complex.ext <;> simp [coo, F.uv, F.uw]

/-! ## Distances in squares -/

theorem quarter (J : ℕ) : ((1 : ℝ) / 4) ^ J = ((1 / 2) ^ J) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem dist_u {P : Sq J} {x : Space} (hx : x ∈ cellS P) : ‖x - (frameQ P).u‖ ≤ 283 / 200 * (1 / 2) ^ J := by
  have h1 := U.CubeMis.dist_centre_sq hx
  rw [quarter, norm_sub_rev] at h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ J)]

/-- `q'` and `P` have a common point: the points of `P` are near the centre of `q'`. -/
theorem dist_u' {q' P : Sq J} (h : (cellS P ∩ cellS q').Nonempty) {x : Space} (hx : x ∈ cellS P) :
    ‖x - (frameQ q').u‖ ≤ 849 / 200 * (1 / 2) ^ J := by
  obtain ⟨y, h1, h2⟩ := h
  have a1 := dist_u hx
  have a2 := dist_u h1
  have a3 := dist_u h2
  rw [norm_sub_rev] at a2
  have e : x - (frameQ q').u = (x - (frameQ P).u) + ((frameQ P).u - y) + (y - (frameQ q').u) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith

theorem act_u (R F : Frame) : (rot R F).u = act R F.u := rfl

theorem dist_act (R F : Frame) (x : Space) : ‖act R x - (rot R F).u‖ = ‖x - F.u‖ := by
  rw [act_u, ← act_sub, norm_act]

theorem gnom_mem {P : Sq J} {z : ℂ} (hz : z ∈ sqBox P) : gnom P.1 z ∈ cellS P := ⟨z, hz, rfl⟩

theorem norm_cell {P : Sq J} {x : Space} (hx : x ∈ cellS P) : ‖x‖ = 1 := by
  obtain ⟨z, -, rfl⟩ := hx; exact norm_gnomF _ _

theorem centre_mem (P : Sq J) : centre P ∈ sqBox P := by
  constructor <;> simp

theorem frameQ_u (P : Sq J) : (frameQ P).u = gnom P.1 (centre P) := frameOf_u 1 J P

/-! ## The map between the charts -/

/-- From the face coordinates of `P` to the chart of `rot R (frameQ q')`. -/
def Tm (R : Frame) (q' P : Sq J) (z : ℂ) : ℂ := coo (rot R (frameQ q')) (act R (gnom P.1 z))

/-- The field `U` in the face coordinates of `P`. -/
def pull (R : Frame) (q' P : Sq J) (U : ℂ → ℂ) (z : ℂ) : ℂ := U (Tm R q' P z)

variable {R : Frame} {q' P : Sq J}

theorem act_gnom (R : Frame) (f : Fin 6) (z : ℂ) : act R (gnom f z) = gnomF (rot R (face f)) z := act_gnomF _ _ _

theorem Tm_inner (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) :
    49 / 50 < ⟪act R (gnom P.1 z), (rot R (frameQ q')).u⟫_ℝ := by
  refine inner_u_of_dist (r := 849 / 200 * (1 / 2) ^ J) ?_ ?_ (by linarith)
  · rw [norm_act]; exact norm_cell (gnom_mem hz)
  · rw [dist_act]; exact dist_u' hc (gnom_mem hz)

theorem gnomF_Tm (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) :
    gnomF (rot R (frameQ q')) (Tm R q' P z) = act R (gnom P.1 z) :=
  gnomF_coo (by rw [norm_act]; exact norm_cell (gnom_mem hz)) (by linarith [Tm_inner (R := R) hh hc hz])

theorem Tm_lip {z z' : ℂ} (h1 : 49 / 50 ≤ ⟪act R (gnom P.1 z), (rot R (frameQ q')).u⟫_ℝ)
    (h2 : 49 / 50 ≤ ⟪act R (gnom P.1 z'), (rot R (frameQ q')).u⟫_ℝ) :
    ‖Tm R q' P z - Tm R q' P z'‖ ≤ 21 / 10 * ‖gnom P.1 z - gnom P.1 z'‖ := by
  have := coo_lip2 (by rw [norm_act]; exact norm_gnomF _ _) h1 h2
  rwa [← act_sub, norm_act] at this

theorem norm_Tm (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) :
    ‖Tm R q' P z‖ ≤ 21 / 10 * ‖gnom P.1 z - (frameQ q').u‖ := by
  have := coo_lip2 (F := rot R (frameQ q')) (x := act R (gnom P.1 z)) (y := (rot R (frameQ q')).u) (U.CubeMis.norm_u _)
    (Tm_inner hh hc hz).le (by rw [(rot R (frameQ q')).uu]; norm_num)
  rwa [coo_u, sub_zero, dist_act] at this

theorem Tm_expand (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) (hc : (cellS P ∩ cellS q').Nonempty) {z z' : ℂ} (hz : z ∈ sqBox P)
    (hz' : z' ∈ sqBox P) : ‖z - z'‖ ≤ 16 * ‖Tm R q' P z - Tm R q' P z'‖ := by
  refine (quot_lip (F := rot R (face P.1)) (sqBox_norm hz) (sqBox_norm hz')).trans ?_
  have h3 := Paper3.SqrtUpper.A3.Defect.gnomF_lip (rot R (frameQ q')) (Tm R q' P z) (Tm R q' P z')
  rw [gnomF_Tm hh hc hz, gnomF_Tm hh hc hz', act_gnom, act_gnom] at h3
  gcongr

theorem continuous_act (R : Frame) : Continuous (act R) := by unfold act; fun_prop

theorem measurable_Tm : Measurable (Tm R q' P) :=
  (measurable_coo _).comp ((continuous_act R).comp (continuous_gnom P.1)).measurable

theorem contDiff_gnomF (F : Frame) : ContDiff ℝ 1 (gnomF F) := by
  have h : ContDiff ℝ 1 fun p : ℂ => (√(1 + ‖p‖ ^ 2))⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) fun p => by positivity) fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne'
  have hr : ContDiff ℝ 1 fun p : ℂ => p.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 fun p : ℂ => p.im := Complex.imCLM.contDiff
  unfold gnomF
  exact ((h.smul contDiff_const).add ((h.mul hr).smul contDiff_const)).add ((h.mul hi).smul contDiff_const)

theorem Tm_contDiffAt {z : ℂ} (h : ⟪act R (gnom P.1 z), (rot R (frameQ q')).u⟫_ℝ ≠ 0) : ContDiffAt ℝ 1 (Tm R q' P) z := by
  have hg : ∀ v : Space, ContDiffAt ℝ 1 (fun z => ⟪act R (gnom P.1 z), v⟫_ℝ) z := fun v => by
    simp only [act_gnom]
    exact ((contDiff_gnomF _).inner ℝ contDiff_const).contDiffAt
  have h1 := (hg (rot R (frameQ q')).v).div (hg (rot R (frameQ q')).u) h
  have h2 := (hg (rot R (frameQ q')).w).div (hg (rot R (frameQ q')).u) h
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt (n := 1)).comp z (h1.prodMk h2)

theorem Tm_fderiv {z : ℂ} (h : 49 / 50 < ⟪act R (gnom P.1 z), (rot R (frameQ q')).u⟫_ℝ) :
    ‖fderiv ℝ (Tm R q' P) z‖ ≤ 21 / 10 := by
  have hc : Continuous fun z => ⟪act R (gnom P.1 z), (rot R (frameQ q')).u⟫_ℝ :=
    ((continuous_act R).comp (continuous_gnom P.1)).inner continuous_const
  have hs := (isOpen_lt continuous_const hc).mem_nhds h
  refine norm_fderiv_le_of_lipschitzOn (C := (⟨21 / 10, by norm_num⟩ : ℝ≥0)) ℝ hs (LipschitzOnWith.of_dist_le_mul ?_)
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  refine (Tm_lip (le_of_lt hx) (le_of_lt hy)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Paper3.SqrtUpper.A3.Defect.gnomF_lip _ _ _

theorem pull_contDiffAt {U : ℂ → ℂ} (hU : ContDiff ℝ 1 U) (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30)
    (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) : ContDiffAt ℝ 1 (pull R q' P U) z :=
  hU.contDiffAt.comp z (Tm_contDiffAt (by linarith [Tm_inner (R := R) hh hc hz]))

theorem pull_fderiv {U : ℂ → ℂ} (hU : ContDiff ℝ 1 U) (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30)
    (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) :
    ‖fderiv ℝ (pull R q' P U) z‖ ≤ 21 / 10 * ‖fderiv ℝ U (Tm R q' P z)‖ := by
  have hi := Tm_inner (R := R) hh hc hz
  have h1 : DifferentiableAt ℝ (Tm R q' P) z := (Tm_contDiffAt (by linarith)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ U (Tm R q' P z) := (hU.differentiable (by norm_num)) _
  have e : fderiv ℝ (pull R q' P U) z = (fderiv ℝ U (Tm R q' P z)).comp (fderiv ℝ (Tm R q' P) z) := fderiv_comp z h2 h1
  rw [e, mul_comm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr; exact Tm_fderiv hi

/-! ## The bounds -/

/-- What `BVStatement` says about `U`. -/
structure BVd (X : Configuration N) (F : Frame) (U : ℂ → ℂ) (C δ : ℝ) : Prop where
  C1 : 1 ≤ C
  δ0 : 0 < δ
  smooth : ContDiff ℝ 1 U
  bound : ∀ z, ‖U z‖ ≤ C
  close : ∀ (z : ℂ) (a : ℝ), rhoN N ^ (17 / 40 : ℝ) ≤ a → ‖z‖ + a ≤ 10 * rhoN N ^ (2 / 5 : ℝ) →
    ∫ w in ball z a, ‖U w - dir6 X F (gnomF F w)‖ ≤ δ * a * (enB X (gnomF F z) (20 * a) + a ^ 2)
  grad : ∀ (z : ℂ) (a : ℝ), rhoN N ^ (17 / 40 : ℝ) ≤ a → ‖z‖ + a ≤ 10 * rhoN N ^ (2 / 5 : ℝ) →
    ∫ w in ball z a, ‖fderiv ℝ U w‖ ≤ C * (enB X (gnomF F z) (4 * a) + δ * a ^ 2)

theorem rhoN_nonneg (N : ℕ) : 0 ≤ rhoN N := by rw [Paper3.SqrtUpper.rhoN]; exact Real.sqrt_nonneg _

theorem enB_nonneg (y : Space) (r : ℝ) : 0 ≤ enB X y r := mul_nonneg (rhoN_nonneg N) measureReal_nonneg

variable {U : ℂ → ℂ} {C δ : ℝ}

theorem measurable_pull (hU : Continuous U) : Measurable (pull R q' P U) := hU.measurable.comp measurable_Tm

/-- The gradient on a part of the square that is mapped into a ball. -/
theorem pull_grad (hB : BVd X (rot R (frameQ q')) U C δ) (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30)
    (hc : (cellS P ∩ cellS q').Nonempty) {S : Set ℂ} (hS : MeasurableSet S) (hSP : S ⊆ sqBox P) {w : ℂ} (hw : w ∈ sqBox P)
    {a : ℝ} (ha : rhoN N ^ (17 / 40 : ℝ) ≤ a) (ha' : ‖Tm R q' P w‖ + a ≤ 10 * rhoN N ^ (2 / 5 : ℝ))
    (hm : ∀ z ∈ S, Tm R q' P z ∈ ball (Tm R q' P w) a) :
    ∫ z in S, ‖fderiv ℝ (pull R q' P U) z‖ ≤ 600 * C * (enB X (act R (gnom P.1 w)) (4 * a) + δ * a ^ 2) := by
  have hcont : Continuous fun z => ‖fderiv ℝ U z‖ := (hB.smooth.continuous_fderiv (by norm_num)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (Tm R q' P w) a).exists_bound_of_continuousOn hcont.continuousOn
  have h1 := integral_comp_le' (S := S) (S' := ball (Tm R q' P w) a) (K := 16) hS measurableSet_ball measure_ball_lt_top.ne
    (measurable_Tm (R := R) (q' := q') (P := P)) (fun z hz z' hz' => by
      simpa using Tm_expand (R := R) hh hc (hSP hz) (hSP hz')) hm hcont.measurable (fun _ => norm_nonneg _)
    (le_max_right M 0) (fun z hz => by
      have := hM z (ball_subset_closedBall hz)
      rw [norm_norm] at this; exact this.trans (le_max_left _ _))
  obtain ⟨i1, h1⟩ := h1
  have h2 := hB.grad _ a ha ha'
  rw [gnomF_Tm hh hc hw] at h2
  have hC := hB.C1
  have hE : 0 ≤ enB X (act R (gnom P.1 w)) (4 * a) + δ * a ^ 2 :=
    add_nonneg (enB_nonneg _ _) (mul_nonneg hB.δ0.le (sq_nonneg _))
  have h3 : ∫ z in S, ‖fderiv ℝ (pull R q' P U) z‖ ≤ ∫ z in S, 21 / 10 * ‖fderiv ℝ U (Tm R q' P z)‖ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i1.const_mul _) ?_
    filter_upwards [ae_restrict_mem hS] with z hz
    exact pull_fderiv hB.smooth hh hc (hSP hz)
  rw [integral_const_mul] at h3
  norm_num at h1
  have hCE : 0 ≤ C * (enB X (act R (gnom P.1 w)) (4 * a) + δ * a ^ 2) := by positivity
  linarith

theorem enB_mono (hX : IsFiniteMeasure (Excess.excessMeasure X)) (y : Space) {r r' : ℝ} (h : r ≤ r') :
    enB X y r ≤ enB X y r' :=
  mul_le_mul_of_nonneg_left (measureReal_mono fun _ hx => le_trans (show _ ≤ r from hx) h) (rhoN_nonneg N)

theorem Tm_mem_ball (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) (hc : (cellS P ∩ cellS q').Nonempty) {z : ℂ} (hz : z ∈ sqBox P) :
    Tm R q' P z ∈ ball (Tm R q' P (centre P)) (3 * (1 / 2) ^ J) := by
  rw [mem_ball, dist_eq_norm]
  refine (Tm_lip (Tm_inner hh hc hz).le (Tm_inner hh hc (centre_mem P)).le).trans_lt ?_
  have h1 := dist_u (gnom_mem hz)
  rw [frameQ_u] at h1
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  linarith

/-- The hypotheses on the scale: `h = 2^{−J}`. -/
structure Scale (N J : ℕ) : Prop where
  small : (1 / 2 : ℝ) ^ J ≤ 1 / 30
  up : (1 / 2 : ℝ) ^ J ≤ rhoN N ^ (2 / 5 : ℝ)
  low : rhoN N ^ (17 / 40 : ℝ) ≤ (1 / 2) ^ J

theorem ball_ok (hs : Scale N J) (hc : (cellS P ∩ cellS q').Nonempty) :
    rhoN N ^ (17 / 40 : ℝ) ≤ 3 * (1 / 2) ^ J ∧
      ‖Tm R q' P (centre P)‖ + 3 * (1 / 2) ^ J ≤ 10 * rhoN N ^ (2 / 5 : ℝ) := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  refine ⟨by linarith [hs.low], ?_⟩
  have h1 := norm_Tm (R := R) hs.small hc (centre_mem P)
  obtain ⟨y, hy, hy'⟩ := hc
  have a2 := dist_u hy
  have a3 := dist_u hy'
  rw [norm_sub_rev] at a2
  have e : gnom P.1 (centre P) - (frameQ q').u = ((frameQ P).u - y) + (y - (frameQ q').u) := by rw [← frameQ_u]; abel
  rw [e] at h1
  have := norm_add_le ((frameQ P).u - y) (y - (frameQ q').u)
  linarith [hs.up]

/-- **The gradient on the whole square.** -/
theorem pull_grad_all (hX : IsFiniteMeasure (Excess.excessMeasure X)) (hB : BVd X (rot R (frameQ q')) U C δ) (hs : Scale N J)
    (hc : (cellS P ∩ cellS q').Nonempty) :
    ∫ z in sqBox P, ‖fderiv ℝ (pull R q' P U) z‖ ≤ 600 * C * (enQ X R P + 9 * δ * ((1 / 2) ^ J) ^ 2) := by
  obtain ⟨b1, b2⟩ := ball_ok (R := R) hs hc
  refine (pull_grad hB hs.small hc (measurableSet_sqBox P) subset_rfl (centre_mem P) b1 b2
    fun z hz => Tm_mem_ball hs.small hc hz).trans ?_
  have hC := hB.C1
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have h1 : enB X (act R (gnom P.1 (centre P))) (4 * (3 * (1 / 2) ^ J)) ≤ enQ X R P := by
    rw [enQ, frameQ_u]; exact enB_mono hX _ (by linarith)
  calc _ ≤ 600 * C * (enQ X R P + δ * (3 * (1 / 2) ^ J) ^ 2) := by gcongr
    _ = _ := by ring

/-- **The direction field.** -/
theorem pull_dir6 (hX : IsFiniteMeasure (Excess.excessMeasure X)) (hB : BVd X (rot R (frameQ q')) U C δ) (hs : Scale N J)
    (hc : (cellS P ∩ cellS q').Nonempty) :
    ∫ z in sqBox P, ‖pull R q' P U z - dir6 X (rot R (frameQ q')) (act R (gnom P.1 z))‖ ≤
      768 * δ * (1 / 2) ^ J * (enQ X R P + 9 * ((1 / 2) ^ J) ^ 2) := by
  obtain ⟨b1, b2⟩ := ball_ok (R := R) hs hc
  set F' := rot R (frameQ q') with hF'
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F'
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hm : Measurable fun x : Space => ‖U (coo F' x) - dir6 X F' x‖ :=
    ((hB.smooth.continuous.measurable.comp (measurable_coo F')).sub (measurable_dir6 X F')).norm
  have h1 := integral_chart (F := rot R (face P.1)) (F' := F') (S := sqBox P)
    (S' := ball (Tm R q' P (centre P)) (3 * (1 / 2) ^ J)) (measurableSet_sqBox P) measure_ball_lt_top.ne
    (fun _ hz => sqBox_norm hz) (fun z hz => by rw [← act_gnom]; linarith [Tm_inner (R := R) hs.small hc hz])
    (fun z hz => by rw [← act_gnom]; exact Tm_mem_ball hs.small hc hz) hm (fun _ => norm_nonneg _)
    (M := C + M) (fun x => (norm_sub_le _ _).trans (add_le_add (hB.bound _) (hM x)))
  have h2 := hB.close _ _ b1 b2
  rw [gnomF_Tm hs.small hc (centre_mem P)] at h2
  simp only [coo_gnomF] at h1
  simp only [← act_gnom] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_)
  have h3 : enB X (act R (gnom P.1 (centre P))) (20 * (3 * (1 / 2) ^ J)) ≤ enQ X R P := by
    rw [enQ, frameQ_u]; exact enB_mono hX _ (by linarith)
  have hδ := hB.δ0
  calc _ ≤ 256 * (δ * (3 * (1 / 2) ^ J) * (enQ X R P + (3 * (1 / 2) ^ J) ^ 2)) := by gcongr
    _ = _ := by ring

/-! ## The collar -/

/-- A point of the net in face coordinates. -/
def netZ (n : ℕ) (P : Sq J) (a : Fin 4 × Fin 3 × Fin (2 * n + 1)) : ℂ :=
  centre P + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * netPt n a

/-- The part of the square near a point of the net. -/
def cellN (n : ℕ) (P : Sq J) (a : Fin 4 × Fin 3 × Fin (2 * n + 1)) : Set ℂ :=
  sq (netZ n P a) ((1 / 2) ^ J * (1 / (2 * n))) ∩ sqBox P

/-- The union of these parts: contains the collar of width `2h/n`. -/
def colN (n : ℕ) (P : Sq J) : Set ℂ := ⋃ a, cellN n P a

theorem netZ_eq (n : ℕ) (P : Sq J) (k : Fin 4) (i : Fin 3) (j : Fin (2 * n + 1)) :
    (netZ n P (k, i, j)).re = (centre P).re + (1 / 2) ^ J *
      ((![1 - (i : ℝ) / n, -(1 - (i : ℝ) / n), ((j : ℝ) - n) / n, ((j : ℝ) - n) / n] : Fin 4 → ℝ) k) ∧
    (netZ n P (k, i, j)).im = (centre P).im + (1 / 2) ^ J *
      ((![((j : ℝ) - n) / n, ((j : ℝ) - n) / n, 1 - (i : ℝ) / n, -(1 - (i : ℝ) / n)] : Fin 4 → ℝ) k) := by
  rw [netZ, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases fin4 k with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem abs_cj {n : ℕ} (hn : 0 < n) (j : Fin (2 * n + 1)) : |((j : ℝ) - n) / n| ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn0, div_le_one hn0, abs_le]
  have : ((j : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]

theorem abs_ci {n : ℕ} (hn : 2 ≤ n) (i : Fin 3) : |1 - (i : ℝ) / n| ≤ 1 := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  have h2 : ((i : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ ((i : ℕ) : ℝ) / n := by positivity
  rw [abs_le]; constructor <;> linarith

theorem netZ_mem {n : ℕ} (hn : 2 ≤ n) (P : Sq J) (a : Fin 4 × Fin 3 × Fin (2 * n + 1)) : netZ n P a ∈ sqBox P := by
  obtain ⟨k, i, j⟩ := a
  obtain ⟨h1, h2⟩ := netZ_eq n P k i j
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have a1 := abs_cj (by omega) j
  have a2 := abs_ci hn i
  have a3 : |-(1 - (i : ℝ) / n)| ≤ 1 := by rwa [abs_neg]
  have key : ∀ y : ℝ, |y| ≤ 1 → |(1 / 2 : ℝ) ^ J * y| ≤ (1 / 2) ^ J := fun y hy => by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_of_le_one_right h0.le hy
  rw [sqBox_eq]
  refine ⟨?_, ?_⟩
  · rw [h1, add_sub_cancel_left]; apply key
    rcases fin4 k with rfl | rfl | rfl | rfl <;> assumption
  · rw [h2, add_sub_cancel_left]; apply key
    rcases fin4 k with rfl | rfl | rfl | rfl <;> assumption

theorem exists_j {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : |y| ≤ 1) :
    ∃ j : Fin (2 * n + 1), |y - ((j : ℝ) - n) / n| ≤ 1 / (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hr := abs_le.1 (abs_sub_round (n * (y + 1)))
  have h3 : 0 ≤ round (n * (y + 1)) := by
    have : (-1 : ℝ) < round (n * (y + 1)) := by nlinarith [hr.1, hr.2, mul_nonneg hn0.le (by linarith : 0 ≤ y + 1)]
    have : (-1 : ℤ) < round (n * (y + 1)) := by exact_mod_cast this
    omega
  have h4 : round (n * (y + 1)) < 2 * n + 1 := by
    have : (round (n * (y + 1)) : ℝ) < 2 * n + 1 := by nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_left h2 hn0.le]
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h3
  rw [hm] at h4 hr
  refine ⟨⟨m, by omega⟩, ?_⟩
  have e : y - ((m : ℝ) - n) / n = (n * (y + 1) - m) / n := by field_simp; ring
  rw [Fin.val_mk, e, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  have : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
  rw [this, abs_le]; push_cast at hr; exact hr

theorem exists_i {n : ℕ} (hn : 0 < n) {τ : ℝ} (h1 : 1 - 2 / n ≤ τ) (h2 : τ ≤ 1) :
    ∃ i : Fin 3, |τ - (1 - (i : ℝ) / n)| ≤ 1 / (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : 2 / (n : ℝ) = 4 * (1 / (2 * n)) := by field_simp; norm_num
  have e1 : 1 / (n : ℝ) = 2 * (1 / (2 * n)) := by field_simp
  have hp : 0 < 1 / (2 * (n : ℝ)) := by positivity
  set l := 1 / (2 * (n : ℝ))
  rcases le_total (1 - l) τ with h | h
  · refine ⟨0, ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, zero_div]
    rw [abs_le]; constructor <;> linarith
  rcases le_total (1 - 3 * l) τ with h' | h'
  · refine ⟨1, ?_⟩
    simp only [Fin.val_one, Nat.cast_one]
    rw [abs_le]; constructor <;> linarith
  · refine ⟨2, ?_⟩
    simp only [Fin.val_two, Nat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith

/-- The collar is covered. -/
theorem ray_mem_colN {n : ℕ} (hn : 8 ≤ n) (P : Sq J) (k : Fin 4) {τ t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hτ : τ ∈ Icc (1 - 2 / (n : ℝ)) 1) : ray (centre P) ((1 / 2) ^ J) k τ t ∈ colN n P := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 ≤ τ := by
    have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [hτ.1]
  have hy : |τ * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hτ0]
    exact mul_le_one₀ hτ.2 (abs_nonneg _) (abs_le.2 ht)
  obtain ⟨j, hj⟩ := exists_j (n := n) (by omega) hy
  obtain ⟨i, hi⟩ := exists_i (n := n) (by omega) hτ.1 hτ.2
  refine mem_iUnion.2 ⟨(k, i, j), ⟨?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := netZ_eq n P k i j
    have key : ∀ y y' : ℝ, |y - y'| ≤ 1 / (2 * n) →
        |(1 / 2 : ℝ) ^ J * y - (1 / 2 : ℝ) ^ J * y'| ≤ (1 / 2) ^ J * (1 / (2 * n)) := fun y y' hy => by
      rw [← mul_sub, abs_mul, abs_of_pos h0]; gcongr
    have hi' : |-τ - (-(1 - (i : ℝ) / n))| ≤ 1 / (2 * n) := by rw [← abs_neg]; convert hi using 2; ring
    obtain ⟨r0, r1, r2, r3⟩ := ray_re (centre P) ((1 / 2) ^ J) τ t
    obtain ⟨i0, i1, i2, i3⟩ := ray_im (centre P) ((1 / 2) ^ J) τ t
    refine ⟨?_, ?_⟩
    · rw [e1]
      rcases fin4 k with rfl | rfl | rfl | rfl
      · rw [r0, add_sub_add_left_eq_sub]; exact key _ _ hi
      · rw [r1, sub_eq_add_neg _ (_ * τ), ← mul_neg, add_sub_add_left_eq_sub]; exact key _ _ hi'
      · rw [r2, add_sub_add_left_eq_sub]; exact key _ _ hj
      · rw [r3, add_sub_add_left_eq_sub]; exact key _ _ hj
    · rw [e2]
      rcases fin4 k with rfl | rfl | rfl | rfl
      · rw [i0, add_sub_add_left_eq_sub]; exact key _ _ hj
      · rw [i1, add_sub_add_left_eq_sub]; exact key _ _ hj
      · rw [i2, add_sub_add_left_eq_sub]; exact key _ _ hi
      · rw [i3, sub_eq_add_neg _ (_ * τ), ← mul_neg, add_sub_add_left_eq_sub]; exact key _ _ hi'
  · rw [sqBox_eq]
    have := ray_mem (p := centre P) (l := 1) h0 k ht hτ0 hτ.2
    rwa [one_mul] at this

theorem measurableSet_colN (n : ℕ) (P : Sq J) : MeasurableSet (colN n P) :=
  MeasurableSet.iUnion fun _ => (Poin.isCompact_sq _ _).measurableSet.inter (measurableSet_sqBox P)

theorem colN_sub (n : ℕ) (P : Sq J) : colN n P ⊆ sqBox P := iUnion_subset fun _ => inter_subset_right

/-- **The gradient on the collar.** -/
theorem pull_grad_coll (hX : IsFiniteMeasure (Excess.excessMeasure X)) (hB : BVd X (rot R (frameQ q')) U C δ)
    (hs : Scale N J) (hc : (cellS P ∩ cellS q').Nonempty) {n : ℕ} (hn : 8 ≤ n)
    (hρ : rhoN N ^ (17 / 40 : ℝ) ≤ 2 * (1 / 2) ^ J / n) :
    ∫ z in colN n P, ‖fderiv ℝ (pull R q' P U) z‖ ≤ 600 * C * (coll X R n P + 20 * δ * ((1 / 2) ^ J) ^ 2) := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := hB.C1
  have hδ := hB.δ0
  set h : ℝ := (1 / 2) ^ J with hh
  have hhn : h / n ≤ h / 8 := by gcongr
  have hi : IntegrableOn (fun z => ‖fderiv ℝ (pull R q' P U) z‖) (sqBox P) := by
    rw [sqBox_eq]
    exact Poin.integrableOn_fderiv fun z hz => pull_contDiffAt hB.smooth hs.small hc (by rwa [sqBox_eq])
  have h1 : ∀ a, ∫ z in cellN n P a, ‖fderiv ℝ (pull R q' P U) z‖ ≤
      600 * C * (enB X (act R (gnom P.1 (netZ n P a))) (10 * h / n) + δ * (2 * h / n) ^ 2) := by
    intro a
    have hna := netZ_mem (J := J) (by omega : 2 ≤ n) P a
    refine (pull_grad (a := 2 * h / n) hB hs.small hc ((Poin.isCompact_sq _ _).measurableSet.inter (measurableSet_sqBox P))
      inter_subset_right hna hρ ?_ ?_).trans ?_
    · have h2 := norm_Tm (R := R) hs.small hc hna
      have h3 := dist_u' hc (gnom_mem hna)
      have : 2 * h / n = 2 * (h / n) := by ring
      linarith [hs.up]
    · intro z hz
      rw [mem_ball, dist_eq_norm]
      refine (Tm_lip (Tm_inner hs.small hc hz.2).le (Tm_inner hs.small hc hna).le).trans_lt ?_
      have h2 : ‖gnom P.1 z - gnom P.1 (netZ n P a)‖ ≤ ‖z - netZ n P a‖ :=
        Paper3.SqrtUpper.A3.Defect.gnomF_lip _ _ _
      have h3 : ‖z - netZ n P a‖ ≤ 3 / 4 * (h / n) := by
        obtain ⟨z1, z2⟩ := hz.1
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [normSq_eq, Complex.sub_re, Complex.sub_im]
        have e : h * (1 / (2 * (n : ℝ))) = h / n / 2 := by field_simp
        rw [e] at z1 z2
        have a1 := pow_le_pow_left₀ (abs_nonneg _) z1 2
        have a2 := pow_le_pow_left₀ (abs_nonneg _) z2 2
        rw [sq_abs] at a1 a2
        nlinarith [sq_nonneg (h / n)]
      have : 2 * h / n = 2 * (h / n) := by ring
      have : 0 < h / n := by positivity
      linarith
    · gcongr
      refine enB_mono hX _ ?_
      have e1 : 4 * (2 * h / n) = 8 * (h / n) := by ring
      have e2 : 10 * h / n = 10 * (h / n) := by ring
      have : 0 < h / n := by positivity
      linarith
  have h2 : ∫ z in colN n P, ‖fderiv ℝ (pull R q' P U) z‖ ≤ ∑ a, ∫ z in cellN n P a, ‖fderiv ℝ (pull R q' P U) z‖ := by
    have hia : ∀ a ∈ Finset.univ, Integrable (fun z => ‖fderiv ℝ (pull R q' P U) z‖) (volume.restrict (cellN n P a)) :=
      fun a _ => hi.mono_set inter_subset_right
    rw [← integral_finsetSum_measure hia]
    refine integral_mono_measure ?_ (Eventually.of_forall fun _ => norm_nonneg _) (integrable_finsetSum_measure.2 hia)
    refine Measure.restrict_iUnion_le.trans (le_of_eq ?_)
    rw [Measure.sum_fintype]
  refine h2.trans ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have e1 : ∑ a, enB X (act R (gnom P.1 (netZ n P a))) (10 * h / n) = coll X R n P := rfl
  rw [e1]
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have e2 : 4 * (3 * (2 * (n : ℝ) + 1)) * (δ * (2 * h / n) ^ 2) = 48 * (2 * n + 1) / (n ^ 2) * (δ * h ^ 2) := by
    field_simp; ring
  rw [e2]
  have h3 : 48 * (2 * (n : ℝ) + 1) / n ^ 2 ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc _ ≤ 20 * (δ * h ^ 2) := by gcongr
    _ = _ := by ring

end Paper3.SqrtLimit.S.Tr
