import SqrtLimit.S.BlockGeom
import SqrtLimit.S.Turn
import SqrtLimit.S.Light

/-!
# Node S, sub-node (B), part 2: boxes along the chord

The box with start `ψ` lives in the gnomonic chart of `bF R E ψ`: `.u` on the image of the circle, `.v` the image of its
normal, `.w` its tangent.

* `box_sub`: a small box lies in the open square; `measurableSet_boxS`;
* `disj_box`: boxes of length `l` whose start points are more than `l` apart are disjoint;
* `disj_shell`: so are boxes along one circle with different ranges of `|re|`;
* `box_dir`: the lattice direction in the box against the angle of the wall normal, from `dev`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S.Bk

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (Closed mem_cellS_iff mem_sqo_iff)

variable {J : ℕ}

/-- The frame of a box. -/
def bF (R E : Frame) (ψ : ℝ) : Frame := rot R (tF E ψ 0)

theorem tF0_v (E : Frame) (ψ : ℝ) : (tF E ψ 0).v = E.v := by rw [tF_v]; simp
theorem tF0_w (E : Frame) (ψ : ℝ) : (tF E ψ 0).w = cp E (ψ + π / 2) := by rw [tF_w]; simp
theorem bF_u (R E : Frame) (ψ : ℝ) : (bF R E ψ).u = act R (cp E ψ) := rfl
theorem bF_v (R E : Frame) (ψ : ℝ) : (bF R E ψ).v = act R E.v := by rw [bF, rot_v, tF0_v]
theorem bF_w (R E : Frame) (ψ : ℝ) : (bF R E ψ).w = act R (cp E (ψ + π / 2)) := by
  rw [← tF0_w]; rfl

/-- The open square as a set of points of the configuration (as in `enI`). -/
def opQ (R : Frame) (q : Sq J) : Set Point :=
  {p : Point | ∃ z : ℂ, |z.re - (centre q).re| < 1 / 2 ^ J ∧ |z.im - (centre q).im| < 1 / 2 ^ J ∧
    act R (gnom q.1 z) = (p : Space)}

/-! ## Boxes in the square -/

theorem sqo_coo {q : Sq J} {x : Space} (h : x ∈ sqo q) :
    |(coo (face q.1) x).re - (centre q).re| < 1 / 2 ^ J ∧ |(coo (face q.1) x).im - (centre q).im| < 1 / 2 ^ J := by
  obtain ⟨h0, h1, h2⟩ := h
  constructor
  · rw [← eps_eq, coo, div_sub' h0.ne', abs_div, abs_of_pos h0, div_lt_iff₀ h0, mul_comm ⟪x, (face q.1).u⟫_ℝ]
    exact h1
  · rw [← eps_eq, coo, div_sub' h0.ne', abs_div, abs_of_pos h0, div_lt_iff₀ h0, mul_comm ⟪x, (face q.1).u⟫_ℝ]
    exact h2

theorem gnom_coo {q : Sq J} {x : Space} (hx : ‖x‖ = 1) (h : x ∈ sqo q) : gnom q.1 (coo (face q.1) x) = x :=
  gnomF_coo hx h.1

/-- The chart is `1`-Lipschitz at the origin. -/
theorem dist_u (F : Frame) (z : ℂ) : ‖gnomF F z - F.u‖ ≤ ‖z‖ := by
  have := Defect.gnomF_lip F z 0
  rwa [gnomF_zero, sub_zero] at this

theorem box_pt {q : Sq J} {E : Frame} {ψ d : ℝ} (hb : ∀ e : Space, ‖e‖ ≤ d → Closed q (cp E ψ + e)) {z : ℂ}
    (hz : ‖z‖ < d) : gnomF (tF E ψ 0) z ∈ sqo q := by
  have := sqo_of_ball hb ((dist_u (tF E ψ 0) z).trans_lt hz)
  rwa [tF_u, add_sub_cancel] at this

theorem norm_le_box {z : ℂ} {x₁ l : ℝ} (h1 : |z.re| ≤ x₁) (h2 : 0 ≤ z.im) (h3 : z.im ≤ l) : ‖z‖ ≤ x₁ + l := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg h2]; linarith

theorem box_sub {q : Sq J} {E : Frame} {ψ d : ℝ} (hb : ∀ e : Space, ‖e‖ ≤ d → Closed q (cp E ψ + e)) {R : Frame}
    {x₀ x₁ l : ℝ} (h : x₁ + l < d) : boxS (bF R E ψ) x₀ x₁ l ⊆ opQ R q := by
  rintro y ⟨z, -, h1, h2, h3, h4⟩
  have h5 := box_pt hb ((norm_le_box h1 h2 h3).trans_lt h)
  obtain ⟨h6, h7⟩ := sqo_coo h5
  refine ⟨_, h6, h7, ?_⟩
  rw [gnom_coo (norm_gnomF _ _) h5, act_gnomF]; exact h4

theorem measurableSet_boxS (F : Frame) (x₀ x₁ l : ℝ) : MeasurableSet (boxS F x₀ x₁ l) := by
  set S : Set ℂ := {z | x₀ ≤ |z.re| ∧ |z.re| ≤ x₁ ∧ 0 ≤ z.im ∧ z.im ≤ l} with hS
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0 : ℂ) (x₁ + l)).of_isClosed_subset ?_ ?_
    · have h1 : Continuous fun z : ℂ => |z.re| := Complex.continuous_re.abs
      exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))
    · rintro z ⟨-, h1, h2, h3⟩
      rw [mem_closedBall_zero_iff]; exact norm_le_box h1 h2 h3
  have e : boxS F x₀ x₁ l = ((↑) : Point → Space) ⁻¹' (gnomF F '' S) := by
    ext y; constructor
    · rintro ⟨z, h1, h2, h3, h4, h5⟩; exact ⟨z, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨z, h1, h2, h3, h4, h5⟩
  rw [e]
  exact ((hc.image (continuous_gnomF F)).isClosed.preimage continuous_subtype_val).measurableSet

/-! ## Disjointness -/

theorem fac_pos (z : ℂ) : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem disj_box {R E : Frame} {ψ ψ' x₀ x₁ l : ℝ} (h : l < ψ' - ψ) (h0 : 0 ≤ l) (h1 : ψ' - ψ ≤ 1) :
    Disjoint (boxS (bF R E ψ) x₀ x₁ l) (boxS (bF R E ψ') x₀ x₁ l) := by
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, -, -, h2, h3, h4⟩ ⟨z', -, -, h2', -, h4'⟩
  have a1 : ⟪(y : Space), (bF R E ψ).u⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ := by rw [← h4]; exact inner_gnomF_u _ _
  have a2 : ⟪(y : Space), (bF R E ψ).w⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * z.im := by rw [← h4]; exact inner_gnomF_w _ _
  have a3 : ⟪(y : Space), (bF R E ψ').w⟫_ℝ = (√(1 + ‖z'‖ ^ 2))⁻¹ * z'.im := by rw [← h4']; exact inner_gnomF_w _ _
  set D := ψ' - ψ with hD
  have e : (bF R E ψ').w = -sin D • (bF R E ψ).u + cos D • (bF R E ψ).w := by
    rw [bF_w, bF_u, bF_w, ← act_smul, ← act_smul, ← act_add]
    congr 1
    rw [show ψ' + π / 2 = ψ + (D + π / 2) by rw [hD]; ring, cp_add E ψ, cos_add_pi_div_two, sin_add_pi_div_two]
  rw [e, inner_add_right, inner_smul_right, inner_smul_right, a1, a2] at a3
  set s := (√(1 + ‖z‖ ^ 2))⁻¹
  have hs : 0 < s := fac_pos z
  have hs' : 0 ≤ (√(1 + ‖z'‖ ^ 2))⁻¹ * z'.im := mul_nonneg (fac_pos z').le h2'
  rw [← a3] at hs'
  have hD0 : 0 < D := by linarith
  have hπ := pi_gt_three
  have hc : 0 < cos D := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : D * cos D < sin D := by
    have := Real.lt_tan hD0 (by linarith)
    rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
  have : z.im * cos D < sin D := lt_of_le_of_lt (by gcongr; linarith) ht
  have : s * (z.im * cos D - sin D) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
  linarith

theorem disj_shell {R E : Frame} {ψ ψ' x₀ x₁ y₀ y₁ l l' : ℝ} (h : y₁ ≤ 8 / 9 * x₀) (h0 : 0 < x₀) (h1 : x₁ + l ≤ 1 / 2) :
    Disjoint (boxS (bF R E ψ) x₀ x₁ l) (boxS (bF R E ψ') y₀ y₁ l') := by
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, k1, k2, k3, k4, h4⟩ ⟨z', -, k2', -, -, h4'⟩
  have a1 : ⟪(y : Space), act R E.v⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * z.re := by rw [← h4, ← bF_v R E ψ]; exact inner_gnomF_v _ _
  have a2 : ⟪(y : Space), act R E.v⟫_ℝ = (√(1 + ‖z'‖ ^ 2))⁻¹ * z'.re := by rw [← h4', ← bF_v R E ψ']; exact inner_gnomF_v _ _
  have hz : ‖z‖ ≤ 1 / 2 := (norm_le_box k2 k3 k4).trans h1
  have b1 : 8 / 9 < (√(1 + ‖z‖ ^ 2))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 (by positivity)), Real.sqrt_lt' (by norm_num)]
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith
  have b2 : (√(1 + ‖z'‖ ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖z'‖]))
  have c1 : 8 / 9 * x₀ < |⟪(y : Space), act R E.v⟫_ℝ| := by
    rw [a1, abs_mul, abs_of_pos (fac_pos z)]
    calc 8 / 9 * x₀ < (√(1 + ‖z‖ ^ 2))⁻¹ * x₀ := by gcongr
      _ ≤ _ := by gcongr
  have c2 : |⟪(y : Space), act R E.v⟫_ℝ| ≤ y₁ := by
    rw [a2, abs_mul, abs_of_pos (fac_pos z')]
    calc _ ≤ 1 * y₁ := by gcongr
      _ = _ := one_mul _
  linarith

/-! ## The direction field in a box -/

theorem norm_exp_sub (x y : ℝ) : ‖Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I) =
      Complex.exp ((y : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The angles of the two sides of a box.** -/
theorem box_dir : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J : ℕ)
    (q : Sq J) (b : Bi) (ψ d α : ℝ) (S : Set ℂ), (1 / 2 : ℝ) ^ J ≤ 1 / 10 → d ≤ 2 * (1 / 2) ^ J → 0 ≤ d →
    (∀ e : Space, ‖e‖ ≤ d → Closed q (cp b.E ψ + e)) → MeasurableSet S → (∀ z ∈ S, ‖z‖ < d) →
    (∀ z ∈ S, b.ang (gnomF (tF b.E ψ 0) z) = α) →
    ∫ z in S, ‖dir6 X (bF R b.E ψ) (gnomF (bF R b.E ψ) z) -
      Complex.exp ((6 * (α - angleIn (frameQ q) b.E.v) : ℝ) * Complex.I)‖ ≤
        256 * dev X R q b + 10 ^ 6 * (((1 / 2) ^ J) ^ 2 + rhoN N) * volume.real S := by
  obtain ⟨N₀, hN₀, ht⟩ := dir6_turn
  refine ⟨N₀, hN₀, fun N hN X hX R J q b ψ d α S hh hd hd0 hb hS hSd hSa => ?_⟩
  set h : ℝ := (1 / 2) ^ J with hhd
  have h0 : 0 < h := by positivity
  have hρ : 0 ≤ rhoN N := by rw [Paper3.SqrtUpper.rhoN]; exact Real.sqrt_nonneg _
  set G := rot R (frameQ q) with hG
  set G' := bF R b.E ψ with hG'
  set ν := angleIn (frameQ q) b.E.v with hν
  set g : Space → ℝ := fun x => ‖dir6 X G x - Complex.exp ((6 * b.ang (unact R x) : ℝ) * Complex.I)‖ with hg
  have hgm : Measurable g := by
    refine ((measurable_dir6 X G).sub ?_).norm
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact ((measurable_ang b).comp (continuous_unact R).measurable).const_mul 6
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X G
  have hgM : ∀ x, g x ≤ M + 1 := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]; linarith [hM x]
  have hvol : volume S ≠ ⊤ := by
    refine ((measure_mono fun z hz => ?_).trans_lt (measure_ball_lt_top (x := (0 : ℂ)) (r := d))).ne
    rw [mem_ball_zero_iff]; exact hSd z hz
  have hsqo : ∀ z ∈ S, gnomF (tF b.E ψ 0) z ∈ sqo q := fun z hz => box_pt hb (hSd z hz)
  -- 1. change of the chart
  have h1 := integral_chart (F := G') (F' := rot R (face q.1)) (S := S) (S' := sqBox q) hS (isCompact_sqBox q).measure_lt_top.ne
    (fun z hz => by
      have h2 : ‖z‖ ≤ 1 := (hSd z hz).le.trans (by linarith)
      have := pow_le_pow_left₀ (norm_nonneg z) h2 2
      linarith)
    (fun z hz => by
      change 0 < ⟪gnomF (rot R (tF b.E ψ 0)) z, act R (face q.1).u⟫_ℝ
      rw [← act_gnomF, inner_act]; exact (hsqo z hz).1)
    (fun z hz => by
      have e : coo (rot R (face q.1)) (gnomF G' z) = coo (face q.1) (gnomF (tF b.E ψ 0) z) := by
        have e1 : gnomF G' z = act R (gnomF (tF b.E ψ 0) z) := (act_gnomF _ _ _).symm
        rw [e1, coo, coo, rot_v]
        change (⟨_ / ⟪_, act R (face q.1).u⟫_ℝ, ⟪_, act R (face q.1).w⟫_ℝ / ⟪_, act R (face q.1).u⟫_ℝ⟩ : ℂ) = _
        rw [inner_act, inner_act, inner_act]
      rw [e]
      obtain ⟨h2, h3⟩ := sqo_coo (hsqo z hz)
      exact ⟨h2.le, h3.le⟩)
    hgm (fun _ => norm_nonneg _) hgM
  have e1 : ∫ z in sqBox q, g (gnomF (rot R (face q.1)) z) = dev X R q b := by
    unfold dev
    refine setIntegral_congr_fun (measurableSet_sqBox q) fun z _ => ?_
    simp only [hg]
    rw [← act_gnomF, unact_act]; rfl
  rw [e1] at h1
  -- 2. pointwise comparison
  have hcell : cp b.E ψ ∈ cellS q := by
    rw [mem_cellS_iff q (norm_cp _ _)]
    have := hb 0 (by rw [norm_zero]; exact hd0)
    rwa [add_zero] at this
  have hcen : ∀ x ∈ cellS q, ‖G.u - act R x‖ ≤ 2 * h := fun x hx => by
    have e2 : G.u - act R x = act R ((frameQ q).u - x) := by rw [act_sub]; rfl
    rw [e2, norm_act]
    have h2 := U.CubeMis.dist_centre_sq hx
    have e : ((1 : ℝ) / 4) ^ J = h ^ 2 := by rw [hhd, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e] at h2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg h]
  obtain ⟨k, hk⟩ := U.CubeMis.exists_angle (G := G) (G' := G') (n := G'.v) (x := G'.u) (r := 2 * h)
    (by rw [← norm_pos_iff, U.CubeMis.norm_v]; norm_num) (by rw [real_inner_comm, G'.uv]) (hcen _ hcell)
    (by rw [sub_self, norm_zero]; positivity)
  have hv1 : angleIn G' G'.v = 0 := by
    unfold angleIn
    rw [G'.vv, G'.vw]; simp
  have hv2 : angleIn G G'.v = ν := by
    unfold angleIn at hν ⊢
    rw [hG', bF_v, hG, rot_v, inner_act]
    change Complex.arg (_ + (⟪act R b.E.v, act R (frameQ q).w⟫_ℝ : ℂ) * _) = _
    rw [inner_act]; exact hν.symm
  rw [hv1, hv2] at hk
  set θ := angleIn G' (transport G G'.u).v with hθ
  have hpt : ∀ z ∈ S, ‖dir6 X G' (gnomF G' z) - Complex.exp ((6 * (α - ν) : ℝ) * Complex.I)‖ ≤
      g (gnomF G' z) + 10 ^ 6 * (h ^ 2 + rhoN N) := by
    intro z hz
    set y := gnomF G' z with hy
    have hyx : y = act R (gnomF (tF b.E ψ 0) z) := (act_gnomF _ _ _).symm
    have hxc : gnomF (tF b.E ψ 0) z ∈ cellS q :=
      (mem_cellS_iff q (norm_gnomF _ _)).2 (U.Skel.closed_of_sqo (hsqo z hz))
    have t1 := ht N hN X hX G G' y (2 * h) (norm_gnomF _ _) (by rw [hyx]; exact hcen _ hxc)
      (by rw [norm_sub_rev]; exact (dist_u G' z).trans ((hSd z hz).le.trans hd)) (by linarith)
    rw [← hθ] at t1
    have e2 : g y = ‖dir6 X G y - Complex.exp ((6 * α : ℝ) * Complex.I)‖ := by
      simp only [hg]
      rw [hyx, unact_act, hSa z hz]
    have t2 : ‖Complex.exp ((6 * θ : ℝ) * Complex.I) * Complex.exp ((6 * α : ℝ) * Complex.I) -
        Complex.exp ((6 * (α - ν) : ℝ) * Complex.I)‖ ≤ 1920 * h ^ 2 := by
      have e3 : Complex.exp ((6 * (α - ν) : ℝ) * Complex.I) =
          Complex.exp ((6 * (α - ν - 2 * π * k) : ℝ) * Complex.I) := by
        have := Complex.exp_periodic.int_mul (-(6 * k)) ((6 * (α - ν) : ℝ) * Complex.I)
        rw [← this]; congr 1; push_cast; ring
      rw [e3, ← Complex.exp_add, show ((6 * θ : ℝ) : ℂ) * Complex.I + ((6 * α : ℝ) : ℂ) * Complex.I =
        ((6 * θ + 6 * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
      refine (norm_exp_sub _ _).trans ?_
      rw [show 6 * θ + 6 * α - 6 * (α - ν - 2 * π * k) = 6 * (θ - (0 - ν) + 2 * π * k) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      nlinarith
    have e4 : dir6 X G' y - Complex.exp ((6 * (α - ν) : ℝ) * Complex.I) =
        (dir6 X G' y - Complex.exp ((6 * θ : ℝ) * Complex.I) * dir6 X G y) +
        (Complex.exp ((6 * θ : ℝ) * Complex.I) * (dir6 X G y - Complex.exp ((6 * α : ℝ) * Complex.I)) +
        (Complex.exp ((6 * θ : ℝ) * Complex.I) * Complex.exp ((6 * α : ℝ) * Complex.I) -
          Complex.exp ((6 * (α - ν) : ℝ) * Complex.I))) := by ring
    rw [e4, e2]
    refine (norm_add_le _ _).trans ((add_le_add t1 ((norm_add_le _ _).trans (add_le_add le_rfl t2))).trans ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    nlinarith [sq_nonneg h]
  have hgi : IntegrableOn (fun z => g (gnomF G' z)) S := by
    refine Measure.integrableOn_of_bounded (M := M + 1) hvol (hgm.comp (continuous_gnomF G').measurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgM _
  calc _ ≤ ∫ z in S, (g (gnomF G' z) + 10 ^ 6 * (h ^ 2 + rhoN N)) :=
        setIntegral_mono_on (integrableOn_dir6_sub X G' _ hvol) (hgi.add (integrableOn_const hvol)) hS hpt
    _ = (∫ z in S, g (gnomF G' z)) + 10 ^ 6 * (h ^ 2 + rhoN N) * volume.real S := by
        rw [integral_add hgi (integrableOn_const hvol), setIntegral_const, smul_eq_mul]; ring
    _ ≤ _ := by gcongr

end Paper3.SqrtLimit.S.Bk
