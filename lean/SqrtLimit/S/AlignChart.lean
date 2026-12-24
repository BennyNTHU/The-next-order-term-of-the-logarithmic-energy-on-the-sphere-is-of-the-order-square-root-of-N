import SqrtLimit.S.AlignPlane

/-!
# Node S, sub-node (A), part 2: the mollified direction field in face coordinates

* `coo_lip2`: near the base point the gnomonic coordinate is `2`-Lipschitz;
* `chart_fun`: for every square `Q₀` of a level `J₀` a function `u ∈ C¹(ℂ)` which on every square `q ⊆ Q₀` of a level in
  the range is close to `dir6` in the frame of `Q₀`, with `∫_q |∇u| ≤ C · energy`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S.Al

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtLimit.U.CubeMis (norm_u norm_v norm_w)

theorem inner_near {F : Frame} {x : Space} (hx : ‖x‖ = 1) {r : ℝ} (h : ‖x - F.u‖ ≤ r) : 1 - r ^ 2 / 2 ≤ ⟪x, F.u⟫_ℝ := by
  have h1 : ‖x - F.u‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, hx, norm_u] at h1
  linarith

/-- Near the base point the coordinate is `2`-Lipschitz. -/
theorem coo_lip2 {F : Frame} {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h1 : ‖x - F.u‖ ≤ 1 / 10)
    (h2 : ‖y - F.u‖ ≤ 1 / 10) : ‖coo F x - coo F y‖ ≤ 2 * ‖x - y‖ := by
  have ux := inner_near hx h1
  have uy := inner_near hy h2
  set a := ⟪x, F.u⟫_ℝ with ha
  set b := ⟪y, F.u⟫_ℝ with hb
  have ha0 : 99 / 100 ≤ a := by linarith
  have hb0 : 99 / 100 ≤ b := by linarith
  have pa : (0 : ℝ) < a := by linarith
  have pb : (0 : ℝ) < b := by linarith
  have ca : (a : ℂ) ≠ 0 := by exact_mod_cast pa.ne'
  have cb : (b : ℂ) ≠ 0 := by exact_mod_cast pb.ne'
  have hc : ∀ z : Space, coo F z = Hol.zE F z / ((⟪z, F.u⟫_ℝ : ℝ) : ℂ) := by
    intro z
    apply Complex.ext
    · rw [Complex.div_ofReal_re]; simp [coo, Hol.zE]
    · rw [Complex.div_ofReal_im]; simp [coo, Hol.zE]
  have hu0 : Hol.zE F F.u = 0 := by
    apply Complex.ext
    · simp [Hol.zE, F.uv]
    · simp [Hol.zE, F.uw]
  have hsub : ∀ z w : Space, Hol.zE F (z - w) = Hol.zE F z - Hol.zE F w := by
    intro z w
    apply Complex.ext <;> simp [Hol.zE, inner_sub_left]
  have ny : ‖Hol.zE F y‖ ≤ 1 / 10 := by
    have := Hol.norm_zE_le F (y - F.u)
    rw [hsub, hu0, sub_zero] at this; linarith
  have nxy := Hol.norm_zE_le F (x - y)
  rw [hsub] at nxy
  have nab : |b - a| ≤ ‖x - y‖ := by
    rw [ha, hb, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_u, mul_one, norm_sub_rev]
  have e : coo F x - coo F y = (Hol.zE F x - Hol.zE F y) / (a : ℂ) + Hol.zE F y * ((b - a : ℝ) : ℂ) / ((a * b : ℝ) : ℂ) := by
    rw [hc, hc, ← ha, ← hb]; push_cast; field_simp; ring
  have hd := norm_nonneg (x - y)
  have hab : 9 / 10 ≤ a * b := by nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg pa.le,
    Real.norm_eq_abs, Real.norm_of_nonneg (mul_pos pa pb).le]
  have t1 : ‖Hol.zE F x - Hol.zE F y‖ / a ≤ 10 / 9 * ‖x - y‖ := by
    rw [div_le_iff₀ pa]; nlinarith
  have t2 : ‖Hol.zE F y‖ * |b - a| / (a * b) ≤ 1 / 9 * ‖x - y‖ := by
    rw [div_le_iff₀ (mul_pos pa pb)]
    calc _ ≤ 1 / 10 * ‖x - y‖ := by gcongr
      _ ≤ _ := by nlinarith
  linarith

theorem pow_two_lt {J : ℕ} {q : Sq J} {z : ℂ} (hz : z ∈ sqBox q) : ‖z - centre q‖ ≤ 142 / 100 * (1 / 2) ^ J := by
  obtain ⟨h1, h2⟩ := hz
  have e : (1 : ℝ) / 2 ^ J = (1 / 2) ^ J := by rw [div_pow, one_pow]
  rw [e] at h1 h2
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [normSq_eq, Complex.sub_re, Complex.sub_im, mul_pow]
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ J)]

theorem rot_frameQ_u (R : Frame) {J : ℕ} (q : Sq J) : (rot R (frameQ q)).u = gnomF (rot R (face q.1)) (centre q) := by
  change act R (frameQ q).u = _
  rw [show (frameQ q).u = gnom q.1 (centre q) from frameOf_u 1 J q, gnom, act_gnomF]

theorem centre_mem {J : ℕ} (q : Sq J) : centre q ∈ sqBox q := by
  constructor <;> simp

/-- The denominator of the coordinate is affine. -/
theorem contDiffAt_coo (F F' : Frame) {z : ℂ} (h : 0 < ⟪gnomF F z, F'.u⟫_ℝ) :
    ContDiffAt ℝ 1 (fun z => coo F' (gnomF F z)) z := by
  let L : Space → ℂ → ℝ := fun v z => ⟪F.u, v⟫_ℝ + z.re * ⟪F.v, v⟫_ℝ + z.im * ⟪F.w, v⟫_ℝ
  have hL : ∀ v, ContDiff ℝ 1 (L v) := fun v =>
    (contDiff_const.add (Complex.reCLM.contDiff.mul contDiff_const)).add (Complex.imCLM.contDiff.mul contDiff_const)
  have hs : ∀ z : ℂ, 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := fun z => inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hi : ∀ v z, ⟪gnomF F z, v⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * L v z := by
    intro v z
    simp only [gnomF, inner_add_left, inner_smul_left, L, RCLike.conj_to_real]; ring
  have e : (fun z => coo F' (gnomF F z)) =
      fun z => Complex.equivRealProdCLM.symm (L F'.v z / L F'.u z, L F'.w z / L F'.u z) := by
    funext z
    have := (hs z).ne'
    apply Complex.ext
    · change ⟪gnomF F z, F'.v⟫_ℝ / ⟪gnomF F z, F'.u⟫_ℝ = L F'.v z / L F'.u z
      rw [hi, hi, mul_div_mul_left _ _ this]
    · change ⟪gnomF F z, F'.w⟫_ℝ / ⟪gnomF F z, F'.u⟫_ℝ = L F'.w z / L F'.u z
      rw [hi, hi, mul_div_mul_left _ _ this]
  have h0 : L F'.u z ≠ 0 := by
    rw [hi] at h
    exact (pos_of_mul_pos_right h (hs z).le).ne'
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (((hL _).contDiffAt.div (hL _).contDiffAt h0).prodMk ((hL _).contDiffAt.div (hL _).contDiffAt h0))

theorem enB_mono {N : ℕ} (hN : 3 ≤ N) {X : Configuration N} (hX : IsMinimizer X) (y : Space) {r s : ℝ} (h : r ≤ s) :
    0 ≤ enB X y r ∧ enB X y r ≤ enB X y s := by
  haveI := Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer hN hX)
  have hρ : 0 ≤ rhoN N := by rw [Paper3.SqrtUpper.rhoN]; exact Real.sqrt_nonneg _
  exact ⟨mul_nonneg hρ measureReal_nonneg, mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => le_trans hx h) hρ⟩

/-- The extension of `U` in the chart of the frame of `Q₀` to the plane, `C¹`. -/
theorem exists_ext {J₀ : ℕ} (hJ : (1 / 2 : ℝ) ^ J₀ ≤ 1 / 30) (R : Frame) (Q₀ : Sq J₀) {U : ℂ → ℂ} (hU : ContDiff ℝ 1 U) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ ∀ z ∈ sqBox Q₀,
      u z = U (coo (rot R (frameQ Q₀)) (gnomF (rot R (face Q₀.1)) z)) ∧
      ‖fderiv ℝ u z‖ ≤ 2 * ‖fderiv ℝ U (coo (rot R (frameQ Q₀)) (gnomF (rot R (face Q₀.1)) z))‖ := by
  set h : ℝ := (1 / 2) ^ J₀ with hh
  have h0 : 0 < h := by positivity
  set F := rot R (face Q₀.1) with hF
  set F' := rot R (frameQ Q₀) with hF'
  set c := centre Q₀ with hc
  have hu : F'.u = gnomF F c := rot_frameQ_u R Q₀
  set φ : ℂ → ℂ := fun z => coo F' (gnomF F z) with hφ
  have hd : ∀ z ∈ closedBall c (3 * h), ‖gnomF F z - F'.u‖ ≤ 1 / 10 := by
    intro z hz
    rw [hu]
    refine (Defect.gnomF_lip F z c).trans ?_
    rw [mem_closedBall, dist_eq_norm] at hz; linarith
  have hφd : ∀ z ∈ closedBall c (3 * h), ContDiffAt ℝ 1 φ z := fun z hz =>
    contDiffAt_coo F F' (by linarith [inner_near (norm_gnomF F z) (hd z hz)])
  let χ : ContDiffBump c := ⟨2 * h, 3 * h, by positivity, by linarith⟩
  have hball : ∀ z ∈ ball c (2 * h), (fun z => ((χ z : ℝ) : ℂ) * U (φ z)) =ᶠ[𝓝 z] fun z => U (φ z) := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw)]; simp
  refine ⟨fun z => ((χ z : ℝ) : ℂ) * U (φ z), ?_, fun z hz => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (fun z => ((χ z : ℝ) : ℂ) * U (φ z))
    swap
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)
    have hz' : z ∈ closedBall c (3 * h) := by
      have h1 : tsupport (fun z => ((χ z : ℝ) : ℂ) * U (φ z)) ⊆ tsupport χ := by
        refine closure_mono fun w hw => ?_
        rw [Function.mem_support] at hw ⊢
        intro h2; apply hw; rw [h2]; simp
      have h2 := h1 hz
      rwa [χ.tsupport_eq] at h2
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contDiff.contDiffAt).mul
      (hU.contDiffAt.comp z (hφd z hz'))
  · have hzb : z ∈ ball c (2 * h) := by
      rw [mem_ball, dist_eq_norm]; exact (pow_two_lt hz).trans_lt (by nlinarith)
    have hzc : z ∈ closedBall c (3 * h) := closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hzb)
    refine ⟨(hball z hzb).self_of_nhds, ?_⟩
    rw [(hball z hzb).fderiv_eq]
    have h1 := (hφd z hzc).differentiableAt one_ne_zero
    have h2 := hU.differentiable one_ne_zero (φ z)
    have h3 : fderiv ℝ (fun z => U (φ z)) z = (fderiv ℝ U (φ z)).comp (fderiv ℝ φ z) := fderiv_comp z h2 h1
    have h4 : ‖fderiv ℝ φ z‖ ≤ (2 : NNReal) := by
      refine norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hzb) (LipschitzOnWith.of_dist_le_mul ?_)
      intro x hx y hy
      have hx' := hd x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
      have hy' := hd y (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
      rw [dist_eq_norm, dist_eq_norm]
      refine (coo_lip2 (norm_gnomF F x) (norm_gnomF F y) hx' hy').trans ?_
      have := Defect.gnomF_lip F x y
      push_cast; linarith
    rw [h3]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    gcongr; exact_mod_cast h4

/-- **The mollified direction field in face coordinates.** -/
theorem chart_fun (hV : BVStatement) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J₀ : ℕ), InR N J₀ → ∀ Q₀ : Sq J₀,
      ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ ∀ (J : ℕ) (h : J₀ ≤ J), InR N J → ∀ q : Sq J, up J₀ h q = Q₀ →
        (∀ z ∈ sqBox q, ‖u z‖ ≤ C) ∧
        ∫ z in sqBox q, |‖u z‖ - 1| ≤ δ * (1 / 2) ^ J * (enQ X R q + ((1 / 2) ^ J) ^ 2) ∧
        ∫ z in sqBox q, ‖fderiv ℝ u z‖ ≤ C * (enQ X R q + δ * ((1 / 2) ^ J) ^ 2) ∧
        ∫ z in sqBox q, ‖u z - dir6 X (rot R (frameQ Q₀)) (act R (gnom q.1 z))‖ ≤
          δ * (1 / 2) ^ J * (enQ X R q + ((1 / 2) ^ J) ^ 2) := by
  obtain ⟨C, hC, hV⟩ := hV
  refine ⟨512 * C, by linarith, fun δ hδ => ?_⟩
  obtain ⟨N₁, hV⟩ := hV (δ / 6912) (by positivity)
  obtain ⟨N₂, hN₂, hsm⟩ := rho_small (show (0 : ℝ) < 1 / 30 by norm_num)
  refine ⟨max N₁ N₂, fun N hN X hX R J₀ hJ₀ Q₀ => ?_⟩
  obtain ⟨hρ, hρ1, hp⟩ := hsm N ((le_max_right _ _).trans hN)
  have hN3 : 3 ≤ N := hN₂.trans ((le_max_right _ _).trans hN)
  have hs30 : (1 / 2 : ℝ) ^ J₀ ≤ 1 / 30 := hJ₀.2.trans (hp _ (by norm_num))
  set F := rot R (face Q₀.1) with hF
  set F' := rot R (frameQ Q₀) with hF'
  obtain ⟨U, hU, hUb, hUe⟩ := hV N ((le_max_left _ _).trans hN) X hX F'
  obtain ⟨u, hu, hue⟩ := exists_ext hs30 R Q₀ hU
  refine ⟨u, hu, fun J h hJ q hq => ?_⟩
  set s : ℝ := (1 / 2) ^ J with hs
  have hs0 : 0 < s := by positivity
  have hss : s ≤ (1 / 2) ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hsub : sqBox q ⊆ sqBox Q₀ := by rw [← hq]; exact sqBox_up h q
  have hf : q.1 = Q₀.1 := by rw [← hq]; rfl
  have hFq : rot R (face q.1) = F := by rw [hf]
  have hx : ∀ z ∈ sqBox Q₀, ‖gnomF F z - F'.u‖ ≤ 1 / 10 := by
    intro z hz
    rw [hF', rot_frameQ_u]
    refine (Defect.gnomF_lip F z _).trans ((pow_two_lt hz).trans (by linarith))
  -- the ball
  set p := coo F' (gnomF F (centre q)) with hp0
  have hcq := centre_mem q
  have hpos : ∀ z ∈ sqBox Q₀, 0 < ⟪gnomF F z, F'.u⟫_ℝ := fun z hz => by
    linarith [inner_near (norm_gnomF F z) (hx z hz)]
  have hgp : gnomF F' p = act R (frameQ q).u := by
    rw [hp0, gnomF_coo (norm_gnomF _ _) (hpos _ (hsub hcq)), ← hFq, ← rot_frameQ_u]; rfl
  have hpn : ‖p‖ ≤ 2 * (1 / 2) ^ J₀ := by
    have := (coo_square (hs30.trans (by norm_num)) R (q := Q₀) (z := centre q) (hsub hcq)).2
    rw [mem_ball_zero_iff] at this; exact this.le
  have hmap : ∀ z ∈ sqBox q, coo F' (gnomF F z) ∈ ball p (3 * s) := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    refine (coo_lip2 (norm_gnomF _ _) (norm_gnomF _ _) (hx z (hsub hz)) (hx _ (hsub hcq))).trans_lt ?_
    have h1 := Defect.gnomF_lip F z (centre q)
    have h2 := pow_two_lt hz
    nlinarith
  obtain ⟨b1, b2, b3⟩ := hUe p (3 * s)
    ((Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)).trans (hJ.1.trans (by linarith)))
    (by have := hJ₀.2; linarith)
  rw [hgp] at b1 b2 b3
  have m1 := enB_mono hN3 hX (act R (frameQ q).u) (r := 20 * (3 * s)) (s := 100 * s) (by linarith)
  have m2 := enB_mono hN3 hX (act R (frameQ q).u) (r := 4 * (3 * s)) (s := 100 * s) (by linarith)
  have en0 : 0 ≤ enQ X R q := m1.1.trans m1.2
  have m1' : enB X (act R (frameQ q).u) (20 * (3 * s)) ≤ enQ X R q := m1.2
  have m2' : enB X (act R (frameQ q).u) (4 * (3 * s)) ≤ enQ X R q := m2.2
  have hbd : δ / 6912 * (3 * s) * (enB X (act R (frameQ q).u) (20 * (3 * s)) + (3 * s) ^ 2) ≤
      δ / 256 * s * (enQ X R q + s ^ 2) := by
    calc _ ≤ δ / 6912 * (3 * s) * (9 * enQ X R q + (3 * s) ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have hvol : volume (ball p (3 * s)) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F'
  have hUm : Measurable fun x => U (coo F' x) := hU.continuous.measurable.comp (measurable_coo F')
  have chart := fun {g : Space → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM : ∀ x, g x ≤ M) =>
    integral_chart (F := F) (F' := F') (S := sqBox q) (S' := ball p (3 * s)) (measurableSet_sqBox q) hvol
      (fun _ hz => sqBox_norm hz) (fun z hz => hpos z (hsub hz)) hmap hg h0 hM
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [(hue z (hsub hz)).1]; exact (hUb _).trans (by linarith)
  · have h1 := chart (g := fun x => |‖U (coo F' x)‖ - 1|) (hUm.norm.sub_const 1).abs (fun _ => abs_nonneg _)
      (M := C + 1) (fun x => by
        refine (abs_sub _ _).trans ?_
        rw [abs_norm, abs_one]; gcongr; exact hUb _)
    simp only [coo_gnomF] at h1
    rw [setIntegral_congr_fun (measurableSet_sqBox q) fun z hz => by rw [(hue z (hsub hz)).1]]
    refine h1.trans ((mul_le_mul_of_nonneg_left (b2.trans hbd) (by norm_num)).trans (le_of_eq ?_))
    ring
  · obtain ⟨M', hM'⟩ := (isCompact_closedBall p (3 * s)).exists_bound_of_continuousOn
      (hU.continuous_fderiv one_ne_zero).norm.continuousOn
    have h1 := chart (g := fun x => min ‖fderiv ℝ U (coo F' x)‖ (max M' 0))
      (((hU.continuous_fderiv one_ne_zero).norm.measurable.comp (measurable_coo F')).min measurable_const)
      (fun _ => le_min (norm_nonneg _) (le_max_right _ _)) (M := max M' 0) (fun x => min_le_right _ _)
    simp only [coo_gnomF] at h1
    have h2 : ∫ z in ball p (3 * s), min ‖fderiv ℝ U z‖ (max M' 0) = ∫ z in ball p (3 * s), ‖fderiv ℝ U z‖ := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => min_eq_left ?_
      have := hM' z (ball_subset_closedBall hz)
      rw [norm_norm] at this; exact this.trans (le_max_left _ _)
    rw [h2] at h1
    have ci : ContinuousOn (fun z => coo F' (gnomF F z)) (sqBox q) := fun z hz =>
      (contDiffAt_coo F F' (hpos z (hsub hz))).continuousAt.continuousWithinAt
    have h3 : ∫ z in sqBox q, ‖fderiv ℝ u z‖ ≤
        ∫ z in sqBox q, 2 * min ‖fderiv ℝ U (coo F' (gnomF F z))‖ (max M' 0) := by
      refine setIntegral_mono_on ((hu.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact
        (isCompact_sqBox q)) ?_ (measurableSet_sqBox q) fun z hz => ?_
      · refine ContinuousOn.integrableOn_compact (isCompact_sqBox q) ?_
        exact continuousOn_const.mul
          (((hU.continuous_fderiv one_ne_zero).norm.min continuous_const).comp_continuousOn ci)
      · refine (hue z (hsub hz)).2.trans ?_
        gcongr
        refine le_min le_rfl ?_
        have := hM' _ (ball_subset_closedBall (hmap z hz))
        rw [norm_norm] at this; exact this.trans (le_max_left _ _)
    rw [integral_const_mul] at h3
    calc _ ≤ 2 * (256 * (C * (enB X (act R (frameQ q).u) (4 * (3 * s)) + δ / 6912 * (3 * s) ^ 2))) := by linarith
      _ ≤ 2 * (256 * (C * (enQ X R q + δ * s ^ 2))) := by
          have : δ / 6912 * (3 * s) ^ 2 ≤ δ * s ^ 2 := by nlinarith [mul_pos hδ (pow_pos hs0 2)]
          gcongr
      _ = _ := by ring
  · have h1 := chart (g := fun x => ‖U (coo F' x) - dir6 X F' x‖) (hUm.sub (measurable_dir6 X F')).norm
      (fun _ => norm_nonneg _) (M := C + M) (fun x => (norm_sub_le _ _).trans (add_le_add (hUb _) (hM x)))
    simp only [coo_gnomF] at h1
    rw [setIntegral_congr_fun (measurableSet_sqBox q) fun z hz => by
      rw [(hue z (hsub hz)).1, gnom, act_gnomF, hFq]]
    refine h1.trans ((mul_le_mul_of_nonneg_left (b1.trans hbd) (by norm_num)).trans (le_of_eq ?_))
    ring

end Paper3.SqrtLimit.S.Al
