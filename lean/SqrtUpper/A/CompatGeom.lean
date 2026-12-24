import SqrtUpper.A.AtlasDef

/-!
# Node A, sub-prop (a), part 1: the kite lemma and the disjointness of squares and diamonds

For the edge `e` with the line coordinate `c` and the parameters `s₀, s₁ = s₀ + 2ε` put
`a = ⟨P,u⟩`, `t` = the coordinate of `P` along the edge (`tt`), `p` = the one across (`pp`), all in the
frame of the face. The *diamond* `dia e` is `|p − c a| + |t − (s₀+ε)a| < ε a`.

* `Ψe_mem_dia`: `Ψe e (x+iy) ∈ dia e` if `|x| < 0.3 min(y, len − y)`; it lies in the
  left square if `x < 0` and in the right one if `x > 0`.
* `dia_unique`: the diamonds of distinct edges are disjoint.
* `sqo_unique`: the open squares are pairwise disjoint.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A3.Compat

open SphericalLogEnergy A P1

/-! ## Scalar part -/

theorem sin_ge {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 4) : 0.98 * y ≤ sin y := by
  have := Real.sin_gt_sub_cube h0
  have h2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  have h3 : y ^ 3 ≤ 1 / 16 * y := by
    have := mul_le_mul_of_nonneg_right h2 h0.le
    linarith [show y ^ 3 = y ^ 2 * y by ring]
  linarith

theorem kite_key {R x c Y q s X : ℝ} (hc : |c| ≤ 1) (hR : 0.99 ≤ R) (hY : 0 < Y) (hY1 : Y ≤ 1 / 4)
    (hxY : |x| < 3 / 10 * Y) (hq : 1 ≤ q) (hs : |s| ≤ 1) (hX : |X| = |x| * (|c| * |s|)) :
    |x| * (1 + c ^ 2) < R * sin Y * q + X := by
  have h1 := sin_ge hY hY1
  have h2 : 0.99 * (0.98 * Y) ≤ R * sin Y := mul_le_mul hR h1 (by positivity) (by linarith)
  have h3 : R * sin Y ≤ R * sin Y * q := le_mul_of_one_le_right (by linarith) hq
  have h4 : |c| * |s| ≤ 1 := mul_le_one₀ hc (abs_nonneg _) hs
  have h5 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).mpr hc
  have h6 := neg_abs_le X
  rw [hX] at h6
  have h7 := abs_nonneg x
  have h8 := mul_le_mul_of_nonneg_left h4 h7
  have h9 := mul_le_mul_of_nonneg_left h5 h7
  linarith

/-- `f₁ = r(R q₀ sin y ± x c s₀)` and `f₂ = r(R q₁ sin(L−y) ± x c s₁)` exceed `|x|/r`. -/
theorem kite_real {R x y L c s₀ s₁ r σ₀ σ₁ a t κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hσ₀ : 0 < σ₀) (h₀ : σ₀ ^ 2 * (1 + c ^ 2 + s₀ ^ 2) = 1)
    (hσ₁ : 0 < σ₁) (h₁ : σ₁ ^ 2 * (1 + c ^ 2 + s₁ ^ 2) = 1)
    (hr : 0 < r)
    (hc : |c| ≤ 1) (hs₀ : |s₀| ≤ 1) (hs₁ : |s₁| ≤ 1)
    (hL1 : σ₁ = cos L * σ₀ - sin L * σ₀ * r * s₀)
    (hL2 : σ₁ * s₁ = cos L * σ₀ * s₀ + sin L * σ₀ * r * (1 + c ^ 2))
    (hR : 0.99 ≤ R) (hy : 0 < y) (hyL : y < L) (hL : L ≤ 1 / 4)
    (hx₀ : |x| < 3 / 10 * y) (hx₁ : |x| < 3 / 10 * (L - y))
    (ha : a = R * (cos y * σ₀ - sin y * σ₀ * r * s₀) - κ * x * r * c)
    (ht : t = R * (cos y * σ₀ * s₀ + sin y * σ₀ * r * (1 + c ^ 2))) :
    |x| * r * (1 + c ^ 2) < t - s₀ * a ∧ |x| * r * (1 + c ^ 2) < s₁ * a - t := by
  have hsig : ∀ {σ s : ℝ}, 0 < σ → σ ^ 2 * (1 + c ^ 2 + s ^ 2) = 1 → 1 ≤ σ⁻¹ := by
    intro σ s h h'
    rw [one_le_inv₀ h]
    nlinarith [sq_nonneg c, sq_nonneg s, sq_nonneg σ, mul_nonneg (sq_nonneg σ) (sq_nonneg c),
      mul_nonneg (sq_nonneg σ) (sq_nonneg s)]
  have hq₀ := hsig hσ₀ h₀
  have hq₁ := hsig hσ₁ h₁
  have e₀ : σ₀ * σ₀⁻¹ = 1 := mul_inv_cancel₀ hσ₀.ne'
  have e₁ : σ₁ * σ₁⁻¹ = 1 := mul_inv_cancel₀ hσ₁.ne'
  set q₀ := σ₀⁻¹
  set q₁ := σ₁⁻¹
  have hq0 : q₀ = σ₀ * (1 + c ^ 2 + s₀ ^ 2) := by linear_combination (-q₀) * h₀ + (σ₀ * (1 + c ^ 2 + s₀ ^ 2)) * e₀
  have hsinL : r * q₁ * sin L = σ₀ * (s₁ - s₀) := by
    have h : sin L * r * q₀ = σ₁ * (s₁ - s₀) := by
      rw [hq0]; linear_combination s₀ * hL1 - hL2
    have h2 : sin L * r = σ₀ * σ₁ * (s₁ - s₀) := by linear_combination σ₀ * h - sin L * r * e₀
    linear_combination q₁ * h2 + σ₀ * (s₁ - s₀) * e₁
  have hcosL : q₁ * cos L = σ₀ * (1 + c ^ 2 + s₀ * s₁) := by
    have h : cos L * q₀ = σ₁ * (1 + c ^ 2 + s₀ * s₁) := by
      rw [hq0]; linear_combination -(1 + c ^ 2) * hL1 - s₀ * hL2
    have h2 : cos L = σ₀ * σ₁ * (1 + c ^ 2 + s₀ * s₁) := by linear_combination σ₀ * h - cos L * e₀
    linear_combination q₁ * h2 + σ₀ * (1 + c ^ 2 + s₀ * s₁) * e₁
  have f₁ : t - s₀ * a = r * (R * sin y * q₀ + κ * x * (c * s₀)) := by
    rw [ha, ht, hq0]; ring
  have f₂ : s₁ * a - t = r * (R * sin (L - y) * q₁ - κ * x * (c * s₁)) := by
    rw [ha, ht, sin_sub]
    linear_combination (-R * cos y) * hsinL + (R * sin y * r) * hcosL
  have hκa : |κ| = 1 := by rcases hκ with h | h <;> simp [h]
  constructor
  · rw [f₁]
    have := kite_key (X := κ * x * (c * s₀)) hc hR hy (by linarith) hx₀ hq₀ hs₀
      (by simp [abs_mul, hκa])
    linarith [mul_lt_mul_of_pos_left this hr]
  · rw [f₂]
    have := kite_key (X := -(κ * x * (c * s₁))) hc hR (sub_pos.mpr hyL) (by linarith) hx₁ hq₁ hs₁
      (by simp [abs_mul, hκa])
    linarith [mul_lt_mul_of_pos_left this hr]

/-! ## Coordinates of `Ψe e z` in the frame of the face -/

theorem comb_u (F : Frame) : F.u = (1 : ℝ) • F.u + (0 : ℝ) • F.v + (0 : ℝ) • F.w := by simp
theorem comb_v (F : Frame) : F.v = (0 : ℝ) • F.u + (1 : ℝ) • F.v + (0 : ℝ) • F.w := by simp
theorem comb_w (F : Frame) : F.w = (0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w := by simp

theorem inner_cross_u (F : Frame) (a b c a' b' c' : ℝ) :
    ⟪cross (a • F.u + b • F.v + c • F.w) (a' • F.u + b' • F.v + c' • F.w), F.u⟫_ℝ =
      b * c' - c * b' := by
  rw [real_inner_comm, inner_cross]
  nth_rw 1 [comb_u F]
  rw [F.triple_comb]; ring

theorem inner_cross_v (F : Frame) (a b c a' b' c' : ℝ) :
    ⟪cross (a • F.u + b • F.v + c • F.w) (a' • F.u + b' • F.v + c' • F.w), F.v⟫_ℝ =
      c * a' - a * c' := by
  rw [real_inner_comm, inner_cross]
  nth_rw 1 [comb_v F]
  rw [F.triple_comb]; ring

theorem inner_cross_w (F : Frame) (a b c a' b' c' : ℝ) :
    ⟪cross (a • F.u + b • F.v + c • F.w) (a' • F.u + b' • F.v + c' • F.w), F.w⟫_ℝ =
      a * b' - b * a' := by
  rw [real_inner_comm, inner_cross]
  nth_rw 1 [comb_w F]
  rw [F.triple_comb]; ring

theorem Ψe_expand {J : ℕ} (e : Edge J) (z : ℂ) : Ψe e z =
    (rad (-z.re) * cos z.im) • e.v1 + (rad (-z.re) * sin z.im) • cross e.nrm e.v1 +
      (-z.re) • e.nrm := by
  rw [Ψe, Frame.Ψ, negI_re, negI_im]; rfl

/-- `P_perp`, the coordinate across the edge. -/
def pp {J : ℕ} (e : Edge J) (P : Space) : ℝ :=
  if e.vert then ⟪P, (face e.f).v⟫_ℝ else ⟪P, (face e.f).w⟫_ℝ

/-- `P_tan`, the coordinate along the edge. -/
def tt {J : ℕ} (e : Edge J) (P : Space) : ℝ :=
  if e.vert then ⟪P, (face e.f).w⟫_ℝ else ⟪P, (face e.f).v⟫_ℝ

/-- `+1` for a vertical edge, `−1` for a horizontal one. -/
def sg {J : ℕ} (e : Edge J) : ℝ := if e.vert then 1 else -1

/-- `σ(s) = (1 + c² + s²)^{−1/2}`. -/
def sig {J : ℕ} (e : Edge J) (s : ℝ) : ℝ := (√(1 + ‖e.pt s‖ ^ 2))⁻¹

theorem sig_pos {J : ℕ} (e : Edge J) (s : ℝ) : 0 < sig e s :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem sig_sq {J : ℕ} (e : Edge J) (s : ℝ) : sig e s ^ 2 * (1 + e.c ^ 2 + s ^ 2) = 1 := by
  have h : 1 + ‖e.pt s‖ ^ 2 = 1 + e.c ^ 2 + s ^ 2 := by
    rw [normSq_eq]; unfold Edge.pt; split_ifs <;> ring
  rw [sig, inv_pow, Real.sq_sqrt (by positivity), h]
  exact inv_mul_cancel₀ (by positivity)

theorem coords {J : ℕ} (e : Edge J) (z : ℂ) :
    ⟪Ψe e z, (face e.f).u⟫_ℝ = rad (-z.re) * (cos z.im * sig e e.s0 -
        sin z.im * sig e e.s0 * e.r * e.s0) - sg e * z.re * e.r * e.c ∧
    tt e (Ψe e z) = rad (-z.re) * (cos z.im * sig e e.s0 * e.s0 +
        sin z.im * sig e e.s0 * e.r * (1 + e.c ^ 2)) ∧
    pp e (Ψe e z) - e.c * ⟪Ψe e z, (face e.f).u⟫_ℝ = sg e * z.re * e.r * (1 + e.c ^ 2) := by
  rw [Ψe_expand]
  unfold tt pp sg sig Edge.v1 Edge.nrm gnom gnomF Edge.pt
  cases hv : e.vert
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [inner_add_left (_ + _) (_ : Space), inner_add_left (_ • _) (_ • _),
        inner_smul_left (cross _ _), inner_cross_u, inner_cross_v, inner_cross_w,
        inner_smul_left, Frame.uu, Frame.vv, Frame.ww, Frame.uv, Frame.uw, Frame.vw,
        real_inner_comm (face e.f).u (face e.f).v, real_inner_comm (face e.f).u (face e.f).w,
        real_inner_comm (face e.f).v (face e.f).w, RCLike.conj_to_real]
      ring

/-! ## The kite lemma -/

theorem grid_abs {J k : ℕ} (hk : k ≤ 2 ^ J) : |-1 + 2 * (k : ℝ) / 2 ^ J| ≤ 1 := by
  have h1 : (k : ℝ) / 2 ^ J ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ J := by positivity
  rw [abs_le, mul_div_assoc]; constructor <;> linarith

theorem c_abs {J : ℕ} (e : Edge J) : |e.c| ≤ 1 := grid_abs e.m.isLt.le

theorem s0_abs {J : ℕ} (e : Edge J) : |e.s0| ≤ 1 := grid_abs e.k.isLt.le

theorem s1_abs {J : ℕ} (e : Edge J) : |e.s1| ≤ 1 := by
  have := grid_abs (J := J) (k := e.k + 1) e.k.isLt
  rw [Edge.s1, Edge.s0]
  push_cast at this
  convert this using 2
  ring

theorem s1_eq {J : ℕ} (e : Edge J) : e.s1 = e.s0 + 2 * eps J := by rw [Edge.s1, eps_eq]; ring

/-- The diamond of `e`. -/
def dia {J : ℕ} (e : Edge J) : Set Space :=
  {P | 0 < ⟪P, (face e.f).u⟫_ℝ ∧
    |pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ| + |tt e P - (e.s0 + eps J) * ⟪P, (face e.f).u⟫_ℝ| <
      eps J * ⟪P, (face e.f).u⟫_ℝ}

theorem v2_coords {J : ℕ} (e : Edge J) :
    ⟪e.v2, (face e.f).u⟫_ℝ = sig e e.s1 ∧ tt e e.v2 = sig e e.s1 * e.s1 := by
  refine ⟨inner_gnomF_u _ _, ?_⟩
  unfold tt Edge.v2 gnom
  have h := inner_gnomF_v (face e.f) (e.pt e.s1)
  have h' := inner_gnomF_w (face e.f) (e.pt e.s1)
  split_ifs with hv
  · rw [h', sig]; simp [Edge.pt, hv]
  · rw [h, sig]; simp [Edge.pt, hv]

theorem kite_ineq {J : ℕ} (hJ : 4 ≤ J) (e : Edge J) {z : ℂ} (hy : 0 < z.im) (hyL : z.im < e.len)
    (hx₀ : |z.re| < 3 / 10 * z.im) (hx₁ : |z.re| < 3 / 10 * (e.len - z.im)) :
    |z.re| * e.r * (1 + e.c ^ 2) < tt e (Ψe e z) - e.s0 * ⟪Ψe e z, (face e.f).u⟫_ℝ ∧
    |z.re| * e.r * (1 + e.c ^ 2) < e.s1 * ⟪Ψe e z, (face e.f).u⟫_ℝ - tt e (Ψe e z) := by
  have hL : e.len ≤ 1 / 4 := by linarith [len_le hJ e, eps_le hJ]
  obtain ⟨hu, ht, -⟩ := coords e z
  obtain ⟨hu', ht', -⟩ := coords e (Complex.I * (e.len : ℂ))
  obtain ⟨g1, g2⟩ := v2_coords e
  rw [Ψe_len] at hu' ht'
  rw [g1] at hu'
  rw [g2] at ht'
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, neg_zero,
    show rad 0 = 1 by simp [rad], sub_self] at hu' ht'
  have hR : 0.99 ≤ rad (-z.re) := by
    have h1 : z.re ^ 2 ≤ (1 / 10) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    rw [rad]; apply Real.le_sqrt_of_sq_le; rw [neg_sq]; norm_num at h1 ⊢; linarith
  refine kite_real (κ := sg e) (by unfold sg; split_ifs <;> simp) (sig_pos e e.s0) (sig_sq e e.s0)
    (sig_pos e e.s1) (sig_sq e e.s1) e.r_pos (c_abs e) (s0_abs e) (s1_abs e)
    ?_ ?_ hR hy hyL hL hx₀ hx₁ hu ht
  · linarith
  · linarith

/-- **Kite lemma, (1).** -/
theorem Ψe_mem_dia {J : ℕ} (hJ : 4 ≤ J) (e : Edge J) {z : ℂ} (hy : 0 < z.im) (hyL : z.im < e.len)
    (hx₀ : |z.re| < 3 / 10 * z.im) (hx₁ : |z.re| < 3 / 10 * (e.len - z.im)) :
    Ψe e z ∈ dia e := by
  obtain ⟨h1, h2⟩ := kite_ineq hJ e hy hyL hx₀ hx₁
  obtain ⟨-, -, h3⟩ := coords e z
  have hε := eps_pos J
  have hr := e.r_pos
  have h0 : 0 ≤ |z.re| * e.r * (1 + e.c ^ 2) := by positivity
  rw [s1_eq] at h2
  have ha : 0 < ⟪Ψe e z, (face e.f).u⟫_ℝ := by
    by_contra h
    have := mul_nonneg hε.le (sub_nonneg.mpr (not_lt.mp h))
    linarith
  refine ⟨ha, ?_⟩
  have h4 : |sg e * z.re * e.r * (1 + e.c ^ 2)| = |z.re| * e.r * (1 + e.c ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < 1 + e.c ^ 2)]
    unfold sg; split_ifs <;> simp
  rw [h3, h4, ← lt_sub_iff_add_lt', abs_lt]
  constructor <;> linarith

theorem centre_re' {J : ℕ} (q : Sq J) : (centre q).re = -1 + (2 * (q.2.1 : ℝ) + 1) * eps J := by
  rw [centre_re, eps_eq]; ring

theorem centre_im' {J : ℕ} (q : Sq J) : (centre q).im = -1 + (2 * (q.2.2 : ℝ) + 1) * eps J := by
  rw [centre_im, eps_eq]; ring

theorem c_eq {J : ℕ} (e : Edge J) : e.c = -1 + 2 * (e.m : ℝ) * eps J := by
  rw [Edge.c, eps_eq]; ring

theorem s0_eq {J : ℕ} (e : Edge J) : e.s0 = -1 + 2 * (e.k : ℝ) * eps J := by
  rw [Edge.s0, eps_eq]; ring

theorem mPred_cast {J : ℕ} (e : Edge J) : ((e.mPred : ℕ) : ℝ) = e.m - 1 := by
  have := e.pos
  rw [Edge.mPred]; push_cast [Nat.cast_sub (show 1 ≤ (e.m : ℕ) from this)]; ring

theorem mem_sqo_of_dia {J : ℕ} (e : Edge J) {P : Space} (hP : P ∈ dia e) :
    (0 < sg e * (e.c * ⟪P, (face e.f).u⟫_ℝ - pp e P) → P ∈ sqo e.left) ∧
    (0 < sg e * (pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ) → P ∈ sqo e.right) := by
  obtain ⟨ha, hd⟩ := hP
  have hε := eps_pos J
  have a1 := abs_nonneg (pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ)
  have a2 := abs_nonneg (tt e P - (e.s0 + eps J) * ⟪P, (face e.f).u⟫_ℝ)
  have b1 := abs_lt.mp (show |pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ| <
    eps J * ⟪P, (face e.f).u⟫_ℝ by linarith)
  have b2 := abs_lt.mp (show |tt e P - (e.s0 + eps J) * ⟪P, (face e.f).u⟫_ℝ| <
    eps J * ⟪P, (face e.f).u⟫_ℝ by linarith)
  have hm := mPred_cast e
  rw [c_eq] at b1 ⊢
  rw [s0_eq] at b2
  unfold pp tt sg at *
  unfold Edge.left Edge.right sqo
  cases hv : e.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at b1 b2 ⊢ <;>
    refine ⟨fun h => ⟨ha, ?_, ?_⟩, fun h => ⟨ha, ?_, ?_⟩⟩ <;>
    simp only [centre_re', centre_im', hm] <;> rw [abs_lt] <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **Kite lemma, (1)**, the sides. -/
theorem Ψe_mem_sqo {J : ℕ} (hJ : 4 ≤ J) (e : Edge J) {z : ℂ} (hy : 0 < z.im) (hyL : z.im < e.len)
    (hx₀ : |z.re| < 3 / 10 * z.im) (hx₁ : |z.re| < 3 / 10 * (e.len - z.im)) :
    (z.re < 0 → Ψe e z ∈ sqo e.left) ∧ (0 < z.re → Ψe e z ∈ sqo e.right) := by
  have hd := mem_sqo_of_dia e (Ψe_mem_dia hJ e hy hyL hx₀ hx₁)
  obtain ⟨-, -, h3⟩ := coords e z
  have hr := e.r_pos
  have hs : sg e * sg e = 1 := by unfold sg; split_ifs <;> norm_num
  have h4 : sg e * (pp e (Ψe e z) - e.c * ⟪Ψe e z, (face e.f).u⟫_ℝ) =
      z.re * (e.r * (1 + e.c ^ 2)) := by
    rw [h3]; linear_combination z.re * e.r * (1 + e.c ^ 2) * hs
  have hp : 0 < e.r * (1 + e.c ^ 2) := by positivity
  refine ⟨fun h => hd.1 ?_, fun h => hd.2 ?_⟩
  · have := mul_neg_of_neg_of_pos h hp
    linarith
  · rw [h4]; exact mul_pos h hp

/-! ## Uniqueness of the face -/

/-- The open cone over the face `f`. -/
def cone (f : Fin 6) : Set Space :=
  {P | |⟪P, (face f).v⟫_ℝ| < ⟪P, (face f).u⟫_ℝ ∧ |⟪P, (face f).w⟫_ℝ| < ⟪P, (face f).u⟫_ℝ}

theorem cone_unique {f f' : Fin 6} {P : Space} (h : P ∈ cone f) (h' : P ∈ cone f') : f = f' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  rw [abs_lt] at h1 h2 h3 h4
  by_contra hne
  revert hne h1 h2 h3 h4
  simp only [inner3, face, P1.frameOf, cross0, cross1, cross2]
  fin_cases f <;> fin_cases f' <;> simp [faceU, faceW, e0, e1, e2] <;> intros <;> linarith

theorem abs_lt_of {t s a δ : ℝ} (ha : 0 < a) (h : |t - s * a| < δ * a) (hs : |s| ≤ 1 - δ) :
    |t| < a := by
  rw [abs_lt] at h ⊢
  rw [abs_le] at hs
  have h1 := mul_le_mul_of_nonneg_right hs.1 ha.le
  have h2 := mul_le_mul_of_nonneg_right hs.2 ha.le
  constructor <;> linarith [h.1, h.2]

theorem odd_abs {J k : ℕ} (hk : k < 2 ^ J) : |-1 + (2 * (k : ℝ) + 1) * eps J| ≤ 1 - eps J := by
  have h1 : (k : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast hk
  have h2 := eps_pos J
  have h3 := mul_le_mul_of_nonneg_right h1 h2.le
  have h4 := eps_mul J
  have h5 : 0 ≤ (k : ℝ) * eps J := by positivity
  rw [abs_le]; constructor <;> linarith

theorem c_abs' {J : ℕ} (e : Edge J) : |e.c| ≤ 1 - eps J := by
  have h1 : ((e.m : ℕ) : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast e.m.isLt
  have h0 : (1 : ℝ) ≤ (e.m : ℕ) := by exact_mod_cast e.pos
  have h2 := eps_pos J
  have h3 := mul_le_mul_of_nonneg_right h1 h2.le
  have h3' := mul_le_mul_of_nonneg_right h0 h2.le
  have h4 := eps_mul J
  rw [c_eq, abs_le]; constructor <;> linarith

theorem sqo_sub_cone {J : ℕ} (q : Sq J) : sqo q ⊆ cone q.1 := by
  rintro P ⟨ha, h1, h2⟩
  rw [centre_re'] at h1
  rw [centre_im'] at h2
  exact ⟨abs_lt_of ha h1 (odd_abs q.2.1.isLt), abs_lt_of ha h2 (odd_abs q.2.2.isLt)⟩

theorem dia_sub_cone {J : ℕ} (e : Edge J) : dia e ⊆ cone e.f := by
  rintro P ⟨ha, hd⟩
  have a1 := abs_nonneg (pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ)
  have a2 := abs_nonneg (tt e P - (e.s0 + eps J) * ⟪P, (face e.f).u⟫_ℝ)
  have b1 := abs_lt_of ha (show |pp e P - e.c * ⟪P, (face e.f).u⟫_ℝ| <
    eps J * ⟪P, (face e.f).u⟫_ℝ by linarith) (c_abs' e)
  have b2 := abs_lt_of ha (show |tt e P - (e.s0 + eps J) * ⟪P, (face e.f).u⟫_ℝ| <
    eps J * ⟪P, (face e.f).u⟫_ℝ by linarith)
    (by rw [s0_eq]; convert odd_abs e.k.isLt using 2; ring)
  unfold pp tt at *
  cases hv : e.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at b1 b2
  · exact ⟨b2, b1⟩
  · exact ⟨b1, b2⟩

/-! ## Disjointness -/

/-- Two real multiples of `ε a` closer than `2` with integer factors of the same parity. -/
theorem int_close {ε a t : ℝ} (hε : 0 < ε) (ha : 0 < a) {m n : ℤ}
    (h1 : |t - (-1 + (m : ℝ) * ε) * a| < ε * a) (h2 : |t - (-1 + (n : ℝ) * ε) * a| < ε * a) :
    |m - n| ≤ 1 := by
  have hp := mul_pos hε ha
  rw [abs_lt] at h1 h2
  have h3 : ((m : ℝ) - n) * (ε * a) < 2 * (ε * a) := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : (-2 : ℝ) * (ε * a) < ((m : ℝ) - n) * (ε * a) := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : m - n < 2 := by exact_mod_cast lt_of_mul_lt_mul_right h3 hp.le
  have h6 : -2 < m - n := by exact_mod_cast lt_of_mul_lt_mul_right h4 hp.le
  rw [abs_le]; constructor <;> omega

theorem sqo_unique {J : ℕ} {q q' : Sq J} {P : Space} (h : P ∈ sqo q) (h' : P ∈ sqo q') :
    q = q' := by
  have hf := cone_unique (sqo_sub_cone q h) (sqo_sub_cone q' h')
  obtain ⟨f, k, l⟩ := q
  obtain ⟨f', k', l'⟩ := q'
  simp only at hf
  subst hf
  obtain ⟨ha, h1, h2⟩ := h
  obtain ⟨-, h3, h4⟩ := h'
  rw [centre_re'] at h1 h3
  rw [centre_im'] at h2 h4
  have e1 := int_close (eps_pos J) ha (m := 2 * (k : ℕ) + 1) (n := 2 * (k' : ℕ) + 1)
    (by push_cast; exact h1) (by push_cast; exact h3)
  have e2 := int_close (eps_pos J) ha (m := 2 * (l : ℕ) + 1) (n := 2 * (l' : ℕ) + 1)
    (by push_cast; exact h2) (by push_cast; exact h4)
  rw [abs_le] at e1 e2
  have e3 : k = k' := Fin.ext (by omega)
  have e4 : l = l' := Fin.ext (by omega)
  rw [e3, e4]

/-- The same for two coordinates with the `L¹` distance. -/
theorem int_close2 {ε a s t : ℝ} (hε : 0 < ε) (ha : 0 < a) {m n m' n' : ℤ}
    (h1 : |s - (-1 + (m : ℝ) * ε) * a| + |t - (-1 + (n : ℝ) * ε) * a| < ε * a)
    (h2 : |s - (-1 + (m' : ℝ) * ε) * a| + |t - (-1 + (n' : ℝ) * ε) * a| < ε * a) :
    (m - m' + (n - n') ≤ 1 ∧ m - m' - (n - n') ≤ 1) ∧
      -(m - m') + (n - n') ≤ 1 ∧ -(m - m') - (n - n') ≤ 1 := by
  have hp := mul_pos hε ha
  have h3 : |((m : ℝ) - m') * (ε * a)| ≤
      |s - (-1 + (m : ℝ) * ε) * a| + |s - (-1 + (m' : ℝ) * ε) * a| := by
    have := abs_sub (s - (-1 + (m' : ℝ) * ε) * a) (s - (-1 + (m : ℝ) * ε) * a)
    rw [show ((m : ℝ) - m') * (ε * a) =
      s - (-1 + (m' : ℝ) * ε) * a - (s - (-1 + (m : ℝ) * ε) * a) by ring]
    linarith
  have h4 : |((n : ℝ) - n') * (ε * a)| ≤
      |t - (-1 + (n : ℝ) * ε) * a| + |t - (-1 + (n' : ℝ) * ε) * a| := by
    have := abs_sub (t - (-1 + (n' : ℝ) * ε) * a) (t - (-1 + (n : ℝ) * ε) * a)
    rw [show ((n : ℝ) - n') * (ε * a) =
      t - (-1 + (n' : ℝ) * ε) * a - (t - (-1 + (n : ℝ) * ε) * a) by ring]
    linarith
  rw [abs_mul, abs_of_pos hp] at h3 h4
  have h5 : (|(m : ℝ) - m'| + |(n : ℝ) - n'|) * (ε * a) < 2 * (ε * a) := by linarith
  have h6 : |m - m'| + |n - n'| < 2 := by exact_mod_cast lt_of_mul_lt_mul_right h5 hp.le
  have a1 := le_abs_self (m - m')
  have a2 := neg_abs_le (m - m')
  have a3 := le_abs_self (n - n')
  have a4 := neg_abs_le (n - n')
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Kite lemma, (2).** -/
theorem dia_unique {J : ℕ} {e e' : Edge J} {P : Space} (h : P ∈ dia e) (h' : P ∈ dia e') :
    e = e' := by
  have hf := cone_unique (dia_sub_cone e h) (dia_sub_cone e' h')
  obtain ⟨f, v, m, k, hm⟩ := e
  obtain ⟨f', v', m', k', hm'⟩ := e'
  simp only at hf
  subst hf
  obtain ⟨ha, h1⟩ := h
  obtain ⟨-, h2⟩ := h'
  rw [c_eq, s0_eq] at h1 h2
  unfold pp tt at h1 h2
  simp only at h1 h2 ha
  have hε := eps_pos J
  have aux : ∀ (n : ℕ), -1 + 2 * (n : ℝ) * eps J + eps J = -1 + ((2 * (n : ℤ) + 1 : ℤ) : ℝ) * eps J := by
    intro n; push_cast; ring
  have aux' : ∀ (n : ℕ), -1 + 2 * (n : ℝ) * eps J = -1 + ((2 * (n : ℤ) : ℤ) : ℝ) * eps J := by
    intro n; push_cast; ring
  rw [aux, aux'] at h1 h2
  cases v <;> cases v' <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
  · have := int_close2 hε ha h1 h2
    have h3 : m = m' ∧ k = k' := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    obtain ⟨rfl, rfl⟩ := h3; rfl
  · rw [add_comm] at h2
    have := int_close2 hε ha h1 h2
    omega
  · rw [add_comm] at h2
    have := int_close2 hε ha h1 h2
    omega
  · have := int_close2 hε ha h1 h2
    have h3 : m = m' ∧ k = k' := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    obtain ⟨rfl, rfl⟩ := h3; rfl

theorem left_ne_right {J : ℕ} (e : Edge J) : e.left ≠ e.right := by
  have h := e.pos
  intro h'
  have h1 : e.mPred = e.m := by
    unfold Edge.left Edge.right at h'
    split_ifs at h'
    · exact (Prod.mk.inj (Prod.mk.inj h').2).1
    · exact ((Prod.mk.inj (Prod.mk.inj h').2).2).symm
  have h2 := congrArg Fin.val h1
  simp only [Edge.mPred] at h2
  omega

end Paper3.SqrtUpper.A3.Compat
