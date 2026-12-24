import SqrtLimit.S.WriteGeom
import SqrtLimit.S.Cell

/-!
# Node S, sub-node (Fa): the geometry of a fan

The circles go through one point `P` of the circle of `E`, at distance `6h` from a deep point `p₀` of the square
(`h = 2^{−J}`), and are turned there by `δ_i = τ + i g`.

* `phase`, `deep_ball`: a point of a circle; a neighbourhood of `p₀` lies in the cone over the square;
* `arcLen_turn`: the turned circle is not much longer in the square (convexity: shrink towards `p₀`);
* `side_meas`: a function that is affine in face coordinates and vanishes at `p₀` is small only on a small part of the sides;
* `small_ge`: both parts of the boundary have length `≥ 2h/n`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (Closed mem_cellS_iff closed_iff)
open Paper3.SqrtLimit.U.CubeMis

variable {J : ℕ}

theorem phase (E : Frame) {x : Space} (hx : ‖x‖ = 1) (hv : ⟪x, E.v⟫_ℝ = 0) : ∃ φ, x = cp E φ := by
  set a := ⟪x, E.u⟫_ℝ with ha
  set c := ⟪x, E.w⟫_ℝ with hc
  have hac : a ^ 2 + c ^ 2 = 1 := by
    have := Defect.frame_sq E hx
    rw [hv] at this; linarith
  have hz : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
    have := normSq_eq (⟨a, c⟩ : ℂ)
    simp only at this
    rw [hac] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have h0 : (⟨a, c⟩ : ℂ) ≠ 0 := by rw [← norm_pos_iff, hz]; norm_num
  refine ⟨Complex.arg ⟨a, c⟩, ?_⟩
  have := E.expand x
  rw [hv, zero_smul, add_zero] at this
  rw [cp, Complex.cos_arg h0, Complex.sin_arg, hz, div_one, div_one]; exact this

/-- A neighbourhood of a deep point lies in the cone over the square. -/
theorem deep_ball {n : ℕ} (hn : 8 ≤ n) {q : Sq J} {z : ℂ} (hz : z ∈ inner n q) {e : Space}
    (he : ‖e‖ ≤ (1 / 2) ^ J / (6 * n)) : Closed q (gnom q.1 z + e) := by
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hεh : eps J = h := rfl
  have h1h : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hzQ : z ∈ sqBox q := by
    have : (1 - 1 / (n : ℝ)) * h ≤ 1 / 2 ^ J := by
      rw [show (1 : ℝ) / 2 ^ J = h by rw [hh, div_pow, one_pow]]
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    exact ⟨hz.1.trans this, hz.2.trans this⟩
  set s := (√(1 + ‖z‖ ^ 2))⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs1 : 1 / 2 ≤ s := by
    have := closed_u_sq' hzQ
    nlinarith
  have hin : ∀ v : Space, ‖v‖ = 1 → |⟪e, v⟫_ℝ| ≤ ‖e‖ := fun v hv => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
  have he6 : 6 * ‖e‖ ≤ h / n := by
    rw [le_div_iff₀ (by positivity)] at he
    rw [le_div_iff₀ hn0]; linarith
  have key : ∀ (v : Space) (t c : ℝ), ‖v‖ = 1 → ⟪gnom q.1 z, v⟫_ℝ = s * t → |t - c| ≤ (1 - 1 / n) * h → |c| ≤ 1 →
      |⟪gnom q.1 z + e, v⟫_ℝ - c * ⟪gnom q.1 z + e, (face q.1).u⟫_ℝ| ≤ eps J * ⟪gnom q.1 z + e, (face q.1).u⟫_ℝ := by
    intro v t c hv hvz ht hc
    have hu : ⟪gnom q.1 z, (face q.1).u⟫_ℝ = s := by rw [gnom, inner_gnomF_u]
    rw [inner_add_left, inner_add_left, hvz, hu, hεh]
    have h1 := hin v hv
    have h2 := hin (face q.1).u (norm_u _)
    have e1 : s * t + ⟪e, v⟫_ℝ - c * (s + ⟪e, (face q.1).u⟫_ℝ) = s * (t - c) + (⟪e, v⟫_ℝ - c * ⟪e, (face q.1).u⟫_ℝ) := by ring
    rw [e1]
    have h3 : |s * (t - c)| ≤ s * ((1 - 1 / n) * h) := by rw [abs_mul, abs_of_pos hs0]; gcongr
    have h4 : |⟪e, v⟫_ℝ - c * ⟪e, (face q.1).u⟫_ℝ| ≤ 2 * ‖e‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have : |c| * |⟪e, (face q.1).u⟫_ℝ| ≤ 1 * ‖e‖ := by gcongr
      linarith
    have h5 : -‖e‖ ≤ ⟪e, (face q.1).u⟫_ℝ := (abs_le.1 h2).1
    have h6 : h * -‖e‖ ≤ h * ⟪e, (face q.1).u⟫_ℝ := by gcongr
    have h7 : h * ‖e‖ ≤ 1 * ‖e‖ := by gcongr
    have h8 : 1 / 2 * (h / n) ≤ s * (h / n) := by gcongr
    have e2 : s * ((1 - 1 / n) * h) = s * h - s * (h / n) := by ring
    refine (abs_add_le _ _).trans ?_
    linarith
  have hc1 := odd_abs (J := J) q.2.1.isLt
  have hc2 := odd_abs (J := J) q.2.2.isLt
  rw [← centre_re' q] at hc1
  rw [← centre_im' q] at hc2
  have hε := eps_pos J
  rw [closed_iff]
  exact ⟨key _ z.re _ (norm_v _) (by rw [gnom, inner_gnomF_v]) hz.1 (by linarith),
    key _ z.im _ (norm_w _) (by rw [gnom, inner_gnomF_w]) hz.2 (by linarith)⟩
where
  closed_u_sq' {q : Sq J} {z : ℂ} (hz : z ∈ sqBox q) : 1 / 3 ≤ ((√(1 + ‖z‖ ^ 2))⁻¹) ^ 2 := by
    have hu : ⟪gnom q.1 z, (face q.1).u⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ := by rw [gnom, inner_gnomF_u]
    rw [← hu]
    have n1 : ‖gnom q.1 z‖ = 1 := index_close.norm_gnomU _ _
    exact U.Skel.closed_u_sq n1 ((mem_cellS_iff q n1).1 ⟨z, hz, rfl⟩)

/-! ## The turned circles -/

/-- The frame at the point `cp E ψ` of the circle, turned by `δ`: `.v = cos δ · E.v + sin δ · (tangent)`. -/
def tF (E : Frame) (ψ δ : ℝ) : Frame :=
  Frame.ofOrtho (cp E ψ) (cos δ • E.v + sin δ • cp E (ψ + π / 2)) (-sin δ • E.v + cos δ • cp E (ψ + π / 2))
    (by rw [real_inner_self_eq_norm_sq, norm_cp]; norm_num)
    (by
      have h1 : ⟪E.v, cp E (ψ + π / 2)⟫_ℝ = 0 := by rw [real_inner_comm, inner_cp, E.uv, real_inner_comm, E.vw]; ring
      have h2 : ⟪cp E (ψ + π / 2), cp E (ψ + π / 2)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_cp]; norm_num
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h2, E.vv, h1,
        real_inner_comm E.v (cp E (ψ + π / 2))]
      have := sin_sq_add_cos_sq δ; nlinarith)
    (by
      have h1 : ⟪E.v, cp E (ψ + π / 2)⟫_ℝ = 0 := by rw [real_inner_comm, inner_cp, E.uv, real_inner_comm, E.vw]; ring
      have h2 : ⟪cp E (ψ + π / 2), cp E (ψ + π / 2)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_cp]; norm_num
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h2, E.vv, h1,
        real_inner_comm E.v (cp E (ψ + π / 2))]
      have := sin_sq_add_cos_sq δ; nlinarith)
    (by
      have h1 : ⟪cp E ψ, E.v⟫_ℝ = 0 := by rw [inner_cp, E.uv, real_inner_comm, E.vw]; ring
      have h2 : ⟪cp E ψ, cp E (ψ + π / 2)⟫_ℝ = 0 := by rw [inner_cp_cp]; simp
      rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2]; ring)
    (by
      have h1 : ⟪cp E ψ, E.v⟫_ℝ = 0 := by rw [inner_cp, E.uv, real_inner_comm, E.vw]; ring
      have h2 : ⟪cp E ψ, cp E (ψ + π / 2)⟫_ℝ = 0 := by rw [inner_cp_cp]; simp
      rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2]; ring)
    (by
      have h1 : ⟪E.v, cp E (ψ + π / 2)⟫_ℝ = 0 := by rw [real_inner_comm, inner_cp, E.uv, real_inner_comm, E.vw]; ring
      have h2 : ⟪cp E (ψ + π / 2), cp E (ψ + π / 2)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_cp]; norm_num
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h2, E.vv, h1,
        real_inner_comm E.v (cp E (ψ + π / 2))]
      ring)
    (by
      have e1 : cp E ψ = cos ψ • E.u + (0 : ℝ) • E.v + sin ψ • E.w := by simp [cp]
      have e2 : cos δ • E.v + sin δ • cp E (ψ + π / 2) =
          (-(sin δ * sin ψ)) • E.u + cos δ • E.v + (sin δ * cos ψ) • E.w := by
        rw [cp, cos_add_pi_div_two, sin_add_pi_div_two]; module
      have e3 : -sin δ • E.v + cos δ • cp E (ψ + π / 2) =
          (-(cos δ * sin ψ)) • E.u + (-sin δ) • E.v + (cos δ * cos ψ) • E.w := by
        rw [cp, cos_add_pi_div_two, sin_add_pi_div_two]; module
      rw [e1, e2, e3, E.triple_comb]
      have h1 := sin_sq_add_cos_sq δ
      have h2 := sin_sq_add_cos_sq ψ
      linear_combination (sin ψ ^ 2 + cos ψ ^ 2) * h1 + h2)

theorem tF_u (E : Frame) (ψ δ : ℝ) : (tF E ψ δ).u = cp E ψ := rfl
theorem tF_v (E : Frame) (ψ δ : ℝ) : (tF E ψ δ).v = cos δ • E.v + sin δ • cp E (ψ + π / 2) := rfl
theorem tF_w (E : Frame) (ψ δ : ℝ) : (tF E ψ δ).w = -sin δ • E.v + cos δ • cp E (ψ + π / 2) := rfl

theorem cp_add (E : Frame) (φ s : ℝ) : cp E (φ + s) = cos s • cp E φ + sin s • cp E (φ + π / 2) := by
  simp only [cp, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  module

theorem inner_tF_v (E : Frame) (ψ δ : ℝ) (x : Space) :
    ⟪x, (tF E ψ δ).v⟫_ℝ = cos δ * ⟪x, E.v⟫_ℝ + sin δ * ⟪x, cp E (ψ + π / 2)⟫_ℝ := by
  rw [tF_v, inner_add_right, inner_smul_right, inner_smul_right]

/-- The angle of the turned normal. -/
theorem angle_tF (G E : Frame) (ψ : ℝ) {δ r : ℝ} (hδ : |δ| ≤ 1) (hr : ‖G.u - cp E ψ‖ ≤ r) :
    misor (angleIn G (tF E ψ δ).v - (angleIn G E.v + δ)) ≤ 160 * r ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  set P := tF E ψ 0 with hP
  have hv0 : P.v = E.v := by rw [hP, tF_v]; simp
  have hw0 : P.w = cp E (ψ + π / 2) := by rw [hP, tF_w]; simp
  have hx : ∀ δ, ⟪(tF E ψ δ).v, cp E ψ⟫_ℝ = 0 := fun δ => by
    have := (tF E ψ δ).uv; rw [real_inner_comm] at this; exact this
  have ha : ∀ δ : ℝ, |δ| ≤ 1 → angleIn P (tF E ψ δ).v = δ := by
    intro δ hδ
    have e : Hol.zE P (tF E ψ δ).v = Complex.exp ((δ : ℂ) * Complex.I) := by
      have h1 : (tF E ψ δ).v = cos δ • P.v + sin δ • P.w := by rw [hv0, hw0, tF_v]
      rw [h1, Hol.zE_add, Hol.zE_smul, Hol.zE_smul]
      apply Complex.ext
      · simp only [Hol.zE, Complex.add_re, Complex.re_ofReal_mul, P.vv, Complex.exp_ofReal_mul_I_re]
        rw [real_inner_comm, P.vw]; ring
      · simp only [Hol.zE, Complex.add_im, Complex.im_ofReal_mul, P.ww, P.vw, Complex.exp_ofReal_mul_I_im]; ring
    rw [angleIn_eq, e, Complex.arg_exp_mul_I, toIocMod_eq_self]
    have := abs_le.1 hδ
    constructor <;> linarith [pi_gt_three]
  have hPu : ‖P.u - cp E ψ‖ ≤ r := by rw [hP, tF_u, sub_self, norm_zero]; exact hr0
  obtain ⟨k, hk⟩ := exists_angle (G := G) (G' := P) (hit (tF E ψ δ)) (hx δ) hr hPu
  obtain ⟨l, hl⟩ := exists_angle (G := G) (G' := P) (hit (tF E ψ 0)) (hx 0) hr hPu
  rw [ha δ hδ] at hk
  rw [ha 0 (by simp)] at hl
  have hv0' : (tF E ψ 0).v = E.v := hv0
  rw [hv0'] at hl
  refine (misor_le _ (-(6 * (k - l)))).trans ?_
  have e : π / 3 * ((-(6 * (k - l)) : ℤ) : ℝ) = -(2 * π * (k - l)) := by push_cast; ring
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [hk.1, hk.2, hl.1, hl.2]
where
  hit (F : Frame) : F.v ≠ 0 := by rw [← norm_pos_iff, norm_v]; norm_num

/-- `sin((1−ε)θ) ≤ (1−t) sin θ cos((1−ε)θ)` for small `θ > 0`, `ε ≥ t + θ²`. -/
theorem trig_shrink {θ t ε : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (ht0 : 0 ≤ t) (ht : t ≤ 1) (he : t + θ ^ 2 ≤ ε) (he1 : ε ≤ 1) :
    sin ((1 - ε) * θ) ≤ (1 - t) * sin θ * cos ((1 - ε) * θ) := by
  have hx0 : 0 ≤ (1 - ε) * θ := mul_nonneg (by linarith) h0.le
  have hε0 : 0 ≤ ε := by nlinarith [sq_nonneg θ]
  have hx1 : (1 - ε) * θ ≤ θ := by nlinarith
  have a1 : sin ((1 - ε) * θ) ≤ (1 - ε) * θ := sin_le hx0
  have a2 : θ - θ ^ 3 / 4 < sin θ := by
    have := sin_gt_sub_cube h0
    have : 0 < θ ^ 3 := by positivity
    linarith
  have a3 := one_sub_sq_div_two_le_cos (x := (1 - ε) * θ)
  have a4 : 1 - θ ^ 2 / 2 ≤ cos ((1 - ε) * θ) := by
    have : ((1 - ε) * θ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    linarith
  have hθ2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have b1 : 0 ≤ (1 - t) * (θ - θ ^ 3 / 4) := by
    have : 0 ≤ θ - θ ^ 3 / 4 := by nlinarith [mul_nonneg h0.le (sq_nonneg θ)]
    exact mul_nonneg (by linarith) this
  have b2 : (1 - t) * (θ - θ ^ 3 / 4) * (1 - θ ^ 2 / 2) ≤ (1 - t) * sin θ * cos ((1 - ε) * θ) := by
    have : (1 - t) * (θ - θ ^ 3 / 4) ≤ (1 - t) * sin θ := mul_le_mul_of_nonneg_left a2.le (by linarith)
    exact mul_le_mul this a4 (by linarith) (b1.trans this)
  refine a1.trans (le_trans ?_ b2)
  have e : (1 - t) * (θ - θ ^ 3 / 4) * (1 - θ ^ 2 / 2) = θ * ((1 - t) * (1 - θ ^ 2 / 4) * (1 - θ ^ 2 / 2)) := by ring
  rw [e, mul_comm (1 - ε)]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have c1 : 1 - θ ^ 2 ≤ (1 - θ ^ 2 / 4) * (1 - θ ^ 2 / 2) := by nlinarith [sq_nonneg θ, sq_nonneg (θ ^ 2)]
  have c2 : (1 - t) * (1 - θ ^ 2) ≤ (1 - t) * ((1 - θ ^ 2 / 4) * (1 - θ ^ 2 / 2)) := mul_le_mul_of_nonneg_left c1 (by linarith)
  nlinarith [mul_nonneg ht0 (sq_nonneg θ)]

set_option maxHeartbeats 4000000 in
/-- **The length of the turned circle in the square.** `s₀` is the parameter of the deep point. -/
theorem arcLen_turn {n : ℕ} (hn : 8 ≤ n) {m : ℝ} (hm : 0 < m) (hnm : 10 ^ 6 * (n * m) ≤ 1) (hh2 : 10 ^ 6 * ((1 / 2 : ℝ) ^ J) ^ 2 ≤ m)
    {q : Sq J} {z : ℂ} (hz : z ∈ inner n q) (E : Frame) {ψ s₀ : ℝ} (hs₀ : |s₀| ≤ 6 * (1 / 2) ^ J)
    (hp : gnom q.1 z = cp E (ψ + s₀)) {δ : ℝ} (hδ : |δ| ≤ 5 * m) :
    arcLen (tF E ψ δ) q ≤ (1 + 10 ^ 4 * (n * m)) * arcLen E q := by
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnm0 : 0 < (n : ℝ) * m := by positivity
  have hmnm : m ≤ n * m := by nlinarith
  have hh1 : h ≤ 1 / 1000 := by
    by_contra hc; push Not at hc
    nlinarith
  set p₀ := cp E (ψ + s₀) with hp₀
  set F := tF E ψ δ with hF
  set t : ℝ := 1000 * (n * m) with ht
  set ε : ℝ := 1001 * (n * m) with hε
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 100 := by rw [ht]; linarith
  have hε1 : ε ≤ 1 / 100 := by rw [hε]; linarith
  have hz' : z ∈ sqBox q := by
    have : (1 - 1 / (n : ℝ)) * (1 / 2) ^ J ≤ 1 / 2 ^ J := by
      rw [show (1 : ℝ) / 2 ^ J = (1 / 2) ^ J by rw [div_pow, one_pow]]
      have h1 : 0 ≤ 1 / (n : ℝ) := by positivity
      have h2 : (0 : ℝ) < (1 / 2) ^ J := by positivity
      nlinarith
    exact ⟨hz.1.trans this, hz.2.trans this⟩
  have hp₀q : p₀ ∈ cellS q := by rw [← hp]; exact ⟨z, hz', rfl⟩
  set τ := cp E (ψ + π / 2) with hτ
  set τ₀ := cp E (ψ + s₀ + π / 2) with hτ₀
  -- the claim: shrink towards `s₀`
  have claim : ∀ s ∈ Ioc (-π) π, cp F s ∈ cellS q →
      s₀ + (1 - ε) * (s - s₀) ∈ Ioc (-π) π ∧ cp E (ψ + (s₀ + (1 - ε) * (s - s₀))) ∈ cellS q := by
    intro s hs hsq
    set y := cp F s with hy
    set x := cp E (ψ + s) with hx
    have ey : y = cos s • cp E ψ + sin s • (-sin δ • E.v + cos δ • τ) := rfl
    have ex : x = cos s • cp E ψ + sin s • τ := cp_add E ψ s
    -- `s` is small
    have d1 : ‖y - p₀‖ ≤ 3 * h := dist_cell hsq hp₀q
    have d2 : ‖p₀ - cp E ψ‖ ≤ 6 * h := by
      have h2 : ‖p₀ - cp E ψ‖ ^ 2 ≤ (6 * h) ^ 2 := by
        rw [norm_sub_sq_real, norm_cp, norm_cp, hp₀, inner_cp_cp, show ψ + s₀ - ψ = s₀ by ring]
        have := one_sub_sq_div_two_le_cos (x := s₀)
        have h3 : s₀ ^ 2 ≤ (6 * h) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs₀ 2
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    have d3 : ‖y - cp E ψ‖ ≤ 9 * h := by
      calc ‖y - cp E ψ‖ = ‖(y - p₀) + (p₀ - cp E ψ)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hsa : |s| ≤ π := abs_le.2 ⟨hs.1.le, hs.2⟩
    have hs15 : |s| ≤ 15 * h := by
      have e1 : ⟪y, cp E ψ⟫_ℝ = cos s := by
        have : ⟪cp F s, F.u⟫_ℝ = cos s := by rw [inner_cp, F.uu, real_inner_comm, F.uw]; ring
        exact this
      have h2 : ‖y - cp E ψ‖ ^ 2 = 2 - 2 * cos s := by
        rw [norm_sub_sq_real, e1, norm_cp, norm_cp]; ring
      have h3 := cos_le_one_sub_mul_cos_sq hsa
      have h4 : ‖y - cp E ψ‖ ^ 2 ≤ (9 * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d3 2
      have h5 : 4 / π ^ 2 * s ^ 2 ≤ 81 * h ^ 2 := by
        have : 4 / π ^ 2 * s ^ 2 = 2 * (2 / π ^ 2 * s ^ 2) := by ring
        rw [this]; nlinarith
      have h6 : s ^ 2 ≤ (15 * h) ^ 2 := by
        have hπ2 : π ^ 2 ≤ 11 := by nlinarith [pi_lt_d2, pi_pos]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
        nlinarith [sq_nonneg h]
      exact abs_le_of_sq_le_sq h6 (by positivity) |> fun h => h
    set θ := s - s₀ with hθ
    have hθ21 : |θ| ≤ 21 * h := (abs_sub _ _).trans (by linarith)
    have hθ2 : θ ^ 2 ≤ n * m := by
      have : θ ^ 2 ≤ (21 * h) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ21 2
      nlinarith [sq_nonneg h]
    have hθh : |θ| ≤ 1 / 2 := by linarith
    constructor
    · -- the parameter stays in the interval
      have h1 : |s₀ + (1 - ε) * θ| ≤ 27 * h := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]
        have : (1 - ε) * |θ| ≤ 1 * |θ| := by
          gcongr
          have : 0 < ε := by positivity
          linarith
        linarith
      have := abs_le.1 h1
      constructor <;> linarith [pi_gt_three]
    -- the points `x` and `y` are close
    have dxy : ‖x - y‖ ≤ 150 * m * h := by
      have e1 : x - y = sin s • (sin δ • E.v + (1 - cos δ) • τ) := by rw [ex, ey]; module
      have h2 : ‖sin δ • E.v + (1 - cos δ) • τ‖ ≤ 10 * m := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_v, norm_cp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        have a1 := abs_sin_le_abs (x := δ)
        have a2 := one_sub_sq_div_two_le_cos (x := δ)
        have a3 := cos_le_one δ
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - cos δ)]
        have a4 : δ ^ 2 ≤ |δ| := by
          rw [← sq_abs]
          have : |δ| ≤ 1 := by linarith
          nlinarith [abs_nonneg δ]
        have a5 := abs_nonneg δ
        linarith
      rw [e1, norm_smul, Real.norm_eq_abs]
      have h3 : |sin s| ≤ 15 * h := (abs_sin_le_abs (x := s)).trans hs15
      calc _ ≤ 15 * h * (10 * m) := by gcongr
        _ = _ := by ring
    -- the convex combination
    have hyC := (mem_cellS_iff q (norm_cp _ _)).1 hsq
    have hpC : Closed q (p₀ + ((1 - t) / t) • (x - y)) := by
      rw [← hp]
      refine deep_ball hn hz ?_
      rw [norm_smul, Real.norm_of_nonneg (by have : 0 ≤ 1 - t := by linarith
                                             positivity)]
      calc (1 - t) / t * ‖x - y‖ ≤ 1 / t * (150 * m * h) := by gcongr; linarith
        _ = 150 / 1000 * (h / n) := by rw [ht]; field_simp
        _ ≤ (1 / 2) ^ J / (6 * n) := by
            rw [← hh, show h / (6 * (n : ℝ)) = 1 / 6 * (h / n) by field_simp]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hvC : ∀ j, ⟪(1 - t) • x + t • p₀, (U.Skel.S q j).w⟫_ℝ ≤ 0 := by
      intro j
      have e1 : (1 - t) • x + t • p₀ = (1 - t) • y + t • (p₀ + ((1 - t) / t) • (x - y)) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne']; module
      rw [e1, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      have a1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - t) (hyC j)
      have a2 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hpC j)
      linarith
    have hp0C := (mem_cellS_iff q (norm_cp _ _)).1 hp₀q
    -- the shrunk point is a positive combination
    have ex2 : x = cos θ • p₀ + sin θ • τ₀ := by
      rw [hx, show ψ + s = ψ + s₀ + θ by rw [hθ]; ring]; exact cp_add E (ψ + s₀) θ
    have eX : cp E (ψ + (s₀ + (1 - ε) * θ)) = cos ((1 - ε) * θ) • p₀ + sin ((1 - ε) * θ) • τ₀ := by
      rw [← add_assoc]; exact cp_add E (ψ + s₀) _
    rw [mem_cellS_iff q (norm_cp _ _)]
    intro j
    rcases eq_or_ne θ 0 with hz0 | hne
    · rw [hz0, mul_zero, add_zero]; exact hp0C j
    set c₀ := (1 - t) * cos θ + t with hc₀
    have hc₀1 : c₀ ≤ 1 := by
      have := cos_le_one θ
      rw [hc₀]; nlinarith
    have hv : (1 - t) • x + t • p₀ = c₀ • p₀ + ((1 - t) * sin θ) • τ₀ := by rw [ex2, hc₀]; module
    have hv2 := hvC j
    rw [hv, inner_add_left, inner_smul_left, inner_smul_left] at hv2
    rw [eX, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real] at hv2 ⊢
    have hp0j := hp0C j
    set A := ⟪p₀, (U.Skel.S q j).w⟫_ℝ
    set B := ⟪τ₀, (U.Skel.S q j).w⟫_ℝ
    have hcos : 0 < cos ((1 - ε) * θ) := cos_pos_of_mem_Ioo (by
      have h1 : |(1 - ε) * θ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]
        have : 0 < ε := by positivity
        nlinarith [abs_nonneg θ]
      have := abs_le.1 h1
      constructor <;> linarith [pi_gt_three])
    have hεt : t + θ ^ 2 ≤ ε := by rw [ht, hε]; linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h1 := trig_shrink (θ := -θ) (t := t) (ε := ε) (by linarith) (by linarith [(abs_le.1 hθh).1]) ht0.le (by linarith)
        (by rw [neg_sq]; exact hεt) (by linarith)
      rw [mul_neg, sin_neg, sin_neg, cos_neg] at h1
      set S := sin ((1 - ε) * θ)
      set D := cos ((1 - ε) * θ)
      have hsθ : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [(abs_le.1 hθh).1, pi_gt_three])
      have hSn : S ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le) (by
        have := abs_le.1 hθh
        nlinarith [pi_gt_three])
      by_contra hc
      push Not at hc
      -- multiply by `(1−t) sin θ < 0`
      have hd : (1 - t) * sin θ < 0 := mul_neg_of_pos_of_neg (by linarith) hsθ
      have k1 : (1 - t) * sin θ * (D * A + S * B) < 0 := mul_neg_of_neg_of_pos hd hc
      have k2 : 0 ≤ S * (c₀ * A + (1 - t) * sin θ * B) := mul_nonneg_of_nonpos_of_nonpos hSn hv2
      have k3 : (1 - t) * sin θ * (D * A + S * B) - S * (c₀ * A + (1 - t) * sin θ * B) =
          ((1 - t) * sin θ * D - S * c₀) * A := by ring
      have k4 : (1 - t) * sin θ * D - S * c₀ ≤ 0 := by nlinarith
      have k5 := mul_nonneg_of_nonpos_of_nonpos k4 hp0j
      linarith
    · have h1 := trig_shrink (θ := θ) (t := t) (ε := ε) hpos (by linarith [(abs_le.1 hθh).2]) ht0.le (by linarith) hεt
        (by linarith)
      set S := sin ((1 - ε) * θ)
      set D := cos ((1 - ε) * θ)
      have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hpos (by linarith [(abs_le.1 hθh).2, pi_gt_three])
      have hSn : 0 ≤ S := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hpos.le) (by
        have := abs_le.1 hθh
        nlinarith [pi_gt_three])
      by_contra hc
      push Not at hc
      have hd : 0 < (1 - t) * sin θ := mul_pos (by linarith) hsθ
      have k1 : 0 < (1 - t) * sin θ * (D * A + S * B) := mul_pos hd hc
      have k2 : S * (c₀ * A + (1 - t) * sin θ * B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSn hv2
      have k3 : (1 - t) * sin θ * (D * A + S * B) - S * (c₀ * A + (1 - t) * sin θ * B) =
          ((1 - t) * sin θ * D - S * c₀) * A := by ring
      have k4 : 0 ≤ (1 - t) * sin θ * D - S * c₀ := by nlinarith
      have k5 := mul_nonpos_of_nonneg_of_nonpos k4 hp0j
      linarith
  -- volumes
  set A' : Set ℝ := {s | s ∈ Ioc (-π) π ∧ cp F s ∈ cellS q} with hA'
  set A : Set ℝ := {s | s ∈ Ioc (-π) π ∧ cp E (ψ + s) ∈ cellS q} with hA
  have e1 : arcLen F q = volume.real A' := rfl
  have e2 : arcLen E q = volume.real A := arcLen_eq E q ψ
  have hAfin : volume A ≠ ⊤ := ((measure_mono fun s (hs : s ∈ A) => hs.1).trans_lt measure_Ioc_lt_top).ne
  have hsub : (AffineMap.homothety s₀ (1 - ε)) '' A' ⊆ A := by
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have := claim s hs1 hs2
    rw [AffineMap.homothety_apply]
    have e : (1 - ε) • (s -ᵥ s₀) +ᵥ s₀ = s₀ + (1 - ε) * (s - s₀) := by
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
    rw [e]; exact this
  have h1 : (1 - ε) * volume.real A' ≤ volume.real A := by
    have h2 := measureReal_mono hsub hAfin
    rw [measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul] at h2
    simp only [Module.finrank_self, pow_one] at h2
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - ε), ENNReal.toReal_ofReal (by linarith)] at h2
    exact h2
  rw [e1, e2]
  have hA0 : 0 ≤ volume.real A' := measureReal_nonneg
  have hA00 : 0 ≤ volume.real A := measureReal_nonneg
  have h3 : 1 ≤ (1 + 10 ^ 4 * (n * m)) * (1 - ε) := by rw [hε]; nlinarith
  calc volume.real A' ≤ (1 + 10 ^ 4 * (n * m)) * (1 - ε) * volume.real A' := le_mul_of_one_le_left hA0 h3
    _ = (1 + 10 ^ 4 * (n * m)) * ((1 - ε) * volume.real A') := by ring
    _ ≤ _ := by gcongr

/-! ## The sides -/

/-- The affine function of `E.v` in face coordinates. -/
def aff (f : Fin 6) (v : Space) (z : ℂ) : ℝ := ⟪(face f).u, v⟫_ℝ + z.re * ⟪(face f).v, v⟫_ℝ + z.im * ⟪(face f).w, v⟫_ℝ

theorem inner_gnom (f : Fin 6) (v : Space) (z : ℂ) : ⟪gnom f z, v⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * aff f v z := by
  rw [gnom, gnomF, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, aff]
  simp only [RCLike.conj_to_real]; ring

theorem fac_bounds {q : Sq J} {z : ℂ} (hz : z ∈ sqBox q) : 1 / 2 ≤ (√(1 + ‖z‖ ^ 2))⁻¹ ∧ (√(1 + ‖z‖ ^ 2))⁻¹ ≤ 1 := by
  have h1 := deep_ball.closed_u_sq' hz
  have h0 : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨by nlinarith, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖]))⟩

/-- The point of the side in face coordinates. -/
def zS (q : Sq J) (k : Fin 4) (t : ℝ) : ℂ :=
  centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k

theorem zS_re (q : Sq J) (t : ℝ) : (zS q 0 t).re = (centre q).re + (1 / 2) ^ J ∧ (zS q 1 t).re = (centre q).re - (1 / 2) ^ J ∧
    (zS q 2 t).re = (centre q).re + (1 / 2) ^ J * t ∧ (zS q 3 t).re = (centre q).re + (1 / 2) ^ J * t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [zS, Complex.add_re, Complex.re_ofReal_mul]
  · change _ + _ * (1 : ℝ) = _; ring
  · change _ + _ * (-1 : ℝ) = _; ring
  · rfl
  · rfl

theorem zS_im (q : Sq J) (t : ℝ) : (zS q 0 t).im = (centre q).im + (1 / 2) ^ J * t ∧
    (zS q 1 t).im = (centre q).im + (1 / 2) ^ J * t ∧ (zS q 2 t).im = (centre q).im + (1 / 2) ^ J ∧
    (zS q 3 t).im = (centre q).im - (1 / 2) ^ J := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [zS, Complex.add_im, Complex.im_ofReal_mul]
  · rfl
  · rfl
  · change _ + _ * (1 : ℝ) = _; ring
  · change _ + _ * (-1 : ℝ) = _; ring

theorem zS_mem (q : Sq J) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : zS q k t ∈ sqBox q := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have e : (1 : ℝ) / 2 ^ J = (1 / 2) ^ J := by rw [div_pow, one_pow]
  have ht' : |(1 / 2 : ℝ) ^ J * t| ≤ (1 / 2) ^ J := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_of_le_one_right h0.le (abs_le.2 ht)
  obtain ⟨r0, r1, r2, r3⟩ := zS_re q t
  obtain ⟨i0, i1, i2, i3⟩ := zS_im q t
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hcase with rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_⟩ <;> rw [e]
    · rw [r0, add_sub_cancel_left, abs_of_pos h0]
    · rw [i0, add_sub_cancel_left]; exact ht'
  · refine ⟨?_, ?_⟩ <;> rw [e]
    · rw [r1, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
    · rw [i1, add_sub_cancel_left]; exact ht'
  · refine ⟨?_, ?_⟩ <;> rw [e]
    · rw [r2, add_sub_cancel_left]; exact ht'
    · rw [i2, add_sub_cancel_left, abs_of_pos h0]
  · refine ⟨?_, ?_⟩ <;> rw [e]
    · rw [r3, add_sub_cancel_left]; exact ht'
    · rw [i3, sub_sub_cancel_left, abs_neg, abs_of_pos h0]

/-- The gradient of `aff` is not small if `aff` vanishes in the square. -/
theorem grad_ge (f : Fin 6) {v : Space} (hv : ‖v‖ = 1) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 2) (h : aff f v z = 0) :
    1 / 3 ≤ ⟪(face f).v, v⟫_ℝ ^ 2 + ⟪(face f).w, v⟫_ℝ ^ 2 := by
  have h1 := Defect.frame_sq (face f) hv
  rw [real_inner_comm, real_inner_comm (face f).v, real_inner_comm (face f).w] at h1
  unfold aff at h
  rw [normSq_eq] at hz
  set a := ⟪(face f).v, v⟫_ℝ
  set b := ⟪(face f).w, v⟫_ℝ
  set d := ⟪(face f).u, v⟫_ℝ
  have h2 : d ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * (a ^ 2 + b ^ 2) := by
    have : d = -(z.re * a + z.im * b) := by linarith
    rw [this]; nlinarith [sq_nonneg (z.re * b - z.im * a)]
  have h3 : (z.re ^ 2 + z.im ^ 2) * (a ^ 2 + b ^ 2) ≤ 2 * (a ^ 2 + b ^ 2) := by gcongr
  linarith

theorem affine_meas {S : Set ℝ} {A B β l : ℝ} (hβ : 0 < β) (hB : β ≤ |B|) (hl : 0 ≤ l)
    (hS : ∀ t ∈ Icc (-1 : ℝ) 1, t ∈ S → |A + B * t| ≤ l) : ∫ t in (-1 : ℝ)..1, S.indicator (1 : ℝ → ℝ) t ≤ 2 * l / β := by
  have hB0 : B ≠ 0 := by intro h; rw [h, abs_zero] at hB; linarith
  set I : Set ℝ := Icc (-A / B - l / β) (-A / B + l / β) with hI
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have hIv : volume.real I = 2 * l / β := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by have : 0 ≤ l / β := by positivity
                                                                    linarith)]; ring
  calc _ ≤ ∫ t in Ioc (-1 : ℝ) 1, I.indicator (1 : ℝ → ℝ) t := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
          ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases h : t ∈ S
        · have h1 := hS t (Ioc_subset_Icc_self ht) h
          have h2 : |t - -A / B| ≤ l / β := by
            have e : t - -A / B = (A + B * t) / B := by field_simp; ring
            rw [e, abs_div]
            exact div_le_div₀ hl h1 hβ hB
          rw [abs_le] at h2
          rw [indicator_of_mem h, indicator_of_mem (show t ∈ I from ⟨by linarith, by linarith⟩)]
        · rw [indicator_of_notMem h]; exact indicator_nonneg (fun _ _ => zero_le_one) t
    _ = volume.real (I ∩ Ioc (-1 : ℝ) 1) := by
        rw [integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc]
    _ ≤ volume.real I := measureReal_mono inter_subset_left (by simp [I])
    _ = _ := hIv

/-- **The part of the sides near the circle.** -/
theorem side_meas {n : ℕ} (hn : 8 ≤ n) {m : ℝ} (hm : 0 < m) (hnm : 10 ^ 6 * (n * m) ≤ 1) {q : Sq J} {z : ℂ} (hz : z ∈ inner n q)
    (hzQ : z ∈ sqBox q) {v : Space} (hv : ‖v‖ = 1) (h0 : aff q.1 v z = 0) {D : Set Space}
    (hD : ∀ x ∈ cellS q, x ∈ D → |⟪x, v⟫_ℝ| ≤ 100 * m * (1 / 2) ^ J) : bdM q D ≤ 10 ^ 6 * (n * m) * (1 / 2) ^ J := by
  set h : ℝ := (1 / 2) ^ J with hh
  have hh0 : 0 < h := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a := ⟪(face q.1).v, v⟫_ℝ with ha
  set b := ⟪(face q.1).w, v⟫_ℝ with hb
  have hz2 : ‖z‖ ^ 2 ≤ 2 := by
    have := fac_bounds hzQ
    have h1 := deep_ball.closed_u_sq' hzQ
    rw [inv_pow, Real.sq_sqrt (by positivity), ← one_div, one_div_le_one_div (by norm_num) (by positivity)] at h1
    linarith
  have hg := grad_ge q.1 hv hz2 h0
  rw [← ha, ← hb] at hg
  have hdiff : ∀ w : ℂ, aff q.1 v w = (w.re - z.re) * a + (w.im - z.im) * b := fun w => by
    have : aff q.1 v w = aff q.1 v w - aff q.1 v z := by rw [h0, sub_zero]
    rw [this]; unfold aff; ring
  have hL : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, sPt q k t ∈ D → |aff q.1 v (zS q k t)| ≤ 200 * m * h := by
    intro k t ht hd
    have h1 := hD _ (sPt_mem q k ht) hd
    have e : sPt q k t = gnom q.1 (zS q k t) := rfl
    obtain ⟨f1, -⟩ := fac_bounds (zS_mem q k ht)
    rw [e, inner_gnom, abs_mul, abs_of_pos (by linarith)] at h1
    have h2 : 1 / 2 * |aff q.1 v (zS q k t)| ≤ 100 * m * h := le_trans (by gcongr) h1
    linarith
  obtain ⟨z1, z2⟩ := hz
  rw [abs_le] at z1 z2
  have hhn : 0 < h / n := by positivity
  have e1 : (1 - 1 / (n : ℝ)) * h = h - h / n := by ring
  rw [← hh, e1] at z1 z2
  have hsmall : 200 * m * h < h / (4 * n) := by
    rw [lt_div_iff₀ (by positivity)]
    calc 200 * m * h * (4 * n) = 800 * (n * m) * h := by ring
      _ < 1 * h := by gcongr; linarith
      _ = h := one_mul _
  have e4 : h / (4 * n) = h / n / 4 := by field_simp
  -- one pair of sides: `β` the slope along the side, `α` across
  have key : ∀ (k : Fin 4) (α β p : ℝ), 1 / 3 ≤ α ^ 2 + β ^ 2 → h / n ≤ |p| →
      (∀ t ∈ Icc (-1 : ℝ) 1, ∃ r, |r| ≤ 2 * h ∧ aff q.1 v (zS q k t) = p * α + r * β) →
      (∃ A, ∀ t, aff q.1 v (zS q k t) = A + h * β * t) →
      ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt q k t) ≤ 3200 * (n * m) := by
    intro k α β p hαβ hp hr ⟨A, hA⟩
    have hnn : 0 ≤ (n : ℝ) * m := by positivity
    by_cases hβ : 1 / (8 * n) ≤ |β|
    · have h1 := affine_meas (S := {t | sPt q k t ∈ D}) (A := A) (B := h * β) (β := h * (1 / (8 * n))) (l := 200 * m * h)
        (by positivity) (by rw [abs_mul, abs_of_pos hh0]; gcongr) (by positivity)
        (fun t ht hd => by rw [← hA]; exact hL k t ht hd)
      refine h1.trans (le_of_eq ?_)
      field_simp; norm_num
    · push Not at hβ
      have hα : 1 / 2 ≤ |α| := by
        have h1 : β ^ 2 ≤ 1 / 64 := by
          rw [← sq_abs]
          have h2 : 1 / (8 * (n : ℝ)) ≤ 1 / 8 := by
            refine one_div_le_one_div_of_le (by norm_num) ?_
            have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
          have h3 := pow_le_pow_left₀ (abs_nonneg β) (hβ.le.trans h2) 2
          norm_num at h3 ⊢; linarith
        by_contra hc; push Not at hc
        have h4 : α ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc.le 2
        norm_num at h4; linarith
      have hz0 : ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt q k t) = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by norm_num)] at ht
        refine indicator_of_notMem (fun hd => ?_) _
        have h1 := hL k t ht hd
        obtain ⟨r, hr1, hr2⟩ := hr t ht
        have h2 : h / n / 2 ≤ |p * α| := by
          rw [abs_mul]
          calc h / n / 2 = h / n * (1 / 2) := by ring
            _ ≤ _ := by gcongr
        have h3 : |r * β| ≤ h / n / 4 := by
          rw [abs_mul]
          calc |r| * |β| ≤ 2 * h * (1 / (8 * n)) := by gcongr
            _ = _ := by field_simp; norm_num
        have h4 : |p * α| - |r * β| ≤ |p * α + r * β| := by
          have := abs_sub_abs_le_abs_sub (p * α) (-(r * β))
          rwa [abs_neg, sub_neg_eq_add] at this
        rw [hr2] at h1
        rw [e4] at hsmall
        linarith
      rw [hz0]; simp; positivity
  have hside : ∀ k, ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt q k t) ≤ 3200 * (n * m) := by
    intro k
    have hbt : ∀ t ∈ Icc (-1 : ℝ) 1, |h * t| ≤ h := fun t ht => by
      rw [abs_mul, abs_of_pos hh0]; exact mul_le_of_le_one_right hh0.le (abs_le.2 ht)
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hcase with rfl | rfl | rfl | rfl
    · refine key 0 a b ((centre q).re + h - z.re) hg (le_trans (by linarith) (le_abs_self _)) (fun t ht => ?_)
        ⟨((centre q).re + h - z.re) * a + ((centre q).im - z.im) * b, fun t => ?_⟩
      · refine ⟨(centre q).im + h * t - z.im, ?_, by rw [hdiff, (zS_re q t).1, (zS_im q t).1]⟩
        have := abs_le.1 (hbt t ht); rw [abs_le]; constructor <;> linarith
      · rw [hdiff, (zS_re q t).1, (zS_im q t).1]; ring
    · refine key 1 a b ((centre q).re - h - z.re) hg (le_trans (by linarith) (neg_le_abs _)) (fun t ht => ?_)
        ⟨((centre q).re - h - z.re) * a + ((centre q).im - z.im) * b, fun t => ?_⟩
      · refine ⟨(centre q).im + h * t - z.im, ?_, by rw [hdiff, (zS_re q t).2.1, (zS_im q t).2.1]⟩
        have := abs_le.1 (hbt t ht); rw [abs_le]; constructor <;> linarith
      · rw [hdiff, (zS_re q t).2.1, (zS_im q t).2.1]; ring
    · refine key 2 b a ((centre q).im + h - z.im) (by linarith) (le_trans (by linarith) (le_abs_self _)) (fun t ht => ?_)
        ⟨((centre q).re - z.re) * a + ((centre q).im + h - z.im) * b, fun t => ?_⟩
      · refine ⟨(centre q).re + h * t - z.re, ?_, by rw [hdiff, (zS_re q t).2.2.1, (zS_im q t).2.2.1]; ring⟩
        have := abs_le.1 (hbt t ht); rw [abs_le]; constructor <;> linarith
      · rw [hdiff, (zS_re q t).2.2.1, (zS_im q t).2.2.1]; ring
    · refine key 3 b a ((centre q).im - h - z.im) (by linarith) (le_trans (by linarith) (neg_le_abs _)) (fun t ht => ?_)
        ⟨((centre q).re - z.re) * a + ((centre q).im - h - z.im) * b, fun t => ?_⟩
      · refine ⟨(centre q).re + h * t - z.re, ?_, by rw [hdiff, (zS_re q t).2.2.2, (zS_im q t).2.2.2]; ring⟩
        have := abs_le.1 (hbt t ht); rw [abs_le]; constructor <;> linarith
      · rw [hdiff, (zS_re q t).2.2.2, (zS_im q t).2.2.2]; ring
  calc bdM q D = ∑ k : Fin 4, h * ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt q k t) := rfl
    _ ≤ ∑ _k : Fin 4, h * (3200 * (n * m)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hside k) hh0.le
    _ = 12800 * (n * m) * h := by simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem side_lower {n : ℕ} (hn : 8 ≤ n) {q : Sq J} {S : Set Space} (hS : MeasurableSet S) {k : Fin 4} {t₀ : ℝ}
    (h1 : |t₀| ≤ 1 - 1 / n) (h2 : ∀ t, |t - t₀| < 1 / n → sPt q k t ∈ S) : (1 / 2 : ℝ) ^ J * (2 / n) ≤ bdM q S := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi : 0 < 1 / (n : ℝ) := by positivity
  set I : Set ℝ := Ioo (t₀ - 1 / n) (t₀ + 1 / n) with hI
  have hb := abs_le.1 h1
  have h3 : 2 / (n : ℝ) ≤ ∫ t in (-1 : ℝ)..1, S.indicator (1 : Space → ℝ) (sPt q k t) := by
    have hsub : I ⊆ Ioc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e : volume.real I = 2 / n := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [intervalIntegral.integral_of_le (by norm_num)]
    calc 2 / (n : ℝ) = volume.real (I ∩ Ioc (-1 : ℝ) 1) := by rw [inter_eq_self_of_subset_left hsub, e]
      _ = ∫ t in Ioc (-1 : ℝ) 1, I.indicator (1 : ℝ → ℝ) t := by
          rw [integral_indicator_one measurableSet_Ioo, measureReal_restrict_apply measurableSet_Ioo]
      _ ≤ _ := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo) ?_ fun t => ?_
          · have := (nice_indicator hS).ii q k
            rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at this
          · dsimp only
            by_cases ht : t ∈ I
            · rw [indicator_of_mem ht, indicator_of_mem (h2 t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))]
              rfl
            · rw [indicator_of_notMem ht]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  calc _ ≤ (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, S.indicator (1 : Space → ℝ) (sPt q k t) := by gcongr
    _ ≤ _ := Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, S.indicator (1 : Space → ℝ) (sPt q k t))
        (fun k _ => mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
          indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_univ k)

/-- **Both parts of the boundary are long.** -/
theorem small_ge {n : ℕ} (hn : 8 ≤ n) {q : Sq J} {z : ℂ} (hz : z ∈ inner n q) (hzQ : z ∈ sqBox q) (E : Frame)
    (h0 : aff q.1 E.v z = 0) : (1 / 2 : ℝ) ^ J * (2 / n) ≤ small q E := by
  set h : ℝ := (1 / 2) ^ J with hh
  have hh0 : 0 < h := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a := ⟪(face q.1).v, E.v⟫_ℝ with ha
  set b := ⟪(face q.1).w, E.v⟫_ℝ with hb
  have hz2 : ‖z‖ ^ 2 ≤ 2 := by
    have h1 := deep_ball.closed_u_sq' hzQ
    rw [inv_pow, Real.sq_sqrt (by positivity), ← one_div, one_div_le_one_div (by norm_num) (by positivity)] at h1
    linarith
  have hg := grad_ge q.1 (norm_v E) hz2 h0
  rw [← ha, ← hb] at hg
  have hdiff : ∀ w : ℂ, aff q.1 E.v w = (w.re - z.re) * a + (w.im - z.im) * b := fun w => by
    have : aff q.1 E.v w = aff q.1 E.v w - aff q.1 E.v z := by rw [h0, sub_zero]
    rw [this]; unfold aff; ring
  have hsgn : ∀ w : ℂ, (⟪gnom q.1 w, E.v⟫_ℝ < 0 ↔ aff q.1 E.v w < 0) ∧ (0 ≤ ⟪gnom q.1 w, E.v⟫_ℝ ↔ 0 ≤ aff q.1 E.v w) := by
    intro w
    have hs : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [inner_gnom]
    exact ⟨⟨fun h' => (pos_iff_neg_of_mul_neg h').1 hs, fun h' => mul_neg_of_pos_of_neg hs h'⟩, by rw [mul_nonneg_iff_of_pos_left hs]⟩
  have hz' := hz
  obtain ⟨z1, z2⟩ := hz'
  rw [abs_le] at z1 z2
  have hhn : 0 < h / n := by positivity
  have e1 : (1 - 1 / (n : ℝ)) * h = h - h / n := by ring
  rw [← hh, e1] at z1 z2
  -- positions along the sides
  set tr : ℝ := (z.re - (centre q).re) / h with htr
  set ti : ℝ := (z.im - (centre q).im) / h with hti
  have hr1 : |tr| ≤ 1 - 1 / n := by
    rw [htr, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; exact hz.1
  have hi1 : |ti| ≤ 1 - 1 / n := by
    rw [hti, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; exact hz.2
  have er : (centre q).re = z.re - h * tr := by rw [htr]; field_simp; ring
  have ei : (centre q).im = z.im - h * ti := by rw [hti]; field_simp; ring
  -- the sign on a side: `p` across, `|p| ≥ h/n`, `β` along, `|β| ≤ |α|`
  have hsign : ∀ (α β p t : ℝ), α ≠ 0 → |β| ≤ |α| → h / n ≤ p → |t| < 1 / n → 0 < α * (p * α + h * t * β) := by
    intro α β p t hα hβ hp ht
    have h1 : |h * t * β| < h / n * |α| := by
      rw [abs_mul, abs_mul, abs_of_pos hh0]
      have : 0 < |α| := abs_pos.2 hα
      calc h * |t| * |β| ≤ h * |t| * |α| := by gcongr
        _ < h * (1 / n) * |α| := by gcongr
        _ = _ := by ring
    have h2 : h / n * |α| ≤ p * |α| := by gcongr
    have h3 : |α * (h * t * β)| < p * |α| * |α| := by
      rw [abs_mul, mul_comm]
      exact mul_lt_mul_of_pos_right (h1.trans_le h2) (abs_pos.2 hα)
    have h4 := (abs_lt.1 h3).1
    have h5 : p * |α| * |α| = α * (p * α) := by rw [mul_assoc, abs_mul_abs_self]; ring
    have : α * (p * α + h * t * β) = α * (p * α) + α * (h * t * β) := by ring
    linarith
  -- two opposite sides give both parts
  have two : ∀ (kp km : Fin 4) (α β t₀ p p' : ℝ), α ≠ 0 → |β| ≤ |α| → |t₀| ≤ 1 - 1 / n → h / n ≤ p → h / n ≤ p' →
      (∀ t, aff q.1 E.v (zS q kp t) = p * α + h * (t - t₀) * β) →
      (∀ t, aff q.1 E.v (zS q km t) = -(p' * α) + h * (t - t₀) * β) → h * (2 / n) ≤ small q E := by
    intro kp km α β t₀ p p' hα hβ ht₀ hp hp' h1 h2
    have s1 : ∀ t, |t - t₀| < 1 / n → 0 < α * aff q.1 E.v (zS q kp t) := fun t ht => by
      rw [h1]; exact hsign α β p _ hα hβ hp ht
    have s2 : ∀ t, |t - t₀| < 1 / n → α * aff q.1 E.v (zS q km t) < 0 := fun t ht => by
      have := hsign α β p' (-(t - t₀)) hα hβ hp' (by rwa [abs_neg])
      rw [h2]; nlinarith
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · refine le_min (side_lower hn (meas_neg E) (k := kp) ht₀ fun t ht => ?_)
        (side_lower hn (meas_pos E) (k := km) ht₀ fun t ht => ?_)
      · exact (hsgn (zS q kp t)).1.2 (by have := s1 t ht; nlinarith)
      · exact (hsgn (zS q km t)).2.2 (by have := s2 t ht; nlinarith)
    · refine le_min (side_lower hn (meas_neg E) (k := km) ht₀ fun t ht => ?_)
        (side_lower hn (meas_pos E) (k := kp) ht₀ fun t ht => ?_)
      · exact (hsgn (zS q km t)).1.2 (by have := s2 t ht; nlinarith)
      · exact (hsgn (zS q kp t)).2.2 (by have := s1 t ht; nlinarith)
  rcases le_total |b| |a| with hab | hab
  · have ha0 : a ≠ 0 := by
      intro h; rw [h, abs_zero] at hab
      have : b = 0 := abs_nonpos_iff.1 hab
      rw [h, this] at hg; norm_num at hg
    refine two 0 1 a b ti ((centre q).re + h - z.re) (z.re - ((centre q).re - h)) ha0 hab hi1 (by linarith) (by linarith)
      (fun t => ?_) fun t => ?_
    · rw [hdiff, (zS_re q t).1, (zS_im q t).1, ← hh]; rw [ei]; ring
    · rw [hdiff, (zS_re q t).2.1, (zS_im q t).2.1, ← hh]; rw [ei]; ring
  · have hb0 : b ≠ 0 := by
      intro h; rw [h, abs_zero] at hab
      have : a = 0 := abs_nonpos_iff.1 hab
      rw [h, this] at hg; norm_num at hg
    refine two 2 3 b a tr ((centre q).im + h - z.im) (z.im - ((centre q).im - h)) hb0 hab hr1 (by linarith) (by linarith)
      (fun t => ?_) fun t => ?_
    · rw [hdiff, (zS_re q t).2.2.1, (zS_im q t).2.2.1, ← hh]; rw [er]; ring
    · rw [hdiff, (zS_re q t).2.2.2, (zS_im q t).2.2.2, ← hh]; rw [er]; ring

/-! ## The statement -/

theorem tan_diff {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (h : x ≤ y) : (y - x) / 2 ≤ sin y / cos y - sin x / cos x := by
  have cx : 0 < cos x := cos_pos_of_mem_Ioo (by have := abs_le.1 hx; constructor <;> linarith [pi_gt_three])
  have cy : 0 < cos y := cos_pos_of_mem_Ioo (by have := abs_le.1 hy; constructor <;> linarith [pi_gt_three])
  have e : sin y / cos y - sin x / cos x = sin (y - x) / (cos y * cos x) := by rw [sin_sub]; field_simp
  have h1 : y - x ≤ 1 := by linarith [(abs_le.1 hx).1, (abs_le.1 hy).2]
  have h2 : (y - x) / 2 ≤ sin (y - x) := by
    refine le_trans ?_ (mul_le_sin (by linarith) (by linarith [pi_gt_three]))
    have : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
    calc (y - x) / 2 = 1 / 2 * (y - x) := by ring
      _ ≤ _ := by gcongr
  rw [e, le_div_iff₀ (mul_pos cy cx)]
  have h3 : cos y * cos x ≤ 1 := by
    have := cos_le_one x; have := cos_le_one y; nlinarith
  have h4 : 0 ≤ (y - x) / 2 := by linarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Sub-node (Fa).** -/
theorem fanStatement : FanStatement := by
  classical
  refine ⟨10 ^ 6, by norm_num, fun n m μ J q E τ g k hn hm hnm hμ hμm hJ hD hτ hk hkg hg => ?_⟩
  obtain ⟨z, hz, hz0⟩ := hD
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have e4 : ((1 : ℝ) / 4) ^ J = h ^ 2 := by rw [hh, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e4] at hJ
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm1 : m ≤ 1 / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hh2 : 10 ^ 6 * h ^ 2 ≤ m := hJ.trans hμm
  have hh1 : h ≤ 1 / 1000 := by
    by_contra hc; push Not at hc
    nlinarith
  have hzQ : z ∈ sqBox q := by
    have h1 : (1 - 1 / (n : ℝ)) * (1 / 2) ^ J ≤ 1 / 2 ^ J := by
      rw [show (1 : ℝ) / 2 ^ J = h by rw [hh, div_pow, one_pow], ← hh]
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    exact ⟨hz.1.trans h1, hz.2.trans h1⟩
  have haff : aff q.1 E.v z = 0 := by
    have hs : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [inner_gnom] at hz0
    exact (mul_eq_zero.1 hz0).resolve_left hs.ne'
  constructor
  · have h1 := small_ge hn hz hzQ E haff
    have h2 : h = n / 2 * (h * (2 / n)) := by field_simp
    rw [← hh] at h1
    calc h = n / 2 * (h * (2 / n)) := h2
      _ ≤ n / 2 * small q E := by gcongr
      _ ≤ 10 ^ 6 * n * small q E := by
          have := small_nonneg q E
          gcongr; linarith
  -- the point `P`
  set p₀ := gnom q.1 z with hp₀
  have np : ‖p₀‖ = 1 := index_close.norm_gnomU _ _
  have hp₀q : p₀ ∈ cellS q := ⟨z, hzQ, rfl⟩
  obtain ⟨φ₀, hφ₀⟩ := phase E np hz0
  set σ : ℝ := if g < 0 then 1 else -1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσg : σ * g = -|g| := by
    rw [hσ]; split_ifs with hc
    · rw [abs_of_neg hc]; ring
    · rw [abs_of_nonneg (not_lt.1 hc)]; ring
  set s₀ : ℝ := σ * (6 * h) with hs₀
  have hs₀a : |s₀| ≤ 6 * h := by rw [hs₀, abs_mul, hσ1, one_mul, abs_of_pos (by positivity)]
  set ψ : ℝ := φ₀ - s₀ with hψ
  have hpE : p₀ = cp E (ψ + s₀) := by rw [hψ, sub_add_cancel]; exact hφ₀
  set T := cp E (ψ + π / 2) with hT
  have hPT : ⟪cp E ψ, T⟫_ℝ = 0 := by rw [hT, inner_cp_cp]; simp
  -- distances
  have d2 : ‖p₀ - cp E ψ‖ ≤ 6 * h := by
    have h2 : ‖p₀ - cp E ψ‖ ^ 2 ≤ (6 * h) ^ 2 := by
      rw [hpE, norm_sub_sq_real, norm_cp, norm_cp, inner_cp_cp, show ψ + s₀ - ψ = s₀ by ring]
      have := one_sub_sq_div_two_le_cos (x := s₀)
      have h3 : s₀ ^ 2 ≤ (6 * h) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs₀a 2
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have dT : ∀ x ∈ cellS q, |⟪x, T⟫_ℝ| ≤ 9 * h ∧ 2 * h ≤ σ * ⟪x, T⟫_ℝ := by
    intro x hx
    have h1 : |⟪x, T⟫_ℝ - ⟪p₀, T⟫_ℝ| ≤ 3 * h := by
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hT, norm_cp, mul_one]; exact dist_cell hx hp₀q
    have h2 : ⟪p₀, T⟫_ℝ = sin s₀ := by
      rw [hpE, hT, inner_cp_cp, show ψ + s₀ - (ψ + π / 2) = s₀ - π / 2 by ring, cos_sub_pi_div_two]
    have h3 : σ * sin s₀ = sin (6 * h) := by
      rw [hs₀, hσ]; split_ifs
      · rw [one_mul, one_mul]
      · rw [show -1 * (6 * h) = -(6 * h) by ring, sin_neg]; ring
    have h4 : 5 * h ≤ sin (6 * h) := by
      have := sin_gt_sub_cube (show 0 < 6 * h by positivity)
      have : (6 * h) ^ 3 / 6 ≤ h := by
        have : (6 * h) ^ 3 / 6 = 36 * h ^ 2 * h := by ring
        rw [this]
        have : 36 * h ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    have h5 : sin (6 * h) ≤ 6 * h := sin_le (by positivity)
    rw [h2] at h1
    have h6 : |σ * ⟪x, T⟫_ℝ - σ * sin s₀| ≤ 3 * h := by rw [← mul_sub, abs_mul, hσ1, one_mul]; exact h1
    rw [h3] at h6
    have h7 := abs_le.1 h6
    refine ⟨?_, by linarith⟩
    have h8 : |⟪x, T⟫_ℝ| = |σ * ⟪x, T⟫_ℝ| := by rw [abs_mul, hσ1, one_mul]
    rw [h8, abs_le]; constructor <;> linarith
  -- the angles
  let δ : ℕ → ℝ := fun i => τ + i * g
  have hδ : ∀ i < k, |δ i| ≤ 5 * m := by
    intro i hi
    have h1 : (i : ℝ) ≤ (k : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have : (i : ℝ) * |g| ≤ ((k : ℝ) - 1) * |g| := by gcongr
    linarith
  have hδ2 : ∀ i < k, |δ i| ≤ 1 / 2 := fun i hi => (hδ i hi).trans (by linarith)
  have hcosδ : ∀ i < k, 1 / 2 ≤ cos (δ i) := by
    intro i hi
    have h1 := one_sub_sq_div_two_le_cos (x := δ i)
    have h2 : δ i ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ2 i hi) 2
    linarith
  refine ⟨fun i => tF E ψ (δ i), fun i => if i < k then 1 / cos (δ i) else 1, if g = 0 then 1 else |g| * h, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · split_ifs with hc
    · exact one_pos
    · have := abs_pos.2 hc; positivity
  · intro i
    dsimp only
    split_ifs with hc
    · have := hcosδ i hc; positivity
    · exact one_pos
  · -- the order
    intro i hi x hx
    have hik : i < k := by omega
    have hg0 : g ≠ 0 := hg (by omega)
    dsimp only
    rw [if_neg hg0, if_pos hi, if_pos hik]
    have c1 := hcosδ i hik
    have c2 := hcosδ (i + 1) hi
    have e : ∀ j, 1 / 2 ≤ cos (δ j) → 1 / cos (δ j) * ⟪x, (tF E ψ (δ j)).v⟫_ℝ =
        ⟪x, E.v⟫_ℝ + sin (δ j) / cos (δ j) * ⟪x, T⟫_ℝ := by
      intro j hj
      have : cos (δ j) ≠ 0 := by linarith
      rw [inner_tF_v, ← hT]; field_simp
    rw [e i c1, e (i + 1) c2]
    obtain ⟨-, t2⟩ := dT x hx
    set u := ⟪x, T⟫_ℝ with hu
    set a := sin (δ i) / cos (δ i)
    set b := sin (δ (i + 1)) / cos (δ (i + 1))
    have hstep : δ (i + 1) = δ i + g := by simp only [δ]; push_cast; ring
    have hgp : 0 ≤ |g| := abs_nonneg g
    rcases lt_or_gt_of_ne hg0 with hneg | hpos
    · have h1 := tan_diff (hδ2 (i + 1) hi) (hδ2 i hik) (by rw [hstep]; linarith)
      have hσv : σ = 1 := by rw [hσ, if_pos hneg]
      rw [hσv, one_mul] at t2
      have h2 : |g| / 2 ≤ a - b := by
        refine le_trans (le_of_eq ?_) h1
        rw [hstep, abs_of_neg hneg]; ring
      have h3 : |g| / 2 * (2 * h) ≤ (a - b) * u := mul_le_mul h2 t2 (by positivity) (by linarith)
      linarith
    · have h1 := tan_diff (hδ2 i hik) (hδ2 (i + 1) hi) (by rw [hstep]; linarith)
      have hσv : σ = -1 := by rw [hσ, if_neg (not_lt.2 hpos.le)]
      rw [hσv] at t2
      have h2 : |g| / 2 ≤ b - a := by
        refine le_trans (le_of_eq ?_) h1
        rw [hstep, abs_of_pos hpos]; ring
      have h3 : |g| / 2 * (2 * h) ≤ (b - a) * (-1 * u) := mul_le_mul h2 t2 (by positivity) (by linarith)
      linarith
  · -- the angles
    intro i hi
    have hr : ‖(frameQ q).u - cp E ψ‖ ≤ 8 * h := by
      have h1 : ‖(frameQ q).u - p₀‖ ≤ 2 * h := by
        have h2 := dist_centre_sq hp₀q
        rw [e4] at h2
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans ?_)
        nlinarith
      calc _ = ‖((frameQ q).u - p₀) + (p₀ - cp E ψ)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have h1 := angle_tF (frameQ q) E ψ (δ := δ i) ((hδ2 i hi).trans (by norm_num)) hr
    have e : angleIn (frameQ q) E.v + τ + i * g = angleIn (frameQ q) E.v + δ i := by simp only [δ]; ring
    rw [e]
    refine h1.trans ?_
    nlinarith [sq_nonneg h]
  · -- the lengths
    intro i hi
    refine (arcLen_turn hn hm hnm hh2 hz E hs₀a hpE (hδ i hi)).trans ?_
    have := arcLen_nonneg E q
    have h2 : (0 : ℝ) ≤ n * m := by positivity
    have h3 : 10 ^ 4 * ((n : ℝ) * m) ≤ 10 ^ 6 * (n * m) := mul_le_mul_of_nonneg_right (by norm_num) h2
    gcongr
  · -- the displaced part
    refine side_meas hn hm hnm hz hzQ (norm_v E) haff fun x hx hxD => ?_
    have key : ∀ i < k, (⟪x, E.v⟫_ℝ < 0 ∧ 0 ≤ ⟪x, (tF E ψ (δ i)).v⟫_ℝ) ∨ (0 ≤ ⟪x, E.v⟫_ℝ ∧ ⟪x, (tF E ψ (δ i)).v⟫_ℝ < 0) →
        |⟪x, E.v⟫_ℝ| ≤ 100 * m * h := by
      intro i hi hor
      obtain ⟨t1, -⟩ := dT x hx
      have c1 := hcosδ i hi
      have h1 : |sin (δ i) * ⟪x, T⟫_ℝ| ≤ 5 * m * (9 * h) := by
        rw [abs_mul]
        have := (abs_sin_le_abs (x := δ i)).trans (hδ i hi)
        gcongr
      have h2 := abs_le.1 h1
      rw [inner_tF_v] at hor
      have h3 : cos (δ i) * |⟪x, E.v⟫_ℝ| ≤ 45 * m * h := by
        rcases hor with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [abs_of_neg a1]; linarith
        · rw [abs_of_nonneg a1]; linarith
      have h4 : 1 / 2 * |⟪x, E.v⟫_ℝ| ≤ cos (δ i) * |⟪x, E.v⟫_ℝ| := by gcongr
      have : 0 < m * h := by positivity
      linarith
    rw [mem_setOf_eq, not_and_or] at hxD
    rcases hxD with hxD | hxD <;> push Not at hxD
    · obtain ⟨a1, i, hi, a2⟩ := hxD
      exact key i hi (Or.inl ⟨a1, a2⟩)
    · obtain ⟨a1, i, hi, a2⟩ := hxD
      exact key i hi (Or.inr ⟨a1, a2⟩)

end Paper3.SqrtLimit.S
