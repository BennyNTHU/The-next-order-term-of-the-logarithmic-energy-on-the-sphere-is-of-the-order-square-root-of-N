import SqrtLimit.U.Defs
import SqrtUpper.A.Defect
import SqrtUpper.A.Holonomy

/-!
# Node U, (K), shared lemma: the misorientation of two adjacent squares

`Pattern.mis q q' x` compares the lattice angles of two squares by transporting the frame of `q` to the centre of `q'`.
Here it is compared with the angles measured against **one common tangent vector `n` at `x`** (`n ≠ 0`, `⟨n, x⟩ = 0`): the
lattice angle of `q` against `n` is `θ_q − angleIn (frameQ q) n`, and `mis` is the difference of the two, mod `π/3`, up to
`160 · 4^{−J}`. Nothing is assumed about the position of the squares except `x ∈ cellS q ∩ cellS q'`; in particular the
side may lie on an edge of the cube, and `x` may be a common vertex.

| Lemma | Use |
|---|---|
| `exists_angle` | two frames near `x`, equality mod `2π`, no pattern |
| `misor_transport` | the same with `misor`, any two angles `θ, θ'` |
| `mis_tangent'` | the angles of two squares against a tangent vector `n` at `x`, for any `θ, θ'` (pattern not needed) |
| `mis_relAng` | the same with `relAng F (twist (frameQ q) θ)`, `F` the frame of an arc through `x` |
| `relAng_twist` | `relAng F (twist G θ) = θ − angleIn G (−F.w)` mod `2π` |
| `misor_le`, `misor_sub_le`, `misor_add_two_pi`, … | calculus of `misor` |
| `angleIn_smul`, `angleIn_twist` | calculus of `angleIn` |
-/

noncomputable section

open Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.CubeMis

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper
open Paper3.SqrtUpper.A

/-! ## `misor` -/

theorem misor_nonneg (t : ℝ) : 0 ≤ misor t := abs_nonneg _

/-- `misor t` is the smallest distance to a multiple of `π/3`. -/
theorem misor_le (t : ℝ) (k : ℤ) : misor t ≤ |t - π / 3 * k| := by
  have hp : 0 < π / 3 := by positivity
  have h := round_le (t / (π / 3)) k
  have e : ∀ y : ℝ, |t - π / 3 * y| = π / 3 * |t / (π / 3) - y| := by
    intro y
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1; field_simp
  rw [misor, e, e]
  exact mul_le_mul_of_nonneg_left h hp.le

theorem misor_exists (t : ℝ) : ∃ k : ℤ, misor t = |t - π / 3 * k| := ⟨_, rfl⟩

theorem misor_le_abs (t : ℝ) : misor t ≤ |t| := by simpa using misor_le t 0

@[simp] theorem misor_zero : misor 0 = 0 := le_antisymm (by simpa using misor_le_abs 0) (misor_nonneg _)

theorem misor_le_add (s t : ℝ) : misor s ≤ misor t + |s - t| := by
  obtain ⟨k, hk⟩ := misor_exists t
  rw [hk]
  refine (misor_le s k).trans ?_
  have := abs_add_le (t - π / 3 * k) (s - t)
  rwa [show t - π / 3 * k + (s - t) = s - π / 3 * k by ring] at this

/-- `misor` is `1`-Lipschitz. -/
theorem misor_sub_le (s t : ℝ) : |misor s - misor t| ≤ |s - t| := by
  rw [abs_le]
  have h1 := misor_le_add s t
  have h2 := misor_le_add t s
  rw [abs_sub_comm] at h2
  constructor <;> linarith

theorem misor_add_period (t : ℝ) (k : ℤ) : misor (t + π / 3 * k) = misor t := by
  have key : ∀ (t : ℝ) (k : ℤ), misor (t + π / 3 * k) ≤ misor t := by
    intro t k
    obtain ⟨l, hl⟩ := misor_exists t
    rw [hl]
    refine (misor_le _ (l + k)).trans (le_of_eq ?_)
    push_cast; congr 1; ring
  refine le_antisymm (key t k) ?_
  have := key (t + π / 3 * k) (-k)
  push_cast at this
  rwa [show t + π / 3 * k + π / 3 * -k = t by ring] at this

theorem misor_add_two_pi (t : ℝ) (k : ℤ) : misor (t + 2 * π * k) = misor t := by
  rw [← misor_add_period t (6 * k)]; push_cast; congr 1; ring

theorem misor_neg (t : ℝ) : misor (-t) = misor t := by
  have key : ∀ t : ℝ, misor (-t) ≤ misor t := by
    intro t
    obtain ⟨k, hk⟩ := misor_exists t
    rw [hk]
    refine (misor_le _ (-k)).trans (le_of_eq ?_)
    rw [← abs_neg]; push_cast; congr 1; ring
  refine le_antisymm (key t) ?_
  have := key (-t)
  rwa [neg_neg] at this

theorem misor_le_pi (t : ℝ) : misor t ≤ π / 6 := by
  have hp : 0 < π / 3 := by positivity
  have h := abs_sub_round (t / (π / 3))
  have : misor t = π / 3 * |t / (π / 3) - round (t / (π / 3))| := by
    rw [misor, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1; field_simp
  rw [this]; nlinarith

theorem misor_lt_one (t : ℝ) : misor t < 1 := by
  have := misor_le_pi t; have := pi_lt_four; linarith

theorem measurable_misor : Measurable misor := by
  unfold misor
  have : Measurable fun t : ℝ => ((round (t / (π / 3)) : ℤ) : ℝ) := by
    simp only [round_eq]
    exact (measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp ((measurable_id.div_const (π / 3)).add_const (1 / 2)))
  exact ((measurable_id.sub (this.const_mul (π / 3))).abs)

/-! ## `angleIn` -/

/-- `angleIn F n` is the argument of `zE F n = ⟨n, F.v⟩ + i ⟨n, F.w⟩`. -/
theorem angleIn_eq (F : Frame) (n : Space) : angleIn F n = Complex.arg (Hol.zE F n) := by
  unfold angleIn Hol.zE
  congr 1
  apply Complex.ext <;> simp

/-- Only the direction of `n` matters. -/
theorem angleIn_smul (F : Frame) (n : Space) {c : ℝ} (hc : 0 < c) : angleIn F (c • n) = angleIn F n := by
  rw [angleIn_eq, angleIn_eq, Hol.zE_smul, Complex.arg_real_mul _ hc]

/-- Adding a multiple of `F.u` does not change the angle. -/
theorem angleIn_add_u (F : Frame) (n : Space) (s : ℝ) : angleIn F (n + s • F.u) = angleIn F n := by
  rw [angleIn_eq, angleIn_eq, Hol.zE_add, Hol.zE_smul, Hol.zE_u]; simp

/-- Equality of the classes mod `2π`, spelled out. -/
theorem exists_of_angle {a b : ℝ} (h : (a : Real.Angle) = b) : ∃ k : ℤ, a = b + 2 * π * k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  exact ⟨k, by linarith⟩

theorem zE_twist (F : Frame) (t : ℝ) (n : Space) :
    Hol.zE (twist F t) n = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * Hol.zE F n := by
  have hv : (twist F t).v = cos t • F.v + sin t • F.w := rfl
  apply Complex.ext
  · simp only [Hol.zE, hv, inner_add_right, inner_smul_right, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
    ring
  · simp only [Hol.zE, twist_w, inner_add_right, inner_smul_right, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
    ring

/-- Turning the frame by `t` lowers the angle by `t` (mod `2π`), unless `n` is parallel to `F.u`. -/
theorem angleIn_twist (F : Frame) (t : ℝ) {n : Space} (hz : Hol.zE F n ≠ 0) :
    ∃ k : ℤ, angleIn (twist F t) n = angleIn F n - t + 2 * π * k := by
  apply exists_of_angle
  rw [angleIn_eq, angleIn_eq, zE_twist, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz,
    Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod, Real.Angle.coe_sub, Real.Angle.coe_neg]
  abel

/-- **`relAng` of a turned frame**: the lattice of `twist G θ` has the angle `θ − angleIn G (−F.w)` against the normal
`−F.w` of the arc of `F` (mod `2π`). -/
theorem relAng_twist (F G : Frame) (θ : ℝ) (hz : Hol.zE G (-F.w) ≠ 0) :
    ∃ k : ℤ, relAng F (twist G θ) = θ - angleIn G (-F.w) + 2 * π * k := by
  obtain ⟨k, hk⟩ := angleIn_twist G θ hz
  exact ⟨-k, by rw [relAng, hk]; push_cast; ring⟩

/-! ## Transport between two frames near a common point -/

/-- The transported `v`: `v − ⟨v,b⟩(u + b)/(1 + ⟨u,b⟩)` (compare `transport_w`). -/
theorem transport_v (F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    (transport F b).v = F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
  rw [transport, dif_pos (one_add_pos_of_unit hc hb)]
  change A.refl b (A.refl (F.u + b) F.v) = _
  have hne : 1 + ⟪F.u, b⟫_ℝ ≠ 0 := by linarith
  have h2 : ⟪F.u + b, F.u + b⟫_ℝ = 2 * (1 + ⟪F.u, b⟫_ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, F.uu, hb, real_inner_comm b F.u]; ring
  have h3 : ⟪F.v, F.u + b⟫_ℝ = ⟪F.v, b⟫_ℝ := by
    rw [inner_add_right, real_inner_comm, F.uv, zero_add]
  have hy : A.refl (F.u + b) F.v = F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
    rw [A.refl, h3, h2]; congr 2; field_simp
  rw [hy]
  have h4 : ⟪F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b), b⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_add_left, hb, RCLike.conj_to_real]
    field_simp; ring
  rw [A.refl, h4]; simp

/-- Two frames with the same `u` differ by a rotation: `zE G n = zE G T.v · zE T n`. -/
theorem zE_same_u {G T : Frame} (h : T.u = G.u) (n : Space) :
    Hol.zE G n = Hol.zE G T.v * Hol.zE T n := by
  have hw : Hol.zE G T.w = Complex.I * Hol.zE G T.v := by
    have e : T.w = Paper3.SqrtUpper.P1.cross T.u T.v := by
      have a := Hol.inner_u_cross T T.u T.v
      have b := Hol.inner_v_cross T T.u T.v
      have c := Hol.inner_w_cross T T.u T.v
      have h1 : ⟪T.v, T.u⟫_ℝ = 0 := by rw [real_inner_comm, T.uv]
      rw [T.uv, T.uw, T.vv, T.vw] at a
      rw [T.uw, h1, T.uu, T.vw] at b
      rw [T.uu, T.vv, T.uv, h1] at c
      rw [T.expand (Paper3.SqrtUpper.P1.cross T.u T.v), a, b, c]
      simp
    apply Complex.ext
    · simp only [Hol.zE, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [e, Hol.inner_v_cross, h, G.uu, G.uw]; ring
    · simp only [Hol.zE, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [e, Hol.inner_w_cross, h, G.uu, G.uv]; ring
  conv_lhs => rw [T.expand n]
  rw [Hol.zE_add, Hol.zE_add, Hol.zE_smul, Hol.zE_smul, Hol.zE_smul, h, Hol.zE_u, hw]
  apply Complex.ext <;> simp [Hol.zE] <;> ring

theorem norm_v (F : Frame) : ‖F.v‖ = 1 := by
  have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]

theorem norm_w (F : Frame) : ‖F.w‖ = 1 := by
  have := F.ww; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.w]

theorem norm_u (F : Frame) : ‖F.u‖ = 1 := by
  have := F.uu; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.u]

/-- A vector `n ⟂ x` is nearly orthogonal to `u` if `u` is near `x`. -/
theorem abs_inner_le {n x u : Space} {r : ℝ} (hn : ‖n‖ = 1) (hx : ⟪n, x⟫_ℝ = 0) (hu : ‖u - x‖ ≤ r) :
    |⟪n, u⟫_ℝ| ≤ r := by
  have h : ⟪n, u⟫_ℝ = ⟪n, u - x⟫_ℝ := by rw [inner_sub_right, hx, sub_zero]
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hn, one_mul]; exact hu

/-- `n ⟂ x` is not parallel to `G.u` if `G.u` is near `x`. -/
theorem zE_ne_zero {G : Frame} {n x : Space} {r : ℝ} (hn : n ≠ 0) (hx : ⟪n, x⟫_ℝ = 0) (hr : r < 1)
    (hu : ‖G.u - x‖ ≤ r) : Hol.zE G n ≠ 0 := by
  intro h
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have h1 := Hol.norm_zE_sq G n
  rw [h, norm_zero] at h1
  have h2 : |⟪n, G.u⟫_ℝ| ≤ ‖n‖ * r := by
    have e : ⟪n, G.u⟫_ℝ = ⟪n, G.u - x⟫_ℝ := by rw [inner_sub_right, hx, sub_zero]
    rw [e]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu hn0.le)
  have h3 : |⟪n, G.u⟫_ℝ| = ‖n‖ := by
    rw [← abs_of_pos hn0, ← sq_eq_sq_iff_abs_eq_abs]; linarith
  rw [h3] at h2
  nlinarith

/-- The transport over a distance `2r` moves the coordinates of `n ⟂ x` by `O(r²)`. -/
theorem norm_zE_transport_sub {G : Frame} {n x b : Space} {r : ℝ} (hn : ‖n‖ = 1) (hx : ⟪n, x⟫_ℝ = 0)
    (hb : ⟪b, b⟫_ℝ = 1) (h1 : ‖G.u - x‖ ≤ r) (h2 : ‖b - x‖ ≤ r) (hr : r ≤ 1 / 5) :
    0 < ⟪G.u, b⟫_ℝ ∧ ‖Hol.zE (transport G b) n - Hol.zE G n‖ ≤ 8 * r ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h1
  have hub : ‖b - G.u‖ ≤ 2 * r := by
    calc ‖b - G.u‖ = ‖(b - x) - (G.u - x)‖ := by congr 1; abel
      _ ≤ ‖b - x‖ + ‖G.u - x‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hin : 0 < ⟪G.u, b⟫_ℝ := by
    have e : ‖b - G.u‖ ^ 2 = 2 - 2 * ⟪G.u, b⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hb, G.uu,
        real_inner_comm b G.u]; ring
    have := pow_le_pow_left₀ (norm_nonneg _) hub 2
    nlinarith
  refine ⟨hin, ?_⟩
  have key : ∀ y : Space, ‖y‖ = 1 → ⟪y, G.u⟫_ℝ = 0 →
      |⟪n, (⟪y, b⟫_ℝ / (1 + ⟪G.u, b⟫_ℝ)) • (G.u + b)⟫_ℝ| ≤ 4 * r ^ 2 := by
    intro y hy hyu
    have a1 : |⟪y, b⟫_ℝ| ≤ 2 * r := abs_inner_le hy hyu hub
    have a2 : |⟪n, G.u + b⟫_ℝ| ≤ 2 * r := by
      rw [inner_add_right]
      refine (abs_add_le _ _).trans ?_
      linarith [abs_inner_le hn hx h1, abs_inner_le hn hx h2]
    have a3 : |⟪y, b⟫_ℝ / (1 + ⟪G.u, b⟫_ℝ)| ≤ 2 * r := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + ⟪G.u, b⟫_ℝ), div_le_iff₀ (by linarith)]
      nlinarith
    rw [inner_smul_right, abs_mul]
    calc _ ≤ (2 * r) * (2 * r) := mul_le_mul a3 a2 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have kv := key G.v (norm_v G) (by rw [real_inner_comm, G.uv])
  have kw := key G.w (norm_w G) (by rw [real_inner_comm, G.uw])
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hv := transport_v G (by linarith) hb
  have hw := transport_w G (by linarith) hb
  have er : (Hol.zE (transport G b) n - Hol.zE G n).re =
      -⟪n, (⟪G.v, b⟫_ℝ / (1 + ⟪G.u, b⟫_ℝ)) • (G.u + b)⟫_ℝ := by
    rw [Complex.sub_re]; simp only [Hol.zE]; rw [hv, inner_sub_right]; ring
  have ei : (Hol.zE (transport G b) n - Hol.zE G n).im =
      -⟪n, (⟪G.w, b⟫_ℝ / (1 + ⟪G.u, b⟫_ℝ)) • (G.u + b)⟫_ℝ := by
    rw [Complex.sub_im]; simp only [Hol.zE]; rw [hw, inner_sub_right]; ring
  rw [er, ei, abs_neg, abs_neg]; linarith

/-- Core of the shared lemma, `r ≤ 1/5`, `‖n‖ = 1`. -/
theorem exists_angle_small {G G' : Frame} {n x : Space} {r : ℝ} (hn : ‖n‖ = 1) (hx : ⟪n, x⟫_ℝ = 0)
    (h1 : ‖G.u - x‖ ≤ r) (h2 : ‖G'.u - x‖ ≤ r) (hr : r ≤ 1 / 5) :
    ∃ k : ℤ, |angleIn G' (transport G G'.u).v - (angleIn G' n - angleIn G n) + 2 * π * k| ≤ 80 * r ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h1
  have hn0 : n ≠ 0 := by rw [← norm_pos_iff, hn]; norm_num
  obtain ⟨hin, hT⟩ := norm_zE_transport_sub hn hx G'.uu h1 h2 hr
  set T := transport G G'.u with hTdef
  have hTu : T.u = G'.u := transport_u G (by linarith) G'.uu
  set z := Hol.zE G n with hz
  have hz0 : z ≠ 0 := zE_ne_zero (r := r) hn0 hx (by linarith) h1
  have hT0 : Hol.zE T n ≠ 0 := zE_ne_zero (r := r) hn0 hx (by linarith) (by rw [hTu]; exact h2)
  have hG'0 : Hol.zE G' n ≠ 0 := zE_ne_zero (r := r) hn0 hx (by linarith) h2
  have hsame := zE_same_u hTu n
  have hTv0 : Hol.zE G' T.v ≠ 0 := by
    intro h; rw [h, zero_mul] at hsame; exact hG'0 hsame
  have hznorm : 9 / 10 ≤ ‖z‖ := by
    have a := Hol.norm_zE_sq G n
    have b := abs_inner_le hn hx h1
    have c : ⟪n, G.u⟫_ℝ ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [hn, ← hz] at a
    nlinarith [norm_nonneg z]
  set W := Hol.zE T n / z with hW
  have hW1 : ‖W - ((1 : ℝ) : ℂ)‖ ≤ 9 * r ^ 2 := by
    have : W - ((1 : ℝ) : ℂ) = (Hol.zE T n - z) / z := by
      rw [hW, sub_div, div_self hz0, Complex.ofReal_one]
    rw [this, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg r]
  have harg := Hol.abs_arg_le one_pos (by nlinarith) hW1
  rw [div_one] at harg
  have hW0 : W ≠ 0 := div_ne_zero hT0 hz0
  have hang : ((Complex.arg (Hol.zE G' T.v) - (Complex.arg (Hol.zE G' n) - Complex.arg z) : ℝ) : Real.Angle) =
      ((-Complex.arg W : ℝ) : Real.Angle) := by
    have e : Hol.zE T n = W * z := by rw [hW, div_mul_cancel₀ _ hz0]
    rw [hsame, e, Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_neg]
    rw [Complex.arg_mul_coe_angle hTv0 (mul_ne_zero hW0 hz0), Complex.arg_mul_coe_angle hW0 hz0]
    abel
  obtain ⟨k, hk⟩ := exists_of_angle hang
  refine ⟨-k, ?_⟩
  rw [angleIn_eq, angleIn_eq, angleIn_eq, hk]
  push_cast
  rw [show -Complex.arg W + 2 * π * k + 2 * π * -k = -Complex.arg W by ring, abs_neg]
  nlinarith [sq_nonneg r]

/-- **Shared lemma, frame form.** `G`, `G'` two frames whose base points have distance `≤ r` to `x`, `n ≠ 0` a tangent
vector at `x`. The angle of the transported `G.v` in `G'` is `angleIn G' n − angleIn G n`, up to `80 r²` and mod `2π`. -/
theorem exists_angle {G G' : Frame} {n x : Space} {r : ℝ} (hn : n ≠ 0) (hx : ⟪n, x⟫_ℝ = 0)
    (h1 : ‖G.u - x‖ ≤ r) (h2 : ‖G'.u - x‖ ≤ r) :
    ∃ k : ℤ, |angleIn G' (transport G G'.u).v - (angleIn G' n - angleIn G n) + 2 * π * k| ≤ 80 * r ^ 2 := by
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  rcases le_or_gt r (1 / 5) with hr | hr
  · have h := exists_angle_small (G := G) (G' := G') (n := ‖n‖⁻¹ • n) (x := x)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne'])
      (by rw [inner_smul_left, hx, mul_zero]) h1 h2 hr
    rwa [angleIn_smul _ _ (inv_pos.mpr hn0), angleIn_smul _ _ (inv_pos.mpr hn0)] at h
  · set a := angleIn G' (transport G G'.u).v - (angleIn G' n - angleIn G n)
    refine ⟨-round (a / (2 * π)), ?_⟩
    have hp : 0 < 2 * π := by positivity
    have h := abs_sub_round (a / (2 * π))
    have e : a + 2 * π * ((-round (a / (2 * π)) : ℤ) : ℝ) = 2 * π * (a / (2 * π) - round (a / (2 * π))) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos hp]
    nlinarith [pi_lt_d2]

/-- **Shared lemma, `misor` form**: lattices with the angles `θ` in `G` and `θ'` in `G'`; `θ − angleIn G n` is the angle of
the first lattice against the tangent vector `n` at `x`. -/
theorem misor_transport {G G' : Frame} {n x : Space} {r : ℝ} (hn : n ≠ 0) (hx : ⟪n, x⟫_ℝ = 0)
    (h1 : ‖G.u - x‖ ≤ r) (h2 : ‖G'.u - x‖ ≤ r) (θ θ' : ℝ) :
    |misor (angleIn G' (transport G G'.u).v + θ - θ') -
      misor ((θ - angleIn G n) - (θ' - angleIn G' n))| ≤ 80 * r ^ 2 := by
  obtain ⟨k, hk⟩ := exists_angle hn hx h1 h2
  rw [← misor_add_two_pi (angleIn G' (transport G G'.u).v + θ - θ') k]
  refine (misor_sub_le _ _).trans (le_trans (le_of_eq ?_) hk)
  congr 1; ring

/-! ## Squares -/

/-- The points of a square are within `√2 · 2^{−J}` of its centre. -/
theorem dist_centre_sq {J : ℕ} {q : Sq J} {x : Space} (hx : x ∈ cellS q) :
    ‖(frameQ q).u - x‖ ^ 2 ≤ 2 * (1 / 4) ^ J := by
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hx
  have hu : (frameQ q).u = gnom q.1 (centre q) := frameOf_u 1 J q
  rw [hu]
  refine (Hol.gnom_dist _ _ _).trans ?_
  rw [normSq_eq, Complex.sub_re, Complex.sub_im]
  have e : ((1 : ℝ) / 4) ^ J = (1 / 2 ^ J) ^ 2 := by
    rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, mul_comm J 2, pow_mul]; norm_num
  have a : ∀ t s : ℝ, |t - s| ≤ 1 / 2 ^ J → (s - t) ^ 2 ≤ (1 / 4) ^ J := by
    intro t s h
    rw [e, ← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith [a _ _ hz1, a _ _ hz2]

theorem dist_centre {J : ℕ} {q : Sq J} {x : Space} (hx : x ∈ cellS q) :
    ‖(frameQ q).u - x‖ ≤ √(2 * (1 / 4) ^ J) :=
  Real.le_sqrt_of_sq_le (dist_centre_sq hx)

/-- **Shared lemma, square form, any angles.** `x` a common point of the squares `q`, `q'` (also across an edge of the
cube), `n ≠ 0` a tangent vector at `x`, `θ`, `θ'` lattice angles in the frames of the squares: the misorientation measured
by transport is the difference of the angles against `n`, mod `π/3`, up to `160 · 4^{−J}`. -/
theorem mis_tangent' {J : ℕ} {q q' : Sq J} {x n : Space} (hq : x ∈ cellS q) (hq' : x ∈ cellS q') (hn : n ≠ 0)
    (hx : ⟪n, x⟫_ℝ = 0) (θ θ' : ℝ) :
    |misor (angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v + θ - θ') -
      misor ((θ - angleIn (frameQ q) n) - (θ' - angleIn (frameQ q') n))| ≤ 160 * (1 / 4) ^ J := by
  refine (misor_transport hn hx (dist_centre hq) (dist_centre hq') θ θ').trans (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity)]; ring

/-- **Shared lemma, arc form.** `F` the frame of a great circle through the common point `x` (`⟨x, F.w⟩ = 0`; e.g. the arc
of the common side): the misorientation is the difference of `relAng F` of the two lattice frames
`twist (frameQ q) θ`, `twist (frameQ q') θ'`, mod `π/3`, up to `160 · 4^{−J}`. The case `J ≤ 1` is only a trivial bound. -/
theorem mis_relAng {J : ℕ} {q q' : Sq J} {x : Space} (hq : x ∈ cellS q) (hq' : x ∈ cellS q') (F : Frame)
    (hx : ⟪x, F.w⟫_ℝ = 0) (θ θ' : ℝ) :
    |misor (angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v + θ - θ') -
      misor (relAng F (twist (frameQ q) θ) - relAng F (twist (frameQ q') θ'))| ≤ 160 * (1 / 4) ^ J := by
  have hn : -F.w ≠ 0 := by rw [neg_ne_zero, ← norm_pos_iff, norm_w]; norm_num
  have hx' : ⟪-F.w, x⟫_ℝ = 0 := by rw [inner_neg_left, real_inner_comm, hx, neg_zero]
  rcases Nat.lt_or_ge J 2 with hJ | hJ
  · have h1 := misor_le_pi (angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v + θ - θ')
    have h2 := misor_le_pi (relAng F (twist (frameQ q) θ) - relAng F (twist (frameQ q') θ'))
    have h3 := misor_nonneg (angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v + θ - θ')
    have h4 := misor_nonneg (relAng F (twist (frameQ q) θ) - relAng F (twist (frameQ q') θ'))
    have h5 : ((1 : ℝ) / 4) ^ 1 ≤ (1 / 4) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have := pi_lt_four
    rw [abs_le]; constructor <;> linarith
  · have hr : √(2 * ((1 : ℝ) / 4) ^ J) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      have : ((1 : ℝ) / 4) ^ J ≤ (1 / 4) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
      linarith
    obtain ⟨k, hk⟩ := relAng_twist F (frameQ q) θ (zE_ne_zero hn hx' hr (dist_centre hq))
    obtain ⟨k', hk'⟩ := relAng_twist F (frameQ q') θ' (zE_ne_zero hn hx' hr (dist_centre hq'))
    have e : relAng F (twist (frameQ q) θ) - relAng F (twist (frameQ q') θ') =
        ((θ - angleIn (frameQ q) (-F.w)) - (θ' - angleIn (frameQ q') (-F.w))) + 2 * π * ((k - k' : ℤ) : ℝ) := by
      rw [hk, hk']; push_cast; ring
    rw [e, misor_add_two_pi]
    exact mis_tangent' hq hq' hn hx' θ θ'

end Paper3.SqrtLimit.U.CubeMis
