import SqrtLimit.U.Defs
import SqrtUpper.A.Defect
import SqrtUpper.A.Holonomy
import SqrtUpper.A.Transition
import SqrtUpper.A.TransitionLocal

/-!
# Strips, part 3: the plane of the wall chart

* `spacing_bounds`: `ρ = 1.07… √A`.
* `wall_lower`, `wall_upper`, `wall_local`: the wall chart is a near-isometry near the arc, and locally onto.
* `shiftF`, `flipF`: moving the origin of a wall chart along its arc, and the rotation by `π`.
* `mem_hexLeft_scaled`, `mem_hexRight_scaled`: the sides of a block in the scale of the sphere; turning by `π/3` changes nothing.
* `angle_rot`: the angle condition of `StripProp` in the form that the transition estimates need.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy SphericalLogEnergy.Triangular Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-! ## Constants -/

theorem spacing_bounds : 107 / 100 ≤ spacing ∧ spacing ≤ 108 / 100 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h1 : √3 ≤ 1.7321 := by rw [sqrt_le_iff]; norm_num
  have h2 : 1.732 ≤ √3 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs : spacing = √(2 / √3) := rfl
  rw [hs]
  constructor
  · rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ h0]; nlinarith
  · rw [sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ h0]; nlinarith

theorem rho_eq {A : ℝ} (hA : 0 < A) : rhoOf A = √A * spacing := P1.rhoOf_eq hA.le

theorem lam_bounds {A : ℝ} (hA : 0 < A) :
    0 < √A ∧ √A ≤ rhoOf A ∧ rhoOf A ≤ 108 / 100 * √A ∧ 9 / 10 * rhoOf A ≤ √A := by
  have h0 : 0 < √A := sqrt_pos.mpr hA
  obtain ⟨h1, h2⟩ := spacing_bounds
  rw [rho_eq hA]
  refine ⟨h0, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## The wall chart is a near-isometry -/

theorem inner_wall_wall (F : Frame) (Z Z' : ℂ) : ⟪wallChart F Z, wallChart F Z'⟫_ℝ =
    rad Z.re * rad Z'.re * cos (Z.im - Z'.im) + Z.re * Z'.re := by
  rw [Tr.wall_comb, Tr.wall_comb, A.Frame.inner_comb2, cos_sub]; ring

theorem norm_wall_sub_sq (F : Frame) {Z Z' : ℂ} (h : |Z.re| < 1) (h' : |Z'.re| < 1) :
    ‖wallChart F Z - wallChart F Z'‖ ^ 2 =
      2 - 2 * (rad Z.re * rad Z'.re * cos (Z.im - Z'.im) + Z.re * Z'.re) := by
  rw [norm_sub_sq_real, norm_wall F h, norm_wall F h', inner_wall_wall]; ring

theorem wall_lower (F : Frame) {Z Z' : ℂ} (h : |Z.re| ≤ 1 / 20) (h' : |Z'.re| ≤ 1 / 20)
    (hy : |Z.im - Z'.im| ≤ 1 / 2) : ‖Z - Z'‖ ≤ 21 / 20 * ‖wallChart F Z - wallChart F Z'‖ := by
  have h1 : |Z.re| < 1 := by linarith
  have h1' : |Z'.re| < 1 := by linarith
  have hx : Z.re ^ 2 ≤ 1 / 400 := by rw [← sq_abs]; nlinarith [abs_nonneg Z.re]
  have hx' : Z'.re ^ 2 ≤ 1 / 400 := by rw [← sq_abs]; nlinarith [abs_nonneg Z'.re]
  have r1 := P1.rad_sq h1
  have r2 := P1.rad_sq h1'
  have r3 := P1.rad_pos h1
  have r4 := P1.rad_pos h1'
  have key := norm_wall_sub_sq F h1 h1'
  set t := Z.im - Z'.im with ht
  have ht2 : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hcos : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 * (5 / 96) := by
    have := (abs_le.mp (Real.cos_bound (x := t) (by linarith))).2
    have e : |t| ^ 4 = t ^ 4 := by
      rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [e] at this; linarith
  have hrr1 : rad Z.re * rad Z'.re ≤ 1 - (Z.re ^ 2 + Z'.re ^ 2) / 2 := by
    nlinarith [sq_nonneg (rad Z.re - rad Z'.re)]
  have hrr2 : 399 / 400 ≤ rad Z.re * rad Z'.re := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, r1, r2]; nlinarith
  have hn : ‖Z - Z'‖ ^ 2 = (Z.re - Z'.re) ^ 2 + t ^ 2 := by
    rw [normSq_eq, Complex.sub_re, Complex.sub_im]
  have hc1 : 0.97 * (t ^ 2 / 2) ≤ 1 - cos t := by nlinarith [sq_nonneg t]
  have hc2 : 399 / 400 * (0.97 * (t ^ 2 / 2)) ≤ rad Z.re * rad Z'.re * (1 - cos t) :=
    mul_le_mul hrr2 hc1 (by positivity) (by positivity)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, key, hn]
  nlinarith [sq_nonneg (Z.re - Z'.re), sq_nonneg t]

theorem wall_upper (F : Frame) {Z Z' : ℂ} (h : |Z.re| ≤ 1 / 20) (h' : |Z'.re| ≤ 1 / 20) :
    ‖wallChart F Z - wallChart F Z'‖ ≤ 101 / 100 * ‖Z - Z'‖ := by
  have hconv : Convex ℝ {z : ℂ | |z.re| ≤ 1 / 20} := by
    have : {z : ℂ | |z.re| ≤ 1 / 20} = Complex.reCLM ⁻¹' (Icc (-(1 / 20)) (1 / 20)) := by
      ext z; simp [abs_le]
    rw [this]; exact (convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap
  refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := dWall F)
    (fun z hz => (hasFDerivAt_wall F (lt_of_le_of_lt hz (by norm_num))).hasFDerivWithinAt)
    (fun z hz => ?_) h' h
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  refine A3.Lens.norm_dWall_le F ?_ v
  have hz' : |z.re| ≤ 1 / 20 := hz
  rw [← sq_abs]; nlinarith [abs_nonneg z.re]

/-- Points near `ψ Z` are values of `ψ` near `Z`. -/
theorem wall_local (F : Frame) {Z : ℂ} (h : |Z.re| ≤ 1 / 50) (hy : |Z.im| ≤ 1 / 8) {P : Space}
    (hP : ‖P‖ = 1) (hd : ‖P - wallChart F Z‖ ≤ 1 / 50) :
    ∃ Z' : ℂ, wallChart F Z' = P ∧ ‖Z' - Z‖ ≤ 21 / 20 * ‖P - wallChart F Z‖ := by
  have h1 : |Z.re| < 1 := by linarith
  have r1 := P1.rad_sq h1
  have r3 := P1.rad_pos h1
  have hx : Z.re ^ 2 ≤ 1 / 2500 := by rw [← sq_abs]; nlinarith [abs_nonneg Z.re]
  have hr : 99 / 100 ≤ rad Z.re := by nlinarith
  have hr1 : rad Z.re ≤ 1 := by nlinarith [sq_nonneg Z.re]
  have hc : 127 / 128 ≤ cos Z.im := by
    have := one_sub_sq_div_two_le_cos (x := Z.im)
    have h2 : Z.im ^ 2 ≤ 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg Z.im]
    linarith
  have hs : |sin Z.im| ≤ 1 / 8 := abs_sin_le_abs.trans hy
  have hu : ⟪wallChart F Z, F.u⟫_ℝ = rad Z.re * cos Z.im := by
    rw [Tr.wall_comb, F.inner_comb_u]
  have hv : ⟪wallChart F Z, F.v⟫_ℝ = rad Z.re * sin Z.im := by
    rw [Tr.wall_comb, F.inner_comb_v]
  have hw := inner_wall_w F Z
  have d1 := (Defect.inner_sub_le P (wallChart F Z) F.u F.uu).trans hd
  have d2 := (Defect.inner_sub_le P (wallChart F Z) F.v F.vv).trans hd
  have d3 := (Defect.inner_sub_le P (wallChart F Z) F.w F.ww).trans hd
  rw [hu] at d1; rw [hv] at d2; rw [hw] at d3
  have hu1 : 95 / 100 ≤ ⟪P, F.u⟫_ℝ := by
    have := (abs_le.mp d1).1; nlinarith
  have hv1 : |⟪P, F.v⟫_ℝ| ≤ 15 / 100 := by
    have h2 : |rad Z.re * sin Z.im| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos r3]; nlinarith [abs_nonneg (sin Z.im)]
    have := abs_sub_abs_le_abs_sub ⟪P, F.v⟫_ℝ (rad Z.re * sin Z.im)
    linarith
  set Z' : ℂ := Complex.I * Ξ F P with hZ'
  have hψ : wallChart F Z' = P := by
    rw [wallChart, hZ', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    exact Ψ_Ξ F hP (by linarith)
  have hre : Z'.re = -⟪P, F.w⟫_ℝ := by
    rw [hZ', Complex.I_mul_re, Defect.Ξ_im]
  have him : Z'.im = arctan (⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ) := by
    rw [hZ', Complex.I_mul_im, Defect.Ξ_re]
  refine ⟨Z', hψ, ?_⟩
  rw [← hψ]
  refine wall_lower F ?_ (by linarith) ?_
  · rw [hre, abs_neg]
    have := abs_sub_abs_le_abs_sub ⟪P, F.w⟫_ℝ (-Z.re)
    rw [abs_neg] at this; linarith
  · have h5 : |⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ| ≤ 1 / 5 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < ⟪P, F.u⟫_ℝ), div_le_iff₀ (by linarith)]
      linarith
    have h6 := Defect.arctan_lip (⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ) 0
    rw [arctan_zero, sub_zero, sub_zero, ← him] at h6
    have := abs_sub Z'.im Z.im
    linarith

/-! ## Moving the frame -/

/-- The frame at the point `arc F t`, with the same `w`. -/
def shiftF (F : Frame) (t : ℝ) : Frame :=
  A.Frame.ofOrtho (cos t • F.u + sin t • F.v + (0 : ℝ) • F.w) (-sin t • F.u + cos t • F.v + (0 : ℝ) • F.w)
    ((0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w)
    (by rw [A.Frame.inner_comb2]; linear_combination cos_sq_add_sin_sq t)
    (by rw [A.Frame.inner_comb2]; linear_combination cos_sq_add_sin_sq t)
    (by rw [A.Frame.inner_comb2]; ring)
    (by rw [A.Frame.inner_comb2]; ring) (by rw [A.Frame.inner_comb2]; ring)
    (by rw [A.Frame.inner_comb2]; ring)
    (by rw [F.triple_comb]; linear_combination cos_sq_add_sin_sq t)

/-- The frame turned by `π` about `u`. -/
def flipF (F : Frame) : Frame :=
  A.Frame.ofOrtho ((1 : ℝ) • F.u + (0 : ℝ) • F.v + (0 : ℝ) • F.w)
    ((0 : ℝ) • F.u + (-1 : ℝ) • F.v + (0 : ℝ) • F.w)
    ((0 : ℝ) • F.u + (0 : ℝ) • F.v + (-1 : ℝ) • F.w)
    (by rw [A.Frame.inner_comb2]; ring) (by rw [A.Frame.inner_comb2]; ring)
    (by rw [A.Frame.inner_comb2]; ring) (by rw [A.Frame.inner_comb2]; ring)
    (by rw [A.Frame.inner_comb2]; ring) (by rw [A.Frame.inner_comb2]; ring)
    (by rw [F.triple_comb]; ring)

theorem shiftF_w (F : Frame) (t : ℝ) : (shiftF F t).w = F.w := by
  show (0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w = F.w
  simp

theorem flipF_u (F : Frame) : (flipF F).u = F.u := by
  show (1 : ℝ) • F.u + (0 : ℝ) • F.v + (0 : ℝ) • F.w = F.u
  simp

theorem flipF_v (F : Frame) : (flipF F).v = -F.v := by
  show (0 : ℝ) • F.u + (-1 : ℝ) • F.v + (0 : ℝ) • F.w = -F.v
  simp

theorem flipF_w (F : Frame) : (flipF F).w = -F.w := by
  show (0 : ℝ) • F.u + (0 : ℝ) • F.v + (-1 : ℝ) • F.w = -F.w
  simp

theorem wall_shift (F : Frame) (t : ℝ) (Z : ℂ) :
    wallChart (shiftF F t) Z = wallChart F (Z + (t : ℂ) * Complex.I) := by
  rw [Tr.wall_comb, Tr.wall_comb]
  have e1 : (Z + (t : ℂ) * Complex.I).re = Z.re := by simp
  have e2 : (Z + (t : ℂ) * Complex.I).im = Z.im + t := by simp
  rw [e1, e2, cos_add, sin_add]
  show _ • (cos t • F.u + sin t • F.v + (0 : ℝ) • F.w) +
    _ • (-sin t • F.u + cos t • F.v + (0 : ℝ) • F.w) +
    _ • ((0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w) = _
  module

theorem wall_flip (F : Frame) (Z : ℂ) : wallChart (flipF F) Z = wallChart F (-Z) := by
  rw [Tr.wall_comb, Tr.wall_comb, flipF_u, flipF_v, flipF_w]
  simp only [Complex.neg_re, Complex.neg_im, cos_neg, sin_neg, P1.rad, neg_sq]
  module

theorem shiftF_u (F : Frame) (t : ℝ) : (shiftF F t).u = arc F t := by
  rw [arc, Tr.wall_comb]
  show cos t • F.u + sin t • F.v + (0 : ℝ) • F.w = _
  simp [P1.rad]

theorem relAng_shift (F G : Frame) (t : ℝ) : relAng (shiftF F t) G = relAng F G := by
  rw [relAng, relAng, shiftF_w]

/-! ## Lattice rotations by multiples of `π/3` -/

/-- Multiplication by `u` maps the lattices and their hexagons to themselves. -/
def Rot (u : ℂ) : Prop :=
  ‖u‖ = 1 ∧ (∀ A q, IsLat A q → IsLat A (u * q)) ∧
    ∀ A p z, z ∈ hexAt A p → u * z ∈ hexAt A (u * p)

theorem Rot.mul {u v : ℂ} (h : Rot u) (h' : Rot v) : Rot (u * v) :=
  ⟨by rw [norm_mul, h.1, h'.1, one_mul], fun A q hq => by rw [mul_assoc]; exact h.2.1 A _ (h'.2.1 A q hq),
    fun A p z hz => by rw [mul_assoc, mul_assoc]; exact h.2.2 A _ _ (h'.2.2 A p z hz)⟩

theorem rot_one : Rot 1 := ⟨norm_one, fun A q hq => by rwa [one_mul], fun A p z hz => by rwa [one_mul, one_mul]⟩

theorem tau_sq : tau * tau = tau - 1 := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [Complex.mul_re, Complex.sub_re, P1.tau_re', P1.tau_im', Complex.one_re]; linarith
  · rw [Complex.mul_im, Complex.sub_im, P1.tau_re', P1.tau_im', Complex.one_im]; ring

theorem rot_tau : Rot tau := by
  refine ⟨P1.norm_nrm 2, ?_, ?_⟩
  · rintro A _ ⟨k, l, rfl⟩
    refine ⟨-l, k + l, ?_⟩
    simp only [P1.latPt]; push_cast
    linear_combination ((rhoOf A : ℂ) * l) * tau_sq
  · intro A p z hz
    simp only [hexAt, mem_setOf_eq] at hz ⊢
    rw [← mul_sub, mul_div_assoc]
    set w := (z - p) / (√A : ℂ)
    rw [P1.mem_refHex] at hz ⊢
    obtain ⟨h1, h2, h3⟩ := hz
    have h3' : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    have e1 : (tau * w).re = (w.re - √3 * w.im) / 2 := by
      rw [Complex.mul_re, P1.tau_re', P1.tau_im']; ring
    have e2 : √3 * (tau * w).im = (3 * w.re + √3 * w.im) / 2 := by
      rw [Complex.mul_im, P1.tau_re', P1.tau_im']; linear_combination (w.re / 2) * h3'
    rw [e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_two]; linarith
    · rw [show (w.re - √3 * w.im) / 2 + (3 * w.re + √3 * w.im) / 2 = 2 * w.re by ring, abs_mul, abs_two]
      linarith
    · rw [show (w.re - √3 * w.im) / 2 - (3 * w.re + √3 * w.im) / 2 = -(w.re + √3 * w.im) by ring, abs_neg]
      exact h2

theorem tau_exp : tau = Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_pi_div_three, P1.tau_re']
  · rw [Complex.exp_ofReal_mul_I_im, sin_pi_div_three, P1.tau_im']

theorem rot_exp (k : ℤ) : Rot (Complex.exp (((k * (π / 3) : ℝ) : ℂ) * Complex.I)) := by
  have hinv : Rot (Complex.exp (((-(π / 3) : ℝ) : ℂ) * Complex.I)) := by
    have h5 := rot_tau.mul (rot_tau.mul (rot_tau.mul (rot_tau.mul rot_tau)))
    convert h5 using 1
    rw [tau_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  induction k using Int.induction_on with
  | zero => simpa using rot_one
  | succ k ih =>
    have := ih.mul rot_tau
    rw [tau_exp, ← Complex.exp_add] at this
    convert this using 2
    push_cast; ring
  | pred k ih =>
    have := ih.mul hinv
    rw [← Complex.exp_add] at this
    convert this using 2
    push_cast; ring

/-! ## The sides of a block on the scale `√A` -/

theorem rhoOf_one : rhoOf 1 = spacing := by rw [rho_eq one_pos, sqrt_one, one_mul]

theorem isLat_scale {A : ℝ} (hA : 0 < A) {p : ℂ} : IsLat 1 p ↔ IsLat A ((√A : ℂ) * p) := by
  have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  have e : ∀ k l, (√A : ℂ) * P1.latPt 1 k l = P1.latPt A k l := by
    intro k l; simp only [P1.latPt]; rw [rho_eq hA, rhoOf_one]; push_cast; ring
  constructor
  · rintro ⟨k, l, rfl⟩; exact ⟨k, l, e k l⟩
  · rintro ⟨k, l, h⟩; exact ⟨k, l, mul_left_cancel₀ h0 (h.trans (e k l).symm)⟩

theorem hexAt_scale {A : ℝ} (hA : 0 < A) {p z : ℂ} :
    z ∈ hexAt 1 p ↔ (√A : ℂ) * z ∈ hexAt A ((√A : ℂ) * p) := by
  have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  simp only [hexAt, mem_setOf_eq]
  rw [← mul_sub, mul_div_cancel_left₀ _ h0, sqrt_one, Complex.ofReal_one, div_one]

theorem mem_triLattice {p : ℂ} : p ∈ triLattice (rhoOf 1) 0 ↔ IsLat 1 p := by
  simp [triLattice, IsLat, P1.latPt]

/-- The unit number of the angle `α`, turned by `kπ/3`. -/
def uk (α : ℝ) (k : ℤ) : ℂ := Complex.exp (((α + k * (π / 3) : ℝ) : ℂ) * Complex.I)

theorem norm_uk (α : ℝ) (k : ℤ) : ‖uk α k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem conj_mul_unit {a : ℂ} (ha : ‖a‖ = 1) : conj a * a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num

theorem hex_scaled {A : ℝ} (hA : 0 < A) (Q : ℝ → Prop) (α : ℝ) (k : ℤ) (o z : ℂ) :
    (∃ p ∈ triLattice (rhoOf 1) 0, Q (o + Complex.exp (α * Complex.I) * p).re ∧
      Complex.exp (-(α * Complex.I)) * (z - o) ∈ hexAt 1 p) ↔
    ∃ q, IsLat A q ∧ Q (((√A : ℂ) * o + uk α k * q).re / √A) ∧
      conj (uk α k) * ((√A : ℂ) * z - (√A : ℂ) * o) ∈ hexAt A q := by
  have hl := sqrt_pos.mpr hA
  have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set u := Complex.exp (((k * (π / 3) : ℝ) : ℂ) * Complex.I) with hu
  set v := Complex.exp ((((-k : ℤ) * (π / 3) : ℝ) : ℂ) * Complex.I) with hv
  have huv : u * v = 1 := by rw [hu, hv, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hu' : Rot u := rot_exp k
  have hv' : Rot v := rot_exp (-k)
  have ea : uk α k = Complex.exp (α * Complex.I) * u := by
    rw [uk, hu, ← Complex.exp_add]; congr 1; push_cast; ring
  have ec : conj (uk α k) = Complex.exp (-(α * Complex.I)) * v := by
    rw [uk, ← Complex.exp_conj, hv, ← Complex.exp_add]
    congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hre : ∀ w : ℂ, ((√A : ℂ) * w).re / √A = w.re := fun w => by
    rw [Complex.re_ofReal_mul]; field_simp
  rw [ec, ea]
  constructor
  · rintro ⟨p, hp, hQ, hz⟩
    refine ⟨(√A : ℂ) * (v * p), (isLat_scale hA).mp (hv'.2.1 _ _ (mem_triLattice.mp hp)), ?_, ?_⟩
    · rw [show (√A : ℂ) * o + Complex.exp (α * Complex.I) * u * ((√A : ℂ) * (v * p)) =
        (√A : ℂ) * (o + Complex.exp (α * Complex.I) * p) by
          linear_combination ((√A : ℂ) * Complex.exp (α * Complex.I) * p) * huv, hre]
      exact hQ
    · have := (hexAt_scale hA).mp (hv'.2.2 _ _ _ hz)
      convert this using 1; ring
  · rintro ⟨q, hq, hQ, hz⟩
    set p := u * ((√A : ℂ)⁻¹ * q) with hp
    have hq' : (√A : ℂ) * ((√A : ℂ)⁻¹ * q) = q := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    refine ⟨p, mem_triLattice.mpr (hu'.2.1 _ _ ((isLat_scale hA).mpr (by rwa [hq']))), ?_, ?_⟩
    · rw [show (√A : ℂ) * o + Complex.exp (α * Complex.I) * u * q =
        (√A : ℂ) * (o + Complex.exp (α * Complex.I) * p) by
          rw [hp]; linear_combination (-(Complex.exp (α * Complex.I) * u)) * hq', hre] at hQ
      exact hQ
    · have h1 : v * (Complex.exp (-(α * Complex.I)) * (z - o)) ∈ hexAt 1 ((√A : ℂ)⁻¹ * q) := by
        rw [hexAt_scale hA, hq']; convert hz using 1; ring
      have h2 := hu'.2.2 _ _ _ h1
      rwa [show ∀ w : ℂ, u * (v * w) = w from fun w => by rw [← mul_assoc, huv, one_mul]] at h2

theorem mem_hexLeft_scaled {A : ℝ} (hA : 0 < A) (α x : ℝ) (k : ℤ) (o z : ℂ) :
    z ∈ hexLeft α o x ↔ ∃ q, IsLat A q ∧ ((√A : ℂ) * o + uk α k * q).re < √A * x ∧
      conj (uk α k) * ((√A : ℂ) * z - (√A : ℂ) * o) ∈ hexAt A q := by
  have := hex_scaled hA (fun t => t < x) α k o z
  simp only [div_lt_iff₀ (sqrt_pos.mpr hA), mul_comm x] at this
  exact this

theorem mem_hexRight_scaled {A : ℝ} (hA : 0 < A) (α x : ℝ) (k : ℤ) (o z : ℂ) :
    z ∈ hexRight α o x ↔ ∃ q, IsLat A q ∧ √A * x < ((√A : ℂ) * o + uk α k * q).re ∧
      conj (uk α k) * ((√A : ℂ) * z - (√A : ℂ) * o) ∈ hexAt A q := by
  have := hex_scaled hA (fun t => x < t) α k o z
  simp only [lt_div_iff₀ (sqrt_pos.mpr hA), mul_comm x] at this
  exact this

/-! ## The angle -/

/-- `ζ = ⟨G.w, F.v⟩ + i⟨G.w, F.w⟩`, the direction of `G.w` in the frame `F`. -/
def zt (F G : Frame) : ℂ := ⟨⟪G.w, F.v⟫_ℝ, ⟪G.w, F.w⟫_ℝ⟩

/-- The angle condition of `StripProp` as a condition on the rotation part of the transition. -/
theorem angle_rot {F G : Frame} {β m η : ℝ} (hm : 0 < m) (hη : ‖F.u - G.u‖ ≤ η) (hηm : η ≤ m / 200)
    (hm1 : m ≤ 1) (h : misor (relAng F G - β - 3 * m) ≤ 11 / 10 * m) :
    ∃ k : ℤ, ∀ α, |α - β| ≤ m → ∃ d : ℝ, 17 / 20 * m ≤ d ∧ d ≤ 103 / 20 * m ∧
      uk α k * conj (zt F G) = Complex.exp (-(d : ℂ) * Complex.I) * (‖zt F G‖ : ℂ) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  set φ := relAng F G with hφ
  set k := round ((φ - β - 3 * m) / (π / 3)) with hk
  refine ⟨k, fun α hα => ?_⟩
  set ξ := Hol.zE G (-F.w) with hξ
  have hang : φ = -Complex.arg ξ := by
    rw [hφ, relAng, angleIn, hξ, Hol.zE, ← Complex.mk_eq_add_mul_I]
  have nw : ‖F.w‖ = 1 := by
    have : ‖F.w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, F.ww]
    nlinarith [norm_nonneg F.w]
  -- `ξ` is almost a unit
  have hξ1 : 1 - η ^ 2 ≤ ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ 1 := by
    have h1 := Hol.norm_zE_sq G (-F.w)
    rw [norm_neg, nw, inner_neg_left] at h1
    have h2 : |⟪F.w, G.u⟫_ℝ| ≤ η :=
      (Hol.abs_inner_w_le F G.u).trans ((norm_sub_rev _ _).trans_le hη)
    have h3 : ⟪F.w, G.u⟫_ℝ ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [← hξ] at h1
    constructor <;> nlinarith [sq_nonneg ⟪F.w, G.u⟫_ℝ]
  have hη1 : η ^ 2 ≤ 1 / 100 := by nlinarith
  have hξ2 : |‖ξ‖ - 1| ≤ η ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg ξ]
  -- `conj ζ` is almost `ξ`
  have hζξ : ‖conj (zt F G) - ξ‖ ≤ η ^ 2 / 2 := by
    have h1 := Hol.norm_zE_v_add F G
    rw [norm_sub_rev] at h1
    have h2 : conj (zt F G) - ξ =
        (((Hol.zE F G.v + Complex.I * Hol.zE F G.w).im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [zt, hξ, Hol.zE, real_inner_comm F.w G.v]; ring
      · simp [zt, hξ, Hol.zE, real_inner_comm F.w G.w]
    rw [h2, Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans (h1.trans ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) hη 2
    linarith
  have hpol : Complex.exp ((φ : ℂ) * Complex.I) * ξ = ‖ξ‖ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I ξ
    nth_rw 1 [← h1]
    rw [hang, mul_left_comm, ← Complex.exp_add]
    push_cast; rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  set W := Complex.exp ((φ : ℂ) * Complex.I) * conj (zt F G) with hW
  have hW1 : ‖W - (1 : ℝ)‖ ≤ 2 * η ^ 2 := by
    have e : W - (1 : ℝ) = Complex.exp ((φ : ℂ) * Complex.I) * (conj (zt F G) - ξ) +
        ((‖ξ‖ - 1 : ℝ) : ℂ) := by
      push_cast; rw [mul_sub, hpol, hW]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [sq_nonneg η]
  have harg := Hol.abs_arg_le one_pos (by linarith) hW1
  have hηm2 : 2 * η ^ 2 ≤ m / 100 := by nlinarith
  rw [div_one] at harg
  have hnW : ‖W‖ = ‖zt F G‖ := by
    rw [hW, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  set ε := φ - β - 3 * m - π / 3 * k with hε
  have hε1 : |ε| ≤ 11 / 10 * m := h
  refine ⟨3 * m + ε - (α - β) - Complex.arg W, ?_, ?_, ?_⟩
  · linarith [(abs_le.mp hε1).1, (abs_le.mp hα).2, (abs_le.mp harg).2]
  · linarith [(abs_le.mp hε1).2, (abs_le.mp hα).1, (abs_le.mp harg).1]
  · rw [← hnW]
    have h1 := Complex.norm_mul_exp_arg_mul_I W
    have e1 : uk α k = Complex.exp (-((3 * m + ε - (α - β) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [uk, ← Complex.exp_add]; congr 1; rw [hε]; push_cast; ring
    rw [e1, mul_assoc, ← hW]
    nth_rw 1 [← h1]
    rw [mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2; push_cast; ring

theorem zt_flip (F G : Frame) : zt (flipF F) G = -zt F G := by
  apply Complex.ext <;> simp [zt, flipF_v, flipF_w]

end Paper3.SqrtLimit.U.StripAux
