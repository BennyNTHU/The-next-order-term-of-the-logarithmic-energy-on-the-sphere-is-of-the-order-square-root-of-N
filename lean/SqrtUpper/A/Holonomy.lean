import SqrtUpper.A.Grid

/-!
# Node A, part 3: the holonomy of the square frames

* `zE E x = ⟨x, v_E⟩ + i⟨x, w_E⟩`, so `zeta C' q e = zE e.frame (frameOf C' J q).w`.
* Twist step: `zE (twist F t).w = e^{it} zE F.w` up to `1 − ⟨u_F, u_E⟩` (`norm_zE_v_add`).
* Transport step: `zE` changes by at most `‖b − u‖(‖u − u_E‖ + ‖b − u_E‖)` (`norm_zE_transport`).
* The gnomonic map is `1`-Lipschitz (`gnom_dist`), so level `i` costs at most `7·4^{−i}`.
* `frame_near`: the frame of a square adjacent to `e` is within `2·2^{−J}` of `v₁`.
* `holonomy`: `ζ_right/|ζ_right| = e^{id} ζ_left/|ζ_left|`, `d = ς C' 4^{−level} + O((C'/3 + C₁) 4^{−level})`.
-/

noncomputable section

open Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A.Hol

open SphericalLogEnergy P1

/-! ### The calculus of `zE` -/

def zE (E : Frame) (x : Space) : ℂ := ⟨⟪x, E.v⟫_ℝ, ⟪x, E.w⟫_ℝ⟩

theorem zE_add (E : Frame) (x y : Space) : zE E (x + y) = zE E x + zE E y := by
  apply Complex.ext <;> simp [zE, inner_add_left]

theorem zE_sub (E : Frame) (x y : Space) : zE E (x - y) = zE E x - zE E y := by
  apply Complex.ext <;> simp [zE, inner_sub_left]

theorem zE_smul (E : Frame) (a : ℝ) (x : Space) : zE E (a • x) = (a : ℂ) * zE E x := by
  apply Complex.ext <;> simp [zE, inner_smul_left]

theorem zE_u (E : Frame) : zE E E.u = 0 := by
  apply Complex.ext <;> simp [zE, E.uv, E.uw]

theorem norm_zE_sq (E : Frame) (x : Space) : ‖zE E x‖ ^ 2 + ⟪x, E.u⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have h := E.norm_comb ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ
  rw [← E.expand x] at h
  rw [normSq_eq, h]; simp only [zE]; ring

theorem norm_zE_le (E : Frame) (x : Space) : ‖zE E x‖ ≤ ‖x‖ := by
  have h := norm_zE_sq E x
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ⟪x, E.u⟫_ℝ]) (norm_nonneg _) |>.2

theorem norm_zE_le_sub (E : Frame) (x : Space) : ‖zE E x‖ ≤ ‖x - E.u‖ := by
  have h := norm_zE_le E (x - E.u)
  rwa [zE_sub, zE_u, sub_zero] at h

theorem inner_v_cross (E : Frame) (x y : Space) : ⟪cross x y, E.v⟫_ℝ =
    ⟪x, E.w⟫_ℝ * ⟪y, E.u⟫_ℝ - ⟪x, E.u⟫_ℝ * ⟪y, E.w⟫_ℝ := by
  have h := E.triple_comb 0 1 0 ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ ⟪y, E.u⟫_ℝ ⟪y, E.v⟫_ℝ ⟪y, E.w⟫_ℝ
  rw [← E.expand x, ← E.expand y, zero_smul, zero_smul, one_smul, zero_add, add_zero] at h
  rw [real_inner_comm, inner_cross, h]; ring

theorem inner_w_cross (E : Frame) (x y : Space) : ⟪cross x y, E.w⟫_ℝ =
    ⟪x, E.u⟫_ℝ * ⟪y, E.v⟫_ℝ - ⟪x, E.v⟫_ℝ * ⟪y, E.u⟫_ℝ := by
  have h := E.triple_comb 0 0 1 ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ ⟪y, E.u⟫_ℝ ⟪y, E.v⟫_ℝ ⟪y, E.w⟫_ℝ
  rw [← E.expand x, ← E.expand y, zero_smul, zero_smul, one_smul, zero_add, zero_add] at h
  rw [real_inner_comm, inner_cross, h]; ring

theorem inner_u_cross (E : Frame) (x y : Space) : ⟪cross x y, E.u⟫_ℝ =
    ⟪x, E.v⟫_ℝ * ⟪y, E.w⟫_ℝ - ⟪x, E.w⟫_ℝ * ⟪y, E.v⟫_ℝ := by
  have h := E.triple_comb 1 0 0 ⟪x, E.u⟫_ℝ ⟪x, E.v⟫_ℝ ⟪x, E.w⟫_ℝ ⟪y, E.u⟫_ℝ ⟪y, E.v⟫_ℝ ⟪y, E.w⟫_ℝ
  rw [← E.expand x, ← E.expand y, zero_smul, zero_smul, one_smul, add_zero, add_zero] at h
  rw [real_inner_comm, inner_cross, h]; ring

theorem frame_v_eq (F : Frame) : F.v = cross F.w F.u := by
  have hu := inner_u_cross F F.w F.u
  have hv := inner_v_cross F F.w F.u
  have hw := inner_w_cross F F.w F.u
  have h1 : ⟪F.w, F.u⟫_ℝ = 0 := by rw [real_inner_comm, F.uw]
  have h2 : ⟪F.w, F.v⟫_ℝ = 0 := by rw [real_inner_comm, F.vw]
  rw [h2, F.uv, F.ww, F.uw] at hu
  rw [F.ww, F.uu, h1, F.uw] at hv
  rw [h1, F.uv, h2, F.uu] at hw
  rw [F.expand (cross F.w F.u), hu, hv, hw]
  simp

theorem norm_sub_sq_frame (E : Frame) {x : Space} (hx : ⟪x, x⟫_ℝ = 1) :
    ‖x - E.u‖ ^ 2 = 2 * (1 - ⟪x, E.u⟫_ℝ) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hx, E.uu]; ring

/-- The defect of `zE v = −i zE w`: its norm is exactly `1 − ⟨u_F, u_E⟩`. -/
theorem norm_zE_v_add (E F : Frame) :
    ‖zE E F.v + Complex.I * zE E F.w‖ ≤ ‖F.u - E.u‖ ^ 2 / 2 := by
  have hD := norm_sub_sq_frame E F.uu
  have h0 : 0 ≤ 1 - ⟪F.u, E.u⟫_ℝ := by nlinarith [sq_nonneg ‖F.u - E.u‖]
  have hu := E.norm_comb ⟪F.u, E.u⟫_ℝ ⟪F.u, E.v⟫_ℝ ⟪F.u, E.w⟫_ℝ
  rw [← E.expand F.u, ← real_inner_self_eq_norm_sq, F.uu] at hu
  have hw := E.norm_comb ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ
  rw [← E.expand F.w, ← real_inner_self_eq_norm_sq, F.ww] at hw
  have huw := A.Frame.inner_comb2 E ⟪F.u, E.u⟫_ℝ ⟪F.u, E.v⟫_ℝ ⟪F.u, E.w⟫_ℝ ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ
  rw [← E.expand F.u, ← E.expand F.w, F.uw] at huw
  have hs : ‖zE E F.v + Complex.I * zE E F.w‖ ^ 2 = (1 - ⟪F.u, E.u⟫_ℝ) ^ 2 := by
    rw [normSq_eq, frame_v_eq F]
    simp only [zE, inner_v_cross, inner_w_cross, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    generalize ⟪F.u, E.u⟫_ℝ = a at *
    generalize ⟪F.u, E.v⟫_ℝ = b at *
    generalize ⟪F.u, E.w⟫_ℝ = c at *
    generalize ⟪F.w, E.u⟫_ℝ = α at *
    generalize ⟪F.w, E.v⟫_ℝ = β at *
    generalize ⟪F.w, E.w⟫_ℝ = γ at *
    linear_combination (-α ^ 2) * hu - (1 - a) ^ 2 * hw - 2 * (1 - a) * α * huw
  have := (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).mp hs
  rw [this, hD]; linarith

/-- Twist step. -/
theorem norm_zE_twist (E F : Frame) (t : ℝ) :
    ‖zE E (twist F t).w - Complex.exp ((t : ℂ) * Complex.I) * zE E F.w‖ ≤ ‖F.u - E.u‖ ^ 2 / 2 := by
  have h : zE E (twist F t).w - Complex.exp ((t : ℂ) * Complex.I) * zE E F.w =
      ((-sin t : ℝ) : ℂ) * (zE E F.v + Complex.I * zE E F.w) := by
    rw [twist_w, zE_add, zE_smul, zE_smul, Complex.exp_mul_I]
    push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  calc |sin t| * _ ≤ 1 * _ := by gcongr; exact abs_sin_le_one t
    _ ≤ _ := by rw [one_mul]; exact norm_zE_v_add E F

theorem abs_inner_w_le (F : Frame) (x : Space) : |⟪F.w, x⟫_ℝ| ≤ ‖x - F.u‖ := by
  have h : ⟪F.w, x⟫_ℝ = ⟪F.w, x - F.u⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm F.u F.w, F.uw, sub_zero]
  have hw : ‖F.w‖ = 1 := by
    have := F.ww; rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg F.w]
  rw [h]
  simpa [hw] using abs_real_inner_le_norm F.w (x - F.u)

/-- Transport step. -/
theorem norm_zE_transport (E F : Frame) {b : Space} (hb : ⟪b, b⟫_ℝ = 1) (h0 : 0 ≤ ⟪F.u, b⟫_ℝ) :
    ‖zE E (transport F b).w - zE E F.w‖ ≤ ‖b - F.u‖ * (‖F.u - E.u‖ + ‖b - E.u‖) := by
  rw [transport_w F (by linarith) hb, zE_sub, sub_sub_cancel_left, norm_neg, zE_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, zE_add]
  have h1 : |⟪F.w, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)| ≤ ‖b - F.u‖ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + ⟪F.u, b⟫_ℝ)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (abs_inner_w_le F b)
  have h2 : ‖zE E F.u + zE E b‖ ≤ ‖F.u - E.u‖ + ‖b - E.u‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_zE_le_sub E _) (norm_zE_le_sub E _))
  gcongr

/-! ### The gnomonic map is 1-Lipschitz -/

theorem gnom_dist (f : Fin 6) (p p' : ℂ) : ‖gnom f p - gnom f p'‖ ^ 2 ≤ ‖p - p'‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, gnom, gnom,
    gnomF_unit, gnomF_unit, inner_gnomF, ← mul_inv, normSq_eq (p - p'), Complex.sub_re,
    Complex.sub_im]
  set A := √(1 + ‖p‖ ^ 2) with hA
  set B := √(1 + ‖p'‖ ^ 2) with hB
  have hA2 : A ^ 2 = 1 + p.re ^ 2 + p.im ^ 2 := by
    rw [hA, Real.sq_sqrt (by positivity), normSq_eq]; ring
  have hB2 : B ^ 2 = 1 + p'.re ^ 2 + p'.im ^ 2 := by
    rw [hB, Real.sq_sqrt (by positivity), normSq_eq]; ring
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖p‖])
  have hB1 : 1 ≤ B := by rw [hB]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖p'‖])
  set c := 1 + p.re * p'.re + p.im * p'.im with hc
  have hs1 : 1 ≤ A * B := by nlinarith
  have hcs : c ≤ A * B := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hA2, hB2, hc]
    nlinarith [sq_nonneg (p.re - p'.re), sq_nonneg (p.im - p'.im),
      sq_nonneg (p.re * p'.im - p.im * p'.re)]
  have hx : (A * B)⁻¹ * c ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  have hxc : (A * B) * ((A * B)⁻¹ * c) = c := by field_simp
  set x := (A * B)⁻¹ * c
  -- `RHS − LHS = (A−B)² + 2(AB − 1)(1 − x)`
  nlinarith [sq_nonneg (A - B), mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hx)]

/-! ### Grid coordinates -/

theorem coord_near {J i k k' : ℕ} (hi : i ≤ J) (h1 : k / 2 ^ (J - i) * 2 ^ (J - i) ≤ k')
    (h2 : k' ≤ (k / 2 ^ (J - i) + 1) * 2 ^ (J - i)) :
    (coord J i k - (-1 + 2 * (k' : ℝ) / 2 ^ J)) ^ 2 ≤ (1 / 4) ^ i := by
  have hJ : (2 : ℝ) ^ J = 2 ^ (J - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
  rw [coord, hJ]
  generalize k / 2 ^ (J - i) = n at *
  have h1' : (n : ℝ) * 2 ^ (J - i) ≤ k' := by exact_mod_cast h1
  have h2' : (k' : ℝ) ≤ (n + 1) * 2 ^ (J - i) := by exact_mod_cast h2
  have hP : (0 : ℝ) < 2 ^ (J - i) := by positivity
  have hQ : (0 : ℝ) < 2 ^ i := by positivity
  have h4 : ((1 : ℝ) / 4) ^ i = (1 / 2 ^ i) ^ 2 := by
    rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  rw [h4]
  have e : -1 + (2 * (n : ℝ) + 1) / 2 ^ i - (-1 + 2 * (k' : ℝ) / (2 ^ (J - i) * 2 ^ i)) =
      (2 * n + 1 - 2 * (k' / 2 ^ (J - i))) * (1 / 2 ^ i) := by field_simp; ring
  have l1 : (n : ℝ) ≤ k' / 2 ^ (J - i) := by rwa [le_div_iff₀ hP]
  have l2 : (k' : ℝ) / 2 ^ (J - i) ≤ n + 1 := by rwa [div_le_iff₀ hP]
  rw [e, mul_pow]
  refine mul_le_of_le_one_left (by positivity) ?_
  nlinarith

theorem coord_step {J i : ℕ} (hi : i + 1 ≤ J) (k : ℕ) :
    (coord J (i + 1) k - coord J i k) ^ 2 = (1 / 4) ^ (i + 1) := by
  have hd : k / 2 ^ (J - i) = k / 2 ^ (J - (i + 1)) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
  rw [coord, coord, hd]
  generalize k / 2 ^ (J - (i + 1)) = n
  have hQ : (0 : ℝ) < 2 ^ i := by positivity
  have h4 : ((1 : ℝ) / 4) ^ (i + 1) = (1 / (2 ^ i * 2)) ^ 2 := by
    rw [← pow_succ, div_pow, div_pow, one_pow, one_pow, ← pow_mul, mul_comm (i + 1) 2, pow_mul]
    norm_num
  rw [h4, pow_succ]
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left _ (by norm_num)]; push_cast; field_simp; ring
  · rw [show (2 * r + 1) / 2 = r by omega]; push_cast; field_simp; ring

theorem div_bounds (k P : ℕ) (hP : 0 < P) : k / P * P ≤ k ∧ k ≤ (k / P + 1) * P :=
  ⟨Nat.div_mul_le_self k P, by rw [mul_comm]; exact (Nat.lt_mul_div_succ k hP).le⟩

theorem pred_bounds (m P : ℕ) (hP : 0 < P) (hm : 0 < m) :
    (m - 1) / P * P ≤ m ∧ m ≤ ((m - 1) / P + 1) * P := by
  have h1 := Nat.div_mul_le_self (m - 1) P
  have h2 := Nat.lt_mul_div_succ (m - 1) hP
  rw [mul_comm] at h2
  constructor <;> omega

/-- The level-`i` centre of a square adjacent to `e` is within `2^{−i}` of `v₁` per coordinate. -/
theorem centre_near {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) {i : ℕ}
    (hi : i ≤ J) : ‖centreAt J q i - e.pt e.s0‖ ^ 2 ≤ 2 * (1 / 4) ^ i := by
  have hP : 0 < 2 ^ (J - i) := by positivity
  have kk := div_bounds e.k _ hP
  have mm := div_bounds e.m _ hP
  have mp := pred_bounds e.m _ hP e.pos
  have a1 := coord_near hi kk.1 kk.2
  have a2 := coord_near hi mm.1 mm.2
  have a3 := coord_near hi mp.1 mp.2
  rw [normSq_eq, Complex.sub_re, Complex.sub_im]
  cases hv : e.vert <;> rcases hq with rfl | rfl <;>
    simp only [Edge.left, Edge.right, Edge.pt, Edge.c, Edge.s0, Edge.mPred, hv, if_true, if_false,
      Bool.false_eq_true, centreAt] <;> linarith

theorem centre_step {J i : ℕ} (hi : i + 1 ≤ J) (q : Sq J) :
    ‖centreAt J q (i + 1) - centreAt J q i‖ ^ 2 = 2 * (1 / 4) ^ (i + 1) := by
  rw [normSq_eq, Complex.sub_re, Complex.sub_im]
  simp only [centreAt]
  rw [coord_step hi, coord_step hi]; ring

theorem adj_face {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) : q.1 = e.f := by
  rcases hq with rfl | rfl <;> simp only [Edge.left, Edge.right] <;> split_ifs <;> rfl

theorem u_near (C' : ℝ) {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) {i : ℕ}
    (hi : i ≤ J) : ‖(frameAt C' J q i).u - e.v1‖ ^ 2 ≤ 2 * (1 / 4) ^ i := by
  rw [frameAt_u, adj_face e hq, Edge.v1]
  exact (gnom_dist _ _ _).trans (centre_near e hq hi)

/-! ### One level of the recursion -/

theorem step (C' : ℝ) {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) {i : ℕ}
    (hi : i + 1 ≤ J) :
    ‖zE e.frame (frameAt C' J q (i + 1)).w -
      Complex.exp (((C' * (1 / 4) ^ (i + 1) * col J q (i + 1) : ℝ) : ℂ) * Complex.I) *
        zE e.frame (frameAt C' J q i).w‖ ≤ 7 * (1 / 4) ^ (i + 1) := by
  set F := frameAt C' J q i with hF
  set b := gnom q.1 (centreAt J q (i + 1)) with hbdef
  set t := C' * (1 / 4) ^ (i + 1) * col J q (i + 1)
  have hb : ⟪b, b⟫_ℝ = 1 := gnomF_unit _ _
  have hFu : F.u = gnom q.1 (centreAt J q i) := frameAt_u _ _ _ _
  have hx : ‖b - F.u‖ ^ 2 ≤ 2 * (1 / 4) ^ (i + 1) := by
    rw [hFu]; exact (gnom_dist _ _ _).trans (centre_step hi q).le
  have hy : ‖F.u - e.frame.u‖ ^ 2 ≤ 2 * (1 / 4) ^ i := u_near C' e hq (by omega)
  have hz : ‖b - e.frame.u‖ ^ 2 ≤ 2 * (1 / 4) ^ (i + 1) := by
    have := u_near C' e hq hi
    rwa [frameAt_u] at this
  have h4 : ((1 : ℝ) / 4) ^ (i + 1) ≤ 1 / 4 := by
    rw [pow_succ]
    have : ((1 : ℝ) / 4) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hin : 0 ≤ ⟪F.u, b⟫_ℝ := by
    have := norm_sub_sq_frame F hb
    rw [real_inner_comm] at this
    linarith
  have hu : (transport F b).u = b := transport_u F (by linarith) hb
  have h1 := norm_zE_twist e.frame (transport F b) t
  rw [hu] at h1
  have h2 := norm_zE_transport e.frame F hb hin
  have hfr : frameAt C' J q (i + 1) = twist (transport F b) t := rfl
  have key : zE e.frame (frameAt C' J q (i + 1)).w - Complex.exp ((t : ℂ) * Complex.I) * zE e.frame F.w =
      (zE e.frame (twist (transport F b) t).w -
        Complex.exp ((t : ℂ) * Complex.I) * zE e.frame (transport F b).w) +
      Complex.exp ((t : ℂ) * Complex.I) * (zE e.frame (transport F b).w - zE e.frame F.w) := by
    rw [hfr]; ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hp : ((1 : ℝ) / 4) ^ i = 4 * (1 / 4) ^ (i + 1) := by rw [pow_succ]; ring
  rw [hp] at hy
  nlinarith [sq_nonneg (2 * ‖b - F.u‖ - ‖F.u - e.frame.u‖), sq_nonneg (‖b - F.u‖ - ‖b - e.frame.u‖)]

/-- The accumulated twist of the levels `a+1, …, a+n`. -/
def phase (C' : ℝ) (J : ℕ) (q : Sq J) (a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, C' * (1 / 4) ^ (a + k + 1) * col J q (a + k + 1)

theorem steps (C' : ℝ) {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) (a n : ℕ)
    (hn : a + n ≤ J) :
    ‖zE e.frame (frameAt C' J q (a + n)).w -
      Complex.exp ((phase C' J q a n : ℂ) * Complex.I) * zE e.frame (frameAt C' J q a).w‖ ≤
      7 / 3 * ((1 / 4) ^ a - (1 / 4) ^ (a + n)) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
      have h1 := ih (by omega)
      have h2 := step C' e hq (i := a + n) (by omega)
      set t := C' * (1 / 4) ^ (a + n + 1) * col J q (a + n + 1)
      have hph : phase C' J q a (n + 1) = phase C' J q a n + t := Finset.sum_range_succ _ _
      have hexp : Complex.exp ((phase C' J q a (n + 1) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((phase C' J q a n : ℂ) * Complex.I) := by
        rw [hph, ← Complex.exp_add]; congr 1; push_cast; ring
      have key : zE e.frame (frameAt C' J q (a + (n + 1))).w -
          Complex.exp ((phase C' J q a (n + 1) : ℂ) * Complex.I) * zE e.frame (frameAt C' J q a).w =
          (zE e.frame (frameAt C' J q (a + n + 1)).w -
            Complex.exp ((t : ℂ) * Complex.I) * zE e.frame (frameAt C' J q (a + n)).w) +
          Complex.exp ((t : ℂ) * Complex.I) * (zE e.frame (frameAt C' J q (a + n)).w -
            Complex.exp ((phase C' J q a n : ℂ) * Complex.I) * zE e.frame (frameAt C' J q a).w) := by
        rw [hexp, ← add_assoc]; ring
      rw [key]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← add_assoc]
      have hp : ((1 : ℝ) / 4) ^ (a + n) = 4 * (1 / 4) ^ (a + n + 1) := by rw [pow_succ]; ring
      rw [hp] at h1
      linarith

/-! ### Left and right: equal frames below the level, different colours at the level -/

theorem div_pred_of_not_dvd {m P : ℕ} (hm : 0 < m) (h : ¬P ∣ m) : (m - 1) / P = m / P := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.succ_div, if_neg h]; simp

theorem div_pred_of_dvd {m P : ℕ} (hm : 0 < m) (h : P ∣ m) : (m - 1) / P + 1 = m / P := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.succ_div, if_pos h]; simp

theorem val_lt {J : ℕ} (e : Edge J) : padicValNat 2 e.m < J := by
  have h1 : 2 ^ padicValNat 2 e.m ≤ (e.m : ℕ) := Nat.le_of_dvd e.pos pow_padicValNat_dvd
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans_lt e.m.isLt)

theorem level_pos {J : ℕ} (e : Edge J) : 1 ≤ e.level := by
  have := val_lt e; unfold Edge.level; omega

theorem level_le {J : ℕ} (e : Edge J) : e.level ≤ J := Nat.sub_le _ _

theorem not_dvd_of_lt {J i : ℕ} (e : Edge J) (hi : i < e.level) : ¬2 ^ (J - i) ∣ (e.m : ℕ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat_dvd_iff_le e.pos.ne']
  have := val_lt e
  unfold Edge.level at hi; omega

theorem dvd_level {J : ℕ} (e : Edge J) : 2 ^ (J - e.level) ∣ (e.m : ℕ) := by
  have h : J - e.level = padicValNat 2 e.m := by
    have := val_lt e; unfold Edge.level; omega
  rw [h]; exact pow_padicValNat_dvd

theorem centreAt_eq {J i : ℕ} (e : Edge J) (hi : i < e.level) :
    centreAt J e.left i = centreAt J e.right i := by
  have h := div_pred_of_not_dvd e.pos (not_dvd_of_lt e hi)
  cases hv : e.vert <;> simp [centreAt, coord, Edge.left, Edge.right, Edge.mPred, hv, h]

theorem col_eq {J i : ℕ} (e : Edge J) (hi : i < e.level) : col J e.left i = col J e.right i := by
  have h := div_pred_of_not_dvd e.pos (not_dvd_of_lt e hi)
  cases hv : e.vert <;> simp [col, Edge.left, Edge.right, Edge.mPred, hv, h]

theorem frameAt_eq (C' : ℝ) {J : ℕ} (e : Edge J) {i : ℕ} (hi : i < e.level) :
    frameAt C' J e.left i = frameAt C' J e.right i := by
  have hf : e.left.1 = e.right.1 := by
    rw [adj_face e (Or.inl rfl), adj_face e (Or.inr rfl)]
  induction i with
  | zero => simp only [frameAt, hf]
  | succ i ih => simp only [frameAt, ih (by omega), hf, centreAt_eq e hi, col_eq e hi]

theorem col_diff {J : ℕ} (e : Edge J) :
    col J e.right e.level - col J e.left e.level = 1 ∨
      col J e.right e.level - col J e.left e.level = -1 := by
  have h := div_pred_of_dvd e.pos (dvd_level e)
  have aux : ∀ a b : ℕ, a % 2 + 1 = b % 2 ∨ b % 2 + 1 = a % 2 →
      ((b % 2 : ℕ) : ℝ) - ((a % 2 : ℕ) : ℝ) = 1 ∨ ((b % 2 : ℕ) : ℝ) - ((a % 2 : ℕ) : ℝ) = -1 := by
    rintro a b (h | h)
    · left; rw [← h]; push_cast; ring
    · right; rw [← h]; push_cast; ring
  cases hv : e.vert <;>
    simp only [col, Edge.left, Edge.right, Edge.mPred, hv, if_true, if_false, Bool.false_eq_true] <;>
    apply aux <;> omega

theorem col_mem (J : ℕ) (q : Sq J) (i : ℕ) : 0 ≤ col J q i ∧ col J q i ≤ 1 := by
  unfold col
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : ((q.2.1 : ℕ) / 2 ^ (J - i) + (q.2.2 : ℕ) / 2 ^ (J - i)) % 2 ≤ 1 := by omega
  exact_mod_cast this

theorem phase_diff {C' : ℝ} (hC : 0 ≤ C') {J : ℕ} (q q' : Sq J) (a n : ℕ) :
    |phase C' J q' a (n + 1) - phase C' J q a (n + 1) -
      (col J q' (a + 1) - col J q (a + 1)) * C' * (1 / 4) ^ (a + 1)| ≤
      C' / 3 * ((1 / 4) ^ (a + 1) - (1 / 4) ^ (a + n + 1)) := by
  induction n with
  | zero => simp only [phase, zero_add, Finset.sum_range_one, add_zero, sub_self, mul_zero]
            rw [abs_nonpos_iff]; ring
  | succ n ih =>
      have e1 : ∀ q : Sq J, phase C' J q a (n + 1 + 1) = phase C' J q a (n + 1) +
          C' * (1 / 4) ^ (a + (n + 1) + 1) * col J q (a + (n + 1) + 1) :=
        fun q => Finset.sum_range_succ _ _
      rw [e1 q, e1 q']
      have hp : ((1 : ℝ) / 4) ^ (a + n + 1) = 4 * (1 / 4) ^ (a + (n + 1) + 1) := by
        rw [show a + (n + 1) + 1 = a + n + 1 + 1 by ring, pow_succ _ (a + n + 1)]; ring
      rw [hp] at ih
      have c1 := col_mem J q (a + (n + 1) + 1)
      have c2 := col_mem J q' (a + (n + 1) + 1)
      set x := ((1 : ℝ) / 4) ^ (a + (n + 1) + 1)
      have hx : 0 ≤ C' * x := mul_nonneg hC (by positivity)
      rw [abs_le] at ih ⊢
      constructor <;> nlinarith [mul_nonneg hx c1.1, mul_nonneg hx c2.1,
        mul_nonneg hx (sub_nonneg.mpr c1.2), mul_nonneg hx (sub_nonneg.mpr c2.2)]

/-! ### The argument of the quotient -/

theorem abs_arg_le {W : ℂ} {r η : ℝ} (hr : 0 < r) (hη : η ≤ r / 2) (h : ‖W - r‖ ≤ η) :
    |Complex.arg W| ≤ 4 * (η / r) := by
  have hre : |W.re - r| ≤ η := by simpa using (Complex.abs_re_le_norm (W - r)).trans h
  have him : |W.im| ≤ η := by simpa using (Complex.abs_im_le_norm (W - r)).trans h
  have hre' : r / 2 ≤ W.re := by rw [abs_le] at hre; linarith
  have hn : r / 2 ≤ ‖W‖ := hre'.trans (Complex.re_le_norm W)
  have hnp : 0 < ‖W‖ := by linarith
  rw [Complex.arg_of_re_nonneg (by linarith)]
  have ht : |W.im / ‖W‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnp, div_le_one hnp]; exact Complex.abs_im_le_norm W
  refine (Frame.abs_arcsin_le ht).trans ?_
  rw [abs_div, abs_of_pos hnp]
  have h1 : |W.im| / ‖W‖ ≤ 2 * (η / r) := by
    rw [show 2 * (η / r) = η / (r / 2) by field_simp]
    exact div_le_div₀ ((abs_nonneg _).trans him) him (by linarith) hn
  have h2 : 0 ≤ |W.im| / ‖W‖ := by positivity
  nlinarith [pi_pos, pi_le_four]

/-- `z_r/|z_r| = e^{id} z_l/|z_l|` with `d = φ + arg(conj z_l · z_r · e^{−iφ})`. -/
theorem polar (zl zr : ℂ) (φ : ℝ) :
    zr * (‖zl‖ : ℂ) = Complex.exp (((φ + Complex.arg (conj zl * zr * Complex.exp (-(φ : ℂ) * Complex.I)) : ℝ) : ℂ)
      * Complex.I) * zl * (‖zr‖ : ℂ) := by
  by_cases h1 : zl = 0
  · simp [h1]
  have hn1 : (‖zl‖ : ℂ) ≠ 0 := by simpa using h1
  set W := conj zl * zr * Complex.exp (-(φ : ℂ) * Complex.I) with hW
  have hnW : ‖W‖ = ‖zl‖ * ‖zr‖ := by
    rw [hW, norm_mul, norm_mul, Complex.norm_conj,
      show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hp := Complex.norm_mul_exp_arg_mul_I W
  rw [hnW] at hp
  have hzz : conj zl * zl = (‖zl‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hee : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [show (((φ + Complex.arg W : ℝ) : ℂ) * Complex.I) =
    (φ : ℂ) * Complex.I + (Complex.arg W : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
  apply mul_left_cancel₀ hn1
  push_cast at hp
  linear_combination (-Complex.exp ((φ : ℂ) * Complex.I) * zl) * hp
    - (Complex.exp ((φ : ℂ) * Complex.I) * zl) * hW
    - (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) * zr) * hzz
    - (zr * (‖zl‖ : ℂ) ^ 2) * hee

theorem arg_bound {z0 zl zr : ℂ} {a b x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 256)
    (h0 : 1 - 8 * x ≤ ‖z0‖ ^ 2) (h0' : ‖z0‖ ≤ 1)
    (hl : ‖zl - Complex.exp ((a : ℂ) * Complex.I) * z0‖ ≤ 28 / 3 * x)
    (hr : ‖zr - Complex.exp ((b : ℂ) * Complex.I) * z0‖ ≤ 28 / 3 * x) :
    |Complex.arg (conj zl * zr * Complex.exp (-((b - a : ℝ) : ℂ) * Complex.I))| ≤ 128 * x := by
  set A := Complex.exp ((a : ℂ) * Complex.I) with hA
  set B := Complex.exp ((b : ℂ) * Complex.I) with hB
  have nA : ‖A‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  have nB : ‖B‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  set P := Complex.exp (-((b - a : ℝ) : ℂ) * Complex.I) with hP
  have nP : ‖P‖ = 1 := by
    rw [hP, show -((b - a : ℝ) : ℂ) * Complex.I = ((a - b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hABP : conj A * B * P = 1 := by
    rw [hA, hB, hP, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_zero]; congr 1; push_cast; ring
  have hzz : conj z0 * z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set El := zl - A * z0 with hEl
  set Er := zr - B * z0 with hEr
  have key : conj zl * zr * P - ((‖z0‖ ^ 2 : ℝ) : ℂ) =
      (conj A * conj z0 * Er + conj El * (B * z0) + conj El * Er) * P := by
    have e1 : zl = A * z0 + El := by rw [hEl]; ring
    have e2 : zr = B * z0 + Er := by rw [hEr]; ring
    rw [← hzz, e1, e2, map_add, map_mul]
    linear_combination (conj z0 * z0) * hABP
  have hW : ‖conj zl * zr * P - ((‖z0‖ ^ 2 : ℝ) : ℂ)‖ ≤ 20 * x := by
    rw [key, norm_mul, nP, mul_one]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, Complex.norm_conj, nA, nB, one_mul]
    have n0 := norm_nonneg z0
    have nl := norm_nonneg El
    have nr := norm_nonneg Er
    have b1 : ‖z0‖ * ‖Er‖ ≤ 1 * (28 / 3 * x) := by gcongr
    have b2 : ‖El‖ * ‖z0‖ ≤ (28 / 3 * x) * 1 := by gcongr
    have b3 : ‖El‖ * ‖Er‖ ≤ (28 / 3 * x) * (28 / 3 * x) := by gcongr
    nlinarith
  have hr0 : 3 / 4 ≤ ‖z0‖ ^ 2 := by linarith
  refine (abs_arg_le (by linarith) (by linarith) hW).trans ?_
  have : 20 * x / ‖z0‖ ^ 2 ≤ 32 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ### The main results -/

theorem s0_mul_s1 {J : ℕ} (hJ : 1 ≤ J) (e : Edge J) : 0 ≤ e.s0 * e.s1 := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hQ : (0 : ℝ) < 2 ^ n := by positivity
  have p2 : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
  have e0 : e.s0 = ((e.k : ℝ) - 2 ^ n) / 2 ^ n := by
    rw [Edge.s0, p2]; field_simp; ring
  have e1 : e.s1 = ((e.k : ℝ) + 1 - 2 ^ n) / 2 ^ n := by
    rw [Edge.s1, e0, p2]; field_simp; ring
  rw [e0, e1]
  rcases Nat.lt_or_ge (e.k : ℕ) (2 ^ n) with h | h
  · have h' : (e.k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hQ.le)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hQ.le)
  · have h' : (2 : ℝ) ^ n ≤ e.k := by exact_mod_cast h
    exact mul_nonneg (div_nonneg (by linarith) hQ.le) (div_nonneg (by linarith) hQ.le)

theorem len_le {J : ℕ} (hJ : 1 ≤ J) (e : Edge J) : e.len ≤ 2 * (1 / 2 : ℝ) ^ J := by
  have hs := s0_mul_s1 hJ e
  have hd : e.s1 = e.s0 + 2 * (1 / 2 : ℝ) ^ J := by
    rw [Edge.s1, div_pow, one_pow]; ring
  have hδ : 0 < 2 * (1 / 2 : ℝ) ^ J := by positivity
  set δ := 2 * (1 / 2 : ℝ) ^ J
  set σ := (√(1 + ‖e.pt e.s1‖ ^ 2))⁻¹ * (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hx : ⟪e.v2, e.v1⟫_ℝ = σ * (1 + e.c ^ 2 + e.s0 * e.s1) := by
    rw [Edge.v2, Edge.v1, gnom, gnom, inner_gnomF, ← hσ]
    clear_value σ
    unfold Edge.pt; split_ifs <;> simp only <;> ring
  have hσ2 : σ ^ 2 * ((1 + e.c ^ 2 + e.s1 ^ 2) * (1 + e.c ^ 2 + e.s0 ^ 2)) = 1 := by
    have n1 : ‖e.pt e.s1‖ ^ 2 = e.c ^ 2 + e.s1 ^ 2 := by
      rw [normSq_eq]; unfold Edge.pt; split_ifs; exacts [rfl, add_comm _ _]
    have n0 : ‖e.pt e.s0‖ ^ 2 = e.c ^ 2 + e.s0 ^ 2 := by
      rw [normSq_eq]; unfold Edge.pt; split_ifs; exacts [rfl, add_comm _ _]
    rw [hσ, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      n1, n0]
    have p1 : 0 < 1 + (e.c ^ 2 + e.s1 ^ 2) := by positivity
    have p0 : 0 < 1 + (e.c ^ 2 + e.s0 ^ 2) := by positivity
    field_simp; ring
  set x := ⟪e.v2, e.v1⟫_ℝ with hxdef
  have hx0 : 0 < x := by rw [hx]; positivity
  have hsin : √(1 - x ^ 2) ≤ δ * x := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 1 - x ^ 2 = σ ^ 2 * (δ ^ 2 * (1 + e.c ^ 2)) := by
      rw [hd] at hσ2
      rw [hx, hd]; linear_combination -hσ2
    rw [this, hx]
    have h1 : 1 + e.c ^ 2 ≤ (1 + e.c ^ 2 + e.s0 * e.s1) ^ 2 := by nlinarith [sq_nonneg e.c]
    calc σ ^ 2 * (δ ^ 2 * (1 + e.c ^ 2))
        ≤ σ ^ 2 * (δ ^ 2 * (1 + e.c ^ 2 + e.s0 * e.s1) ^ 2) := by gcongr
      _ = _ := by ring
  have hlt : arccos x < π / 2 := Real.arccos_lt_pi_div_two.mpr hx0
  calc e.len = arccos x := rfl
    _ ≤ tan (arccos x) := Real.le_tan (Real.arccos_nonneg x) hlt
    _ = √(1 - x ^ 2) / x := Real.tan_arccos x
    _ ≤ δ := by rw [div_le_iff₀ hx0]; exact hsin

theorem frame_near : ∃ J₀ : ℕ, ∀ (C' : ℝ) (J : ℕ), J₀ ≤ J → ∀ e : Edge J, ∀ q,
    (q = e.left ∨ q = e.right) →
    ‖(frameOf C' J q).u - e.v1‖ ≤ 2 * (1 / 2 : ℝ) ^ J ∧
      |⟪(frameOf C' J q).w, e.v1⟫_ℝ| ≤ 2 * (1 / 2 : ℝ) ^ J ∧ e.len ≤ 2 * (1 / 2 : ℝ) ^ J := by
  refine ⟨1, fun C' J hJ e q hq => ?_⟩
  have h := u_near C' e hq le_rfl
  have h1 : ‖(frameOf C' J q).u - e.v1‖ ≤ 2 * (1 / 2 : ℝ) ^ J := by
    refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]
    have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    norm_num
  exact ⟨h1, (abs_inner_w_le _ _).trans (by rwa [norm_sub_rev]), len_le hJ e⟩

theorem holonomy : ∃ (C₁ : ℝ) (J₀ : ℕ), 1 ≤ C₁ ∧ ∀ C' : ℝ, 1 ≤ C' → ∀ J : ℕ, J₀ ≤ J →
    ∀ e : Edge J, ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * C' * (1 / 4) ^ e.level| ≤ (C' / 3 + C₁) * (1 / 4) ^ e.level ∧
      zeta C' e.right e * (‖zeta C' e.left e‖ : ℂ) =
        Complex.exp ((d : ℂ) * Complex.I) * zeta C' e.left e * (‖zeta C' e.right e‖ : ℂ) := by
  refine ⟨256, 1, by norm_num, fun C' hC J _ e => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, e.level = a + 1 := ⟨e.level - 1, by have := level_pos e; omega⟩
  obtain ⟨n, hn⟩ : ∃ n, J = a + (n + 1) := ⟨J - (a + 1), by have := level_le e; omega⟩
  have hl := steps C' e (Or.inl rfl) a (n + 1) hn.ge
  have hr := steps C' e (Or.inr rfl) a (n + 1) hn.ge
  rw [← hn] at hl hr
  rw [← frameAt_eq C' e (by omega : a < e.level)] at hr
  change ‖zeta C' e.left e - _‖ ≤ _ at hl
  change ‖zeta C' e.right e - _‖ ≤ _ at hr
  set z0 := zE e.frame (frameAt C' J e.left a).w with hz0
  set sl := phase C' J e.left a (n + 1)
  set sr := phase C' J e.right a (n + 1)
  have hphase := phase_diff (by linarith : 0 ≤ C') e.left e.right a n
  have hcol := col_diff e
  rw [ha] at hcol ⊢
  have hp : ((1 : ℝ) / 4) ^ a = 4 * (1 / 4) ^ (a + 1) := by rw [pow_succ]; ring
  have harg : |Complex.arg (conj (zeta C' e.left e) * zeta C' e.right e *
      Complex.exp (-((sr - sl : ℝ) : ℂ) * Complex.I))| ≤ 256 * (1 / 4) ^ (a + 1) := by
    have hJ0 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    have hx0 : (0 : ℝ) ≤ (1 / 4) ^ (a + 1) := by positivity
    rcases Nat.lt_or_ge a 3 with h3 | h3
    · refine (Complex.abs_arg_le_pi _).trans ?_
      have : ((1 : ℝ) / 4) ^ 3 ≤ (1 / 4) ^ (a + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith [pi_le_four]
    · have hx1 : ((1 : ℝ) / 4) ^ (a + 1) ≤ 1 / 256 := by
        refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ a + 1)).trans ?_
        norm_num
      rw [hp] at hl hr
      have hw1 : ‖(frameAt C' J e.left a).w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; exact (frameAt C' J e.left a).ww
      have hz := norm_zE_sq e.frame (frameAt C' J e.left a).w
      rw [hw1, ← hz0] at hz
      have hal := abs_inner_w_le (frameAt C' J e.left a) e.v1
      rw [norm_sub_rev] at hal
      have hun := u_near C' e (Or.inl rfl) (by omega : a ≤ J)
      have hsq : ⟪(frameAt C' J e.left a).w, e.v1⟫_ℝ ^ 2 ≤ 8 * (1 / 4) ^ (a + 1) := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hal 2
        rw [hp] at hun; linarith
      have h0 : 1 - 8 * (1 / 4) ^ (a + 1) ≤ ‖z0‖ ^ 2 := by
        rw [Edge.frame_u] at hz; linarith
      have h0' : ‖z0‖ ≤ 1 := by
        refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
        nlinarith [sq_nonneg ⟪(frameAt C' J e.left a).w, e.frame.u⟫_ℝ]
      exact (arg_bound hx0 hx1 h0 h0' (by linarith) (by linarith)).trans (by linarith)
  refine ⟨_, _, hcol, ?_, polar _ _ (sr - sl)⟩
  have hx0 : (0 : ℝ) ≤ C' * (1 / 4) ^ (a + n + 1) := by positivity
  rw [abs_le] at hphase harg ⊢
  constructor <;> nlinarith

end Paper3.SqrtUpper.A.Hol
