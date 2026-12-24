import SqrtLimit.U.Glue.Rot

/-!
# `GlueProp`, part 5: angles of the lattices along an arc

`misor_relAng`: the lattice of a fine square `G` of the rotated patch has, along the arc of `F`, the same angle as the
target frame `H`, up to `O(4^{−J})`: the vectors `⟨n, ·.v⟩ + i⟨n, ·.w⟩` of `H₀'`, `H₀`, `transport H₀ G.u`, `G` for a
unit vector `n ⊥ G.u` (almost) are close.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (tripleProduct)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (transport one_add_pos_of_unit refl_ub transport_u transport_w)

theorem misor_le (t : ℝ) (n : ℤ) : misor t ≤ |t - π / 3 * n| := by
  have hp : 0 < π / 3 := by positivity
  have e : ∀ x : ℝ, |t - π / 3 * x| = π / 3 * |t / (π / 3) - x| := by
    intro x
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
  rw [misor, e, e]
  exact mul_le_mul_of_nonneg_left (round_le _ n) hp.le

theorem misor_near {s t δ : ℝ} (k : ℤ) (h : |s - t - 2 * π * k| ≤ δ) : misor s ≤ misor t + δ := by
  refine (misor_le s (round (t / (π / 3)) + 6 * k)).trans ?_
  have e : s - π / 3 * ((round (t / (π / 3)) + 6 * k : ℤ) : ℝ) =
      (t - π / 3 * round (t / (π / 3))) + (s - t - 2 * π * k) := by push_cast; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add le_rfl h)

theorem arg_near {z₁ z₂ : ℂ} {ε : ℝ} (h2 : 1 / 2 ≤ ‖z₂‖) (hε : ‖z₁ - z₂‖ ≤ ε) (hε1 : ε ≤ 1 / 4) :
    ∃ k : ℤ, |Complex.arg z₁ - Complex.arg z₂ - 2 * π * k| ≤ 3 * ε := by
  have hz2 : z₂ ≠ 0 := by rw [← norm_pos_iff]; linarith
  set u := (z₁ - z₂) / z₂ with hu
  have hun : ‖u‖ ≤ 2 * ε := by
    rw [hu, norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (z₁ - z₂)]
  have hz1 : z₁ = z₂ * (1 + u) := by rw [hu]; field_simp; ring
  have h1u : 1 + u ≠ 0 := by
    intro h0
    have : u = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hun; linarith
  have harg : |Complex.arg (1 + u)| ≤ 3 * ε := by
    rw [← Complex.log_im]
    refine (Complex.abs_im_le_norm _).trans ((Complex.norm_log_one_add_half_le_self (by linarith)).trans ?_)
    linarith
  have hA := Complex.arg_mul_coe_angle hz2 h1u
  rw [← hz1, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hA
  obtain ⟨k, hk⟩ := hA
  refine ⟨k, ?_⟩
  rw [show Complex.arg z₁ - Complex.arg z₂ - 2 * π * k = Complex.arg (1 + u) by linarith]
  exact harg

/-! ### Transport -/

theorem transport_v (F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    (transport F b).v = F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
  rw [transport, dif_pos (one_add_pos_of_unit hc hb)]
  change SqrtUpper.A.refl b (SqrtUpper.A.refl (F.u + b) F.v) = _
  have hne : 1 + ⟪F.u, b⟫_ℝ ≠ 0 := by linarith
  have h2 : ⟪F.u + b, F.u + b⟫_ℝ = 2 * (1 + ⟪F.u, b⟫_ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, F.uu, hb, real_inner_comm b F.u]; ring
  have h3 : ⟪F.v, F.u + b⟫_ℝ = ⟪F.v, b⟫_ℝ := by
    rw [inner_add_right, real_inner_comm, F.uv, zero_add]
  have hy : SqrtUpper.A.refl (F.u + b) F.v = F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
    rw [SqrtUpper.A.refl, h3, h2]; congr 2; field_simp
  rw [hy]
  have h4 : ⟪F.v - (⟪F.v, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b), b⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_add_left, hb, RCLike.conj_to_real]
    field_simp; ring
  rw [SqrtUpper.A.refl, h4]; simp

theorem norm_one_of {x : Space} (h : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg x]

/-- Two frames with the same `u`: the `w` differ as much as the `v`. -/
theorem norm_w_eq (K G : Frame) (h : K.u = G.u) : ‖K.w - G.w‖ = ‖K.v - G.v‖ := by
  have hv := K.expand G.v
  have hw := K.expand G.w
  have h1 : ⟪G.v, K.u⟫_ℝ = 0 := by rw [h, real_inner_comm, G.uv]
  have h2 : ⟪G.w, K.u⟫_ℝ = 0 := by rw [h, real_inner_comm, G.uw]
  rw [h1] at hv; rw [h2] at hw
  set α := ⟪G.v, K.v⟫_ℝ
  set β := ⟪G.v, K.w⟫_ℝ
  set γ := ⟪G.w, K.v⟫_ℝ
  set d := ⟪G.w, K.w⟫_ℝ
  have hu : G.u = (1 : ℝ) • K.u + (0 : ℝ) • K.v + (0 : ℝ) • K.w := by simp [h]
  have hdet := G.det
  rw [hu, hv, hw, K.triple_comb] at hdet
  have n1 := K.norm_comb 0 α β
  have n2 := K.norm_comb 0 γ d
  rw [← hv, norm_one_of G.vv] at n1
  rw [← hw, norm_one_of G.ww] at n2
  have e : α = d := by nlinarith [sq_nonneg (α - d), sq_nonneg (β + γ)]
  have s1 : ‖K.w - G.w‖ ^ 2 = ‖K.v - G.v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_one_of K.ww, norm_one_of G.ww, norm_one_of K.vv,
      norm_one_of G.vv, real_inner_comm, real_inner_comm G.v]
    rw [show ⟪G.w, K.w⟫_ℝ = d from rfl, show ⟪G.v, K.v⟫_ℝ = α from rfl, e]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp s1

/-- `⟨n, F.v⟩ + i⟨n, F.w⟩`. -/
def vec (F : Frame) (n : Space) : ℂ := (⟪n, F.v⟫_ℝ : ℂ) + (⟪n, F.w⟫_ℝ : ℂ) * Complex.I

theorem vec_sub (F G : Frame) (n : Space) {c : ℝ} (h1 : |⟪n, F.v⟫_ℝ - ⟪n, G.v⟫_ℝ| ≤ c)
    (h2 : |⟪n, F.w⟫_ℝ - ⟪n, G.w⟫_ℝ| ≤ c) : ‖vec F n - vec G n‖ ≤ 2 * c := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [vec, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
  linarith

theorem inner_sub_le {n x y : Space} (hn : ‖n‖ = 1) : |⟪n, x⟫_ℝ - ⟪n, y⟫_ℝ| ≤ ‖x - y‖ := by
  rw [← inner_sub_right]
  have := abs_real_inner_le_norm n (x - y); rwa [hn, one_mul] at this

theorem norm_vec {F : Frame} {n : Space} (hn : ‖n‖ = 1) (h : |⟪n, F.u⟫_ℝ| ≤ 1 / 2) : 1 / 2 ≤ ‖vec F n‖ := by
  have h1 := F.norm_comb ⟪n, F.u⟫_ℝ ⟪n, F.v⟫_ℝ ⟪n, F.w⟫_ℝ
  rw [← F.expand n, hn] at h1
  have h2 : ‖vec F n‖ ^ 2 = ⟪n, F.v⟫_ℝ ^ 2 + ⟪n, F.w⟫_ℝ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, vec, Complex.normSq_add_mul_I]
  have h3 : ⟪n, F.u⟫_ℝ ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [norm_nonneg (vec F n)]

/-- Transport changes the angle of `n ⊥ b` by `O(|b − u|²)`. -/
theorem vec_transport (H : Frame) {b n : Space} (hb : ‖b‖ = 1) (hn : ‖n‖ = 1) {d e : ℝ} (hd : ‖b - H.u‖ ≤ d)
    (hd1 : d ≤ 1) (he : |⟪n, b⟫_ℝ| ≤ e) :
    |⟪n, (transport H b).v⟫_ℝ - ⟪n, H.v⟫_ℝ| ≤ d * (2 * e + d) ∧
    |⟪n, (transport H b).w⟫_ℝ - ⟪n, H.w⟫_ℝ| ≤ d * (2 * e + d) := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hub : 0 ≤ ⟪H.u, b⟫_ℝ := by
    have := norm_sub_sq_real b H.u
    rw [hb, norm_one_of H.uu, real_inner_comm] at this
    have h2 : ‖b - H.u‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hd.trans hd1) 2; linarith
    linarith
  have hsum : |⟪n, H.u + b⟫_ℝ| ≤ 2 * e + d := by
    have e1 : ⟪n, H.u + b⟫_ℝ = 2 * ⟪n, b⟫_ℝ - (⟪n, b⟫_ℝ - ⟪n, H.u⟫_ℝ) := by rw [inner_add_right]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    have := (inner_sub_le (x := b) (y := H.u) hn).trans hd
    linarith
  have key : ∀ y : Space, ‖y‖ = 1 → ⟪y, H.u⟫_ℝ = 0 →
      |⟪n, y - (⟪y, b⟫_ℝ / (1 + ⟪H.u, b⟫_ℝ)) • (H.u + b)⟫_ℝ - ⟪n, y⟫_ℝ| ≤ d * (2 * e + d) := by
    intro y hy hyu
    have h1 : |⟪y, b⟫_ℝ| ≤ d := by
      have := (inner_sub_le (x := b) (y := H.u) hy).trans hd
      rwa [hyu, sub_zero] at this
    rw [inner_sub_right, inner_smul_right, sub_sub_cancel_left, abs_neg, abs_mul, abs_div]
    refine mul_le_mul ?_ hsum (abs_nonneg _) hd0
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + ⟪H.u, b⟫_ℝ), div_le_iff₀ (by linarith)]
    nlinarith
  rw [transport_v H (by linarith) hbb, transport_w H (by linarith) hbb]
  exact ⟨key _ (norm_one_of H.vv) (by rw [real_inner_comm, H.uv]),
    key _ (norm_one_of H.ww) (by rw [real_inner_comm, H.uw])⟩

/-- The angle of `n` in the frames `H₀'` and `G`. -/
theorem arg_compare {H₀ H₀' G : Frame} {n P : Space} (hn : ‖n‖ = 1) (hP : ⟪n, P⟫_ℝ = 0) {e d c δ : ℝ}
    (hPG : ‖P - G.u‖ ≤ e) (hd : ‖G.u - H₀.u‖ ≤ d) (hd1 : d ≤ 1) (he : e ≤ 1 / 2)
    (hc : ‖(transport H₀ G.u).v - G.v‖ ≤ c) (hv : ‖H₀'.v - H₀.v‖ ≤ δ) (hw : ‖H₀'.w - H₀.w‖ ≤ δ)
    (hs : 2 * (δ + d * (2 * e + d) + c) ≤ 1 / 4) :
    ∃ k : ℤ, |angleIn H₀' n - angleIn G n - 2 * π * k| ≤ 6 * (δ + d * (2 * e + d) + c) := by
  have hGu := norm_one_of G.uu
  have hne : |⟪n, G.u⟫_ℝ| ≤ e := by
    have := (inner_sub_le (x := P) (y := G.u) hn).trans hPG
    rwa [hP, zero_sub, abs_neg] at this
  obtain ⟨t1, t2⟩ := vec_transport H₀ hGu hn hd hd1 hne
  have hub : -1 < ⟪H₀.u, G.u⟫_ℝ := by
    have := norm_sub_sq_real G.u H₀.u
    rw [hGu, norm_one_of H₀.uu, real_inner_comm] at this
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hd.trans hd1) 2
    linarith
  have hKw : ‖(transport H₀ G.u).w - G.w‖ ≤ c := by
    rw [norm_w_eq _ _ (transport_u H₀ hub G.uu)]; exact hc
  have a1 : |⟪n, H₀'.v⟫_ℝ - ⟪n, G.v⟫_ℝ| ≤ δ + d * (2 * e + d) + c := by
    have h1 := (inner_sub_le (x := H₀'.v) (y := H₀.v) hn).trans hv
    have h2 := (inner_sub_le (x := (transport H₀ G.u).v) (y := G.v) hn).trans hc
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, t1.1, t1.2]
  have a2 : |⟪n, H₀'.w⟫_ℝ - ⟪n, G.w⟫_ℝ| ≤ δ + d * (2 * e + d) + c := by
    have h1 := (inner_sub_le (x := H₀'.w) (y := H₀.w) hn).trans hw
    have h2 := (inner_sub_le (x := (transport H₀ G.u).w) (y := G.w) hn).trans hKw
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, t2.1, t2.2]
  obtain ⟨k, hk⟩ := arg_near (norm_vec hn (hne.trans he)) (vec_sub H₀' G n a1 a2) hs
  exact ⟨k, hk.trans (by linarith)⟩

theorem angleIn_frame (g : Rot) (G : Frame) (n : Space) : angleIn (g.frame G) n = angleIn G (g.L.symm n) := by
  unfold angleIn
  rw [Rot.frame_v, Rot.frame_w, g.inner_symm, g.inner_symm]

/-- **The lattice angle of a fine square along the arc.** `H = g H₀'`, `P = g⁻¹(point of the arc)`. -/
theorem misor_relAng (g : Rot) {F H H₀ H₀' G : Frame} (hH : g.frame H₀' = H) {P : Space} (hP : ⟪F.w, g.L P⟫_ℝ = 0)
    {e d c δ β η : ℝ} (hPG : ‖P - G.u‖ ≤ e) (hd : ‖G.u - H₀.u‖ ≤ d) (hd1 : d ≤ 1) (he : e ≤ 1 / 2)
    (hc : ‖(transport H₀ G.u).v - G.v‖ ≤ c) (hv : ‖H₀'.v - H₀.v‖ ≤ δ) (hw : ‖H₀'.w - H₀.w‖ ≤ δ)
    (hs : 2 * (δ + d * (2 * e + d) + c) ≤ 1 / 4) (hβ : misor (relAng F H - β) ≤ η) :
    misor (relAng F (g.frame G) - β) ≤ η + 6 * (δ + d * (2 * e + d) + c) := by
  have hn : ‖g.L.symm (-F.w)‖ = 1 := by rw [g.L.symm.norm_map, norm_neg, norm_one_of F.ww]
  have hP' : ⟪g.L.symm (-F.w), P⟫_ℝ = 0 := by rw [← g.inner_symm, inner_neg_left, hP, neg_zero]
  obtain ⟨k, hk⟩ := arg_compare hn hP' hPG hd hd1 he hc hv hw hs
  refine (misor_near (t := relAng F H - β) k ?_).trans (add_le_add hβ le_rfl)
  rw [relAng, relAng, ← hH, angleIn_frame, angleIn_frame]
  rw [show -angleIn G (g.L.symm (-F.w)) - β - (-angleIn H₀' (g.L.symm (-F.w)) - β) - 2 * π * k =
    angleIn H₀' (g.L.symm (-F.w)) - angleIn G (g.L.symm (-F.w)) - 2 * π * k by ring]
  exact hk

end Paper3.SqrtLimit.U.GlueAux
