import SqrtLimit.X.Piece.Pot

/-!
# X1, part 12: the flux field in the plane and the repair of its poles

`psh F u v`: the tangent vector `v` at `Ψ u` in the coordinates `dΨ u`. `core`: near a point the Gram form of the chart and
the gnomonic coordinate give the same pole up to `O(t)`; `pole_push`: the flux field of one logarithm is `−v/Q(v) + O(t)`.
`cr` is the divergence-free correction of `SqrtUpper/C/Field.lean` with the Gram form at the point: `v/|v|² − v/Q(v)` near the
point (`cr_near`), `O(ep)` elsewhere (`cr_far`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (tripleProduct)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.C (cut cut' rIn rOut cut_eq_one cut_eq_zero cut_nonneg cut_le_one cut'_eq_zero_of_lt Qf Qf_eq qf kf etaf
  corr unitv corr_of_lt corr_of_ge norm_sq_eq3 inner_eq3 normSq_complex clm_apply_decomp)

/-- `v ∈ T_{Ψ u}` in the coordinates of the chart. -/
def psh (F : Frame) (u : ℂ) (v : Space) : ℂ :=
  ⟨tripleProduct (F.Ψ u) v (F.dΨ u Complex.I), tripleProduct (F.Ψ u) (F.dΨ u 1) v⟩

theorem psh_add (F : Frame) (u : ℂ) (v w : Space) : psh F u (v + w) = psh F u v + psh F u w := by
  apply Complex.ext <;> simp [psh, tripleProduct] <;> ring

theorem psh_zero (F : Frame) (u : ℂ) : psh F u 0 = 0 := by
  apply Complex.ext <;> simp [psh, tripleProduct]

theorem psh_sub (F : Frame) (u : ℂ) (v w : Space) : psh F u (v - w) = psh F u v - psh F u w := by
  apply Complex.ext <;> simp [psh, tripleProduct] <;> ring

theorem psh_sum (F : Frame) (u : ℂ) {ι : Type*} (s : Finset ι) (f : ι → Space) :
    psh F u (∑ i ∈ s, f i) = ∑ i ∈ s, psh F u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psh_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psh_add, ih]

theorem cramer (n a b v : Space) : tripleProduct n a b • v = tripleProduct v a b • n + tripleProduct n v b • a + tripleProduct n a v • b := by
  apply Paper3.SqrtUpper.P1.ext3 <;> simp [tripleProduct] <;> ring

theorem triple_dΨ (F : Frame) {u : ℂ} (hu : |u.im| < 1) : tripleProduct (F.Ψ u) (F.dΨ u 1) (F.dΨ u Complex.I) = 1 := by
  have := F.triple_Ψ hu
  rwa [F.fderiv_Ψ hu] at this

/-- `dΨ (psh v) = v` for tangent `v`. -/
theorem dΨ_psh (F : Frame) {u : ℂ} (hu : |u.im| < 1) {v : Space} (hv : ⟪v, F.Ψ u⟫_ℝ = 0) : F.dΨ u (psh F u v) = v := by
  have h := cramer (F.Ψ u) (F.dΨ u 1) (F.dΨ u Complex.I) v
  rw [triple_dΨ F hu, one_smul] at h
  have h2 : tripleProduct v (F.dΨ u 1) (F.dΨ u Complex.I) = 0 := by
    have := congrArg (fun z => ⟪z, F.Ψ u⟫_ℝ) h
    simp only [inner_add_left, real_inner_smul_left, inner_dΨ_Ψ F hu, mul_zero, add_zero, hv] at this
    rw [real_inner_self_eq_norm_sq, F.norm_Ψ hu] at this
    linarith
  rw [h2, zero_smul, zero_add] at h
  rw [clm_apply_decomp]
  exact h.symm

theorem map_tmul (L : ℂ →L[ℝ] Space) (t : ℝ) (z : ℂ) : L ((t : ℂ) * z) = t • L z := by
  rw [← map_smul, Complex.real_smul]

theorem strain_box (F : Frame) {u : ℂ} (hu : |u.im| ≤ 1 / 100) (b : ℂ) :
    99 / 100 * ‖b‖ ^ 2 ≤ ‖F.dΨ u b‖ ^ 2 ∧ ‖F.dΨ u b‖ ^ 2 ≤ 101 / 100 * ‖b‖ ^ 2 := by
  have h1 : u.im ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h := abs_le.mp (F.strain_Ψ (z := u) (by linarith) b)
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖b‖)
  constructor <;> linarith [h.1, h.2, sq_nonneg ‖b‖]

theorem psh_norm (F : Frame) {u : ℂ} (hu : |u.im| ≤ 1 / 100) {v : Space} (hv : ⟪v, F.Ψ u⟫_ℝ = 0) : ‖psh F u v‖ ≤ 101 / 100 * ‖v‖ := by
  have h := (strain_box F hu (psh F u v)).1
  rw [dΨ_psh F (by linarith) hv] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  nlinarith [sq_nonneg ‖v‖]

/-- A vector is small if its Gram products are. -/
theorem small_of_gram (F : Frame) {u : ℂ} (hu : |u.im| ≤ 1 / 100) {b : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ⟪F.dΨ u b, F.dΨ u b⟫_ℝ ≤ c * ‖b‖) : ‖b‖ ≤ 102 / 100 * c := by
  rw [real_inner_self_eq_norm_sq] at h
  have h1 := (strain_box F hu b).1
  by_cases hb : ‖b‖ = 0
  · rw [hb]; positivity
  have hp : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
  have h2 : (99 / 100 * ‖b‖) * ‖b‖ ≤ c * ‖b‖ := by linarith
  have := le_of_mul_le_mul_right h2 hp
  linarith

/-! ## The Gram form at a point and the correction -/

def al (F : Frame) (u : ℂ) : ℝ := (‖F.dΨ u 1‖ ^ 2 + ‖F.dΨ u Complex.I‖ ^ 2) / 2 - 1
def be (F : Frame) (u : ℂ) : ℂ := ⟨(‖F.dΨ u 1‖ ^ 2 - ‖F.dΨ u Complex.I‖ ^ 2) / 2, -⟪F.dΨ u 1, F.dΨ u Complex.I⟫_ℝ⟩

theorem Qf_dΨ (F : Frame) (u v : ℂ) : Qf (al F u) (be F u) v = ‖F.dΨ u v‖ ^ 2 := by
  rw [clm_apply_decomp (F.dΨ u) v, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    Qf, normSq_complex]
  simp only [al, be, Complex.mul_re, pow_two, Complex.mul_im]
  ring

theorem adm (F : Frame) {u : ℂ} (hr : |u.re| ≤ 1 / 100) (hu : |u.im| ≤ 1 / 100) :
    SqrtUpper.C.Adm (al F u) (be F u) ∧ ‖be F u‖ ≤ 6 * u.im ^ 2 := by
  have hU : u ∈ (ch F).U := ⟨by linarith, by linarith⟩
  have hgd := Paper3.SqrtUpper.C.gram_det (ch F) hU
  have e0 : fderiv ℝ (ch F).Ψ u = F.dΨ u := F.fderiv_Ψ (by linarith)
  rw [e0] at hgd
  have h1im : u.im ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hst : ∀ v, |Qf (al F u) (be F u) v - ‖v‖ ^ 2| ≤ 2 * u.im ^ 2 * ‖v‖ ^ 2 := fun v => by
    rw [Qf_dΨ]; exact F.strain_Ψ (by linarith) v
  set s := 2 * u.im ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set α := al F u with hα
  set β := be F u with hβ
  have h1 := hst 1
  have h2 := hst Complex.I
  have h3 := hst (1 + Complex.I)
  have e1 : Qf α β 1 - ‖(1 : ℂ)‖ ^ 2 = α + β.re := by simp [Qf]; ring
  have e2 : Qf α β Complex.I - ‖Complex.I‖ ^ 2 = α - β.re := by simp [Qf, pow_two]; ring
  have hn3 : ‖(1 + Complex.I)‖ ^ 2 = 2 := by rw [normSq_complex]; simp; norm_num
  have e3 : Qf α β (1 + Complex.I) - ‖(1 + Complex.I)‖ ^ 2 = 2 * α - 2 * β.im := by
    rw [Qf, hn3]; simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
  rw [e1] at h1; rw [e2] at h2; rw [e3, hn3] at h3
  simp only [norm_one, one_pow, mul_one, Complex.norm_I] at h1 h2
  have hre : |β.re| ≤ s := by rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hal : |α| ≤ s := by rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have him : |β.im| ≤ 2 * s := by rw [abs_le] at h3 hal ⊢; constructor <;> linarith
  have hb3 : ‖β‖ ≤ 3 * s := (Complex.norm_le_abs_re_add_abs_im β).trans (by linarith)
  have hdet : 2 * α + α ^ 2 = ‖β‖ ^ 2 := by
    rw [normSq_complex]
    simp only [hα, hβ, al, be]
    linear_combination hgd
  refine ⟨⟨?_, hdet, by linarith⟩, by linarith⟩
  have h5 : -s ≤ α := (abs_le.mp hal).1
  by_contra hc
  push Not at hc
  have h6 : α * (2 + α) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
  nlinarith [sq_nonneg ‖β‖]

/-- The repair of the pole at `p`. -/
def cr (F : Frame) (N : ℕ) (p w : ℂ) : ℂ := corr (al F ((tN N : ℂ) * p)) (be F ((tN N : ℂ) * p)) (w - p)

theorem corr_near {α : ℝ} {β : ℂ} {v : ℂ} (h0 : v ≠ 0) (hr : ‖v‖ < rIn) :
    corr α β v = (‖v‖ ^ 2)⁻¹ • v - (Qf α β v)⁻¹ • v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr h0
  rw [corr_of_lt (hr.trans Paper3.SqrtUpper.C.rIn_lt_rOut), cut_eq_one hr.le, cut'_eq_zero_of_lt hr, Qf_eq, unitv]
  have hk : kf α β v = 1 - 1 / qf α β v := rfl
  rw [hk, Complex.real_smul, Complex.real_smul]
  have hnc : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  push_cast
  rw [mul_inv]
  field_simp
  ring

theorem corr_small {α : ℝ} {β : ℂ} (h : SqrtUpper.C.Adm α β) {v : ℂ} (hr : 1 / 10 ≤ ‖v‖) : ‖corr α β v‖ ≤ (25 + 2 * Kc) * ‖β‖ := by
  have hK := Kc_nonneg
  have hv0 : v ≠ 0 := fun e => by rw [e, norm_zero] at hr; norm_num at hr
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  by_cases h1 : ‖v‖ < rOut
  swap
  · rw [corr_of_ge (not_lt.mp h1), norm_zero]; positivity
  rw [corr_of_lt h1, norm_mul, Paper3.SqrtUpper.C.norm_unitv hv0, mul_one]
  have hb := Paper3.SqrtUpper.C.re_beta_le β v
  have hal := h.alpha_le
  have hb1 := h.small
  have hα : α ≤ ‖β‖ / 10 := by nlinarith [norm_nonneg β]
  have hq := h.qf_bounds v
  have hk : |kf α β v| ≤ 2 * ‖β‖ := by
    have hq0 : 0 < qf α β v := by linarith [hq.1]
    have e : kf α β v = (α + (β * unitv v ^ 2).re) / qf α β v := by
      unfold kf; field_simp; unfold qf; ring
    rw [e, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    have := (abs_add_le α (β * unitv v ^ 2).re).trans (add_le_add (le_of_eq (abs_of_nonneg h.nonneg)) hb)
    nlinarith [norm_nonneg β, mul_le_mul_of_nonneg_left hq.1 (norm_nonneg β)]
  have he : |etaf α β v| ≤ 2 * ‖β‖ := by
    have hre := h.wf_re v
    have him : |(SqrtUpper.C.wf α β v).im| ≤ ‖β‖ := by
      have e : (SqrtUpper.C.wf α β v).im = (β * unitv v ^ 2).im := by simp [SqrtUpper.C.wf]
      rw [e]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_pow, Paper3.SqrtUpper.C.norm_unitv hv0, one_pow, mul_one]
    have hw : 1 ≤ ‖SqrtUpper.C.wf α β v‖ := hre.le.trans (Complex.re_le_norm _)
    unfold etaf
    rw [abs_neg, Complex.arg_of_re_nonneg (by linarith)]
    have h3 : |(SqrtUpper.C.wf α β v).im / ‖SqrtUpper.C.wf α β v‖| ≤ ‖β‖ := by
      rw [abs_div, abs_norm]
      exact (div_le_self (abs_nonneg _) hw).trans him
    refine (Frame.abs_arcsin_le (h3.trans (by linarith))).trans ?_
    have : π / 2 ≤ 2 := by linarith [pi_le_four]
    exact mul_le_mul this h3 (abs_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 : |cut ‖v‖ * kf α β v / ‖v‖| ≤ 25 * ‖β‖ := by
    rw [abs_div, abs_mul, abs_norm, abs_of_nonneg (cut_nonneg _), div_le_iff₀ hn]
    have := mul_le_mul (cut_le_one ‖v‖) hk (abs_nonneg _) zero_le_one
    nlinarith [norm_nonneg β, mul_le_mul_of_nonneg_left hr (norm_nonneg β)]
  have a2 : |cut' ‖v‖ * etaf α β v| ≤ Kc * (2 * ‖β‖) := by
    rw [abs_mul]; exact mul_le_mul (cut'_le _) he (abs_nonneg _) hK
  linarith

/-! ## The poles -/

theorem poleGradient_tangent (x y : Point) : ⟪poleGradient x y, (y : Space)⟫_ℝ = 0 := by
  rw [poleGradient, real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_self_pt, real_inner_comm]; ring

namespace Nr

variable {F : Frame} {t : ℝ} {x : Point} {p w : ℂ} (H : Nr F t x p w) (h0 : w ≠ p)
  (hbox : |((t : ℂ) * w).im| ≤ 1 / 100) (hboxp : |((t : ℂ) * p).im| ≤ 1 / 100) (ht3 : t ≤ 1 / 1000)
include H h0 hbox hboxp ht3

/-- The pole of the chart and the pole of the gnomonic coordinate. -/
theorem core (h : ℂ) : |⟪F.dΨ ((t : ℂ) * w) (w - p), F.dΨ ((t : ℂ) * w) h⟫_ℝ / ‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2 -
    ⟪gm F t x w, gmD F t x w h⟫_ℝ / ‖gm F t x w‖ ^ 2| ≤ 200 * t * ‖h‖ := by
  have ht := H.t0
  have hr1 := H.hr
  have hr : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have a1 := H.gm_pair h
  have a2 := H.gm_normsq_close
  have q1 := (strain_box F hboxp (w - p)).1
  have q2 := (strain_box F hbox (w - p)).2
  have q3 := (strain_box F hbox h).2
  set r := ‖w - p‖
  set Q := ‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2
  set n2 := ‖gm F t x w‖ ^ 2
  set b := ⟪F.dΨ ((t : ℂ) * w) (w - p), F.dΨ ((t : ℂ) * w) h⟫_ℝ
  set g := ⟪gm F t x w, gmD F t x w h⟫_ℝ
  have hr2 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
  have hQ : 99 / 100 * r ^ 2 ≤ Q := q1
  have hQ0 : 0 < Q := by nlinarith [pow_pos hr 2]
  have hn2 : 93 / 100 * r ^ 2 ≤ n2 := by
    have h1 := (abs_le.mp a2).1
    have h2 := mul_le_mul ht3 hr2 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have hn0 : 0 < n2 := by nlinarith [pow_pos hr 2]
  have hb : |b| ≤ 102 / 100 * (r * ‖h‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have k1 : ‖F.dΨ ((t : ℂ) * w) (w - p)‖ ≤ 1005 / 1000 * r :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by nlinarith [sq_nonneg r])
    have k2 : ‖F.dΨ ((t : ℂ) * w) h‖ ≤ 1005 / 1000 * ‖h‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by nlinarith [sq_nonneg ‖h‖])
    refine (mul_le_mul k1 k2 (norm_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ r * ‖h‖ := by positivity
    linarith
  have e : b / Q - g / n2 = b * (n2 - Q) / (Q * n2) - (g - b) / n2 := by field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hn0, abs_of_pos (mul_pos hQ0 hn0)]
  have c1 : |b| * |n2 - Q| / (Q * n2) ≤ 70 * t * ‖h‖ := by
    rw [div_le_iff₀ (mul_pos hQ0 hn0)]
    have k1 := mul_le_mul hb a2 (abs_nonneg _) (by positivity)
    have k2 : 92 / 100 * r ^ 4 ≤ Q * n2 := by
      have := mul_le_mul hQ hn2 (by positivity) hQ0.le
      nlinarith [pow_pos hr 4]
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 70 * t * ‖h‖ by positivity)
    have : 0 ≤ t * ‖h‖ * r ^ 4 := by positivity
    nlinarith
  have c2 : |g - b| / n2 ≤ 22 * t * ‖h‖ := by
    rw [div_le_iff₀ hn0]
    have k3 := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ 22 * t * ‖h‖ by positivity)
    have : 0 ≤ t * ‖h‖ * r ^ 2 := by positivity
    linarith
  have : 0 ≤ t * ‖h‖ := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The flux field of one logarithm near its pole.** -/
theorem pole_push {y : Point} (hy : (y : Space) = F.Ψ ((t : ℂ) * w)) :
    ‖(t : ℂ) * psh F ((t : ℂ) * w) (poleGradient x y) + (‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • (w - p)‖ ≤ 210 * t := by
  have ht := H.t0
  have hr1 := H.hr
  have hr : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  set b := (t : ℂ) * psh F ((t : ℂ) * w) (poleGradient x y) + (‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • (w - p) with hb
  have hu1 : |((t : ℂ) * w).im| < 1 := by linarith
  have hc := H.cs_pos
  have hcb := H.cs_bounds
  -- Gram products
  have key : ∀ h : ℂ, |⟪F.dΨ ((t : ℂ) * w) b, F.dΨ ((t : ℂ) * w) h⟫_ℝ| ≤ 205 * t * ‖h‖ := by
    intro h
    have htan : ⟪poleGradient x y, F.Ψ ((t : ℂ) * w)⟫_ℝ = 0 := by rw [← hy]; exact poleGradient_tangent x y
    have e1 : F.dΨ ((t : ℂ) * w) b = t • poleGradient x y +
        (‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2)⁻¹ • F.dΨ ((t : ℂ) * w) (w - p) := by
      rw [hb, map_add, map_smul, map_tmul, dΨ_psh F hu1 htan]
    have hD : dist y x ^ 2 = 2 * (1 - cs F t x w) := by
      have : dist y x = ‖(y : Space) - x‖ := by rw [← dist_eq_norm]; rfl
      rw [this, hy, H.cs_eq]; ring
    have hφ := H.gm_normsq
    have hD0 : 0 < dist y x ^ 2 := by
      have h2 := (strain_box F hboxp (w - p)).1
      have h3 := (abs_le.mp H.gm_normsq_close).1
      have hr2 : ‖w - p‖ ^ 3 ≤ ‖w - p‖ ^ 2 := by nlinarith [sq_nonneg ‖w - p‖]
      have h4 := mul_le_mul ht3 hr2 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      have h5 : 0 < ‖gm F t x w‖ ^ 2 := by nlinarith [pow_pos hr 2]
      rw [hφ] at h5
      have h6 := (div_pos_iff_of_pos_right (by positivity : 0 < t ^ 2 * cs F t x w ^ 2)).mp h5
      rw [hD]; nlinarith
    have hpair := H.gm_pair_eq h
    set c := cs F t x w
    have hc1 : c < 1 := by rw [hD] at hD0; linarith
    have e2 : t * ⟪poleGradient x y, F.dΨ ((t : ℂ) * w) h⟫_ℝ =
        -(c * (1 + c) / 2) * (⟪gm F t x w, gmD F t x w h⟫_ℝ / ‖gm F t x w‖ ^ 2) := by
      have e3 : ⟪(y : Space), F.dΨ ((t : ℂ) * w) h⟫_ℝ = 0 := by rw [hy, real_inner_comm]; exact inner_dΨ_Ψ F hu1 h
      rw [hpair, hφ, poleGradient, real_inner_smul_left, inner_sub_left, real_inner_smul_left, e3, hD,
        real_inner_comm (F.dΨ ((t : ℂ) * w) h) (x : Space)]
      have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
      rw [this]
      have h7 : 1 - c ≠ 0 := by linarith
      have h8 : 1 + c ≠ 0 := by linarith
      field_simp
      ring
    have hcore := H.core h0 hbox hboxp ht3 h
    set q := ⟪gm F t x w, gmD F t x w h⟫_ℝ / ‖gm F t x w‖ ^ 2
    set b0 := ⟪F.dΨ ((t : ℂ) * w) (w - p), F.dΨ ((t : ℂ) * w) h⟫_ℝ / ‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2
    have e4 : ⟪F.dΨ ((t : ℂ) * w) b, F.dΨ ((t : ℂ) * w) h⟫_ℝ = (b0 - q) + (1 - c * (1 + c) / 2) * q := by
      rw [e1, inner_add_left, real_inner_smul_left, e2, real_inner_smul_left]
      simp only [b0]; ring
    -- `|q| ≤ 2 |h|/|w − p|`
    have hq : |q| ≤ 2 * ‖h‖ * ‖w - p‖⁻¹ := by
      have k1 : |b0| ≤ 11 / 10 * ‖h‖ * ‖w - p‖⁻¹ := by
        have q1 := (strain_box F hboxp (w - p)).1
        have q2 := (strain_box F hbox (w - p)).2
        have q3 := (strain_box F hbox h).2
        have hQ0 : 0 < ‖F.dΨ ((t : ℂ) * p) (w - p)‖ ^ 2 := by nlinarith [pow_pos hr 2]
        rw [abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
        have k1 : ‖F.dΨ ((t : ℂ) * w) (w - p)‖ ≤ 1005 / 1000 * ‖w - p‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by nlinarith [sq_nonneg ‖w - p‖])
        have k2 : ‖F.dΨ ((t : ℂ) * w) h‖ ≤ 1005 / 1000 * ‖h‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by nlinarith [sq_nonneg ‖h‖])
        have k3 := (abs_real_inner_le_norm (F.dΨ ((t : ℂ) * w) (w - p)) (F.dΨ ((t : ℂ) * w) h)).trans
          (mul_le_mul k1 k2 (norm_nonneg _) (by positivity))
        have k4 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 11 / 10 * ‖h‖ * ‖w - p‖⁻¹ by positivity)
        have k5 : 11 / 10 * ‖h‖ * ‖w - p‖⁻¹ * (99 / 100 * ‖w - p‖ ^ 2) = 1089 / 1000 * (‖w - p‖ * ‖h‖) := by field_simp; ring
        rw [k5] at k4
        have : 0 ≤ ‖w - p‖ * ‖h‖ := by positivity
        linarith
      have k2 : |q| ≤ |b0| + |b0 - q| := by
        have := abs_sub b0 (b0 - q); rwa [sub_sub_cancel] at this
      have k3 : 1 ≤ ‖w - p‖⁻¹ := (one_le_inv₀ hr).mpr hr1
      have k4 : 200 * t * ‖h‖ ≤ 2 / 10 * ‖h‖ * ‖w - p‖⁻¹ := by
        have := mul_le_mul_of_nonneg_right ht3 (norm_nonneg h)
        have := le_mul_of_one_le_right (norm_nonneg h) k3
        nlinarith [norm_nonneg h]
      have : 0 ≤ ‖h‖ * ‖w - p‖⁻¹ := by positivity
      linarith
    have hk : |1 - c * (1 + c) / 2| ≤ 2 * t ^ 2 * ‖w - p‖ ^ 2 := by
      have : 1 - c * (1 + c) / 2 = (1 - c) * (2 + c) / 2 := by ring
      rw [this, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))]
      have a1 : 1 - c ≤ 9 / 8 * t ^ 2 * ‖w - p‖ ^ 2 := by linarith [hcb.1]
      have a2 : (1 - c) * (2 + c) ≤ (9 / 8 * t ^ 2 * ‖w - p‖ ^ 2) * 3 := mul_le_mul a1 (by linarith) (by linarith) (by positivity)
      have a3 : 0 ≤ t ^ 2 * ‖w - p‖ ^ 2 := by positivity
      linarith
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have k5 := mul_le_mul hk hq (abs_nonneg _) (by positivity)
    have k6 : 2 * t ^ 2 * ‖w - p‖ ^ 2 * (2 * ‖h‖ * ‖w - p‖⁻¹) = 4 * (t * ‖w - p‖) * (t * ‖h‖) := by field_simp; ring
    rw [k6] at k5
    have k7 : t * ‖w - p‖ ≤ 1 := mul_le_one₀ (by linarith) hr.le hr1
    have k8 := mul_le_mul_of_nonneg_right k7 (show 0 ≤ t * ‖h‖ by positivity)
    have k9 : 0 ≤ t * ‖h‖ := by positivity
    linarith
  have h1 := small_of_gram F hbox (b := b) (c := 205 * t) (by positivity) ((le_abs_self _).trans (key b))
  linarith

end Nr

end Paper3.SqrtLimit.X.PieceAux
