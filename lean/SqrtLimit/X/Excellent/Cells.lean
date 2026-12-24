import SqrtLimit.X.Excellent.Pot
import SqrtLimit.X.Excellent.Smooth
import SqrtLimit.U.FlatHex

/-!
# X3, part 13: the clipped cells

The clipped Voronoi cell of a point lies between the hexagons of its lattice point scaled by `1 − τ` and `1 + τ`
(`cell_low`, `cell_up`), so the symmetric difference with the hexagon has area `≤ 4τ` (`cell_close`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Triangular
open Paper3.SqrtUpper (hexAt)
open Paper3.SqrtLimit.U.Flat (Hx)

/-! ## The hexagon -/

theorem hex_norm {x : ℂ} (hx : x ∈ referenceHexagon) : ‖x‖ ≤ clipRadius := by
  obtain ⟨h1, h2, h3⟩ := Paper3.SqrtUpper.P1.mem_refHex.1 hx
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := spacing_pos
  have hsq := spacing_sq
  refine abs_le_of_sq_le_sq' ?_ clip_pos.le |>.2
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h4 : (|x.re| + √3 * |x.im|) ≤ spacing := by
    rcases abs_cases x.re with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x.im with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;>
      rw [abs_le] at h2 h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h5 : (√3 * |x.im|) ^ 2 ≤ (spacing - |x.re|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, h33, sq_abs] at h5
  have h6 := mul_nonneg (abs_nonneg x.re) (by linarith : 0 ≤ spacing / 2 - |x.re|)
  have h7 : |x.re| ^ 2 = x.re ^ 2 := sq_abs _
  nlinarith

/-- The lattice vector `d`. -/
def lv (d : ℤ × ℤ) : ℂ := (spacing : ℂ) * ((d.1 : ℂ) + (d.2 : ℂ) * tau)

theorem inner_lv (x : ℂ) (d : ℤ × ℤ) : ⟪x, lv d⟫_ℝ = spacing * ((d.1 + d.2 / 2) * x.re + d.2 * (√3 / 2) * x.im) := by
  change (lv d * conj x).re = _
  have hr : tau.re = 1 / 2 := rfl
  have hi : tau.im = √3 / 2 := rfl
  simp only [lv, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, hr, hi, Complex.conj_re, Complex.conj_im]
  ring

theorem hex_of {x : ℂ} (h : ∀ d, Nq d = 1 → 2 * ⟪x, lv d⟫_ℝ ≤ spacing ^ 2) : x ∈ referenceHexagon := by
  have hs := spacing_pos
  have k : ∀ y : ℝ, 2 * (spacing * y) ≤ spacing ^ 2 → y ≤ spacing / 2 := fun y hy => by
    by_contra hc; push Not at hc; nlinarith
  have a1 := h (1, 0) (by decide)
  have a2 := h (-1, 0) (by decide)
  have a3 := h (0, 1) (by decide)
  have a4 := h (0, -1) (by decide)
  have a5 := h (1, -1) (by decide)
  have a6 := h (-1, 1) (by decide)
  rw [inner_lv] at a1 a2 a3 a4 a5 a6
  replace a1 := k _ a1
  replace a2 := k _ a2
  replace a3 := k _ a3
  replace a4 := k _ a4
  replace a5 := k _ a5
  replace a6 := k _ a6
  push_cast at a1 a2 a3 a4 a5 a6
  rw [Paper3.SqrtUpper.P1.mem_refHex, abs_le, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The hexagon is the Voronoi cell of `0`. -/
theorem hex_vor {x : ℂ} (hx : x ∈ referenceHexagon) (d : ℤ × ℤ) : 2 * ⟪x, lv d⟫_ℝ ≤ ‖lv d‖ ^ 2 := by
  have hs := spacing_pos
  have hsq := spacing_sq
  have hn : ‖lv d‖ ^ 2 = spacing ^ 2 * (Nq d : ℝ) := by
    have h1 := norm_lp_sub 0 0 d (0, 0)
    rw [show d - (0, 0) = d from sub_zero d] at h1
    rw [← h1]; congr 2; simp [lv, lp, g1, g2]; ring
  by_cases h1 : Nq d = 1
  · rw [hn, h1, Int.cast_one, mul_one]
    obtain ⟨h1', h2, h3⟩ := Paper3.SqrtUpper.P1.mem_refHex.1 hx
    rw [abs_le] at h1' h2 h3
    rw [inner_lv]
    obtain ⟨a, b⟩ := d
    unfold Nq at h1
    dsimp only at h1 ⊢
    have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
    have ha2 : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (b + 2 * a)]
    have hb2 : -1 ≤ b := by nlinarith [sq_nonneg (b + 2 * a)]
    have k : ∀ y : ℝ, y ≤ spacing / 2 → 2 * (spacing * y) ≤ spacing ^ 2 := fun y hy => by nlinarith
    apply k
    interval_cases a <;> interval_cases b <;> simp at h1 <;> push_cast <;> linarith
  · by_cases h0 : Nq d = 0
    · have : ‖lv d‖ = 0 := by
        rw [h0, Int.cast_zero, mul_zero] at hn; exact pow_eq_zero_iff two_ne_zero |>.1 hn
      rw [norm_eq_zero.1 this]; simp
    · have h2 : 0 ≤ Nq d := by unfold Nq; nlinarith [sq_nonneg (d.1 + 2 * d.2), sq_nonneg d.1]
      have h3 : (2 : ℝ) ≤ Nq d := by exact_mod_cast (by omega : 2 ≤ Nq d)
      have h4 : 2 * clipRadius ≤ ‖lv d‖ := by
        refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
        rw [hn]; nlinarith [sq_nonneg spacing, sq_nonneg clipRadius]
      have h5 := real_inner_le_norm x (lv d)
      have h6 := mul_le_mul_of_nonneg_right (hex_norm hx) (norm_nonneg (lv d))
      nlinarith [norm_nonneg (lv d)]

/-! ## Scaled hexagons -/

/-- The hexagon of `l_m`, scaled by `t`. -/
def Th (α : ℝ) (o : ℂ) (m : ℤ × ℤ) (t : ℝ) : Set ℂ := Hx ((t : ℂ) * Complex.exp (α * Complex.I)) (lp α o m)

theorem mem_Th {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {t : ℝ} {w : ℂ} : w ∈ Th α o m t ↔ (t⁻¹ : ℝ) • fr α o m w ∈ referenceHexagon := by
  unfold Th Hx
  rw [mem_setOf_eq]
  have e : (w - lp α o m) / ((t : ℂ) * Complex.exp (α * Complex.I)) = (t⁻¹ : ℝ) • fr α o m w := by
    rw [Complex.real_smul, fr, Complex.exp_neg]
    push_cast
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [e]

theorem hexCell_Th (α : ℝ) (o : ℂ) (m : ℤ × ℤ) : hexCell α (lp α o m) = Th α o m 1 := by
  ext w
  rw [mem_Th, inv_one, one_smul]
  unfold hexCell hexAt
  simp [fr]

theorem Th_ne {t : ℝ} (ht : 0 < t) (α : ℝ) : (t : ℂ) * Complex.exp (α * Complex.I) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast ht.ne') (Complex.exp_ne_zero _)

theorem Th_vol {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {t : ℝ} (ht : 0 < t) : volume.real (Th α o m t) = t ^ 2 := by
  have h := Paper3.SqrtLimit.U.Flat.integral_Hx (Th_ne ht α) (q := lp α o m) fun _ => (1 : ℝ)
  have h1 : ‖(t : ℂ) * Complex.exp (α * Complex.I)‖ = t := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [h1] at h
  change volume.real (Hx _ _) = _
  simpa [Paper3.SqrtUpper.C.volume_referenceHexagon] using h

theorem Th_meas (α : ℝ) (o : ℂ) (m : ℤ × ℤ) (t : ℝ) : MeasurableSet (Th α o m t) := Paper3.SqrtLimit.U.Flat.Hx_meas _ _

theorem Th_fin {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {t : ℝ} (ht : 0 < t) : volume (Th α o m t) ≠ ⊤ :=
  (Paper3.SqrtLimit.U.Flat.Hx_compact (Th_ne ht α)).measure_lt_top.ne

theorem hex_smul {x : ℂ} (hx : x ∈ referenceHexagon) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • x ∈ referenceHexagon := by
  refine hex_of fun d hd => ?_
  have h2 := hex_vor hx d
  have hn : ‖lv d‖ ^ 2 = spacing ^ 2 := by
    have h1 := norm_lp_sub 0 0 d (0, 0)
    rw [show d - (0, 0) = d from sub_zero d, hd, Int.cast_one, mul_one] at h1
    rw [← h1]; congr 2; simp [lv, lp, g1, g2]; ring
  rw [hn] at h2
  rw [real_inner_smul_left]
  nlinarith [sq_nonneg spacing]

theorem Th_mono {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {t t' : ℝ} (ht : 0 < t) (h : t ≤ t') : Th α o m t ⊆ Th α o m t' := by
  intro w hw
  rw [mem_Th] at hw ⊢
  have ht' : 0 < t' := ht.trans_le h
  have e : (t'⁻¹ : ℝ) • fr α o m w = (t / t') • ((t⁻¹ : ℝ) • fr α o m w) := by
    rw [smul_smul]; congr 1; field_simp
  rw [e]
  exact hex_smul hw (by positivity) ((div_le_one ht').2 h)

theorem lp_sub_eq (α : ℝ) (o : ℂ) (m m' : ℤ × ℤ) : lp α o m' - lp α o m = Complex.exp (α * Complex.I) * lv (m' - m) := by
  unfold lp lv g1 g2; simp; ring

theorem inner_fr (α : ℝ) (o : ℂ) (m m' : ℤ × ℤ) (w : ℂ) : ⟪w - lp α o m, lp α o m' - lp α o m⟫_ℝ = ⟪fr α o m w, lv (m' - m)⟫_ℝ := by
  rw [lp_sub_eq]
  have e : w - lp α o m = Complex.exp (α * Complex.I) * fr α o m w := by
    unfold fr
    rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [e]
  change ((Complex.exp (α * Complex.I) * lv (m' - m)) * conj (Complex.exp (α * Complex.I) * fr α o m w)).re =
    (lv (m' - m) * conj (fr α o m w)).re
  rw [map_mul]
  have : Complex.exp (α * Complex.I) * conj (Complex.exp (α * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  congr 1
  linear_combination (lv (m' - m) * conj (fr α o m w)) * this

theorem norm_lp_lv (α : ℝ) (o : ℂ) (m m' : ℤ × ℤ) : ‖lp α o m' - lp α o m‖ = ‖lv (m' - m)‖ := by
  rw [lp_sub_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## The cell -/

variable {N : ℕ} {X : Configuration N} {F : Paper3.SqrtUpper.P1.Frame} {C₀ δ A L : ℝ}

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R θ ε κ α : ℝ} {o : ℂ} (c : Cx X F D w₀ R θ ε) (G : Reg D X F w₀ R α o κ)
  (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hθκ : θ ≤ κ / 10000)
include c G hκ hκ1 hθκ

theorem cell_up {p : ℂ} (hp : p ∈ D.P) (hpw : ‖p - w₀‖ < R) {m : ℤ × ℤ} (hm : ‖p - lp α o m‖ ≤ κ) :
    D.K p ⊆ Th α o m (1 + 12 * κ) := by
  intro w hw
  rw [c.fit.cells p hp] at hw
  obtain ⟨h1, i, hi, hv, -⟩ := hw
  have hR := c.hR
  have hs := spacing_bds
  have hθ0 := c.S.θpos
  have ht := c.tpos
  have tri : ∀ a b e : ℂ, ‖a - e‖ ≤ ‖a - b‖ + ‖b - e‖ := fun a b e => norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hw10 : ‖w - w₀‖ < 3 * R + 10 := by linarith [tri w p w₀]
  have hp10 : ‖p - w₀‖ < 3 * R + 10 := by linarith
  have hyw := (c.coe hw10).symm
  rw [mem_Th]
  refine hex_of fun d hd => ?_
  set m' := m + d with hm'
  have hd' : m' - m = d := by rw [hm']; abel
  have hnb : ‖lp α o m' - lp α o m‖ = spacing := dist_of_Nq (by rw [hd']; exact hd)
  have hlw : ‖lp α o m - w₀‖ ≤ R + κ := by have := tri (lp α o m) p w₀; rw [norm_sub_rev (lp α o m) p] at this; linarith
  obtain ⟨p', hp', hp'l⟩ := G.lat.pts m' (by linarith [tri (lp α o m') (lp α o m) w₀])
  obtain ⟨j, hj⟩ := c.idx hp'
  have h2 : ‖p' - p‖ ≤ spacing + 2 * κ := by
    calc ‖p' - p‖ = ‖(p' - lp α o m') + (lp α o m' - lp α o m) - (p - lp α o m)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have hp'10 : ‖p' - w₀‖ < 3 * R + 10 := by linarith [tri p' p w₀]
  have hwp' : ‖w - p'‖ ≤ 5 := by have := tri w p p'; rw [norm_sub_rev p p'] at this; linarith
  have e1 := abs_le.1 (c.dq hw10 hp10 (by linarith) hyw hi)
  have e2 := abs_le.1 (c.dq hw10 hp'10 hwp' hyw hj)
  have h3 := div_le_div_of_nonneg_right (hv j) ht.le
  have a1 : ‖w - lp α o m‖ ≤ ‖w - lp α o m'‖ + 3 * κ := by
    have b1 := tri w p (lp α o m)
    have b2 := tri w (lp α o m') p'
    rw [norm_sub_rev (lp α o m') p'] at b2
    linarith [e1.1, e2.2]
  have a2 : ‖w - lp α o m‖ ≤ 11 / 10 := by linarith [tri w p (lp α o m)]
  have a3 := inner_dist (lp α o m) w (lp α o m')
  rw [inner_fr, hd', hnb] at a3
  have a4 : ‖w - lp α o m‖ ^ 2 - 3 * κ * (2 * (11 / 10)) ≤ ‖w - lp α o m'‖ ^ 2 := by
    rcases le_total (‖w - lp α o m‖ - 3 * κ) 0 with h | h
    · have := norm_nonneg (w - lp α o m)
      have := sq_nonneg ‖w - lp α o m'‖
      nlinarith
    · have := pow_le_pow_left₀ h (by linarith : ‖w - lp α o m‖ - 3 * κ ≤ ‖w - lp α o m'‖) 2
      nlinarith [sq_nonneg κ]
  rw [real_inner_smul_left]
  have hpos : 0 < 1 + 12 * κ := by linarith
  have e : 2 * ((1 + 12 * κ)⁻¹ * ⟪fr α o m w, lv d⟫_ℝ) = (2 * ⟪fr α o m w, lv d⟫_ℝ) / (1 + 12 * κ) := by
    field_simp
  rw [e, div_le_iff₀ hpos]
  have a5 : 0 ≤ κ * (spacing ^ 2 - 1) := mul_nonneg hκ.le (by nlinarith)
  linarith

omit c G hκ hκ1 hθκ in
theorem cell_num {κ r e Q I : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hr1 : r ≤ 0.63)
    (he : e ^ 2 ≤ (r + 3 * κ) ^ 2) (hQ : 1.15 ≤ Q) (c1 : (1 - 20 * κ) * I = (r ^ 2 + Q - e ^ 2) / 2) (c2 : 2 * I ≤ Q) :
    False := by
  have c7 : (r + 3 * κ) ^ 2 ≤ r ^ 2 + 4 * κ := by nlinarith
  have c8 : (1 - 20 * κ) * (2 * I) ≤ (1 - 20 * κ) * Q := mul_le_mul_of_nonneg_left c2 (by linarith)
  have c9 := mul_le_mul_of_nonneg_left hQ hκ.le
  nlinarith

theorem cell_low {p : ℂ} (hp : p ∈ D.P) (hpw : ‖p - w₀‖ < R) {m : ℤ × ℤ} (hm : ‖p - lp α o m‖ ≤ κ) :
    Th α o m (1 - 20 * κ) ⊆ D.K p := by
  intro w hw
  rw [c.fit.cells p hp]
  obtain ⟨i, hi⟩ := c.idx hp
  have hR := c.hR
  have hs := spacing_bds
  have hcl := clip_bds
  have hθ0 := c.S.θpos
  have ht := c.tpos
  have htθ := c.S.tle
  have tri : ∀ a b e : ℂ, ‖a - e‖ ≤ ‖a - b‖ + ‖b - e‖ := fun a b e => norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [mem_Th] at hw
  set x := ((1 - 20 * κ)⁻¹ : ℝ) • fr α o m w with hx
  have hpos : 0 < 1 - 20 * κ := by linarith
  have hfr : fr α o m w = (1 - 20 * κ) • x := by rw [hx, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hxn := hex_norm hw
  have a1 : ‖w - lp α o m‖ ≤ (1 - 20 * κ) * clipRadius := by
    rw [← norm_fr, hfr, norm_smul, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left hxn hpos.le
  have a2 : ‖w - p‖ ≤ (1 - 20 * κ) * clipRadius + κ := by
    have := tri w (lp α o m) p; rw [norm_sub_rev (lp α o m) p] at this; linarith
  have a3 : ‖w - p‖ ≤ clipRadius - 10 * κ := by nlinarith
  have hw10 : ‖w - w₀‖ < 3 * R + 10 := by linarith [tri w p w₀]
  have hp10 : ‖p - w₀‖ < 3 * R + 10 := by linarith
  have hyw := (c.coe hw10).symm
  have e1 := abs_le.1 (c.dq hw10 hp10 (by linarith) hyw hi)
  have hdy : dist (sphPt F N w) (X i) ≤ (clipRadius - 9 * κ) * tN N := by
    rw [← div_le_iff₀ ht]; linarith [e1.2]
  refine ⟨by linarith, i, hi, fun j => ?_, clip_of_dist c.N0 c.t100 (hdy.trans ?_)⟩
  · by_contra hc
    push Not at hc
    have b1 : ‖(X j : Space) - sph F N w‖ ≤ (clipRadius - 9 * κ) * tN N := by
      rw [hyw, ← dist_eq_norm, ← Subtype.dist_eq, dist_comm]; exact hc.le.trans hdy
    obtain ⟨p', hp'X, hp'w⟩ := c.preim hw10 (norm_eq_of_mem_sphere (X j)) (by linarith) b1
    have hθs := c.S.hθ
    have b2 : ‖p' - w‖ ≤ clipRadius := hp'w.trans (by nlinarith)
    have hp'w₀ : ‖p' - w₀‖ ≤ R + 2 := by linarith [tri p' w w₀, tri w p w₀]
    have hp'P := c.idx' (by linarith) hp'X
    obtain ⟨m', hm'⟩ := G.lat.lat p' hp'P (by linarith)
    have e2 := abs_le.1 (c.dq hw10 (show ‖p' - w₀‖ < 3 * R + 10 by linarith) (by rw [norm_sub_rev]; linarith) hyw hp'X)
    have b3 := div_lt_div_of_pos_right hc ht
    have b4 : ‖w - lp α o m'‖ ≤ ‖w - lp α o m‖ + 3 * κ := by
      have c1 := tri w p' (lp α o m')
      have c2 := tri w (lp α o m) p
      rw [norm_sub_rev (lp α o m) p] at c2
      linarith [e1.2, e2.1]
    by_cases hmm : m' = m
    · subst hmm
      by_cases hpp : p' = p
      · rw [hpp, hi] at hp'X
        rw [Subtype.ext hp'X] at hc; exact lt_irrefl _ hc
      · have := D.sep p' hp'P p hp hpp
        have : ‖p' - p‖ ≤ 2 * κ := by
          calc ‖p' - p‖ = ‖(p' - lp α o m') - (p - lp α o m')‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
            _ ≤ _ := by linarith
        linarith
    · have c1 := inner_dist (lp α o m) w (lp α o m')
      rw [inner_fr, hfr, real_inner_smul_left, norm_lp_lv] at c1
      have c2 := hex_vor hw (m' - m)
      have c3 := lp_sep (α := α) (o := o) hmm
      rw [norm_lp_lv] at c3
      have c4 := pow_le_pow_left₀ (by linarith) c3 2
      have c5 := pow_le_pow_left₀ (norm_nonneg _) b4 2
      have c6 : ‖w - lp α o m‖ ≤ 0.63 := by
        refine a1.trans ((mul_le_of_le_one_left clip_pos.le (by linarith)).trans (by linarith))
      exact cell_num hκ hκ1 c6 c5 (by nlinarith) c1 c2
  · have h1 : clipRadius * tN N ≤ 9 * κ := by nlinarith
    have h2 := mul_nonneg ht.le (sub_nonneg.2 h1)
    linarith

theorem cell_close {p : ℂ} (hp : p ∈ D.P) (hpw : ‖p - w₀‖ < R) {l : ℂ} (hl : l ∈ Lat α o) (hpl : ‖p - l‖ ≤ 1 / 10) :
    volume.real (symmDiff (D.K p) (hexCell α l)) ≤ 100 * κ := by
  obtain ⟨m, rfl⟩ := mem_Lat.1 hl
  have hR := c.hR
  have hs := spacing_bds
  obtain ⟨m', hm'⟩ := G.lat.lat p hp (by linarith)
  have hmm : m' = m := by
    by_contra h
    have h1 := lp_sep (α := α) (o := o) h
    have : ‖lp α o m' - lp α o m‖ ≤ 1 / 10 + κ := by
      calc _ = ‖(p - lp α o m) - (p - lp α o m')‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    linarith
  subst hmm
  have h1 := cell_up c G hκ hκ1 hθκ hp hpw hm'
  have h2 := cell_low c G hκ hκ1 hθκ hp hpw hm'
  have p1 : 0 < 1 - 20 * κ := by linarith
  have h3 : symmDiff (D.K p) (hexCell α (lp α o m')) ⊆ Th α o m' (1 + 12 * κ) \ Th α o m' (1 - 20 * κ) := by
    rw [hexCell_Th]
    have h4 : Th α o m' 1 ⊆ Th α o m' (1 + 12 * κ) := Th_mono one_pos (by linarith)
    have h5 : Th α o m' (1 - 20 * κ) ⊆ Th α o m' 1 := Th_mono p1 (by linarith)
    rintro w (⟨hw, hw'⟩ | ⟨hw, hw'⟩)
    · exact ⟨h1 hw, fun h => hw' (h5 h)⟩
    · exact ⟨h4 hw, fun h => hw' (h2 h)⟩
  have hfin := Th_fin (α := α) (o := o) (m := m') (t := 1 + 12 * κ) (by linarith)
  refine (measureReal_mono h3 ((measure_mono sdiff_subset).trans_lt hfin.lt_top).ne).trans ?_
  have h6 : Th α o m' (1 - 20 * κ) ⊆ Th α o m' (1 + 12 * κ) := Th_mono p1 (by linarith)
  rw [measureReal_sdiff h6 (Th_meas _ _ _ _) hfin, Th_vol (by linarith), Th_vol p1]
  nlinarith

end

end Paper3.SqrtLimit.X.ExcAux
