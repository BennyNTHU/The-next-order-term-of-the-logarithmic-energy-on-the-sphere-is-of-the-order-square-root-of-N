import Mathlib

/-!
# Node O, part 1: planar algebra

The real-linear map `z ↦ a z + b z̄` that sends a nearly equilateral triangle (edge vectors `d₁, d₂, d₂ − d₁`, squared
lengths within `E ≤ 1/8` of `1`) to a unit triangle: `aC`, `bC`. Every edge goes to a sixth root of unity
(`ab_edges`), `|b| ≤ 3E` and `||a|² − 1| ≤ 3E` (`ab_bounds`). Consequences for `W = conj a ^ 6` and `H` (`H0`), and the
finite form of the weak curl equation: `discrete_defect`.
-/

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.O

/-- `e^{iπ/3}`. -/
def wq : ℂ := ⟨1 / 2, √3 / 2⟩

/-- Cross product. -/
def crs (d₁ d₂ : ℂ) : ℝ := d₁.re * d₂.im - d₁.im * d₂.re

def aP (e₁ e₂ : ℂ) : ℂ := (wq * conj e₁ - conj e₂) / (2 * I * (crs e₁ e₂ : ℂ))
def bP (e₁ e₂ : ℂ) : ℂ := (e₂ - wq * e₁) / (2 * I * (crs e₁ e₂ : ℂ))

/-- The coefficients of the affine map onto the unit triangle (positive orientation first). -/
def aC (d₁ d₂ : ℂ) : ℂ := if 0 < crs d₁ d₂ then aP d₁ d₂ else aP d₂ d₁
def bC (d₁ d₂ : ℂ) : ℂ := if 0 < crs d₁ d₂ then bP d₁ d₂ else bP d₂ d₁

theorem h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem h3' : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem crs_swap (d₁ d₂ : ℂ) : crs d₂ d₁ = -crs d₁ d₂ := by unfold crs; ring

theorem two_I_crs (e₁ e₂ : ℂ) : 2 * I * (crs e₁ e₂ : ℂ) = conj e₁ * e₂ - e₁ * conj e₂ := by
  unfold crs; apply Complex.ext <;> simp; ring

theorem abP_one {e₁ e₂ : ℂ} (h : crs e₁ e₂ ≠ 0) : aP e₁ e₂ * e₁ + bP e₁ e₂ * conj e₁ = 1 := by
  have h0 : (2 * I * (crs e₁ e₂ : ℂ)) ≠ 0 := by simp [h]
  unfold aP bP
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq h0, two_I_crs]
  ring

theorem abP_two {e₁ e₂ : ℂ} (h : crs e₁ e₂ ≠ 0) : aP e₁ e₂ * e₂ + bP e₁ e₂ * conj e₂ = wq := by
  have h0 : (2 * I * (crs e₁ e₂ : ℂ)) ≠ 0 := by simp [h]
  unfold aP bP
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h0, two_I_crs]
  ring

theorem wq_sq : wq ^ 2 = wq - 1 := by
  have := h3'
  apply Complex.ext <;> simp [wq, pow_two] <;> nlinarith

theorem wq_six : wq ^ 6 = 1 := by
  have h := wq_sq
  have h3 : wq ^ 3 = -1 := by linear_combination (wq + 1) * h
  calc wq ^ 6 = (wq ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3]; norm_num

theorem wq_sub_six : (wq - 1) ^ 6 = 1 := by
  rw [← wq_sq, ← pow_mul, mul_comm, pow_mul, wq_six, one_pow]

/-- Every edge goes to a sixth root of unity. -/
theorem ab_edges {d₁ d₂ : ℂ} (h : crs d₁ d₂ ≠ 0) :
    (aC d₁ d₂ * d₁ + bC d₁ d₂ * conj d₁) ^ 6 = 1 ∧ (aC d₁ d₂ * d₂ + bC d₁ d₂ * conj d₂) ^ 6 = 1 ∧
      (aC d₁ d₂ * (d₂ - d₁) + bC d₁ d₂ * conj (d₂ - d₁)) ^ 6 = 1 := by
  unfold aC bC
  split_ifs with hp
  · have e1 := abP_one h
    have e2 := abP_two h
    have e3 : aP d₁ d₂ * (d₂ - d₁) + bP d₁ d₂ * conj (d₂ - d₁) = wq - 1 := by
      rw [map_sub]; linear_combination e2 - e1
    rw [e1, e2, e3]
    exact ⟨one_pow _, wq_six, wq_sub_six⟩
  · have h' : crs d₂ d₁ ≠ 0 := by rw [crs_swap]; exact neg_ne_zero.mpr h
    have e1 := abP_one h'
    have e2 := abP_two h'
    have e3 : aP d₂ d₁ * (d₂ - d₁) + bP d₂ d₁ * conj (d₂ - d₁) = -(wq - 1) := by
      rw [map_sub]; linear_combination e1 - e2
    rw [e1, e2, e3]
    exact ⟨wq_six, one_pow _, by rw [neg_pow, wq_sub_six]; norm_num⟩

/-- Real form of the estimates: `p, q, s` the deviations of the squared lengths. -/
theorem core_bound {E : ℝ} (hE : E ≤ 1 / 8) {p q s D J M : ℝ} (hp : |p| ≤ E) (hq : |q| ≤ E)
    (hs : |s| ≤ E) (hD : D = (1 + p + q - s) / 2) (hDJ : D ^ 2 + J ^ 2 = (1 + p) * (1 + q)) (hJ : 0 < J)
    (hM : M = (3 + p + q + s) / 2) :
    7 / 10 ≤ J ∧ 0 ≤ M ∧ M - √3 * J ≤ 12 * E ^ 2 ∧ |√3 / 2 - J| ≤ 7 / 5 * E := by
  have h3p : 0 < √3 := by positivity
  have h33 := h3
  have h3l : 1.7 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨p1, p2⟩ := abs_le.mp hp
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  have hE0 : 0 ≤ E := (abs_nonneg p).trans hp
  have p3 : p ^ 2 ≤ E ^ 2 := sq_le_sq' p1 p2
  have q3 : q ^ 2 ≤ E ^ 2 := sq_le_sq' q1 q2
  have s3 : s ^ 2 ≤ E ^ 2 := sq_le_sq' s1 s2
  have hE2 : E ^ 2 ≤ E / 8 := by nlinarith
  have quad : M ^ 2 - 3 * J ^ 2 = ((p + q + s) ^ 2 + 3 * (p + q - s) ^ 2) / 4 - 3 * (p * q) := by
    have : J ^ 2 = (1 + p) * (1 + q) - D ^ 2 := by linarith
    rw [this, hD, hM]; ring
  have quad1 : M ^ 2 - 3 * J ^ 2 ≤ 12 * E ^ 2 := by
    have e : ((p + q + s) ^ 2 + 3 * (p + q - s) ^ 2) / 4 - 3 * (p * q) =
        3 / 2 * (p ^ 2 + q ^ 2 + s ^ 2) - (p + q + s) ^ 2 / 2 := by ring
    rw [quad, e]
    linarith [sq_nonneg (p + q + s), sq_nonneg E]
  have quad0 : 0 ≤ M ^ 2 - 3 * J ^ 2 := by
    have e : ((p + q + s) ^ 2 + 3 * (p + q - s) ^ 2) / 4 - 3 * (p * q) =
        ((p - q) ^ 2 + (p - s) ^ 2 + (q - s) ^ 2) / 2 := by ring
    rw [quad, e]; positivity
  have hM1 : 13 / 10 ≤ M := by rw [hM]; linarith
  have hM2 : M ≤ 17 / 10 := by rw [hM]; linarith
  have hM12 : (13 / 10) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM1 2
  have hJ2 : (7 / 10) ^ 2 ≤ J ^ 2 := by linarith
  have hJ1 : 7 / 10 ≤ J := (pow_le_pow_iff_left₀ (by norm_num) hJ.le two_ne_zero).mp hJ2
  refine ⟨hJ1, by linarith, ?_, ?_⟩
  · have e : (M - √3 * J) * (M + √3 * J) = M ^ 2 - 3 * J ^ 2 := by
      have : (√3 * J) ^ 2 = 3 * J ^ 2 := by rw [mul_pow, h33]
      linear_combination -this
    have h1 : 1 ≤ M + √3 * J := by
      have : 0 ≤ √3 * J := by positivity
      linarith
    by_contra hc
    push Not at hc
    have : 12 * E ^ 2 * 1 < (M - √3 * J) * (M + √3 * J) := by
      have h0 : 0 ≤ 12 * E ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h1 (h0.trans hc.le)
      linarith
    linarith
  · have hM3 : |M ^ 2 - 9 / 4| ≤ 24 / 5 * E := by
      have hM4 : |M - 3 / 2| ≤ 3 / 2 * E := by
        rw [abs_le, hM]; constructor <;> linarith
      have : M ^ 2 - 9 / 4 = (M - 3 / 2) * (M + 3 / 2) := by ring
      rw [this, abs_mul, abs_of_pos (by linarith : 0 < M + 3 / 2)]
      calc |M - 3 / 2| * (M + 3 / 2) ≤ (3 / 2 * E) * (16 / 5) := by gcongr; linarith
        _ = 24 / 5 * E := by ring
    obtain ⟨m1, m2⟩ := abs_le.mp hM3
    have e : (√3 / 2 - J) * (√3 / 2 + J) = 3 / 4 - J ^ 2 := by linear_combination h33 / 4
    have h1 : 3 / 2 ≤ √3 / 2 + J := by linarith
    have h2 : |3 / 4 - J ^ 2| ≤ 21 / 10 * E := by rw [abs_le]; constructor <;> linarith
    rw [← e, abs_mul, abs_of_pos (by linarith : 0 < √3 / 2 + J)] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (√3 / 2 - J))
    linarith

theorem normSq_num_b (e₁ e₂ : ℂ) :
    normSq (e₂ - wq * e₁) = normSq e₁ + normSq e₂ - (e₁.re * e₂.re + e₁.im * e₂.im) - √3 * crs e₁ e₂ := by
  have := h3'
  simp only [normSq_apply, wq, crs, sub_re, sub_im, mul_re, mul_im]
  linear_combination ((e₁.re ^ 2 + e₁.im ^ 2) / 4) * this

theorem normSq_num_a (e₁ e₂ : ℂ) :
    normSq (wq * conj e₁ - conj e₂) =
      normSq e₁ + normSq e₂ - (e₁.re * e₂.re + e₁.im * e₂.im) + √3 * crs e₁ e₂ := by
  have := h3'
  simp only [normSq_apply, wq, crs, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
  linear_combination ((e₁.re ^ 2 + e₁.im ^ 2) / 4) * this

theorem abP_bounds {E : ℝ} (hE : E ≤ 1 / 8) {e₁ e₂ : ℂ} (h1 : |‖e₁‖ ^ 2 - 1| ≤ E) (h2 : |‖e₂‖ ^ 2 - 1| ≤ E)
    (h3 : |‖e₂ - e₁‖ ^ 2 - 1| ≤ E) (hJ : 0 < crs e₁ e₂) :
    ‖bP e₁ e₂‖ ≤ 3 * E ∧ |‖aP e₁ e₂‖ ^ 2 - 1| ≤ 3 * E ∧ 7 / 10 ≤ crs e₁ e₂ := by
  simp only [← normSq_eq_norm_sq] at h1 h2 h3
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  set J := crs e₁ e₂ with hJdef
  have hD : e₁.re * e₂.re + e₁.im * e₂.im =
      (1 + (normSq e₁ - 1) + (normSq e₂ - 1) - (normSq (e₂ - e₁) - 1)) / 2 := by
    simp only [normSq_apply, sub_re, sub_im]; ring
  have hDJ : (e₁.re * e₂.re + e₁.im * e₂.im) ^ 2 + J ^ 2 = (1 + (normSq e₁ - 1)) * (1 + (normSq e₂ - 1)) := by
    simp only [normSq_apply, hJdef, crs]; ring
  obtain ⟨g1, g2, g3, g4⟩ := core_bound hE h1 h2 h3 hD hDJ hJ rfl
  have hden : normSq (2 * I * (J : ℂ)) = 4 * J ^ 2 := by
    simp [normSq_mul, normSq_ofReal]; ring
  have hb : normSq (bP e₁ e₂) * (4 * J ^ 2) = normSq (e₂ - wq * e₁) := by
    unfold bP
    rw [normSq_div, ← hJdef, hden]; field_simp
  have ha : normSq (aP e₁ e₂) * (4 * J ^ 2) = normSq (wq * conj e₁ - conj e₂) := by
    unfold aP
    rw [normSq_div, ← hJdef, hden]; field_simp
  rw [normSq_num_b, ← hJdef] at hb
  rw [normSq_num_a, ← hJdef] at ha
  have hb2 : normSq (bP e₁ e₂) ≤ 9 * E ^ 2 := by
    have : normSq (bP e₁ e₂) * (4 * J ^ 2) ≤ 12 * E ^ 2 := by rw [hb, hD]; linarith
    have h4 : 49 / 25 ≤ 4 * J ^ 2 := by nlinarith
    nlinarith [normSq_nonneg (bP e₁ e₂), sq_nonneg E]
  have hbn : ‖bP e₁ e₂‖ ≤ 3 * E := by
    rw [normSq_eq_norm_sq] at hb2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by linarith [mul_pow 3 E 2])
  refine ⟨hbn, ?_, g1⟩
  rw [← normSq_eq_norm_sq]
  have hab : (normSq (aP e₁ e₂) - normSq (bP e₁ e₂) - 1) * J = √3 / 2 - J := by
    have : (normSq (aP e₁ e₂) - normSq (bP e₁ e₂)) * (4 * J ^ 2) = 2 * √3 * J := by linarith
    have hJ' : (4 * J) ≠ 0 := by positivity
    apply mul_left_cancel₀ hJ'
    linarith
  have h5 : |normSq (aP e₁ e₂) - normSq (bP e₁ e₂) - 1| ≤ 2 * E := by
    rw [← hab, abs_mul, abs_of_pos hJ] at g4
    nlinarith [abs_nonneg (normSq (aP e₁ e₂) - normSq (bP e₁ e₂) - 1)]
  obtain ⟨k1, k2⟩ := abs_le.mp h5
  have hb0 := normSq_nonneg (bP e₁ e₂)
  -- sharper bound for `b`
  have hb3 : normSq (bP e₁ e₂) ≤ E := by
    have : normSq (bP e₁ e₂) * (4 * J ^ 2) ≤ 12 * E ^ 2 := by rw [hb, hD]; linarith
    have h4 : 49 / 25 ≤ 4 * J ^ 2 := by nlinarith
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- **Bounds for the coefficients.** -/
theorem ab_bounds {E : ℝ} (hE : E ≤ 1 / 8) {d₁ d₂ : ℂ} (h1 : |‖d₁‖ ^ 2 - 1| ≤ E) (h2 : |‖d₂‖ ^ 2 - 1| ≤ E)
    (h3 : |‖d₂ - d₁‖ ^ 2 - 1| ≤ E) (hJ : crs d₁ d₂ ≠ 0) :
    ‖bC d₁ d₂‖ ≤ 3 * E ∧ |‖aC d₁ d₂‖ ^ 2 - 1| ≤ 3 * E ∧ 7 / 10 ≤ |crs d₁ d₂| := by
  unfold aC bC
  split_ifs with hp
  · obtain ⟨g1, g2, g3⟩ := abP_bounds hE h1 h2 h3 hp
    exact ⟨g1, g2, g3.trans (le_abs_self _)⟩
  · have hp' : 0 < crs d₂ d₁ := by
      rw [crs_swap]; have := lt_of_le_of_ne (not_lt.mp hp) hJ; linarith
    obtain ⟨g1, g2, g3⟩ := abP_bounds hE h2 h1 (by rwa [norm_sub_rev]) hp'
    exact ⟨g1, g2, by rw [crs_swap] at g3; exact g3.trans (neg_le_abs _)⟩

/-- `|x^n − 1| ≤ (2^n − 1)|x − 1|` for `|x − 1| ≤ 1`. -/
theorem pow_sub_one_le (n : ℕ) {x : ℂ} (hx : ‖x - 1‖ ≤ 1) : ‖x ^ n - 1‖ ≤ (2 ^ n - 1) * ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ‖x‖ ≤ 2 := by
      calc ‖x‖ = ‖(x - 1) + 1‖ := by ring_nf
        _ ≤ ‖x - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have h0 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc ‖x ^ (n + 1) - 1‖ = ‖x * (x ^ n - 1) + (x - 1)‖ := by ring_nf
      _ ≤ ‖x‖ * ‖x ^ n - 1‖ + ‖x - 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * ((2 ^ n - 1) * ‖x - 1‖) + ‖x - 1‖ := by gcongr
      _ = (2 ^ (n + 1) - 1) * ‖x - 1‖ := by ring

/-- If `a d + b d̄` is a sixth root of unity then `a⁶d⁶ = 1 + O(b)`. -/
theorem a_pow_edge {a b d : ℂ} (h : (a * d + b * conj d) ^ 6 = 1) (hb : ‖b‖ * ‖d‖ ≤ 1) :
    ‖a ^ 6 * d ^ 6 - 1‖ ≤ 63 * (‖b‖ * ‖d‖) := by
  set z := a * d + b * conj d with hz
  have hz0 : z ≠ 0 := by rintro h0; rw [h0] at h; norm_num at h
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 6 = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have e : a ^ 6 * d ^ 6 = (a * d / z) ^ 6 := by rw [div_pow, h, div_one, mul_pow]
  have e2 : a * d / z - 1 = -(b * conj d) / z := by field_simp; rw [hz]; ring
  have e3 : ‖a * d / z - 1‖ = ‖b‖ * ‖d‖ := by
    rw [e2, norm_div, hz1, div_one, norm_neg, norm_mul, RCLike.norm_conj]
  rw [e]
  have := pow_sub_one_le 6 (x := a * d / z) (by rw [e3]; exact hb)
  rw [e3] at this
  norm_num at this ⊢
  exact this

/-! ## Sixth roots of unity -/

theorem sixth_eq_one {u : ℂ} (h : u ^ 6 = 1) (hu : ‖u - 1‖ < 1) : u = 1 := by
  have hn : ‖u‖ = 1 := by
    have : ‖u‖ ^ 6 = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hn2 : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hn]; norm_num
  have hre : 1 / 2 < u.re := by
    have h1 : ‖u - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - 1)]
    rw [← normSq_eq_norm_sq, normSq_apply] at h1
    simp only [sub_re, one_re, sub_im, one_im] at h1
    nlinarith
  have hf : (u - 1) * ((u + 1) * ((u ^ 2 + u + 1) * (u ^ 2 - u + 1))) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h0 | h0
  · exact sub_eq_zero.mp h0
  exfalso
  rcases mul_eq_zero.mp h0 with h0 | h0
  · have := congrArg Complex.re h0; simp at this; linarith
  rcases mul_eq_zero.mp h0 with h0 | h0
  · have := congrArg Complex.re h0; simp [pow_two] at this; nlinarith
  · have := congrArg Complex.re h0; simp [pow_two] at this; nlinarith

theorem sixth_eq {u v : ℂ} (hu : u ^ 6 = 1) (hv : v ^ 6 = 1) (h : ‖u - v‖ < 1) : u = v := by
  have hv0 : v ≠ 0 := by rintro h0; rw [h0] at hv; norm_num at hv
  have hv1 : ‖v‖ = 1 := by
    have : ‖v‖ ^ 6 = 1 := by rw [← norm_pow, hv, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have : u / v = 1 := by
    refine sixth_eq_one (by rw [div_pow, hu, hv, div_one]) ?_
    have e : u / v - 1 = (u - v) / v := by field_simp
    rwa [e, norm_div, hv1, div_one]
  exact (div_eq_one_iff_eq hv0).mp this

/-- A branch of the sixth root near `1`. -/
theorem exists_root {w : ℂ} (hw : ‖w ^ 6 - 1‖ ≤ 1 / 2) : ∃ ζ : ℂ, ζ ^ 6 = 1 ∧ ‖ζ * w - 1‖ ≤ ‖w ^ 6 - 1‖ := by
  have hw0 : w ≠ 0 := by rintro h0; rw [h0] at hw; norm_num at hw
  set x := w ^ 6 - 1 with hx
  have hx1 : 1 + x ≠ 0 := by rw [hx]; simpa using hw0
  set y := Complex.log (1 + x) / 6 with hy
  have hy1 : ‖Complex.log (1 + x)‖ ≤ 3 / 2 * ‖x‖ := by
    refine (Complex.norm_log_one_add_half_le_self hw).trans (le_of_eq (by ring))
  have hy2 : ‖y‖ ≤ ‖x‖ / 4 := by rw [hy, norm_div]; norm_num; linarith
  have hv : Complex.exp y ^ 6 = w ^ 6 := by
    rw [← Complex.exp_nat_mul, hy]
    have : ((6 : ℕ) : ℂ) * (Complex.log (1 + x) / 6) = Complex.log (1 + x) := by push_cast; ring
    rw [this, Complex.exp_log hx1, hx]; ring
  refine ⟨Complex.exp y / w, by rw [div_pow, hv, div_self (pow_ne_zero _ hw0)], ?_⟩
  rw [div_mul_cancel₀ _ hw0]
  have := Complex.norm_exp_sub_one_le (x := y) (by linarith)
  linarith [norm_nonneg x]

/-! ## The fields as functions of `a, b`, and the finite form of the weak curl equation -/

/-- The strain field `H⁰(a, b)`; invariant under `(a, b) ↦ (ζa, ζb)`, `ζ⁶ = 1`. -/
def H0 (a b : ℂ) (i j : Fin 2) : ℂ :=
  let G0 := a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ)
  let G1 := a ^ 5 * b
  let G2 := a ^ 7 * conj b
  (![![6 * (G0 + (G1 - G2) / 2), -6 * I * (G0 + (G1 + G2) / 2)],
    ![6 * I * (G0 - (G1 + G2) / 2), 6 * (G0 - (G1 - G2) / 2)]] : Fin 2 → Fin 2 → ℂ) i j

theorem H0_00 (a b : ℂ) : H0 a b 0 0 =
    6 * (a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ) + (a ^ 5 * b - a ^ 7 * conj b) / 2) := rfl
theorem H0_01 (a b : ℂ) : H0 a b 0 1 =
    -6 * I * (a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ) + (a ^ 5 * b + a ^ 7 * conj b) / 2) := rfl
theorem H0_10 (a b : ℂ) : H0 a b 1 0 =
    6 * I * (a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ) - (a ^ 5 * b + a ^ 7 * conj b) / 2) := rfl
theorem H0_11 (a b : ℂ) : H0 a b 1 1 =
    6 * (a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ) - (a ^ 5 * b - a ^ 7 * conj b) / 2) := rfl

theorem H0_rot {ζ : ℂ} (hζ : ζ ^ 6 = 1) (a b : ℂ) (i j : Fin 2) : H0 (ζ * a) (ζ * b) i j = H0 a b i j := by
  have hn : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ 6 = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hc : ζ * conj ζ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
  have e0 : ‖ζ * a‖ = ‖a‖ := by rw [norm_mul, hn, one_mul]
  have e1 : (ζ * a) ^ 6 = a ^ 6 := by rw [mul_pow, hζ, one_mul]
  have e2 : (ζ * a) ^ 5 * (ζ * b) = a ^ 5 * b := by linear_combination (a ^ 5 * b) * hζ
  have e3 : (ζ * a) ^ 7 * conj (ζ * b) = a ^ 7 * conj b := by
    rw [map_mul]
    linear_combination (a ^ 7 * conj b * ζ ^ 6) * hc + (a ^ 7 * conj b) * hζ
  unfold H0
  rw [e0, e1, e2, e3]

/-- Bound by `|b|` and `||a|² − 1|`. -/
theorem H0_norm {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ B) (ha2 : |‖a‖ ^ 2 - 1| ≤ B) (i j : Fin 2) :
    ‖H0 a b i j‖ ≤ 1000 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have g0 : ‖a ^ 6 * (((‖a‖ ^ 2 - 1) / 2 : ℝ) : ℂ)‖ ≤ 32 * B := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    calc ‖a‖ ^ 6 * (|‖a‖ ^ 2 - 1| / 2) ≤ 2 ^ 6 * (B / 2) := by gcongr
      _ = 32 * B := by ring
  have g1 : ‖a ^ 5 * b‖ ≤ 32 * B := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ ^ 5 * ‖b‖ ≤ 2 ^ 5 * B := by gcongr
      _ = 32 * B := by ring
  have g2 : ‖a ^ 7 * conj b‖ ≤ 128 * B := by
    rw [norm_mul, norm_pow, RCLike.norm_conj]
    calc ‖a‖ ^ 7 * ‖b‖ ≤ 2 ^ 7 * B := by gcongr
      _ = 128 * B := by ring
  have hh : ∀ G0 G1 G2 : ℂ, ‖G0‖ ≤ 32 * B → ‖G1‖ ≤ 32 * B → ‖G2‖ ≤ 128 * B →
      ‖G0 + (G1 - G2) / 2‖ ≤ 112 * B ∧ ‖G0 + (G1 + G2) / 2‖ ≤ 112 * B ∧
      ‖G0 - (G1 + G2) / 2‖ ≤ 112 * B ∧ ‖G0 - (G1 - G2) / 2‖ ≤ 112 * B := by
    intro G0 G1 G2 h0 h1 h2
    have k1 : ‖(G1 - G2) / 2‖ ≤ 80 * B := by
      rw [norm_div]; norm_num; linarith [norm_sub_le G1 G2]
    have k2 : ‖(G1 + G2) / 2‖ ≤ 80 * B := by
      rw [norm_div]; norm_num; linarith [norm_add_le G1 G2]
    exact ⟨by linarith [norm_add_le G0 ((G1 - G2) / 2)], by linarith [norm_add_le G0 ((G1 + G2) / 2)],
      by linarith [norm_sub_le G0 ((G1 + G2) / 2)], by linarith [norm_sub_le G0 ((G1 - G2) / 2)]⟩
  obtain ⟨k1, k2, k3, k4⟩ := hh _ _ _ g0 g1 g2
  have key : ∀ (c x : ℂ), ‖c‖ = 6 → ‖x‖ ≤ 112 * B → ‖c * x‖ ≤ 1000 * B := by
    intro c x hc h
    rw [norm_mul, hc]; linarith
  fin_cases i <;> fin_cases j
  · exact (H0_00 a b).symm ▸ key 6 _ (by norm_num) k1
  · exact (H0_01 a b).symm ▸ key (-6 * I) _ (by simp) k2
  · exact (H0_10 a b).symm ▸ key (6 * I) _ (by simp) k3
  · exact (H0_11 a b).symm ▸ key 6 _ (by norm_num) k4

/-- The linear part of `H⁰` at `a = 1 + g`, `b = q`. -/
def hL (g q : ℂ) (i j : Fin 2) : ℂ :=
  (![![(g.re : ℂ) + (q - conj q) / 2, -I * ((g.re : ℂ) + (q + conj q) / 2)],
    ![I * ((g.re : ℂ) - (q + conj q) / 2), (g.re : ℂ) - (q - conj q) / 2]] : Fin 2 → Fin 2 → ℂ) i j

theorem H0_taylor {g q : ℂ} (hg : ‖g‖ ≤ 1) (i j : Fin 2) :
    ‖H0 (1 + g) q i j - 6 * hL g q i j‖ ≤ 1200 * (‖g‖ ^ 2 + ‖q‖ ^ 2) := by
  have hg0 := norm_nonneg g
  have hq0 := norm_nonneg q
  have e1 : ∀ n : ℕ, ‖(1 + g) ^ n - 1‖ ≤ (2 ^ n - 1) * ‖g‖ := fun n => by
    have := pow_sub_one_le n (x := 1 + g) (by simpa using hg)
    simpa using this
  have hsq : ‖g‖ * ‖q‖ ≤ (‖g‖ ^ 2 + ‖q‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖g‖ - ‖q‖)]
  set P := ‖g‖ ^ 2 + ‖q‖ ^ 2 with hP
  have hgP : ‖g‖ ^ 2 ≤ P := by rw [hP]; nlinarith
  -- the three pieces
  have hre : (‖1 + g‖ ^ 2 - 1) / 2 = g.re + ‖g‖ ^ 2 / 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, one_re, add_im, one_im]; ring
  have p0 : ‖(1 + g) ^ 6 * (((‖1 + g‖ ^ 2 - 1) / 2 : ℝ) : ℂ) - (g.re : ℂ)‖ ≤ 95 * P := by
    have e : (1 + g) ^ 6 * (((‖1 + g‖ ^ 2 - 1) / 2 : ℝ) : ℂ) - (g.re : ℂ) =
        ((1 + g) ^ 6 - 1) * ((g.re + ‖g‖ ^ 2 / 2 : ℝ) : ℂ) + ((‖g‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [hre]; push_cast; ring
    have k : |g.re + ‖g‖ ^ 2 / 2| ≤ 3 / 2 * ‖g‖ := by
      have := abs_le.mp (Complex.abs_re_le_norm g)
      rw [abs_le]; constructor <;> nlinarith
    rw [e]
    calc _ ≤ ‖(1 + g) ^ 6 - 1‖ * ‖((g.re + ‖g‖ ^ 2 / 2 : ℝ) : ℂ)‖ + ‖((‖g‖ ^ 2 / 2 : ℝ) : ℂ)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ((2 ^ 6 - 1) * ‖g‖) * (3 / 2 * ‖g‖) + ‖g‖ ^ 2 / 2 := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ ‖g‖ ^ 2 / 2)]
          gcongr
          exact e1 6
      _ = 95 * ‖g‖ ^ 2 := by ring
      _ ≤ 95 * P := by linarith
  have p1 : ‖(1 + g) ^ 5 * q - q‖ ≤ 16 * P := by
    have e : (1 + g) ^ 5 * q - q = ((1 + g) ^ 5 - 1) * q := by ring
    rw [e, norm_mul]
    calc _ ≤ ((2 ^ 5 - 1) * ‖g‖) * ‖q‖ := by gcongr; exact e1 5
      _ ≤ 16 * P := by nlinarith
  have p2 : ‖(1 + g) ^ 7 * conj q - conj q‖ ≤ 64 * P := by
    have e : (1 + g) ^ 7 * conj q - conj q = ((1 + g) ^ 7 - 1) * conj q := by ring
    rw [e, norm_mul, RCLike.norm_conj]
    calc _ ≤ ((2 ^ 7 - 1) * ‖g‖) * ‖q‖ := by gcongr; exact e1 7
      _ ≤ 64 * P := by nlinarith
  have hh : ∀ G0 G1 G2 : ℂ, ‖G0‖ ≤ 95 * P → ‖G1‖ ≤ 16 * P → ‖G2‖ ≤ 64 * P →
      ‖G0 + (G1 - G2) / 2‖ ≤ 135 * P ∧ ‖G0 + (G1 + G2) / 2‖ ≤ 135 * P ∧
      ‖G0 - (G1 + G2) / 2‖ ≤ 135 * P ∧ ‖G0 - (G1 - G2) / 2‖ ≤ 135 * P := by
    intro G0 G1 G2 h0 h1 h2
    have k1 : ‖(G1 - G2) / 2‖ ≤ 40 * P := by
      rw [norm_div]; norm_num; linarith [norm_sub_le G1 G2]
    have k2 : ‖(G1 + G2) / 2‖ ≤ 40 * P := by
      rw [norm_div]; norm_num; linarith [norm_add_le G1 G2]
    exact ⟨by linarith [norm_add_le G0 ((G1 - G2) / 2)], by linarith [norm_add_le G0 ((G1 + G2) / 2)],
      by linarith [norm_sub_le G0 ((G1 + G2) / 2)], by linarith [norm_sub_le G0 ((G1 - G2) / 2)]⟩
  obtain ⟨k1, k2, k3, k4⟩ := hh _ _ _ p0 p1 p2
  have hPP : 0 ≤ P := by positivity
  have key : ∀ (c x y : ℂ), ‖c‖ = 6 → ‖x - y‖ ≤ 135 * P → ‖c * x - c * y‖ ≤ 1200 * P := by
    intro c x y hc h
    rw [← mul_sub, norm_mul, hc]; linarith
  set A0 := (1 + g) ^ 6 * (((‖1 + g‖ ^ 2 - 1) / 2 : ℝ) : ℂ) with hA0
  set A1 := (1 + g) ^ 5 * q with hA1
  set A2 := (1 + g) ^ 7 * conj q with hA2
  fin_cases i <;> fin_cases j
  · have := key 6 (A0 + (A1 - A2) / 2) ((g.re : ℂ) + (q - conj q) / 2) (by norm_num)
      (le_trans (le_of_eq (by ring_nf)) k1)
    exact this
  · have := key (-6 * I) (A0 + (A1 + A2) / 2) ((g.re : ℂ) + (q + conj q) / 2) (by simp)
      (le_trans (le_of_eq (by ring_nf)) k2)
    refine le_trans (le_of_eq ?_) this
    congr 1; simp only [H0, hL, ← hA0, ← hA1, ← hA2]; simp; ring
  · have := key (6 * I) (A0 - (A1 + A2) / 2) ((g.re : ℂ) - (q + conj q) / 2) (by simp)
      (le_trans (le_of_eq (by ring_nf)) k3)
    refine le_trans (le_of_eq ?_) this
    congr 1; simp only [H0, hL, ← hA0, ← hA1, ← hA2]; simp; ring
  · have := key 6 (A0 - (A1 - A2) / 2) ((g.re : ℂ) - (q - conj q) / 2) (by norm_num)
      (le_trans (le_of_eq (by ring_nf)) k4)
    exact this

theorem pow_six_taylor {g : ℂ} (hg : ‖g‖ ≤ 1) : ‖(1 + g) ^ 6 - 1 - 6 * g‖ ≤ 57 * ‖g‖ ^ 2 := by
  have e : (1 + g) ^ 6 - 1 - 6 * g = g ^ 2 * (15 + g * (20 + g * (15 + g * (6 + g)))) := by ring
  rw [e, norm_mul, norm_pow, mul_comm]
  gcongr
  have k : ∀ (c : ℝ) (x : ℂ) (M : ℝ), 0 ≤ c → ‖x‖ ≤ M → ‖(c : ℂ) + g * x‖ ≤ c + M := by
    intro c x M hc hx
    calc _ ≤ ‖(c : ℂ)‖ + ‖g * x‖ := norm_add_le _ _
      _ ≤ c + 1 * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]; gcongr
      _ = c + M := by ring
  have k1 := k 6 1 1 (by norm_num) (by simp)
  have k2 := k 15 _ _ (by norm_num) k1
  have k3 := k 20 _ _ (by norm_num) k2
  have k4 := k 15 _ _ (by norm_num) k3
  norm_num at k4
  simpa using k4

/-- The exact linear identity behind the weak curl equation. -/
theorem linear_identity {ι : Type*} (S : Finset ι) (D : Fin 2 → ι → ℝ) (g q : ι → ℂ)
    (h : ∑ t ∈ S, ((D 0 t : ℂ) * (I * (g t - q t)) - (D 1 t : ℂ) * (g t + q t)) = 0) (i : Fin 2) :
    ∑ t ∈ S, ((D i t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) i j) = 0 := by
  have hc : ∑ t ∈ S, ((D 0 t : ℂ) * (-I * (conj (g t) - conj (q t))) - (D 1 t : ℂ) * (conj (g t) + conj (q t)))
      = 0 := by
    have := congrArg conj h
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_sub, map_add, map_mul, conj_ofReal, conj_I]
  have hr : ∀ z : ℂ, (z.re : ℂ) = (z + conj z) / 2 := fun z => by
    rw [Complex.add_conj]; push_cast; ring
  fin_cases i
  · have key : ∑ t ∈ S, ((D 0 t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) 0 j) =
        (-I / 2) * (∑ t ∈ S, ((D 0 t : ℂ) * (I * (g t - q t)) - (D 1 t : ℂ) * (g t + q t))) -
        (I / 2) * ∑ t ∈ S, ((D 0 t : ℂ) * (-I * (conj (g t) - conj (q t))) -
          (D 1 t : ℂ) * (conj (g t) + conj (q t))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.sum_univ_two]
      simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one, hr]
      linear_combination ((D 0 t : ℂ) * (g t - q t - conj (g t) + conj (q t)) / 2) * I_sq
    change ∑ t ∈ S, ((D 0 t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) 0 j) = 0
    rw [key, h, hc]; ring
  · have key : ∑ t ∈ S, ((D 1 t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) 1 j) =
        (-1 / 2) * (∑ t ∈ S, ((D 0 t : ℂ) * (I * (g t - q t)) - (D 1 t : ℂ) * (g t + q t))) +
        (1 / 2) * ∑ t ∈ S, ((D 0 t : ℂ) * (-I * (conj (g t) - conj (q t))) -
          (D 1 t : ℂ) * (conj (g t) + conj (q t))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.sum_univ_two]
      simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one, hr]
      ring
    change ∑ t ∈ S, ((D 1 t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) 1 j) = 0
    rw [key, h, hc]; ring

/-- **The finite form of the weak curl equation.** `D i t = ∫_{K_t} ∂_i φ`, `m t` the area; the weak curl equation
`Σ_t (D₀ A_t(i) − D₁ A_t(1)) = 0` gives `Σ_t (D_i a_t⁶ − Σ_j D_j H⁰_ij) = O(ℓ Σ m_t (|a_t − r|² + |b_t|²))`. -/
theorem discrete_defect {ι : Type*} (S : Finset ι) (D : Fin 2 → ι → ℝ) (m : ι → ℝ) (a b : ι → ℂ) {r : ℂ}
    (hr : ‖r‖ = 1) {l : ℝ} (hD : ∀ i, ∀ t ∈ S, |D i t| ≤ l * m t) (ha : ∀ t ∈ S, ‖a t - r‖ ≤ 1)
    (h0 : ∀ i, ∑ t ∈ S, D i t = 0)
    (h : ∑ t ∈ S, ((D 0 t : ℂ) * (I * (a t - b t)) - (D 1 t : ℂ) * (a t + b t)) = 0) (i : Fin 2) :
    ‖∑ t ∈ S, ((D i t : ℂ) * a t ^ 6 - ∑ j, (D j t : ℂ) * H0 (a t) (b t) i j)‖ ≤
      2500 * l * ∑ t ∈ S, m t * (‖a t - r‖ ^ 2 + ‖b t‖ ^ 2) := by
  have hr0 : r ≠ 0 := by rintro h0; rw [h0] at hr; norm_num at hr
  have hrc : r * conj r = 1 := by rw [mul_conj, normSq_eq_norm_sq, hr]; norm_num
  set g : ι → ℂ := fun t => a t / r - 1 with hg
  set q : ι → ℂ := fun t => b t / r with hq
  have ea : ∀ t, a t = r * (1 + g t) := fun t => by simp only [hg]; field_simp; ring
  have eb : ∀ t, b t = r * q t := fun t => by simp only [hq]; field_simp
  have ng : ∀ t, ‖g t‖ = ‖a t - r‖ := fun t => by
    have : a t - r = r * g t := by rw [ea t]; ring
    rw [this, norm_mul, hr, one_mul]
  have nq : ∀ t, ‖q t‖ = ‖b t‖ := fun t => by rw [eb t, norm_mul, hr, one_mul]
  have h0' : ∀ i, ∑ t ∈ S, (D i t : ℂ) = 0 := fun i => by exact_mod_cast h0 i
  -- the linear equation for `g, q`
  have hl : ∑ t ∈ S, ((D 0 t : ℂ) * (I * (g t - q t)) - (D 1 t : ℂ) * (g t + q t)) = 0 := by
    have e : ∑ t ∈ S, ((D 0 t : ℂ) * (I * (a t - b t)) - (D 1 t : ℂ) * (a t + b t)) =
        r * (∑ t ∈ S, ((D 0 t : ℂ) * (I * (g t - q t)) - (D 1 t : ℂ) * (g t + q t))) +
          r * I * ∑ t ∈ S, (D 0 t : ℂ) - r * ∑ t ∈ S, (D 1 t : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ea t, eb t]; ring
    rw [e, h0', h0', mul_zero, mul_zero, add_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr0
  have hli := linear_identity S D g q hl i
  -- scaling of `H⁰`
  have hH : ∀ t j, H0 (a t) (b t) i j = r ^ 6 * H0 (1 + g t) (q t) i j := by
    intro t j
    have e0 : ‖a t‖ = ‖1 + g t‖ := by rw [ea t, norm_mul, hr, one_mul]
    have e1 : a t ^ 6 = r ^ 6 * (1 + g t) ^ 6 := by rw [ea t]; ring
    have e2 : a t ^ 5 * b t = r ^ 6 * ((1 + g t) ^ 5 * q t) := by rw [ea t, eb t]; ring
    have e3 : a t ^ 7 * conj (b t) = r ^ 6 * ((1 + g t) ^ 7 * conj (q t)) := by
      rw [ea t, eb t, map_mul]
      linear_combination (r ^ 6 * (1 + g t) ^ 7 * conj (q t)) * hrc
    unfold H0
    rw [e0, e1, e2, e3]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  -- subtract the zero
  have e : ∑ t ∈ S, ((D i t : ℂ) * a t ^ 6 - ∑ j, (D j t : ℂ) * H0 (a t) (b t) i j) =
      r ^ 6 * ∑ t ∈ S, ((D i t : ℂ) * ((1 + g t) ^ 6 - 1 - 6 * g t) -
        ∑ j, (D j t : ℂ) * (H0 (1 + g t) (q t) i j - 6 * hL (g t) (q t) i j)) := by
    have e' : ∑ t ∈ S, ((D i t : ℂ) * ((1 + g t) ^ 6 - 1 - 6 * g t) -
        ∑ j, (D j t : ℂ) * (H0 (1 + g t) (q t) i j - 6 * hL (g t) (q t) i j)) =
        ∑ t ∈ S, ((D i t : ℂ) * (1 + g t) ^ 6 - ∑ j, (D j t : ℂ) * H0 (1 + g t) (q t) i j)
          - ∑ t ∈ S, (D i t : ℂ)
          - 6 * ∑ t ∈ S, ((D i t : ℂ) * g t - ∑ j, (D j t : ℂ) * hL (g t) (q t) i j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Fin.sum_univ_two]; ring
    rw [e', hli, h0', mul_zero, sub_zero, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.sum_univ_two, hH]
    rw [ea t]; ring
  rw [e, norm_mul, norm_pow, hr, one_pow, one_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  have hgt : ‖g t‖ ≤ 1 := by rw [ng]; exact ha t ht
  have k1 := pow_six_taylor hgt
  have k2 := fun j => H0_taylor (q := q t) hgt i j
  have hlm : 0 ≤ l * m t := (abs_nonneg _).trans (hD 0 t ht)
  have nD : ∀ i, ‖(D i t : ℂ)‖ ≤ l * m t := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hD i t ht
  rw [← ng, ← nq]
  set P := ‖g t‖ ^ 2 + ‖q t‖ ^ 2 with hP
  have hP1 : ‖g t‖ ^ 2 ≤ P := by rw [hP]; nlinarith [sq_nonneg ‖q t‖]
  have hP0 : 0 ≤ P := by positivity
  rw [Fin.sum_univ_two]
  calc _ ≤ ‖(D i t : ℂ) * ((1 + g t) ^ 6 - 1 - 6 * g t)‖ +
        (‖(D 0 t : ℂ) * (H0 (1 + g t) (q t) i 0 - 6 * hL (g t) (q t) i 0)‖ +
          ‖(D 1 t : ℂ) * (H0 (1 + g t) (q t) i 1 - 6 * hL (g t) (q t) i 1)‖) :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (l * m t) * (57 * P) + ((l * m t) * (1200 * P) + (l * m t) * (1200 * P)) := by
        simp only [norm_mul]
        gcongr
        · exact nD i
        · exact k1.trans (by linarith)
        · exact nD 0
        · exact k2 0
        · exact nD 1
        · exact k2 1
    _ ≤ 2500 * l * (m t * P) := by nlinarith [mul_nonneg hlm hP0]

end Paper3.SqrtLimit.O
