/-
Node C, planar part 4: one ray of the disc `|u| < rOut` (pure one-variable analysis).

Along the ray of angle `φ`, with `B = β e^{2iφ}` and the slope `s(r) = polarSlope r φ`, the
radial and angular components of the cell field are `F_r = −c/r + a`, `F_θ = b + χ' η`
(`a = πr + Re s`, `b = −Im s`, `c = 1 − χ k`), those of `∇H` are `−1/r + a`, `b`, and
`r Q(field) = q c²/r + reg1`, `r |∇H|² = 1/r + reg2` with bounded `reg1`, `reg2`.

* `ray_decomp`: the excised ray difference
  `∫_{η/√q}^{rOut} (q c²/r + reg1) − ∫_η^{rOut} (1/r + reg2) = (1/q − 1)(log rIn − log η) + d0 + e`,
  `|e| ≤ M η`;
* `d0_linear`: `|d0 − Re(B Φ(s))| ≤ C |B|²` with `Φ(s)` independent of the strain.
-/
import SqrtUpper.C.Field

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set

/-! ### Definitions -/

def qB (α : ℝ) (B : ℂ) : ℝ := 1 + α + B.re
def qpB (α : ℝ) (B : ℂ) : ℝ := 1 + α - B.re
def etaB (α : ℝ) (B : ℂ) : ℝ := -Complex.arg (2 + α + B)
def kB (α : ℝ) (B : ℂ) : ℝ := 1 - 1 / qB α B
def ccB (α : ℝ) (B : ℂ) (r : ℝ) : ℝ := 1 - cut r * kB α B
def aS (s : ℝ → ℂ) (r : ℝ) : ℝ := π * r + (s r).re
def bS (s : ℝ → ℂ) (r : ℝ) : ℝ := -(s r).im
def FtB (α : ℝ) (B : ℂ) (s : ℝ → ℂ) (r : ℝ) : ℝ := bS s r + cut' r * etaB α B

def reg1 (α : ℝ) (B : ℂ) (s : ℝ → ℂ) (r : ℝ) : ℝ :=
  qB α B * (-2 * ccB α B r * aS s r + r * aS s r ^ 2) +
    2 * (-B.im) * (-ccB α B r + r * aS s r) * FtB α B s r + qpB α B * r * FtB α B s r ^ 2

def reg2 (s : ℝ → ℂ) (r : ℝ) : ℝ := -2 * aS s r + r * aS s r ^ 2 + r * bS s r ^ 2

/-- The finite part of the ray difference. -/
def d0 (α : ℝ) (B : ℂ) (s : ℝ → ℂ) : ℝ :=
  Real.log (qB α B) / (2 * qB α B) + (∫ r in rIn..rOut, (qB α B * ccB α B r ^ 2 - 1) / r) +
    ∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r)

def Xray (s : ℝ → ℂ) (r : ℝ) : ℝ := -2 * aS s r * (1 - cut r) + r * (aS s r ^ 2 - bS s r ^ 2)
def Yray (s : ℝ → ℂ) (r : ℝ) : ℝ := 2 * (r * aS s r - 1) * bS s r + r * bS s r * cut' r

def PhiR (s : ℝ → ℂ) : ℝ :=
  1 / 2 + (∫ r in rIn..rOut, (1 - 2 * cut r) / r) + ∫ r in (0 : ℝ)..rOut, Xray s r
def PhiI (s : ℝ → ℂ) : ℝ := ∫ r in (0 : ℝ)..rOut, Yray s r

/-- The coefficient of the term linear in `B` (independent of the strain). -/
def Phi (s : ℝ → ℂ) : ℂ := ⟨PhiR s, PhiI s⟩

theorem re_mul_Phi (B : ℂ) (s : ℝ → ℂ) : (B * Phi s).re = B.re * PhiR s - B.im * PhiI s := by
  simp [Phi, Complex.mul_re]

/-! ### Elementary bounds -/

variable {α : ℝ} {B : ℂ}

theorem abs_mul_le' {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) : |u * v| ≤ U * V := by
  rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem Adm.re_abs (_h : Adm α B) : |B.re| ≤ ‖B‖ := Complex.abs_re_le_norm B

theorem Adm.im_abs (_h : Adm α B) : |B.im| ≤ ‖B‖ := Complex.abs_im_le_norm B

theorem Adm.qB_ge (h : Adm α B) : 9 / 10 ≤ qB α B := by
  have := abs_le.mp h.re_abs; have := h.small; have := h.nonneg
  unfold qB; linarith

theorem Adm.qB_pos (h : Adm α B) : 0 < qB α B := by linarith [h.qB_ge]

theorem Adm.qB_le (h : Adm α B) : qB α B ≤ 6 / 5 := by
  have := abs_le.mp h.re_abs; have := h.small; have := h.alpha_small
  unfold qB; linarith

theorem Adm.qpB_pos (h : Adm α B) : 0 < qpB α B := by
  have := abs_le.mp h.re_abs; have := h.small; have := h.nonneg
  unfold qpB; linarith

theorem Adm.qpB_le (h : Adm α B) : qpB α B ≤ 6 / 5 := by
  have := abs_le.mp h.re_abs; have := h.small; have := h.alpha_small
  unfold qpB; linarith

theorem Adm.kB_eq (h : Adm α B) : kB α B = (α + B.re) / qB α B := by
  have := h.qB_pos
  unfold kB; field_simp; unfold qB; ring

theorem Adm.sigma_abs (h : Adm α B) : |α + B.re| ≤ 21 / 20 * ‖B‖ := by
  have := abs_le.mp h.re_abs; have := h.alpha_le; have := h.nonneg; have := h.small
  have : ‖B‖ ^ 2 ≤ ‖B‖ / 10 := by nlinarith [norm_nonneg B]
  rw [abs_le]; constructor <;> nlinarith

theorem Adm.kB_abs (h : Adm α B) : |kB α B| ≤ 3 * ‖B‖ := by
  rw [h.kB_eq, abs_div, abs_of_pos h.qB_pos, div_le_iff₀ h.qB_pos]
  have := h.sigma_abs; have := h.qB_ge
  nlinarith [norm_nonneg B]

theorem Adm.kB_le_one (h : Adm α B) : |kB α B| ≤ 1 := by
  have := h.kB_abs; have := h.small; linarith

theorem Adm.cc_bounds (h : Adm α B) (r : ℝ) : 0 ≤ ccB α B r ∧ ccB α B r ≤ 2 := by
  have hk := abs_le.mp h.kB_le_one
  have h0 := cut_nonneg r; have h1 := cut_le_one r
  unfold ccB
  constructor <;> nlinarith

/-- `η = −arg(2 + α + B)` is `−Im B/2 + O(|B|²)`. -/
theorem Adm.eta_bounds (h : Adm α B) :
    |etaB α B| ≤ ‖B‖ ∧ |etaB α B + B.im / 2| ≤ ‖B‖ ^ 2 := by
  have hα := h.nonneg
  have hb := h.small
  have hα2 := h.alpha_le
  set c : ℝ := 2 + α with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set γ : ℂ := B / (c : ℂ) with hγ
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
  have hnγ : ‖γ‖ = ‖B‖ / c := by rw [hγ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
  have hnγ' : ‖γ‖ ≤ ‖B‖ / 2 := by
    rw [hnγ]; exact div_le_div_of_nonneg_left (norm_nonneg _) two_pos (by linarith)
  have hγ1 : ‖γ‖ < 1 := by linarith
  have hw : (2 : ℂ) + α + B = (c : ℂ) * (1 + γ) := by
    rw [hγ, mul_add, mul_one, mul_div_cancel₀ _ hcne, hc]; push_cast; ring
  have h1γ : (1 : ℂ) + γ ≠ 0 := by
    intro h0
    have : ‖(1 : ℂ) + γ‖ = 0 := by rw [h0, norm_zero]
    have := norm_sub_norm_le (1 : ℂ) (-γ)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have harg : Complex.arg ((2 : ℂ) + α + B) = (Complex.log (1 + γ)).im := by
    rw [hw, ← Complex.log_im, Complex.log_ofReal_mul hcpos h1γ, Complex.add_im, Complex.ofReal_im,
      zero_add]
  have hlog := Complex.norm_log_one_add_sub_self_le hγ1
  have hlog' : ‖Complex.log (1 + γ) - γ‖ ≤ ‖γ‖ ^ 2 := by
    refine hlog.trans ?_
    have : (1 - ‖γ‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    nlinarith [sq_nonneg ‖γ‖]
  have him : |(Complex.log (1 + γ)).im - γ.im| ≤ ‖γ‖ ^ 2 := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hlog'
  have hγim : γ.im = B.im / c := by rw [hγ, Complex.div_ofReal_im]
  have hBim := h.im_abs
  have hsq : ‖γ‖ ^ 2 ≤ ‖B‖ ^ 2 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnγ' 2; rw [div_pow] at this; linarith
  unfold etaB
  rw [harg]
  constructor
  · rw [abs_neg]
    have h1 : |γ.im| ≤ ‖B‖ / 2 := by
      rw [hγim, abs_div, abs_of_pos hcpos]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) two_pos (by linarith)).trans
        (by linarith)
    have := abs_sub_abs_le_abs_sub (Complex.log (1 + γ)).im γ.im
    have hB2 : ‖B‖ ^ 2 / 4 ≤ ‖B‖ / 2 := by nlinarith [norm_nonneg B]
    linarith
  · have e1 : -(Complex.log (1 + γ)).im + B.im / 2 =
        -((Complex.log (1 + γ)).im - γ.im) + (B.im / 2 - B.im / c) := by rw [hγim]; ring
    have e2 : |B.im / 2 - B.im / c| ≤ ‖B‖ ^ 2 / 2 := by
      have : B.im / 2 - B.im / c = B.im * α / (2 * c) := by rw [hc]; field_simp; ring
      rw [this, abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos (by positivity : (0 : ℝ) < 2 * c),
        div_le_iff₀ (by positivity)]
      have : |B.im| * α ≤ ‖B‖ * (‖B‖ ^ 2 / 2) := mul_le_mul hBim hα2 hα (norm_nonneg _)
      have : ‖B‖ * (‖B‖ ^ 2 / 2) ≤ ‖B‖ ^ 2 / 2 * (2 * c) := by
        have : ‖B‖ ≤ 2 * c := by linarith
        nlinarith [sq_nonneg ‖B‖]
      linarith
    rw [e1]
    calc _ ≤ |-((Complex.log (1 + γ)).im - γ.im)| + |B.im / 2 - B.im / c| := abs_add_le _ _
      _ ≤ ‖B‖ ^ 2 / 4 + ‖B‖ ^ 2 / 2 := by rw [abs_neg]; linarith
      _ ≤ ‖B‖ ^ 2 := by nlinarith [sq_nonneg ‖B‖]

/-! ### The linearization: pointwise identities and bounds -/

/-- `w = χ σ / q`, so that `c = 1 − w`. -/
def wB (α : ℝ) (B : ℂ) (r : ℝ) : ℝ := cut r * (α + B.re) / qB α B

theorem Adm.qB_wB (h : Adm α B) (r : ℝ) : qB α B * wB α B r = cut r * (α + B.re) := by
  have := h.qB_pos; unfold wB; field_simp

theorem Adm.ccB_eq (h : Adm α B) (r : ℝ) : ccB α B r = 1 - wB α B r := by
  unfold ccB wB; rw [h.kB_eq]; ring

theorem Adm.wB_abs (h : Adm α B) (r : ℝ) : |wB α B r| ≤ 6 / 5 * ‖B‖ := by
  have hq := h.qB_pos; have hq9 := h.qB_ge
  have hσ := h.sigma_abs
  have hch0 := cut_nonneg r; have hch1 := cut_le_one r
  unfold wB
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq, abs_mul, abs_of_nonneg hch0]
  have : cut r * |α + B.re| ≤ 1 * (21 / 20 * ‖B‖) := mul_le_mul hch1 hσ (abs_nonneg _) zero_le_one
  nlinarith [norm_nonneg B]

/-- Exact form of `reg1 − reg2 − Re(B (X + iY))`. -/
theorem reg_diff_eq (h : Adm α B) (s : ℝ → ℂ) (r : ℝ) :
    reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r) =
      α * (-2 * aS s r * (1 - cut r) + r * aS s r ^ 2 + r * FtB α B s r ^ 2) +
      2 * (-B.im) * (wB α B r * FtB α B s r + (r * aS s r - 1) * cut' r * etaB α B) -
      B.re * r * (2 * bS s r * cut' r * etaB α B + cut' r ^ 2 * etaB α B ^ 2) +
      r * (2 * bS s r * cut' r * (etaB α B + B.im / 2) + cut' r ^ 2 * etaB α B ^ 2) := by
  have hw := h.qB_wB r
  simp only [reg1, reg2, Xray, Yray, FtB, h.ccB_eq, qpB]
  unfold qB at hw ⊢
  linear_combination (2 * aS s r) * hw

/-- Pointwise bound of the nonlinear remainder. -/
theorem reg_diff_bound (h : Adm α B) (s : ℝ → ℂ) {K r : ℝ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |aS s r| ≤ K) (hb : |bS s r| ≤ K) (hc : |cut' r| ≤ K) :
    |reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r)| ≤ 40 * K ^ 2 * ‖B‖ ^ 2 := by
  rw [reg_diff_eq h]
  obtain ⟨hη, hη1⟩ := h.eta_bounds
  have hx := h.re_abs
  have hy := h.im_abs
  have hw := h.wB_abs r
  have hα0 := h.nonneg
  have hα := h.alpha_le
  have ht1 : ‖B‖ ≤ 1 / 10 := h.small
  set t := ‖B‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hch0 := cut_nonneg r
  have hch1 := cut_le_one r
  have hr : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hK0 : 0 ≤ K := by linarith
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hF : |FtB α B s r| ≤ 2 * K := by
    unfold FtB
    have := abs_mul_le' hc hη
    calc _ ≤ |bS s r| + |cut' r * etaB α B| := abs_add_le _ _
      _ ≤ K + K * t := add_le_add hb this
      _ ≤ 2 * K := by nlinarith
  have hsq : ∀ {u U : ℝ}, |u| ≤ U → |u ^ 2| ≤ U ^ 2 := fun hu => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  -- term 1
  have T1 : |α * (-2 * aS s r * (1 - cut r) + r * aS s r ^ 2 + r * FtB α B s r ^ 2)| ≤
      4 * K ^ 2 * t ^ 2 := by
    have h1 : |-2 * aS s r * (1 - cut r)| ≤ 2 * K * 1 := by
      refine abs_mul_le' (abs_mul_le' (by norm_num) ha) ?_
      rw [abs_le]; constructor <;> linarith
    have h2 : |r * aS s r ^ 2| ≤ 1 * K ^ 2 := abs_mul_le' hr (hsq ha)
    have h3 : |r * FtB α B s r ^ 2| ≤ 1 * (2 * K) ^ 2 := abs_mul_le' hr (hsq hF)
    have h4 : |-2 * aS s r * (1 - cut r) + r * aS s r ^ 2 + r * FtB α B s r ^ 2| ≤
        2 * K * 1 + 1 * K ^ 2 + 1 * (2 * K) ^ 2 :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    refine (abs_mul_le' (show |α| ≤ t ^ 2 / 2 by rw [abs_of_nonneg hα0]; exact hα) h4).trans ?_
    calc t ^ 2 / 2 * (2 * K * 1 + 1 * K ^ 2 + 1 * (2 * K) ^ 2) = t ^ 2 * ((2 * K + 5 * K ^ 2) / 2) := by ring
      _ ≤ t ^ 2 * (4 * K ^ 2) := by gcongr; linarith
      _ = _ := by ring
  -- term 2
  have T2 : |2 * (-B.im) * (wB α B r * FtB α B s r + (r * aS s r - 1) * cut' r * etaB α B)| ≤
      16 * K ^ 2 * t ^ 2 := by
    have g1 := abs_mul_le' hw hF
    have hra : |r * aS s r - 1| ≤ 1 * K + 1 := by
      have := abs_mul_le' hr ha
      calc _ ≤ |r * aS s r| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith
    have g2 := abs_mul_le' (abs_mul_le' hra hc) hη
    have g3 := (abs_add_le _ _).trans (add_le_add g1 g2)
    have g4 : |2 * (-B.im)| ≤ 2 * t := by rw [abs_mul, abs_neg, abs_two]; linarith
    refine (abs_mul_le' g4 g3).trans ?_
    calc 2 * t * (6 / 5 * t * (2 * K) + (1 * K + 1) * K * t) =
        t ^ 2 * (2 * (12 / 5 * K + K ^ 2 + K)) := by ring
      _ ≤ t ^ 2 * (16 * K ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      _ = _ := by ring
  -- term 3
  have T3 : |B.re * r * (2 * bS s r * cut' r * etaB α B + cut' r ^ 2 * etaB α B ^ 2)| ≤
      3 * K ^ 2 * t ^ 2 := by
    have g1 := abs_mul_le' (abs_mul_le' (abs_mul_le' (show |(2 : ℝ)| ≤ 2 by norm_num) hb) hc) hη
    have g2 : |cut' r ^ 2 * etaB α B ^ 2| ≤ K ^ 2 * t ^ 2 := abs_mul_le' (hsq hc) (hsq hη)
    have g3 := (abs_add_le _ _).trans (add_le_add g1 g2)
    refine (abs_mul_le' (abs_mul_le' hx hr) g3).trans ?_
    calc t * 1 * (2 * K * K * t + K ^ 2 * t ^ 2) = t ^ 2 * (2 * K ^ 2 + K ^ 2 * t) := by ring
      _ ≤ t ^ 2 * (3 * K ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg K)])
            (sq_nonneg t)
      _ = _ := by ring
  -- term 4
  have T4 : |r * (2 * bS s r * cut' r * (etaB α B + B.im / 2) + cut' r ^ 2 * etaB α B ^ 2)| ≤
      3 * K ^ 2 * t ^ 2 := by
    have g1 := abs_mul_le' (abs_mul_le' (abs_mul_le' (show |(2 : ℝ)| ≤ 2 by norm_num) hb) hc) hη1
    have g2 : |cut' r ^ 2 * etaB α B ^ 2| ≤ K ^ 2 * t ^ 2 := abs_mul_le' (hsq hc) (hsq hη)
    have g3 := (abs_add_le _ _).trans (add_le_add g1 g2)
    refine (abs_mul_le' hr g3).trans ?_
    linarith
  calc _ ≤ |α * (-2 * aS s r * (1 - cut r) + r * aS s r ^ 2 + r * FtB α B s r ^ 2)| +
        |2 * (-B.im) * (wB α B r * FtB α B s r + (r * aS s r - 1) * cut' r * etaB α B)| +
        |B.re * r * (2 * bS s r * cut' r * etaB α B + cut' r ^ 2 * etaB α B ^ 2)| +
        |r * (2 * bS s r * cut' r * (etaB α B + B.im / 2) + cut' r ^ 2 * etaB α B ^ 2)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _)) le_rfl)) le_rfl)
    _ ≤ _ := by nlinarith

/-- Pointwise bound of the singular-part remainder on `[rIn, rOut]`. -/
theorem sing_diff_bound (h : Adm α B) (r : ℝ) :
    |(qB α B * ccB α B r ^ 2 - 1) - B.re * (1 - 2 * cut r)| ≤ 2 * ‖B‖ ^ 2 := by
  have hw := h.qB_wB r
  have e : (qB α B * ccB α B r ^ 2 - 1) - B.re * (1 - 2 * cut r) =
      α * (1 - 2 * cut r) + cut r * (α + B.re) * wB α B r := by
    rw [h.ccB_eq]; unfold qB at hw ⊢; linear_combination (wB α B r - 2) * hw
  rw [e]
  have hα0 := h.nonneg; have hα := h.alpha_le; have hσ := h.sigma_abs
  have hwb := h.wB_abs r
  have hch0 := cut_nonneg r; have hch1 := cut_le_one r
  have g1 : |α * (1 - 2 * cut r)| ≤ ‖B‖ ^ 2 / 2 * 1 :=
    abs_mul_le' (by rw [abs_of_nonneg hα0]; exact hα) (by rw [abs_le]; constructor <;> linarith)
  have g2 : |cut r * (α + B.re) * wB α B r| ≤ 1 * (21 / 20 * ‖B‖) * (6 / 5 * ‖B‖) :=
    abs_mul_le' (abs_mul_le' (by rw [abs_of_nonneg hch0]; exact hch1) hσ) hwb
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ‖B‖ ^ 2 / 2 * 1 + 1 * (21 / 20 * ‖B‖) * (6 / 5 * ‖B‖) := add_le_add g1 g2
    _ ≤ _ := by nlinarith [sq_nonneg ‖B‖]

/-- `log q/(2q) = Re B / 2 + O(|B|²)`. -/
theorem log_term_bound (h : Adm α B) :
    |Real.log (qB α B) / (2 * qB α B) - B.re / 2| ≤ 3 * ‖B‖ ^ 2 := by
  have hq := h.qB_pos
  have hq9 := h.qB_ge
  have hσq : qB α B - 1 = α + B.re := by unfold qB; ring
  have hl1 := Real.log_le_sub_one_of_pos hq
  have hl2 := Real.one_sub_inv_le_log_of_pos hq
  have hσ := h.sigma_abs
  have hσ2 : (α + B.re) ^ 2 ≤ 6 / 5 * ‖B‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hσ 2; rw [sq_abs] at this; nlinarith [sq_nonneg ‖B‖]
  have hlog : |Real.log (qB α B) - (α + B.re)| ≤ (α + B.re) ^ 2 / qB α B := by
    rw [abs_le]; constructor
    · have : 1 - (qB α B)⁻¹ - (α + B.re) = -((α + B.re) ^ 2 / qB α B) := by
        rw [← hσq]; field_simp; ring
      linarith
    · have : 0 ≤ (α + B.re) ^ 2 / qB α B := by positivity
      linarith
  have e : Real.log (qB α B) / (2 * qB α B) - B.re / 2 =
      (Real.log (qB α B) - (α + B.re)) / (2 * qB α B) - (α + B.re) ^ 2 / (2 * qB α B) + α / 2 := by
    rw [← hσq]; field_simp; unfold qB; ring
  rw [e]
  have hα := h.alpha_le; have hα0 := h.nonneg
  have g1 : |(Real.log (qB α B) - (α + B.re)) / (2 * qB α B)| ≤ ‖B‖ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * qB α B), div_le_iff₀ (by positivity)]
    refine hlog.trans ?_
    rw [div_le_iff₀ hq]
    have hqq : (81 / 100 : ℝ) ≤ qB α B * qB α B := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hqq (sq_nonneg ‖B‖)]
  have g2 : |(α + B.re) ^ 2 / (2 * qB α B)| ≤ ‖B‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖B‖]
  have g3 : |α / 2| ≤ ‖B‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ‖B‖]
  calc _ ≤ |(Real.log (qB α B) - (α + B.re)) / (2 * qB α B)| + |(α + B.re) ^ 2 / (2 * qB α B)| +
        |α / 2| := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

end Paper3.SqrtUpper.C
