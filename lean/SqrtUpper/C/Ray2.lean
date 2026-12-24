/-
Node C, planar part 5: the ray difference — exact decomposition (`ray_decomp`) and the
linearization of its finite part (`d0_linear`).
-/
import SqrtUpper.C.Ray

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open Real MeasureTheory Filter Topology Metric Set

variable {α : ℝ} {B : ℂ}

theorem spacing_lt_two : spacing < 2 := by
  unfold spacing
  rw [Real.sqrt_lt' two_pos, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

theorem rOut_le_one : rOut ≤ 1 := by
  unfold rOut inradius; linarith [spacing_lt_two]

theorem rOut_eq : rOut = 2 * rIn := by unfold rOut rIn; ring

theorem continuousOn_aS {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (aS s) (Icc 0 rOut) :=
  (continuous_const.mul continuous_id).continuousOn.add (Complex.continuous_re.comp_continuousOn hs)

theorem continuousOn_bS {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (bS s) (Icc 0 rOut) :=
  (Complex.continuous_im.comp_continuousOn hs).neg

theorem continuousOn_reg1 (α : ℝ) (B : ℂ) {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (reg1 α B s) (Icc 0 rOut) := by
  have ha := continuousOn_aS hs
  have hb := continuousOn_bS hs
  have hc : ContinuousOn (ccB α B) (Icc 0 rOut) :=
    (continuous_const.sub (continuous_cut.mul continuous_const)).continuousOn
  have hF : ContinuousOn (FtB α B s) (Icc 0 rOut) :=
    hb.add (continuous_cut'.mul continuous_const).continuousOn
  unfold reg1
  have hr : ContinuousOn (fun r : ℝ => r) (Icc 0 rOut) := continuousOn_id
  exact ((continuousOn_const.mul ((continuousOn_const.mul hc).mul ha |>.add (hr.mul (ha.pow 2)))).add
    (((continuousOn_const.mul (hc.neg.add (hr.mul ha)))).mul hF)).add
    ((continuousOn_const.mul hr).mul (hF.pow 2))

theorem continuousOn_reg2 {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (reg2 s) (Icc 0 rOut) := by
  have ha := continuousOn_aS hs
  have hb := continuousOn_bS hs
  have hr : ContinuousOn (fun r : ℝ => r) (Icc 0 rOut) := continuousOn_id
  unfold reg2
  exact ((continuousOn_const.mul ha).add (hr.mul (ha.pow 2))).add (hr.mul (hb.pow 2))

theorem continuousOn_Xs {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (Xray s) (Icc 0 rOut) := by
  have ha := continuousOn_aS hs
  have hb := continuousOn_bS hs
  have hr : ContinuousOn (fun r : ℝ => r) (Icc 0 rOut) := continuousOn_id
  unfold Xray
  exact ((continuousOn_const.mul ha).mul (continuous_const.sub continuous_cut).continuousOn).add
    (hr.mul ((ha.pow 2).sub (hb.pow 2)))

theorem continuousOn_Ys {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) :
    ContinuousOn (Yray s) (Icc 0 rOut) := by
  have ha := continuousOn_aS hs
  have hb := continuousOn_bS hs
  have hr : ContinuousOn (fun r : ℝ => r) (Icc 0 rOut) := continuousOn_id
  unfold Yray
  exact ((continuousOn_const.mul ((hr.mul ha).sub continuousOn_const)).mul hb).add
    ((hr.mul hb).mul continuous_cut'.continuousOn)

theorem ii_of_contOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab

theorem continuousOn_inv_mul {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hg : Continuous g) :
    ContinuousOn (fun r => g r / r) (Icc a b) :=
  hg.continuousOn.div continuousOn_id fun _ hr => (ha.trans_le hr.1).ne'

/-- **Linearization of the finite part.** -/
theorem d0_linear (h : Adm α B) {s : ℝ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hs : ContinuousOn s (Icc 0 rOut)) (ha : ∀ r ∈ Icc 0 rOut, |aS s r| ≤ K)
    (hb : ∀ r ∈ Icc 0 rOut, |bS s r| ≤ K) (hc : ∀ r, |cut' r| ≤ K) :
    |d0 α B s - (B * Phi s).re| ≤ (5 + 40 * K ^ 2) * ‖B‖ ^ 2 := by
  have hrIn := rIn_pos
  have hle : rIn ≤ rOut := rIn_lt_rOut.le
  have hrOut := rOut_pos.le
  have hcc : Continuous (ccB α B) := continuous_const.sub (continuous_cut.mul continuous_const)
  have i1 : IntervalIntegrable (fun r => (qB α B * ccB α B r ^ 2 - 1) / r) volume rIn rOut :=
    ii_of_contOn hle (continuousOn_inv_mul hrIn (continuous_const.mul (hcc.pow 2) |>.sub continuous_const))
  have i2 : IntervalIntegrable (fun r => (1 - 2 * cut r) / r) volume rIn rOut :=
    ii_of_contOn hle (continuousOn_inv_mul hrIn (continuous_const.sub (continuous_const.mul continuous_cut)))
  have i3 : IntervalIntegrable (fun r => reg1 α B s r - reg2 s r) volume 0 rOut :=
    ii_of_contOn hrOut ((continuousOn_reg1 α B hs).sub (continuousOn_reg2 hs))
  have i4 := ii_of_contOn hrOut (continuousOn_Xs hs)
  have i5 := ii_of_contOn hrOut (continuousOn_Ys hs)
  have E1 : (∫ r in rIn..rOut, (qB α B * ccB α B r ^ 2 - 1) / r) -
      B.re * (∫ r in rIn..rOut, (1 - 2 * cut r) / r) =
      ∫ r in rIn..rOut, ((qB α B * ccB α B r ^ 2 - 1) / r - B.re * ((1 - 2 * cut r) / r)) := by
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul]
  have E2 : (∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r)) -
      (B.re * (∫ r in (0 : ℝ)..rOut, Xray s r) - B.im * ∫ r in (0 : ℝ)..rOut, Yray s r) =
      ∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r)) := by
    rw [intervalIntegral.integral_sub i3 ((i4.const_mul _).sub (i5.const_mul _)),
      intervalIntegral.integral_sub (i4.const_mul _) (i5.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsplit : d0 α B s - (B * Phi s).re = (Real.log (qB α B) / (2 * qB α B) - B.re / 2) +
      (∫ r in rIn..rOut, ((qB α B * ccB α B r ^ 2 - 1) / r - B.re * ((1 - 2 * cut r) / r))) +
      ∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r)) := by
    rw [re_mul_Phi, ← E1, ← E2]; simp only [d0, PhiR, PhiI]; ring
  rw [hsplit]
  have J1 : |∫ r in rIn..rOut, ((qB α B * ccB α B r ^ 2 - 1) / r - B.re * ((1 - 2 * cut r) / r))|
      ≤ 2 * ‖B‖ ^ 2 / rIn * |rOut - rIn| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hle] at hr
    have hr0 : 0 < r := hrIn.trans hr.1
    rw [Real.norm_eq_abs, show (qB α B * ccB α B r ^ 2 - 1) / r - B.re * ((1 - 2 * cut r) / r) =
      ((qB α B * ccB α B r ^ 2 - 1) - B.re * (1 - 2 * cut r)) / r by field_simp, abs_div,
      abs_of_pos hr0]
    calc _ ≤ 2 * ‖B‖ ^ 2 / r := div_le_div_of_nonneg_right (sing_diff_bound h r) hr0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hrIn hr.1.le
  have J2 : |∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r))|
      ≤ 40 * K ^ 2 * ‖B‖ ^ 2 * |rOut - 0| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hrOut] at hr
    have hr' : r ∈ Icc 0 rOut := ⟨hr.1.le, hr.2⟩
    exact reg_diff_bound h s hK hr.1.le (hr.2.trans rOut_le_one) (ha r hr') (hb r hr') (hc r)
  have J0 := log_term_bound h
  rw [rOut_eq] at J1 J2
  rw [show 2 * rIn - rIn = rIn by ring, abs_of_pos hrIn, div_mul_cancel₀ _ hrIn.ne'] at J1
  rw [sub_zero, abs_of_pos (show (0:ℝ) < 2 * rIn by linarith)] at J2
  have h2 : 2 * rIn ≤ 1 := rOut_eq ▸ rOut_le_one
  have : 40 * K ^ 2 * ‖B‖ ^ 2 * (2 * rIn) ≤ 40 * K ^ 2 * ‖B‖ ^ 2 :=
    mul_le_of_le_one_right (by positivity) h2
  calc _ ≤ |Real.log (qB α B) / (2 * qB α B) - B.re / 2| +
        |∫ r in rIn..rOut, ((qB α B * ccB α B r ^ 2 - 1) / r - B.re * ((1 - 2 * cut r) / r))| +
        |∫ r in (0 : ℝ)..rOut, (reg1 α B s r - reg2 s r - (B.re * Xray s r - B.im * Yray s r))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [rOut_eq]; nlinarith

/-- **The excised ray difference**, exactly. -/
theorem ray_decomp (h : Adm α B) {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 rOut)) {η : ℝ}
    (hη : 0 < η) (hηr : η ≤ rIn / 2) :
    (∫ r in (η / √(qB α B))..rOut, (qB α B * ccB α B r ^ 2 / r + reg1 α B s r)) -
      (∫ r in η..rOut, (1 / r + reg2 s r)) =
    (1 / qB α B - 1) * (Real.log rIn - Real.log η) + d0 α B s -
      (∫ r in (0 : ℝ)..η / √(qB α B), reg1 α B s r) + ∫ r in (0 : ℝ)..η, reg2 s r := by
  set q := qB α B with hqdef
  have hq := h.qB_pos
  have hq9 := h.qB_ge
  have hrIn := rIn_pos
  have hle : rIn ≤ rOut := rIn_lt_rOut.le
  have hrOut := rOut_pos
  have hsq : 1 / 2 ≤ √q := by
    rw [Real.le_sqrt (by norm_num) hq.le]; linarith
  set a := η / √q with hadef
  have ha0 : 0 < a := div_pos hη (by linarith)
  have harIn : a ≤ rIn := by
    rw [hadef, div_le_iff₀ (by linarith)]; nlinarith
  have hηrIn : η ≤ rIn := by linarith
  have hcc : Continuous (ccB α B) := continuous_const.sub (continuous_cut.mul continuous_const)
  have hg : Continuous fun r => q * ccB α B r ^ 2 := continuous_const.mul (hcc.pow 2)
  have hr1 := continuousOn_reg1 α B hs
  have hr2 := continuousOn_reg2 hs
  have sub : ∀ {x y : ℝ}, 0 ≤ x → y ≤ rOut → Icc x y ⊆ Icc 0 rOut := fun hx hy r hr =>
    ⟨hx.trans hr.1, hr.2.trans hy⟩
  have iG : ∀ {x y : ℝ}, 0 < x → x ≤ y → IntervalIntegrable (fun r => q * ccB α B r ^ 2 / r) volume x y :=
    fun hx hxy => ii_of_contOn hxy (continuousOn_inv_mul hx hg)
  have iR1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ rOut → IntervalIntegrable (reg1 α B s) volume x y :=
    fun hx hxy hy => ii_of_contOn hxy (hr1.mono (sub hx hy))
  have iR2 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ rOut → IntervalIntegrable (reg2 s) volume x y :=
    fun hx hxy hy => ii_of_contOn hxy (hr2.mono (sub hx hy))
  have iI : ∀ {x y : ℝ}, 0 < x → x ≤ y → IntervalIntegrable (fun r : ℝ => 1 / r) volume x y :=
    fun hx hxy => ii_of_contOn hxy (continuousOn_inv_mul hx continuous_const)
  have haOut : a ≤ rOut := harIn.trans hle
  have hηOut : η ≤ rOut := hηrIn.trans hle
  -- S1, S4
  have S1 : (∫ r in a..rOut, (q * ccB α B r ^ 2 / r + reg1 α B s r)) =
      (∫ r in a..rIn, q * ccB α B r ^ 2 / r) + (∫ r in rIn..rOut, q * ccB α B r ^ 2 / r) +
      ((∫ r in (0 : ℝ)..rOut, reg1 α B s r) - ∫ r in (0 : ℝ)..a, reg1 α B s r) := by
    rw [intervalIntegral.integral_add (iG ha0 haOut) (iR1 ha0.le haOut le_rfl),
      intervalIntegral.integral_add_adjacent_intervals (iG ha0 harIn) (iG hrIn hle),
      ← intervalIntegral.integral_add_adjacent_intervals (iR1 le_rfl ha0.le haOut)
        (iR1 ha0.le haOut le_rfl)]
    ring
  -- S3
  have S3 : (∫ r in a..rIn, q * ccB α B r ^ 2 / r) = (1 / q) * Real.log (rIn / a) := by
    rw [← integral_one_div_of_pos ha0 hrIn, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le harIn] at hr
    simp only
    have hq' : qB α B ≠ 0 := hq.ne'
    simp only [ccB, cut_eq_one hr.2, kB, one_mul]
    rw [← hqdef]
    have hq'' : q ≠ 0 := hq.ne'
    field_simp
    ring
  -- S5
  have S5 : (∫ r in η..rOut, (1 / r + reg2 s r)) = Real.log (rOut / η) +
      ((∫ r in (0 : ℝ)..rOut, reg2 s r) - ∫ r in (0 : ℝ)..η, reg2 s r) := by
    rw [intervalIntegral.integral_add (iI hη hηOut) (iR2 hη.le hηOut le_rfl),
      integral_one_div_of_pos hη hrOut,
      ← intervalIntegral.integral_add_adjacent_intervals (iR2 le_rfl hη.le hηOut)
        (iR2 hη.le hηOut le_rfl)]
    ring
  -- S6
  have S6 : d0 α B s = Real.log q / (2 * q) +
      ((∫ r in rIn..rOut, q * ccB α B r ^ 2 / r) - Real.log (rOut / rIn)) +
      ((∫ r in (0 : ℝ)..rOut, reg1 α B s r) - ∫ r in (0 : ℝ)..rOut, reg2 s r) := by
    unfold d0
    rw [← hqdef, ← integral_one_div_of_pos hrIn hrOut, ← intervalIntegral.integral_sub (iG hrIn hle)
      (iI hrIn hle), ← intervalIntegral.integral_sub (iR1 le_rfl hrOut.le le_rfl)
      (iR2 le_rfl hrOut.le le_rfl)]
    congr 2
    apply intervalIntegral.integral_congr
    intro r _
    simp only
    ring
  rw [S1, S3, S5, S6]
  have hl1 : Real.log (rIn / a) = Real.log rIn - Real.log η + Real.log q / 2 := by
    rw [Real.log_div hrIn.ne' ha0.ne', hadef, Real.log_div hη.ne' (by linarith), Real.log_sqrt hq.le]
    ring
  have hl2 : Real.log (rOut / η) = Real.log rOut - Real.log η := Real.log_div hrOut.ne' hη.ne'
  have hl3 : Real.log (rOut / rIn) = Real.log rOut - Real.log rIn := Real.log_div hrOut.ne' hrIn.ne'
  rw [hl1, hl2, hl3]
  field_simp
  ring

end Paper3.SqrtUpper.C
