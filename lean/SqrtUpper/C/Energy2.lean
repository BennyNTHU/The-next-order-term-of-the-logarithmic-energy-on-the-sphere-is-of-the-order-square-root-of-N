/-
Node C, planar part 7: the excised energy difference along one full ray of the hexagon.

`fEta η u = 1[Q(u) ≥ η²] Q(field u) − 1[|u| ≥ η] |∇H(u)|²`; along the ray of angle `φ` up to
`L ∈ [rOut, spacing)`, `∫_0^L r fEta(r e^{iφ}) dr` equals
`(1/q − 1)(log rIn − log η) + d0 + outerRay + eRay`, with `|eRay| ≤ M η` (`ray_identity`).
-/
import SqrtUpper.C.Energy1

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped Interval
open Paper3.SqrtUpper.H

variable {α : ℝ} {β : ℂ}

/-- The integrand of the excised energy difference. -/
def fEta (α : ℝ) (β : ℂ) (η : ℝ) (u : ℂ) : ℝ :=
  (if η ^ 2 ≤ Qf α β u then Qf α β (field α β u) else 0) -
    (if η ≤ ‖u‖ then ‖gradH u‖ ^ 2 else 0)

/-- `Q(∇H) − |∇H|²`. -/
def outerF (α : ℝ) (β : ℂ) (u : ℂ) : ℝ := α * ‖gradH u‖ ^ 2 + (β * gradH u ^ 2).re

def outerRay (α : ℝ) (β : ℂ) (φ L : ℝ) : ℝ := ∫ r in rOut..L, r * outerF α β (polarPoint r φ)

def eRay (α : ℝ) (β : ℂ) (η φ : ℝ) : ℝ :=
  -(∫ r in (0 : ℝ)..η / √(qB α (Bray β φ)), reg1 α (Bray β φ) (sray φ) r) +
    ∫ r in (0 : ℝ)..η, reg2 (sray φ) r

/-! ### Interval-integral helpers -/

theorem ind_ii {a b : ℝ} {G : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b) (hG : ContinuousOn G (Icc a b)) :
    IntervalIntegrable (fun r => if a ≤ r then G r else 0) volume 0 b ∧
      ∫ r in (0 : ℝ)..b, (if a ≤ r then G r else 0) = ∫ r in a..b, G r := by
  have heq : (fun r => if a ≤ r then G r else 0) = (Ici a).indicator G := by
    funext r; simp [indicator, mem_Ici]
  have hb : 0 ≤ b := ha.le.trans hab
  have hset : Ici a ∩ Ioc 0 b = Icc a b := by
    ext r; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, ha.trans_le h1, h3⟩
  have hGi : IntegrableOn G (Icc a b) := hG.integrableOn_compact isCompact_Icc
  rw [heq]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, IntegrableOn,
      integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, hset]
    exact hGi
  · rw [intervalIntegral.integral_of_le hb, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]

theorem ii_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b ∧ (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  have hae : f =ᵐ[volume.restrict (Ioc a b)] g := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Measure.ae_ne volume b] with x hx hmem
    exact h x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
    exact hf.congr_fun_ae hae
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hae

theorem ii_congr_Icc {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Icc a b, f x = g x) :
    IntervalIntegrable g volume a b ∧ (∫ x in a..b, f x) = ∫ x in a..b, g x :=
  ii_congr_Ioo hab hf fun x hx => h x (Ioo_subset_Icc_self hx)

/-! ### Values along a ray -/

theorem Qf_polar (r φ : ℝ) (hr : 0 < r) :
    Qf α β (polarPoint r φ) = r ^ 2 * qB α (Bray β φ) := by
  rw [Qf_eq, qf_polar hr, qf_dir, polarPoint_norm, abs_of_pos hr]

theorem le_Qf_iff (h : Adm α β) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (φ : ℝ) :
    η ^ 2 ≤ Qf α β (polarPoint r φ) ↔ η / √(qB α (Bray β φ)) ≤ r := by
  have hq := (h.ray φ).qB_pos
  have hsq : 0 < √(qB α (Bray β φ)) := Real.sqrt_pos.mpr hq
  have e : (r * √(qB α (Bray β φ))) ^ 2 = r ^ 2 * qB α (Bray β φ) := by
    rw [mul_pow, Real.sq_sqrt hq.le]
  rw [Qf_polar r φ hr, div_le_iff₀ hsq, ← e]
  exact (pow_le_pow_iff_left₀ hη.le (by positivity) two_ne_zero)

theorem sqrt_qB_ge (h : Adm α β) (φ : ℝ) : 1 / 2 ≤ √(qB α (Bray β φ)) := by
  have := (h.ray φ).qB_ge
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

theorem fEta_inner (h : Adm α β) {r η : ℝ} (hr : 0 < r) (hro : r < rOut) (hη : 0 < η) (φ : ℝ) :
    r * fEta α β η (polarPoint r φ) =
      (if η / √(qB α (Bray β φ)) ≤ r then
        qB α (Bray β φ) * ccB α (Bray β φ) r ^ 2 / r + reg1 α (Bray β φ) (sray φ) r else 0) -
      (if η ≤ r then 1 / r + reg2 (sray φ) r else 0) := by
  have hn : ‖polarPoint r φ‖ = r := by rw [polarPoint_norm, abs_of_pos hr]
  unfold fEta
  rw [hn, mul_sub]
  congr 1
  · by_cases hc : η / √(qB α (Bray β φ)) ≤ r
    · rw [if_pos ((le_Qf_iff h hr hη φ).mpr hc), if_pos hc, ray_Q hr hro]
    · rw [if_neg (fun h' => hc ((le_Qf_iff h hr hη φ).mp h')), if_neg hc, mul_zero]
  · by_cases hc : η ≤ r
    · rw [if_pos hc, if_pos hc, ray_g hr]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem fEta_outer (h : Adm α β) {r η : ℝ} (hr : rOut ≤ r) (hη : 0 < η) (hηr : η ≤ rIn / 2)
    (φ : ℝ) : r * fEta α β η (polarPoint r φ) = r * outerF α β (polarPoint r φ) := by
  have hr0 : 0 < r := rOut_pos.trans_le hr
  have hn : ‖polarPoint r φ‖ = r := by rw [polarPoint_norm, abs_of_pos hr0]
  have hsq := sqrt_qB_ge h φ
  have h1 : η / √(qB α (Bray β φ)) ≤ r := by
    rw [div_le_iff₀ (by linarith)]
    have := rIn_lt_rOut
    nlinarith [rIn_pos]
  have h2 : η ≤ r := by linarith [rIn_lt_rOut, rIn_pos]
  have h3 : rOut ≤ ‖polarPoint r φ‖ := by rw [hn]; exact hr
  unfold fEta outerF
  rw [if_pos ((le_Qf_iff h hr0 hη φ).mpr h1),
    if_pos (show η ≤ ‖polarPoint r φ‖ by rw [hn]; exact h2), ray_outer h3]

theorem continuousOn_outer (α : ℝ) (β : ℂ) (φ : ℝ) {L : ℝ} (hL : L < spacing) :
    ContinuousOn (fun r => r * outerF α β (polarPoint r φ)) (Icc rOut L) := by
  intro r hr
  have hr0 : 0 < r := rOut_pos.trans_le hr.1
  have hn : ‖polarPoint r φ‖ = r := by rw [polarPoint_norm, abs_of_pos hr0]
  have h0 : polarPoint r φ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
  have hp : ContinuousAt (fun t : ℝ => polarPoint t φ) r := by unfold polarPoint; fun_prop
  have hg : ContinuousAt (fun t : ℝ => gradH (polarPoint t φ)) r :=
    ContinuousAt.comp (f := fun t : ℝ => polarPoint t φ)
      (continuousAt_gradH h0 (by rw [hn]; exact hr.2.trans_lt hL)) hp
  unfold outerF
  refine (continuousAt_id.mul ((continuousAt_const.mul (hg.norm.pow 2)).add
    (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (hg.pow 2))))).continuousWithinAt

/-! ### The ray identity -/

theorem ray_identity (h : Adm α β) {η : ℝ} (hη : 0 < η) (hηr : η ≤ rIn / 2) (φ : ℝ) {L : ℝ}
    (hL : rOut ≤ L) (hLs : L < spacing) :
    IntervalIntegrable (fun r => r * fEta α β η (polarPoint r φ)) volume 0 L ∧
    (∫ r in (0 : ℝ)..L, r * fEta α β η (polarPoint r φ)) =
      (1 / qB α (Bray β φ) - 1) * (Real.log rIn - Real.log η) + d0 α (Bray β φ) (sray φ) +
        outerRay α β φ L + eRay α β η φ := by
  set B := Bray β φ with hB
  have hA := h.ray φ
  set q := qB α B with hq
  have hqpos := hA.qB_pos
  have hsq := sqrt_qB_ge h φ
  set a := η / √q with ha
  have ha0 : 0 < a := div_pos hη (by linarith)
  have harIn : a ≤ rIn := by rw [ha, div_le_iff₀ (by linarith)]; nlinarith
  have haOut : a ≤ rOut := harIn.trans rIn_lt_rOut.le
  have hηOut : η ≤ rOut := by linarith [rIn_lt_rOut, rIn_pos]
  have hs := sray_continuousOn φ
  have hcc : Continuous (ccB α B) := continuous_const.sub (continuous_cut.mul continuous_const)
  -- the two indicator pieces
  have hG1 : ContinuousOn (fun r => q * ccB α B r ^ 2 / r + reg1 α B (sray φ) r) (Icc a rOut) :=
    (continuousOn_inv_mul ha0 (continuous_const.mul (hcc.pow 2))).add
      ((continuousOn_reg1 α B hs).mono (Icc_subset_Icc ha0.le le_rfl))
  have hG2 : ContinuousOn (fun r => 1 / r + reg2 (sray φ) r) (Icc η rOut) :=
    (continuousOn_inv_mul hη continuous_const).add
      ((continuousOn_reg2 hs).mono (Icc_subset_Icc hη.le le_rfl))
  obtain ⟨i1, e1⟩ := ind_ii ha0 haOut hG1
  obtain ⟨i2, e2⟩ := ind_ii hη hηOut hG2
  obtain ⟨iIn, eIn⟩ := ii_congr_Ioo rOut_pos.le (i1.sub i2)
    (g := fun r => r * fEta α β η (polarPoint r φ)) (fun r hr => by
      rw [fEta_inner h hr.1 hr.2 hη φ])
  -- the outer piece
  have iO : IntervalIntegrable (fun r => r * outerF α β (polarPoint r φ)) volume rOut L :=
    (continuousOn_outer α β φ hLs).intervalIntegrable_of_Icc hL
  obtain ⟨iOut, eOut⟩ := ii_congr_Icc hL iO
    (g := fun r => r * fEta α β η (polarPoint r φ)) (fun r hr => (fEta_outer h hr.1 hη hηr φ).symm)
  refine ⟨iIn.trans iOut, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iIn iOut, ← eIn, ← eOut,
    intervalIntegral.integral_sub i1 i2, e1, e2, ray_decomp hA hs hη hηr]
  simp only [outerRay, eRay]
  ring

/-! ### The error term -/

theorem reg1_bound (h : Adm α B) {s : ℝ → ℂ} {K r : ℝ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |aS s r| ≤ K) (hb : |bS s r| ≤ K) (hc : |cut' r| ≤ K) :
    |reg1 α B s r| ≤ 30 * K ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hq1 := h.qB_ge; have hq2 := h.qB_le
  have hp1 := h.qpB_pos; have hp2 := h.qpB_le
  obtain ⟨hc0, hc2⟩ := h.cc_bounds r
  have hη := (h.eta_bounds).1
  have hsm := h.small
  have him := h.im_abs
  have hr : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hF : |FtB α B s r| ≤ 2 * K := by
    unfold FtB
    have := abs_mul_le' hc hη
    calc _ ≤ |bS s r| + |cut' r * etaB α B| := abs_add_le _ _
      _ ≤ K + K * ‖B‖ := add_le_add hb this
      _ ≤ 2 * K := by nlinarith [norm_nonneg B]
  have hsq : ∀ {u U : ℝ}, |u| ≤ U → |u ^ 2| ≤ U ^ 2 := fun hu => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hqa : |qB α B| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hpa : |qpB α B| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hca : |ccB α B r| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have t1 : |qB α B * (-2 * ccB α B r * aS s r + r * aS s r ^ 2)| ≤ 2 * (2 * 2 * K + 1 * K ^ 2) :=
    abs_mul_le' hqa ((abs_add_le _ _).trans (add_le_add
      (abs_mul_le' (abs_mul_le' (by norm_num) hca) ha) (abs_mul_le' hr (hsq ha))))
  have t2 : |2 * (-B.im) * (-ccB α B r + r * aS s r) * FtB α B s r| ≤
      1 * (2 + 1 * K) * (2 * K) := by
    have hca' : |-ccB α B r| ≤ 2 := by rw [abs_neg]; exact hca
    have hb2 : |2 * (-B.im)| ≤ 1 := by rw [abs_mul, abs_neg, abs_two]; linarith
    exact abs_mul_le' (abs_mul_le' hb2 ((abs_add_le _ _).trans (add_le_add hca'
      (abs_mul_le' hr ha)))) hF
  have t3 : |qpB α B * r * FtB α B s r ^ 2| ≤ 2 * 1 * (2 * K) ^ 2 :=
    abs_mul_le' (abs_mul_le' hpa hr) (hsq hF)
  unfold reg1
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * (2 * 2 * K + 1 * K ^ 2) + 1 * (2 + 1 * K) * (2 * K) + 2 * 1 * (2 * K) ^ 2 :=
        add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by nlinarith

theorem reg2_bound {s : ℝ → ℂ} {K r : ℝ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |aS s r| ≤ K) (hb : |bS s r| ≤ K) : |reg2 s r| ≤ 4 * K ^ 2 := by
  have hr : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hsq : ∀ {u U : ℝ}, |u| ≤ U → |u ^ 2| ≤ U ^ 2 := fun hu => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have t1 : |-2 * aS s r| ≤ 2 * K := abs_mul_le' (by norm_num) ha
  have t2 : |r * aS s r ^ 2| ≤ 1 * K ^ 2 := abs_mul_le' hr (hsq ha)
  have t3 : |r * bS s r ^ 2| ≤ 1 * K ^ 2 := abs_mul_le' hr (hsq hb)
  unfold reg2
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * K + 1 * K ^ 2 + 1 * K ^ 2 := add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by nlinarith

theorem exists_eRay_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ α β, Adm α β → ∀ η, 0 < η → η ≤ rIn / 2 →
    ∀ φ, |eRay α β η φ| ≤ M * η := by
  obtain ⟨K, hK, hab, hc⟩ := exists_ray_K
  refine ⟨64 * K ^ 2, by positivity, fun α β h η hη hηr φ => ?_⟩
  have hA := h.ray φ
  have hsq := sqrt_qB_ge h φ
  set a := η / √(qB α (Bray β φ)) with ha
  have ha0 : 0 < a := div_pos hη (by linarith)
  have ha2 : a ≤ 2 * η := by rw [ha, div_le_iff₀ (by linarith)]; nlinarith
  have hηOut : 2 * η ≤ rOut := by linarith [rIn_lt_rOut]
  have j1 : ‖∫ r in (0 : ℝ)..a, reg1 α (Bray β φ) (sray φ) r‖ ≤ 30 * K ^ 2 * |a - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le ha0.le] at hr
    have hr' : r ∈ Icc 0 rOut := ⟨hr.1.le, by linarith [hr.2]⟩
    exact reg1_bound hA hK hr.1.le (hr'.2.trans rOut_le_one) (hab φ r hr').1 (hab φ r hr').2 (hc r)
  have j2 : ‖∫ r in (0 : ℝ)..η, reg2 (sray φ) r‖ ≤ 4 * K ^ 2 * |η - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hη.le] at hr
    have hr' : r ∈ Icc 0 rOut := ⟨hr.1.le, by linarith [hr.2]⟩
    exact reg2_bound hK hr.1.le (hr'.2.trans rOut_le_one) (hab φ r hr').1 (hab φ r hr').2
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha0] at j1
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hη] at j2
  unfold eRay
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 30 * K ^ 2 * a + 4 * K ^ 2 * η := by rw [abs_neg]; exact add_le_add j1 j2
    _ ≤ _ := by nlinarith [sq_nonneg K]

end Paper3.SqrtUpper.C
