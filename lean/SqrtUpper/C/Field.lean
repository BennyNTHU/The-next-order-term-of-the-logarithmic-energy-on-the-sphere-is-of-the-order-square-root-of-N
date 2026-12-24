/-
Node C, planar part 1: the corrected field on the reference hexagon (unit area).

The cell field of the cell lemma is, in the unit-area coordinate `u` of the hexagon,
`field α β = ∇H + corr α β`, where `Q(v) = (1+α)|v|² + Re(β v²)` is the Gram form of the chart at
the centre (`det Q = 1`, i.e. `2α + α² = |β|²`). In polar coordinates `u = r e^{iθ}`,
`corr = (χ(r) k(θ)/r + i χ'(r) η(θ)) e^{iθ}` with `q(θ) = Q(e^{iθ})`, `k = 1 − 1/q`,
`η = −arg(2 + α + β e^{2iθ})`; then `η' = 1/q − 1 = −k` (`hasDerivAt_eta`), so `corr` is the
rotated gradient `J∇(χ h)` and is weakly divergence free (`C/Weak.lean`), and near `0`
`field u = −u/Q(u) + (bounded)` (`field_pole`).
-/
import SqrtUpper.H.Green
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate
open Paper3.SqrtUpper.H

/-! ### Radii and the cutoff -/

theorem spacing_pos : 0 < spacing := by unfold spacing; positivity

theorem inradius_pos : 0 < inradius := by unfold inradius; linarith [spacing_pos]

/-- Outer radius of the correction. -/
def rOut : ℝ := inradius / 2

/-- Inner radius: the cutoff is `1` on `[0, rIn]`. -/
def rIn : ℝ := inradius / 4

theorem rIn_pos : 0 < rIn := by unfold rIn; linarith [inradius_pos]

theorem rIn_lt_rOut : rIn < rOut := by unfold rIn rOut; linarith [inradius_pos]

theorem rOut_pos : 0 < rOut := rIn_pos.trans rIn_lt_rOut

theorem rOut_lt_inradius : rOut < inradius := by unfold rOut; linarith [inradius_pos]

theorem inradius_lt_spacing : inradius < spacing := by unfold inradius; linarith [spacing_pos]

/-- The radial cutoff `χ`: `1` on `[0, rIn]`, `0` on `[rOut, ∞)`. -/
def cut (r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - rIn) / (rOut - rIn))

/-- `χ'`. -/
def cut' (r : ℝ) : ℝ := deriv cut r

theorem cut_contDiff : ContDiff ℝ 1 cut := by
  unfold cut
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem cut_hasDerivAt (r : ℝ) : HasDerivAt cut (cut' r) r :=
  (cut_contDiff.differentiable one_ne_zero r).hasDerivAt

theorem continuous_cut : Continuous cut := cut_contDiff.continuous

theorem continuous_cut' : Continuous cut' := cut_contDiff.continuous_deriv le_rfl

theorem cut_eq_one {r : ℝ} (h : r ≤ rIn) : cut r = 1 := by
  unfold cut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith [rIn_lt_rOut]))]
  ring

theorem cut_eq_zero {r : ℝ} (h : rOut ≤ r) : cut r = 0 := by
  unfold cut
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith [rIn_lt_rOut])]; linarith

theorem cut_nonneg (r : ℝ) : 0 ≤ cut r := by
  unfold cut; linarith [Real.smoothTransition.le_one ((r - rIn) / (rOut - rIn))]

theorem cut_le_one (r : ℝ) : cut r ≤ 1 := by
  unfold cut; linarith [Real.smoothTransition.nonneg ((r - rIn) / (rOut - rIn))]

theorem cut'_eq_zero_of_lt {r : ℝ} (h : r < rIn) : cut' r = 0 := by
  unfold cut'
  have : cut =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with x hx using cut_eq_one (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

theorem cut'_eq_zero_of_gt {r : ℝ} (h : rOut < r) : cut' r = 0 := by
  unfold cut'
  have : cut =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with x hx using cut_eq_zero (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

theorem exists_cut'_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |cut' r| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := rIn) (b := rOut)).exists_bound_of_continuousOn
    continuous_cut'.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun r => ?_⟩
  by_cases h1 : r < rIn
  · rw [cut'_eq_zero_of_lt h1, abs_zero]; exact le_max_right _ _
  by_cases h2 : rOut < r
  · rw [cut'_eq_zero_of_gt h2, abs_zero]; exact le_max_right _ _
  have := hK r ⟨not_lt.mp h1, not_lt.mp h2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-! ### Strain parameters -/

/-- Admissible parameters of the Gram form `Q(v) = (1+α)|v|² + Re(β v²)`: `det Q = 1`,
small strain. -/
structure Adm (α : ℝ) (β : ℂ) : Prop where
  nonneg : 0 ≤ α
  det : 2 * α + α ^ 2 = ‖β‖ ^ 2
  small : ‖β‖ ≤ 1 / 10

variable {α : ℝ} {β : ℂ}

theorem Adm.alpha_le (h : Adm α β) : α ≤ ‖β‖ ^ 2 / 2 := by nlinarith [h.det, h.nonneg]

theorem Adm.alpha_small (h : Adm α β) : α ≤ 1 / 200 := by
  have := h.alpha_le
  have hb := h.small
  have : ‖β‖ ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  linarith

/-- The Gram form. -/
def Qf (α : ℝ) (β : ℂ) (v : ℂ) : ℝ := (1 + α) * ‖v‖ ^ 2 + (β * v ^ 2).re

/-- `u/|u|` (`0` at `0`). -/
def unitv (u : ℂ) : ℂ := u / (‖u‖ : ℂ)

/-- `q = Q(u/|u|)`. -/
def qf (α : ℝ) (β : ℂ) (u : ℂ) : ℝ := 1 + α + (β * unitv u ^ 2).re

/-- `2 + α + β (u/|u|)²`. -/
def wf (α : ℝ) (β : ℂ) (u : ℂ) : ℂ := 2 + α + β * unitv u ^ 2

/-- The stream function `η = −arg w`. -/
def etaf (α : ℝ) (β : ℂ) (u : ℂ) : ℝ := -Complex.arg (wf α β u)

/-- `k = 1 − 1/q`. -/
def kf (α : ℝ) (β : ℂ) (u : ℂ) : ℝ := 1 - 1 / qf α β u

/-- The correction `J∇(χ h)`. -/
def corr (α : ℝ) (β : ℂ) (u : ℂ) : ℂ :=
  if ‖u‖ < rOut then
    (((cut ‖u‖ * kf α β u / ‖u‖ : ℝ) : ℂ) + ((cut' ‖u‖ * etaf α β u : ℝ) : ℂ) * Complex.I) * unitv u
  else 0

/-- The cell field in unit-area coordinates. -/
def field (α : ℝ) (β : ℂ) (u : ℂ) : ℂ := gradH u + corr α β u

theorem norm_unitv_le (u : ℂ) : ‖unitv u‖ ≤ 1 := by
  unfold unitv
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem norm_unitv {u : ℂ} (h : u ≠ 0) : ‖unitv u‖ = 1 := by
  unfold unitv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem unitv_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) : unitv (polarPoint r θ) = direction θ := by
  unfold unitv
  rw [polarPoint_norm, abs_of_pos hr, polarPoint, direction]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

theorem polarPoint_eq (r θ : ℝ) : polarPoint r θ = (r : ℂ) * direction θ := rfl

theorem unitv_direction (θ : ℝ) : unitv (direction θ) = direction θ := by
  have := unitv_polar one_pos θ
  rwa [polarPoint_eq, Complex.ofReal_one, one_mul] at this

theorem mul_unitv {u : ℂ} : ((‖u‖ : ℝ) : ℂ) * unitv u = u := by
  unfold unitv
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)]

theorem re_beta_le (β : ℂ) (u : ℂ) : |(β * unitv u ^ 2).re| ≤ ‖β‖ := by
  calc |(β * unitv u ^ 2).re| ≤ ‖β * unitv u ^ 2‖ := Complex.abs_re_le_norm _
    _ = ‖β‖ * ‖unitv u‖ ^ 2 := by rw [norm_mul, norm_pow]
    _ ≤ ‖β‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) (norm_unitv_le u)
    _ = ‖β‖ := mul_one _

theorem Adm.qf_bounds (h : Adm α β) (u : ℂ) : 9 / 10 ≤ qf α β u ∧ qf α β u ≤ 6 / 5 := by
  have hb := abs_le.mp (re_beta_le β u)
  have := h.small
  have := h.nonneg
  have := h.alpha_small
  unfold qf
  constructor <;> linarith [hb.1, hb.2]

theorem Adm.qf_pos (h : Adm α β) (u : ℂ) : 0 < qf α β u := by linarith [(h.qf_bounds u).1]

theorem Adm.wf_re (h : Adm α β) (u : ℂ) : 1 < (wf α β u).re := by
  have hb := abs_le.mp (re_beta_le β u)
  have := h.small
  have := h.nonneg
  have h2 : (2 : ℂ).re = 2 := by norm_num
  rw [wf, Complex.add_re, Complex.add_re, Complex.ofReal_re, h2]
  linarith [hb.1]

theorem Adm.wf_mem (h : Adm α β) (u : ℂ) : wf α β u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [h.wf_re u]))

theorem Adm.kf_abs (h : Adm α β) (u : ℂ) : |kf α β u| ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.qf_bounds u
  have hq := h.qf_pos u
  unfold kf
  rw [abs_le]
  constructor
  · have : 1 / qf α β u ≤ 2 := by rw [div_le_iff₀ hq]; linarith
    linarith
  · have : 0 ≤ 1 / qf α β u := by positivity
    linarith

theorem etaf_abs (α : ℝ) (β : ℂ) (u : ℂ) : |etaf α β u| ≤ π := by
  unfold etaf; rw [abs_neg]; exact Complex.abs_arg_le_pi _

/-- `Q(u) = |u|² q(u)`. -/
theorem Qf_eq (α : ℝ) (β : ℂ) (u : ℂ) : Qf α β u = ‖u‖ ^ 2 * qf α β u := by
  have hu : u = ((‖u‖ : ℝ) : ℂ) * unitv u := mul_unitv.symm
  unfold Qf qf
  conv_lhs => rw [hu]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rcases eq_or_ne u 0 with h0 | h0
  · simp [h0, unitv]
  rw [norm_unitv h0, show β * (((‖u‖ : ℝ) : ℂ) * unitv u) ^ 2 =
    ((‖u‖ ^ 2 : ℝ) : ℂ) * (β * unitv u ^ 2) by push_cast; ring, Complex.re_ofReal_mul]
  ring

/-! ### The stream function in the angle -/

/-- `η(θ)` on the unit circle has derivative `1/q − 1`. -/
theorem hasDerivAt_eta (h : Adm α β) (θ : ℝ) :
    HasDerivAt (fun t => etaf α β (direction t)) (1 / qf α β (direction θ) - 1) θ := by
  set w : ℝ → ℂ := fun t => 2 + α + β * direction t ^ 2 with hw
  have hdir : ∀ t, HasDerivAt direction (direction t * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.cexp
  have hw' : HasDerivAt w (β * (2 * direction θ * (direction θ * Complex.I))) θ := by
    have := ((hdir θ).pow 2).const_mul β |>.const_add ((2 : ℂ) + α)
    simpa [hw, pow_one] using this
  have hmem : w θ ∈ Complex.slitPlane := by
    have := h.wf_mem (direction θ); simpa [wf, unitv_direction, hw] using this
  have hlog := (hw'.clog_real hmem)
  have him := (Complex.imCLM.hasFDerivAt (x := Complex.log (w θ))).comp_hasDerivAt θ hlog
  have hfun : (fun t => etaf α β (direction t)) = fun t => -(Complex.log (w t)).im := by
    funext t; simp [etaf, wf, unitv_direction, hw, Complex.log_im]
  rw [hfun]
  have him2 := him.neg
  simp only [Function.comp_def, Complex.imCLM_apply] at him2
  refine him2.congr_deriv ?_
  -- the value of the derivative
  set B := β * direction θ ^ 2 with hB
  have hnB : ‖B‖ = ‖β‖ := by rw [hB, norm_mul, norm_pow, norm_direction, one_pow, mul_one]
  have hwB : w θ = 2 + α + B := rfl
  have hq : qf α β (direction θ) = 1 + α + B.re := by simp [qf, unitv_direction, hB]
  have hwne : w θ ≠ 0 := Complex.slitPlane_ne_zero hmem
  have hnw : Complex.normSq (w θ) = 2 * (2 + α) * qf α β (direction θ) := by
    rw [hq, hwB, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    have h2 : B.re ^ 2 + B.im ^ 2 = 2 * α + α ^ 2 := by
      rw [h.det, ← hnB, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [h2]
  have hqpos := h.qf_pos (direction θ)
  have hα := h.nonneg
  rw [show β * (2 * direction θ * (direction θ * Complex.I)) = 2 * Complex.I * B by rw [hB]; ring,
    Complex.div_im]
  rw [hnw]
  rw [hq] at hnw ⊢
  simp only [hwB, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num
  have h2 : B.re ^ 2 + B.im ^ 2 = 2 * α + α ^ 2 := by
    rw [h.det, ← hnB, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hq' : 0 < 1 + α + B.re := by rw [← hq]; exact hqpos
  field_simp
  nlinarith [h2]

/-! ### Values of the field -/

theorem corr_of_lt {u : ℂ} (hu : ‖u‖ < rOut) :
    corr α β u = (((cut ‖u‖ * kf α β u / ‖u‖ : ℝ) : ℂ) +
      ((cut' ‖u‖ * etaf α β u : ℝ) : ℂ) * Complex.I) * unitv u := if_pos hu

theorem corr_of_ge {u : ℂ} (hu : rOut ≤ ‖u‖) : corr α β u = 0 := if_neg (not_lt.mpr hu)

/-- Near the pole, `field u = −u/Q(u) + π u + conj h'(u)`. -/
theorem field_pole (h : Adm α β) {u : ℂ} (h0 : u ≠ 0) (hr : ‖u‖ < rIn) :
    field α β u + ((Qf α β u)⁻¹ : ℝ) • u = (π : ℂ) * u + conj (deriv harmonicField u) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hq := h.qf_pos u
  rw [field, corr_of_lt (hr.trans rIn_lt_rOut), cut_eq_one hr.le, cut'_eq_zero_of_lt hr, gradH,
    Qf_eq, unitv]
  have hk : kf α β u = 1 - 1 / qf α β u := rfl
  rw [hk]
  have hnc : ((‖u‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

/-- `|corr u| ≤ C/|u|` for `|u| < spacing`, uniformly in admissible parameters. -/
theorem exists_corr_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ α β, Adm α β → ∀ u : ℂ, u ≠ 0 → ‖u‖ < spacing →
    ‖corr α β u‖ ≤ C / ‖u‖ := by
  obtain ⟨K, hK, hKb⟩ := exists_cut'_bound
  have hsp := spacing_pos
  refine ⟨1 + K * π * spacing, by positivity, fun α β h u h0 hs => ?_⟩
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr h0
  by_cases hr : ‖u‖ < rOut
  · rw [corr_of_lt hr, norm_mul, norm_unitv h0, mul_one]
    calc ‖((cut ‖u‖ * kf α β u / ‖u‖ : ℝ) : ℂ) + ((cut' ‖u‖ * etaf α β u : ℝ) : ℂ) * Complex.I‖
        ≤ |cut ‖u‖ * kf α β u / ‖u‖| + |cut' ‖u‖ * etaf α β u| := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 / ‖u‖ + K * π := by
          gcongr
          · rw [abs_div, abs_mul, abs_norm]
            gcongr
            calc |cut ‖u‖| * |kf α β u| ≤ 1 * 1 := by
                  gcongr
                  · rw [abs_of_nonneg (cut_nonneg _)]; exact cut_le_one _
                  · exact h.kf_abs u
              _ = 1 := one_mul 1
          · rw [abs_mul]; exact mul_le_mul (hKb _) (etaf_abs α β u) (abs_nonneg _) hK
      _ ≤ _ := by
          rw [add_div]
          have : K * π ≤ K * π * spacing / ‖u‖ := by
            rw [le_div_iff₀ hn]
            exact mul_le_mul_of_nonneg_left hs.le (by positivity)
          linarith
  · rw [corr_of_ge (not_lt.mp hr), norm_zero]; positivity

/-- `|field u| ≤ C/|u|` on the hexagon, uniformly in admissible parameters. -/
theorem exists_field_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 →
    ‖field α β u‖ ≤ C / ‖u‖ := by
  obtain ⟨Cg, hCg, hg⟩ := exists_gradH_bound
  obtain ⟨Cc, hCc, hc⟩ := exists_corr_bound
  refine ⟨Cg + Cc, by positivity, fun α β h u hu h0 => ?_⟩
  calc ‖field α β u‖ ≤ ‖gradH u‖ + ‖corr α β u‖ := norm_add_le _ _
    _ ≤ Cg / ‖u‖ + Cc / ‖u‖ :=
        add_le_add (hg u hu h0) (hc α β h u h0 (norm_lt_spacing_of_mem_hex hu))
    _ = _ := by rw [← add_div]

/-! ### Measurability -/

theorem measurable_unitv : Measurable unitv :=
  measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

theorem measurable_qf (α : ℝ) (β : ℂ) : Measurable (qf α β) :=
  measurable_const.add (Complex.measurable_re.comp (measurable_const.mul (measurable_unitv.pow_const 2)))

theorem measurable_etaf (α : ℝ) (β : ℂ) : Measurable (etaf α β) :=
  (Complex.measurable_arg.comp (measurable_const.add (measurable_const.mul
    (measurable_unitv.pow_const 2)))).neg

theorem measurable_corr (α : ℝ) (β : ℂ) : Measurable (corr α β) := by
  unfold corr
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  refine Measurable.mul ?_ measurable_unitv
  refine Measurable.add (Complex.measurable_ofReal.comp ?_) (Measurable.mul
    (Complex.measurable_ofReal.comp ?_) measurable_const)
  · exact ((continuous_cut.measurable.comp measurable_norm).mul
      (measurable_const.sub (measurable_const.div (measurable_qf α β)))).div measurable_norm
  · exact (continuous_cut'.measurable.comp measurable_norm).mul (measurable_etaf α β)

theorem measurable_field (α : ℝ) (β : ℂ) : Measurable (field α β) :=
  measurable_gradH.add (measurable_corr α β)

end Paper3.SqrtUpper.C
