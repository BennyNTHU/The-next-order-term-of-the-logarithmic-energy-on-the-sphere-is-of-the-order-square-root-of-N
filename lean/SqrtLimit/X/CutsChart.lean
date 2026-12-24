import SqrtLimit.X.Assembly
import SqrtLimit.DirMeas

/-!
# Node X4: the box of `CutsStatement` in the coordinate of the piece

The hypotheses of `CutsStatement` live in the gnomonic chart, the piece in Archimedes' chart. In a flat box both charts,
in units of the piece, differ by at most `1` (`exists_sph_near`), so no change of variables is needed. The off-middle part
of the piece lies in the off-middle part of the box (`side_sub_box`). `dirDefect` is the integrand of the orientation
defect in units of the piece.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate Pointwise

namespace Paper3.SqrtLimit.X.CutsAux

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoOf)
open Paper3.SqrtUpper.P1 (Frame rad rad_sq rad_pos)
open Paper3.SqrtUpper.A (gnomF normSq_eq inner_gnomF_u inner_gnomF_v)

/-! ## The two charts -/

theorem inv_sqrt_lower {s : ℝ} (hs : 0 ≤ s) : 1 - s / 2 ≤ (√(1 + s))⁻¹ ∧ (√(1 + s))⁻¹ ≤ 1 := by
  have h0 : 0 < √(1 + s) := Real.sqrt_pos.2 (by linarith)
  have h1 : √(1 + s) ≤ 1 + s / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  constructor
  · rw [← one_div, le_div_iff₀ h0]
    nlinarith [mul_nonneg hs h0.le, mul_nonneg hs hs, mul_nonneg hs (sub_nonneg.2 h1)]
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))

theorem abs_arctan_sub (x : ℝ) : |arctan x - x| ≤ |x| ^ 3 := by
  have key : ∀ x : ℝ, 0 ≤ x → |arctan x - x| ≤ x ^ 3 := by
    intro x hx
    have h1 : 0 ≤ arctan x := Real.arctan_nonneg.2 hx
    have h2 : arctan x ≤ x := by
      have := Real.le_tan h1 (Real.arctan_lt_pi_div_two x)
      rwa [Real.tan_arctan] at this
    have h3 : x * (√(1 + x ^ 2))⁻¹ ≤ arctan x := by
      have := Real.sin_le h1
      rwa [Real.sin_arctan, div_eq_mul_inv] at this
    have h4 := (inv_sqrt_lower (sq_nonneg x)).1
    have h5 : x * (1 - x ^ 2 / 2) ≤ x * (√(1 + x ^ 2))⁻¹ := by gcongr
    have h6 : 0 ≤ x ^ 3 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · have := key (-x) (by linarith)
    rw [Real.arctan_neg] at this
    rw [abs_of_nonpos hx, ← abs_neg]
    convert this using 2; ring

/-- The gnomonic chart in Archimedes' coordinate. -/
theorem Ψ_of_gnomF (F : Frame) (z : ℂ) : F.Ψ ⟨arctan z.re, z.im * (√(1 + ‖z‖ ^ 2))⁻¹⟩ = gnomF F z := by
  have hn := normSq_eq z
  have h0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 h0
  have h2 : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt h0.le
  have h3 : 0 < √(1 + z.re ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h4 : √(1 + z.re ^ 2) ^ 2 = 1 + z.re ^ 2 := Real.sq_sqrt (by positivity)
  have hr : rad (z.im * (√(1 + ‖z‖ ^ 2))⁻¹) = √(1 + z.re ^ 2) * (√(1 + ‖z‖ ^ 2))⁻¹ := by
    rw [rad, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    rw [h2, h4, hn]; ring
  unfold Frame.Ψ gnomF
  dsimp only
  rw [hr, Real.cos_arctan, Real.sin_arctan]
  congr 2
  · congr 1; field_simp
  · congr 1; field_simp
  · rw [mul_comm]

/-- In a flat box the gnomonic point `tN w'` is the point `sph w` with `‖w − w'‖ ≤ 1`. -/
theorem exists_sph_near (F : Frame) {N : ℕ} {l : ℝ} (ht : 0 < tN N) (hl3 : 4 * l ^ 3 ≤ tN N) {w' : ℂ}
    (h1 : |tN N * w'.re| ≤ l) (h2 : |tN N * w'.im| ≤ l) :
    ∃ w : ℂ, ‖w - w'‖ ≤ 1 ∧ gnomF F ((tN N : ℂ) * w') = sph F N w := by
  set t := tN N with ht'
  set z : ℂ := (t : ℂ) * w' with hz
  have hre : z.re = t * w'.re := by simp [hz]
  have him : z.im = t * w'.im := by simp [hz]
  rw [← hre] at h1
  rw [← him] at h2
  have hl0 : 0 ≤ l := (abs_nonneg _).trans h1
  set h : ℂ := ⟨arctan z.re, z.im * (√(1 + ‖z‖ ^ 2))⁻¹⟩ with hh
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨h / t, ?_, ?_⟩
  · have e : h / t - w' = (h - z) / t := by rw [hz]; field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_one ht]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |(h - z).re| ≤ l ^ 3 :=
      (abs_arctan_sub z.re).trans (pow_le_pow_left₀ (abs_nonneg _) h1 3)
    have hs : ‖z‖ ^ 2 ≤ 2 * l ^ 2 := by
      rw [normSq_eq, ← sq_abs z.re, ← sq_abs z.im]
      have a1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have a2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith
    obtain ⟨b1, b2⟩ := inv_sqrt_lower (sq_nonneg ‖z‖)
    have e2 : |(h - z).im| ≤ l ^ 3 := by
      have e3 : (h - z).im = z.im * ((√(1 + ‖z‖ ^ 2))⁻¹ - 1) := by
        rw [Complex.sub_im, hh]; ring
      rw [e3, abs_mul]
      have e4 : |(√(1 + ‖z‖ ^ 2))⁻¹ - 1| ≤ l ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      calc |z.im| * |(√(1 + ‖z‖ ^ 2))⁻¹ - 1| ≤ l * l ^ 2 := by gcongr
        _ = l ^ 3 := by ring
    have : 0 ≤ l ^ 3 := by positivity
    linarith
  · rw [sph, mul_div_cancel₀ _ ht0, hh, Ψ_of_gnomF]

/-- The part of the piece off the middle strip lies in the part of the box off the middle strip. -/
theorem side_sub_box (F : Frame) {N : ℕ} {a l L : ℝ} (ht : 0 < tN N) (hL : L = l / tN N - 1) (hl : 0 < l)
    (hl1 : l ≤ 1 / 2) (hl3 : 4 * l ^ 3 ≤ tN N) (ha : 0 < a) (ha1 : a ≤ 1 / 2) {Ω : Set ℂ}
    (hΩ : Ω ⊆ recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L) (hΩ' : ∀ w ∈ Ω, a * (L + 1) / 4 ≤ |w.re|) :
    {y : Point | ∃ w ∈ Ω, sph F N w = (y : Space)} ⊆ boxS F (a * l / 4) (2 * a * l) l := by
  rintro y ⟨w, hw, hwy⟩
  obtain ⟨z, -, h2, h3, h4, h5⟩ := rect_sub_box F ht hL hl hl1 hl3 ha ha1 ⟨w, hΩ hw, hwy⟩
  refine ⟨z, ?_, h2, h3, h4, h5⟩
  obtain ⟨b1, b2, -, -⟩ := hΩ hw
  have hltL : l = tN N * (L + 1) := by rw [hL]; field_simp; ring
  set u : ℂ := (tN N : ℂ) * w with hu
  have hre : u.re = tN N * w.re := by simp [hu]
  have hx : |u.re| ≤ 1 := by
    rw [hre, abs_mul, abs_of_pos ht]
    have c1 : |w.re| ≤ 3 / 2 * a * L := abs_le.2 ⟨by linarith, b2⟩
    have c2 : 0 ≤ L := by
      by_contra hneg
      push Not at hneg
      have : 3 / 2 * a * L < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      linarith [abs_nonneg w.re]
    have c3 : 3 / 2 * a * L ≤ L + 1 := by nlinarith
    calc tN N * |w.re| ≤ tN N * (L + 1) := by gcongr; linarith
      _ ≤ 1 := by rw [← hltL]; linarith
  have hx2 : |u.re| < π / 2 := lt_of_le_of_lt hx (by linarith [pi_gt_three])
  have hc : 0 < cos u.re := Real.cos_pos_of_mem_Ioo (abs_lt.1 hx2)
  -- compare the components along `u` and `v`
  have e : gnomF F z = F.Ψ u := h5.trans hwy.symm
  have e1 := inner_gnomF_u F z
  have e2 := inner_gnomF_v F z
  rw [e, F.inner_Ψ_u] at e1
  rw [e, F.inner_Ψ_v, ← e1] at e2
  have h0 : 0 < rad u.im * cos u.re := by
    rw [e1]; exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr : rad u.im ≠ 0 := left_ne_zero_of_mul h0.ne'
  have hz : z.re = tan u.re := by
    rw [tan_eq_sin_div_cos, eq_div_iff hc.ne']
    apply mul_left_cancel₀ hr
    linear_combination -e2
  have key : |u.re| ≤ |tan u.re| := by
    have h := Real.le_tan (abs_nonneg u.re) hx2
    rcases abs_cases u.re with ⟨h', -⟩ | ⟨h', -⟩
    · rw [h'] at h ⊢; exact h.trans (le_abs_self _)
    · rw [h', Real.tan_neg] at h; rw [h']; exact h.trans (neg_le_abs _)
  rw [hz]
  refine le_trans ?_ key
  rw [hre, abs_mul, abs_of_pos ht, hltL]
  calc a * (tN N * (L + 1)) / 4 = tN N * (a * (L + 1) / 4) := by ring
    _ ≤ _ := by gcongr; exact hΩ' w hw

/-! ## The orientation defect in units of the piece -/

variable {N : ℕ}

/-- The integrand of the orientation defect in units of the piece. -/
def dirDefect (X : Configuration N) (F : Frame) (β : ℝ) (w : ℂ) : ℝ :=
  ‖dir6 X F (gnomF F ((tN N : ℂ) * w)) - Complex.exp ((6 * β : ℝ) * Complex.I)‖

theorem dirDefect_nonneg (X : Configuration N) (F : Frame) (β : ℝ) (w : ℂ) : 0 ≤ dirDefect X F β w := norm_nonneg _

theorem integrableOn_dirDefect (X : Configuration N) (F : Frame) (β : ℝ) {S : Set ℂ} (hS : volume S ≠ ⊤) :
    IntegrableOn (dirDefect X F β) S := by
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F
  refine Measure.integrableOn_of_bounded (M := M + ‖Complex.exp ((6 * β : ℝ) * Complex.I)‖) hS
    (((measurable_dir6_gnomF X F).comp (measurable_const.mul measurable_id)).sub_const _).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (dirDefect_nonneg _ _ _ _)]
  exact (norm_sub_le _ _).trans (by gcongr; exact hM _)

theorem integral_dirDefect (X : Configuration N) (F : Frame) (β : ℝ) (ht : 0 < tN N) (x₀ x₁ L : ℝ) :
    tN N ^ 2 * ∫ w in recC x₀ x₁ 0 L, dirDefect X F β w =
      ∫ z in rectC (tN N * x₀) (tN N * x₁) (tN N * L),
        ‖dir6 X F (gnomF F z) - Complex.exp ((6 * β : ℝ) * Complex.I)‖ := by
  have h := Measure.setIntegral_comp_smul (volume : Measure ℂ)
    (fun z => ‖dir6 X F (gnomF F z) - Complex.exp ((6 * β : ℝ) * Complex.I)‖) (recC x₀ x₁ 0 L) ht.ne'
  have hs : tN N • recC x₀ x₁ 0 L = rectC (tN N * x₀) (tN N * x₁) (tN N * L) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    simp only [recC, rectC, mem_setOf_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht, inv_mul_le_iff₀ ht, le_inv_mul_iff₀ ht, inv_mul_le_iff₀ ht, mul_zero]
  rw [hs, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul] at h
  have e : ∫ w in recC x₀ x₁ 0 L, dirDefect X F β w = (tN N ^ 2)⁻¹ * ∫ z in rectC (tN N * x₀) (tN N * x₁) (tN N * L),
        ‖dir6 X F (gnomF F z) - Complex.exp ((6 * β : ℝ) * Complex.I)‖ := by
    rw [← h]; simp only [dirDefect, Complex.real_smul]
  rw [e, mul_inv_cancel_left₀ (by positivity)]

end Paper3.SqrtLimit.X.CutsAux
