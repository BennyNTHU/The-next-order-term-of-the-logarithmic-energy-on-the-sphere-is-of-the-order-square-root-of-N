import SqrtLimit.X.Excellent.Weak
import SqrtLimit.X.Excellent.LatPot

/-!
# X3, part 9: the lattice potential without its poles

`hg α o I = latZ + Σ_{m ∈ I} log |w − l_m|`, extended to the lattice points. Near the lattice points of `I` it is of
class `C²` with Laplacian `2π` (`hg_contDiffAt`, `hg_lap`), and `∇hg = latE + Σ ∇log |w − l_m|` off the lattice
(`hg_grad`).
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate Laplacian

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Triangular SphericalLogEnergy.Sector.Stationarity

theorem lp_inj {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : lp α o m = lp α o m') : m = m' := by
  have h1 := norm_lp_sub α o m m'
  rw [h, sub_self, norm_zero] at h1
  have h2 : (Nq (m - m') : ℝ) = 0 := by
    have := spacing_pos
    have h3 : spacing ^ 2 * (Nq (m - m') : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  have h3 : Nq (m - m') = 0 := by exact_mod_cast h2
  unfold Nq at h3
  have a : (m - m').1 = 0 := by nlinarith [sq_nonneg ((m - m').1 + 2 * (m - m').2), sq_nonneg (m - m').1]
  have b : (m - m').2 = 0 := by nlinarith [sq_nonneg ((m - m').2 + 2 * (m - m').1), sq_nonneg (m - m').2]
  exact sub_eq_zero.1 (Prod.ext a b)

theorem lp_sep {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : m ≠ m') : spacing ≤ ‖lp α o m - lp α o m'‖ := by
  have h1 := norm_lp_sub α o m m'
  have h2 : (1 : ℝ) ≤ Nq (m - m') := by
    have h3 : 0 ≤ Nq (m - m') := by unfold Nq; nlinarith [sq_nonneg ((m - m').1 + 2 * (m - m').2), sq_nonneg (m - m').1]
    have h4 : Nq (m - m') ≠ 0 := by
      intro h5
      rw [h5, Int.cast_zero, mul_zero] at h1
      exact h (lp_inj (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))))
    exact_mod_cast (by omega : 1 ≤ Nq (m - m'))
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [h1]; exact le_mul_of_one_le_right (sq_nonneg _) h2

theorem lp_ne {α : ℝ} {o w : ℂ} {m m' : ℤ × ℤ} (h : ‖w - lp α o m‖ < spacing) (hm : m' ≠ m) : w ≠ lp α o m' := by
  rintro rfl
  exact absurd (lp_sep (α := α) (o := o) hm) (not_le.2 h)

open Classical in
/-- The local formula. -/
def hm (α : ℝ) (o : ℂ) (I : Finset (ℤ × ℤ)) (m : ℤ × ℤ) (w : ℂ) : ℝ :=
  Hr (fr α o m w) - vertexValue + ∑ m' ∈ I.erase m, log ‖w - lp α o m'‖

open Classical in
def hg (α : ℝ) (o : ℂ) (I : Finset (ℤ × ℤ)) (w : ℂ) : ℝ :=
  if h : ∃ m, lp α o m = w then hm α o I h.choose w else latZ α o w + ∑ m ∈ I, log ‖w - lp α o m‖

section
variable {α : ℝ} {o : ℂ} {I : Finset (ℤ × ℤ)} {m : ℤ × ℤ} (hmI : m ∈ I) {w : ℂ} (hw : ‖w - lp α o m‖ < spacing)
include hw

theorem not_lat_of (h0 : w ≠ lp α o m) : ¬ ∃ m', lp α o m' = w := by
  rintro ⟨m', rfl⟩
  by_cases h : m' = m
  · exact h0 (by rw [h])
  · exact lp_ne hw h rfl

theorem hg_off (h0 : w ≠ lp α o m) : hg α o I w = latZ α o w + ∑ m ∈ I, log ‖w - lp α o m‖ := by
  unfold hg; rw [dif_neg (not_lat_of hw h0)]

include hmI

theorem hg_eq : hg α o I w = hm α o I m w := by
  classical
  by_cases h0 : w = lp α o m
  · have h : ∃ m, lp α o m = w := ⟨m, h0.symm⟩
    have h1 : h.choose = m := lp_inj (h.choose_spec.trans h0)
    unfold hg; rw [dif_pos h, h1]
  · have hn : 0 < ‖w - lp α o m‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    rw [hg_off hw h0, latZ_fr hn hw, hm, ← Finset.add_sum_erase _ _ hmI,
      theta_eq_Hr (norm_pos_iff.1 (by rwa [norm_fr])) (by rwa [norm_fr]), norm_fr]
    ring

theorem hg_ev : hg α o I =ᶠ[𝓝 w] hm α o I m := by
  have : ∀ᶠ y in 𝓝 w, ‖y - lp α o m‖ < spacing :=
    (by fun_prop : Continuous fun y : ℂ => ‖y - lp α o m‖).continuousAt.eventually (gt_mem_nhds hw)
  filter_upwards [this] with y hy using hg_eq hmI hy

omit hmI in
/-- The harmonic part and the quadratic part. -/
theorem hm_split : ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicAt H w ∧
    hm α o I m = (fun y => π / 2 * ‖y - lp α o m‖ ^ 2) + H := by
  classical
  have h1 : InnerProductSpace.HarmonicAt (fun y => (harmonicField (fr α o m y)).re) w := by
    refine AnalyticAt.harmonicAt_re (f := fun y => harmonicField (fr α o m y)) ?_
    have h2 : AnalyticAt ℂ harmonicField (fr α o m w) := stationarity_field_analytic (by rwa [norm_fr])
    refine h2.comp ?_
    unfold fr; fun_prop
  have h2 : ∀ J : Finset (ℤ × ℤ), m ∉ J → InnerProductSpace.HarmonicAt (fun y => ∑ m' ∈ J, log ‖y - lp α o m'‖) w := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp
    | insert a J ha ih =>
      intro hJ
      simp only [Finset.sum_insert ha]
      have h3 : InnerProductSpace.HarmonicAt (fun y => log ‖y - lp α o a‖) w :=
        AnalyticAt.harmonicAt_log_norm (f := fun y => y - lp α o a) (by fun_prop)
          (sub_ne_zero.2 (lp_ne hw fun e => hJ (by rw [← e]; exact Finset.mem_insert_self _ _)))
      exact h3.add (ih fun h => hJ (Finset.mem_insert_of_mem h))
  have h3 := (InnerProductSpace.harmonicAt_const (x := w) (etaConstant - vertexValue)).add (h1.add (h2 _ (Finset.notMem_erase m I)))
  refine ⟨_, h3, ?_⟩
  funext y
  simp only [hm, Hr, norm_fr, Pi.add_apply]
  ring

theorem hg_contDiffAt : ContDiffAt ℝ 2 (hg α o I) w := by
  obtain ⟨H, h1, h2⟩ := hm_split hw
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hg_ev hmI hw)
  rw [h2]
  have : ContDiff ℝ 2 fun y : ℂ => π / 2 * ‖y - lp α o m‖ ^ 2 := by
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  exact this.contDiffAt.add h1.1

theorem hg_lap : (Δ (hg α o I)) w = 2 * π := by
  obtain ⟨H, h1, h2⟩ := hm_split hw
  rw [(InnerProductSpace.laplacian_congr_nhds (hg_ev hmI hw)).eq_of_nhds, h2]
  have h3 : ContDiff ℝ 2 fun y : ℂ => π / 2 * ‖y - lp α o m‖ ^ 2 := by
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  rw [h3.contDiffAt.laplacian_add h1.1, h1.2.eq_of_nhds, Pi.zero_apply, add_zero, lap_eq h3.contDiffAt]
  have h4 (y v : ℂ) : fderiv ℝ (fun y : ℂ => π / 2 * ‖y - lp α o m‖ ^ 2) y v = π * ⟪y - lp α o m, v⟫_ℝ := by
    have h5 : HasFDerivAt (fun y : ℂ => ‖y - lp α o m‖ ^ 2) (2 • (innerSL ℝ (y - lp α o m))) y := by
      have := HasFDerivAt.comp (g := fun x : ℂ => ‖x‖ ^ 2) y (hasStrictFDerivAt_norm_sq (y - lp α o m)).hasFDerivAt
        ((hasFDerivAt_id y).sub_const (lp α o m))
      exact this.congr_fderiv (by ext; simp)
    rw [(h5.const_mul (π / 2)).fderiv]
    simp; ring
  have h6 (v : ℂ) : fderiv ℝ (fun y => fderiv ℝ (fun y : ℂ => π / 2 * ‖y - lp α o m‖ ^ 2) y v) w v = π * ‖v‖ ^ 2 := by
    simp only [h4]
    have h7 : HasFDerivAt (fun y : ℂ => ⟪y - lp α o m, v⟫_ℝ) (innerSL ℝ v) w := by
      have := ((innerSL ℝ v).hasFDerivAt (x := w - lp α o m)).comp w ((hasFDerivAt_id w).sub_const (lp α o m))
      refine (this.congr_fderiv (by ext; simp)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [real_inner_comm]
    rw [(h7.const_mul π).fderiv]
    simp
  rw [h6, h6]; simp; ring

end

/-! ## The gradient -/

theorem theta_diff {z : ℂ} (hz : z ∉ Triangular.lattice) : DifferentiableAt ℝ thetaPotential z := by
  have h := thetaPotential_harmonicPart (z := z) (mt (thetaRatio_zero_iff z).1 hz)
  have h1 : DifferentiableAt ℝ (fun w : ℂ => thetaPotential w - π * w.im ^ 2) z := h.1.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun w : ℂ => π * w.im ^ 2) z :=
    ((Complex.imCLM.differentiableAt (x := z)).pow 2).const_mul π
  have := h1.add h2
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp

theorem latZ_grad {α : ℝ} {o w : ℂ} (hw : Complex.exp (-(α * Complex.I)) * (w - o) ∉ Triangular.lattice) :
    HasGradientAt (latZ α o) (latE α o w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set k := Complex.exp (-(α * Complex.I)) with hk
  have h1 : HasFDerivAt (fun w : ℂ => k * (w - o)) (ContinuousLinearMap.mul ℝ ℂ k) w := by
    have := ((ContinuousLinearMap.mul ℝ ℂ k).hasFDerivAt (x := w - o)).comp w ((hasFDerivAt_id w).sub_const o)
    exact this.congr_fderiv (by ext; simp)
  have h2 := ((theta_diff hw).hasFDerivAt.comp w h1).sub_const vertexValue
  refine h2.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, latE, ← hk]
  have e1 : fderiv ℝ thetaPotential (k * (w - o)) (k * v) = ⟪gradient thetaPotential (k * (w - o)), k * v⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  change fderiv ℝ thetaPotential (k * (w - o)) (k * v) = _
  rw [e1]
  set g := gradient thetaPotential (k * (w - o))
  change ((k * v) * conj g).re = (v * conj (Complex.exp (α * Complex.I) * g)).re
  have e2 : conj (Complex.exp (α * Complex.I)) = k := by
    rw [hk, ← Complex.exp_conj]; simp
  rw [map_mul, e2]; ring_nf

theorem hg_grad {α : ℝ} {o : ℂ} {I : Finset (ℤ × ℤ)} {m : ℤ × ℤ} {w : ℂ} (hw : ‖w - lp α o m‖ < spacing)
    (h0 : w ≠ lp α o m) : gradient (hg α o I) w = latE α o w + ∑ m ∈ I, polU (lp α o m) w := by
  have hn : 0 < ‖w - lp α o m‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have h1 : hg α o I =ᶠ[𝓝 w] fun w => latZ α o w + ∑ m ∈ I, log ‖w - lp α o m‖ := by
    have : ∀ᶠ y in 𝓝 w, ‖y - lp α o m‖ < spacing :=
      (by fun_prop : Continuous fun y : ℂ => ‖y - lp α o m‖).continuousAt.eventually (gt_mem_nhds hw)
    filter_upwards [this, isOpen_ne.mem_nhds h0] with y hy hy0 using hg_off hy hy0
  rw [grad_congr h1]
  apply HasGradientAt.gradient
  have h2 := latZ_grad (α := α) (o := o) (w := w) (by
    rw [fr_eq α o m]; exact (theta_add (fr_not_lat hn hw) (latt_mem _ _)).1)
  rw [hasGradientAt_iff_hasFDerivAt] at h2 ⊢
  rw [map_add, map_sum]
  refine h2.add (HasFDerivAt.fun_sum fun m' _ => hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_log ?_))
  by_cases h : m' = m
  · rw [h]; exact h0
  · exact lp_ne hw h

end Paper3.SqrtLimit.X.ExcAux
