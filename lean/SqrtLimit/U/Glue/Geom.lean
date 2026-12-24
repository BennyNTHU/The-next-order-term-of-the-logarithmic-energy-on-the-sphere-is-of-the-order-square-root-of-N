import SqrtLimit.U.Defs
import SqrtUpper.C.CellBasic
import SqrtUpper.P1.Hexagon

/-!
# `GlueProp`, part 6: geometry of the wall chart and of cells

`wall_near`: a point of `S²` near `wallChart F z` is `wallChart F z'` with `z'` near `z`. `arc` is `1`-Lipschitz. The
image of a chart of strain `≤ 1/2` has diameter `≤ 2ρ` (`chart_diam`) and is connected.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoOf hexAt CellChart)
open Paper3.SqrtUpper.P1 (Frame rad)
open Paper3.SqrtUpper.A3 (wallChart negI_im negI_re norm_wall inner_wall_w)

theorem wall_eq (F : Frame) (z : ℂ) :
    wallChart F z = (rad z.re * cos z.im) • F.u + (rad z.re * sin z.im) • F.v + (-z.re) • F.w := by
  rw [wallChart, Paper3.SqrtUpper.P1.Frame.Ψ, negI_im, negI_re, rad, neg_sq]; rfl

theorem rad_zero : rad 0 = 1 := by simp [rad]

theorem arc_eq (F : Frame) (t : ℝ) : arc F t = cos t • F.u + sin t • F.v + (0 : ℝ) • F.w := by
  rw [arc, wall_eq]; simp [rad_zero]

theorem norm_arc (F : Frame) (t : ℝ) : ‖arc F t‖ = 1 := by
  rw [arc]; exact norm_wall F (by simp)

theorem inner_arc_w (F : Frame) (t : ℝ) : ⟪F.w, arc F t⟫_ℝ = 0 := by
  rw [real_inner_comm, arc, inner_wall_w]; simp

theorem arc_lip (F : Frame) (t t' : ℝ) : ‖arc F t - arc F t'‖ ≤ |t - t'| := by
  have e : arc F t - arc F t' = (cos t - cos t') • F.u + (sin t - sin t') • F.v + (0 : ℝ) • F.w := by
    rw [arc_eq, arc_eq, sub_smul, sub_smul]; simp; abel
  have h : ‖arc F t - arc F t'‖ ^ 2 ≤ |t - t'| ^ 2 := by
    rw [e, F.norm_comb, sq_abs]
    have h1 := one_sub_sq_div_two_le_cos (x := t - t')
    rw [cos_sub] at h1
    nlinarith [sin_sq_add_cos_sq t, sin_sq_add_cos_sq t']
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp h

theorem continuous_arc (F : Frame) : Continuous (arc F) := by
  have : arc F = fun t => cos t • F.u + sin t • F.v + (0 : ℝ) • F.w := funext (arc_eq F)
  rw [this]; fun_prop

/-- The arc as a curve in `Point`. -/
def arcP (F : Frame) (t : ℝ) : Point := ⟨arc F t, by simp [norm_arc]⟩

theorem continuous_arcP (F : Frame) : Continuous (arcP F) := (continuous_arc F).subtype_mk _

theorem wall_lip (F : Frame) {z z' : ℂ} (h : |z.re| ≤ 1 / 2) (h' : |z'.re| ≤ 1 / 2) :
    ‖wallChart F z - wallChart F z'‖ ≤ 3 / 2 * ‖z - z'‖ := by
  have := F.lipschitz_Ψ (z := -Complex.I * z) (z' := -Complex.I * z') (by rw [negI_im, abs_neg]; exact h)
    (by rw [negI_im, abs_neg]; exact h')
  rw [← mul_sub, norm_mul] at this
  rw [norm_neg, Complex.norm_I, one_mul] at this
  exact this

/-- A point near `wallChart F z` has coordinates near `z`. -/
theorem wall_near (F : Frame) {z : ℂ} (hz : |z.re| ≤ 1 / 8) {P : Space} (hP : ‖P‖ = 1) {d : ℝ}
    (hd : ‖P - wallChart F z‖ ≤ d) (hd1 : d ≤ 1 / 20) :
    ∃ z' : ℂ, wallChart F z' = P ∧ |z'.re - z.re| ≤ d ∧ |z'.im - z.im| ≤ 2 * d := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  set s := z.im with hs
  -- the frame turned by `s` about `w`
  let Fs : Frame := Paper3.SqrtUpper.A.Frame.ofOrtho
    (cos s • F.u + sin s • F.v + (0 : ℝ) • F.w) ((-sin s) • F.u + cos s • F.v + (0 : ℝ) • F.w)
    ((0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w)
    (by rw [real_inner_self_eq_norm_sq, F.norm_comb]; linear_combination sin_sq_add_cos_sq s)
    (by rw [real_inner_self_eq_norm_sq, F.norm_comb]; linear_combination sin_sq_add_cos_sq s)
    (by rw [real_inner_self_eq_norm_sq, F.norm_comb]; norm_num)
    (by simp only [inner_add_right, inner_smul_right, F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]; ring)
    (by simp only [inner_add_right, inner_smul_right, F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]; ring)
    (by simp only [inner_add_right, inner_smul_right, F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]; ring)
    (by rw [F.triple_comb]; linear_combination sin_sq_add_cos_sq s)
  have eu : Fs.u = cos s • F.u + sin s • F.v + (0 : ℝ) • F.w := rfl
  have ev : Fs.v = (-sin s) • F.u + cos s • F.v + (0 : ℝ) • F.w := rfl
  have ew : Fs.w = F.w := by
    show (0 : ℝ) • F.u + (0 : ℝ) • F.v + (1 : ℝ) • F.w = F.w
    simp
  set Q := wallChart F z with hQ
  have hrad : rad z.re ≥ 97 / 100 := by
    rw [ge_iff_le, rad]; apply le_sqrt_of_sq_le
    have : z.re ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    linarith
  have qu : ⟪Q, Fs.u⟫_ℝ = rad z.re := by
    rw [hQ, wall_eq, eu]
    simp only [inner_add_right, inner_smul_right, F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]
    linear_combination rad z.re * sin_sq_add_cos_sq s
  have qv : ⟪Q, Fs.v⟫_ℝ = 0 := by
    rw [hQ, wall_eq, ev]
    simp only [inner_add_right, inner_smul_right, F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]
    ring
  have near : ∀ y : Space, ‖y‖ = 1 → |⟪P, y⟫_ℝ - ⟪Q, y⟫_ℝ| ≤ d := by
    intro y hy
    rw [← inner_sub_left]
    have := abs_real_inner_le_norm (P - Q) y
    rw [hy, mul_one] at this; exact this.trans hd
  have n1 : ∀ x : Space, ⟪x, x⟫_ℝ = 1 → ‖x‖ = 1 := by
    intro x h; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg x]
  have pu := near _ (n1 _ Fs.uu)
  have pv := near _ (n1 _ Fs.vv)
  have pw := near _ (n1 _ Fs.ww)
  rw [qu] at pu; rw [qv, sub_zero] at pv
  have pu' : 9 / 10 ≤ ⟪P, Fs.u⟫_ℝ := by have := (abs_le.mp pu).1; linarith
  obtain ⟨ζ, h1, h2, h3⟩ := Fs.exists_preimage hP (by linarith)
  have h3' : |ζ.re| ≤ 2 * d := by
    refine h3.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := pi_lt_d2
    nlinarith [abs_nonneg ⟪P, Fs.v⟫_ℝ]
  refine ⟨⟨-ζ.im, ζ.re + s⟩, ?_, ?_, ?_⟩
  · rw [← h1, wall_eq, Paper3.SqrtUpper.P1.Frame.Ψ, eu, ev, ew]
    simp only [cos_add, sin_add]
    rw [show rad (-ζ.im) = rad ζ.im by simp [rad]]
    module
  · rw [ew] at h2 pw
    have hQw : ⟪Q, F.w⟫_ℝ = -z.re := inner_wall_w F z
    rw [hQw] at pw
    show |-ζ.im - z.re| ≤ d
    rw [h2, abs_sub_comm]
    rw [show z.re - -⟪P, F.w⟫_ℝ = ⟪P, F.w⟫_ℝ - -z.re by ring]
    exact pw
  · show |ζ.re + s - s| ≤ 2 * d
    rw [add_sub_cancel_right]; exact h3'

/-! ### Cells -/

variable {A : ℝ}

theorem chart_diam (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 2) {y y' : Point} (hy : y ∈ c.image)
    (hy' : y' ∈ c.image) : ‖(y : Space) - y'‖ ≤ 2 * rhoOf A := by
  obtain ⟨z, hz, h⟩ := hy
  obtain ⟨z', hz', h'⟩ := hy'
  have hconv := SqrtUpper.C.hexAt_convex hA c.p
  have hb : ∀ x ∈ hexAt A c.p, ‖fderiv ℝ c.Ψ x‖ ≤ 5 / 4 := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h1 := (abs_le.mp (c.strain x hx v)).2
    have h2 : ‖fderiv ℝ c.Ψ x v‖ ^ 2 ≤ (5 / 4 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => SqrtUpper.C.differentiableAt_Ψ c (c.hex_subset hx)) hb hz' hz
  rw [h, h'] at h1
  have h2 := SqrtUpper.P1.norm_sub_le_of_mem_hexAt hA hz
  have h3 := SqrtUpper.P1.norm_sub_le_of_mem_hexAt hA hz'
  have h4 : ‖z - z'‖ ≤ ‖z - c.p‖ + ‖z' - c.p‖ := by
    rw [show z - z' = (z - c.p) - (z' - c.p) by ring]; exact norm_sub_le _ _
  linarith

theorem image_preconnected (hA : 0 < A) (c : CellChart A) : IsPreconnected c.image := by
  rw [SqrtUpper.C.image_eq]
  exact (SqrtUpper.C.hexAt_convex hA c.p).isPreconnected.image _ ((SqrtUpper.C.continuousOn_toPoint c).mono c.hex_subset)

theorem image_nonempty (c : CellChart A) : c.image.Nonempty :=
  ⟨_, SqrtUpper.C.toPoint_mem_image c (SqrtUpper.C.center_mem_hexAt c.p)⟩

/-- A connected set that meets one of finitely many disjoint open sets and is covered by them lies in it. -/
theorem subset_of_connected {ι : Type*} {S : Set Point} (hS : IsPreconnected S) (Ω : ι → Set Point)
    (hO : ∀ i, IsOpen (Ω i)) (hd : ∀ i i', i ≠ i' → Disjoint (Ω i) (Ω i')) {i : ι} (hi : (S ∩ Ω i).Nonempty)
    (hc : ∀ y ∈ S, ∃ i, y ∈ Ω i) : S ⊆ Ω i := by
  refine hS.subset_left_of_subset_union (hO i) (isOpen_iUnion fun i' => isOpen_iUnion fun _ : i ≠ i' => hO i')
    ?_ ?_ hi
  · rw [Set.disjoint_iUnion_right]; intro i'
    rw [Set.disjoint_iUnion_right]; exact fun h => hd i i' h
  · intro y hy
    obtain ⟨i', hy'⟩ := hc y hy
    by_cases h : i = i'
    · left; rw [h]; exact hy'
    · right; exact mem_iUnion₂.mpr ⟨i', h, hy'⟩

end Paper3.SqrtLimit.U.GlueAux
