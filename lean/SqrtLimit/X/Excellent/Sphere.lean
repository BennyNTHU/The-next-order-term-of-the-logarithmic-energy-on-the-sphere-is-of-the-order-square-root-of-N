import SqrtLimit.X.Excellent.Facet
import SqrtLimit.X.Excellent.Plane
import SqrtLimit.X.Assembly
import SqrtLimit.O.Mass

/-!
# X3, part 4: the chart on a small box, and the cell coordinates

* `sph_lin`: `sph F N` is `t·(isometry)` up to a relative error `6θ` on the disk `|t w| ≤ θ`, `t = tN N`.
* `exists_preim`: points of the sphere near the box have coordinates.
* `site`, `site_metric`: norms and distances of the effective sites of `x_i` and of `flatCoordinate` agree with chordal
  distances divided by `t`, up to `100 t²`.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (rhoN rhoOf rhoN_pos)
open Paper3.SqrtUpper.P1 (Frame rad rad' rad_sq rad_pos)

variable {N : ℕ}

/-- The isometry `v ↦ v₁ F.v + v₂ F.w`. -/
def Lf (F : Frame) (v : ℂ) : Space := (0 : ℝ) • F.u + v.re • F.v + v.im • F.w

theorem norm_Lf (F : Frame) (v : ℂ) : ‖Lf F v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Lf, F.norm_comb, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- `Lf F` as a continuous linear map. -/
def LfL (F : Frame) : ℂ →L[ℝ] Space := Complex.reCLM.smulRight F.v + Complex.imCLM.smulRight F.w

theorem LfL_apply (F : Frame) (v : ℂ) : LfL F v = Lf F v := by simp [LfL, Lf]

theorem Ψ_lin (F : Frame) {θ : ℝ} (hθ : θ ≤ 1 / 10) {z z' : ℂ} (hz : ‖z‖ ≤ θ) (hz' : ‖z'‖ ≤ θ) :
    ‖F.Ψ z - F.Ψ z' - Lf F (z - z')‖ ≤ 6 * θ * ‖z - z'‖ := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hz
  have h := (convex_closedBall (0 : ℂ) θ).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun z => F.Ψ z - LfL F z) (f' := fun z => F.dΨ z - LfL F) (C := 6 * θ) (x := z') (y := z) (fun y hy => ?_)
    (fun y hy => ?_) (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hz)
  · simp only [LfL_apply] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [← LfL_apply, map_sub, LfL_apply, LfL_apply]; abel
  · have hy' : |y.im| < 1 := ((Complex.abs_im_le_norm y).trans (mem_closedBall_zero_iff.1 hy)).trans_lt (by linarith)
    exact ((F.hasFDerivAt_Ψ hy').sub (LfL F).hasFDerivAt).hasFDerivWithinAt
  · have hy1 := mem_closedBall_zero_iff.1 hy
    have hyi := (Complex.abs_im_le_norm y).trans hy1
    have hyr := (Complex.abs_re_le_norm y).trans hy1
    have hy' : |y.im| < 1 := hyi.trans_lt (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hr0 := rad_pos hy'
    have hr2 := rad_sq hy'
    have him2 : y.im ^ 2 ≤ θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyi 2
    have hr1 : rad y.im ≤ 1 := by nlinarith [sq_nonneg y.im]
    have hrl : 1 - θ ^ 2 ≤ rad y.im := by nlinarith
    have hθ2 : θ ^ 2 ≤ θ / 10 := by nlinarith
    have hs : |sin y.re| ≤ θ := (Real.abs_sin_le_abs).trans hyr
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := y.re)
    have hre2 : y.re ^ 2 ≤ θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyr 2
    have hc2 := Real.cos_le_one y.re
    have hr' : |rad' y.im| ≤ 2 * θ := by
      unfold rad'
      rw [abs_div, abs_neg, abs_of_pos hr0, div_le_iff₀ hr0]; nlinarith [abs_nonneg y.im]
    have e : (F.dΨ y - LfL F) v = (-(rad y.im * sin y.re) * v.re + rad' y.im * cos y.re * v.im) • F.u +
        ((rad y.im * cos y.re - 1) * v.re + rad' y.im * sin y.re * v.im) • F.v + (0 : ℝ) • F.w := by
      rw [sub_apply, F.dΨ_apply, LfL_apply, Lf]; module
    have hvr := Complex.abs_re_le_norm v
    have hvi := Complex.abs_im_le_norm v
    have hnv := norm_nonneg v
    have hcc : |cos y.re| ≤ 1 := Real.abs_cos_le_one _
    have a1 : |-(rad y.im * sin y.re) * v.re + rad' y.im * cos y.re * v.im| ≤ 3 * θ * ‖v‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hr0]
      calc rad y.im * |sin y.re| * |v.re| + |rad' y.im| * |cos y.re| * |v.im|
          ≤ 1 * θ * ‖v‖ + 2 * θ * 1 * ‖v‖ := by gcongr
        _ = _ := by ring
    have a2 : |(rad y.im * cos y.re - 1) * v.re + rad' y.im * sin y.re * v.im| ≤ 3 * θ * ‖v‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have b1 : |rad y.im * cos y.re - 1| ≤ θ := by
        rw [abs_le]
        constructor
        · nlinarith
        · nlinarith
      have b2 : |rad' y.im| * |sin y.re| ≤ 2 * θ * 1 := by
        gcongr; linarith
      calc |rad y.im * cos y.re - 1| * |v.re| + |rad' y.im| * |sin y.re| * |v.im|
          ≤ θ * ‖v‖ + 2 * θ * 1 * ‖v‖ := by gcongr
        _ = _ := by ring
    rw [e]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [F.norm_comb]
    have c1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    have c2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rw [sq_abs] at c1 c2
    nlinarith [sq_nonneg (θ * ‖v‖)]

/-! ## Scaling -/

/-- The standing smallness: `|t w| ≤ θ` on the box, `t ≤ θ`. -/
structure Sm (N : ℕ) (A L θ : ℝ) : Prop where
  hN : 3 ≤ N
  tpos : 0 < tN N
  tle : tN N ≤ θ
  hθ : θ ≤ 1 / 100000
  box : ∀ w ∈ recC (-A) A 0 L, ‖(tN N : ℂ) * w‖ ≤ θ

theorem exists_small {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100000) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ A L, Admissible N A L → Sm N A L θ := by
  have hc : Tendsto (fun N => rhoN N ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_rhoN.rpow_const (p := (2 / 5 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (show 0 < θ / 2 by positivity)))
  refine ⟨max N₁ 3, fun N hN A L ⟨hA, hAL, hL, hl⟩ => ?_⟩
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have ht := tN_pos (by omega : 2 ≤ N)
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have h2 : tN N * L ≤ θ / 2 := hl.trans h1.le
  refine ⟨hN3, ht, ?_, hθ1, fun w hw => ?_⟩
  · nlinarith
  · have h3 : ‖w‖ ≤ 2 * L := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      have := abs_le.2 ⟨hw.1, hw.2.1⟩
      have := abs_le.2 ⟨by linarith [hw.2.2.1] , hw.2.2.2⟩
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    nlinarith

section
variable {A L θ : ℝ} (S : Sm N A L θ) (F : Frame)
include S

theorem Sm.sph_lin {w w' : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ 100 * θ) (hw' : ‖(tN N : ℂ) * w'‖ ≤ 100 * θ) :
    ‖sph F N w - sph F N w' - Lf F ((tN N : ℂ) * (w - w'))‖ ≤ 600 * θ * (tN N * ‖w - w'‖) := by
  have h := Ψ_lin F (θ := 100 * θ) (by linarith [S.hθ]) hw hw'
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.tpos.le] at h
  refine h.trans (le_of_eq (by ring))

/-- On the box itself. -/
theorem Sm.sph_lin' {w w' : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ 10 * θ) (hw' : ‖(tN N : ℂ) * w'‖ ≤ 10 * θ) :
    ‖sph F N w - sph F N w' - Lf F ((tN N : ℂ) * (w - w'))‖ ≤ 60 * θ * (tN N * ‖w - w'‖) := by
  have h := Ψ_lin F (θ := 10 * θ) (by linarith [S.hθ]) hw hw'
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.tpos.le] at h
  refine h.trans (le_of_eq (by ring))

theorem Sm.dist {w w' : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ 10 * θ) (hw' : ‖(tN N : ℂ) * w'‖ ≤ 10 * θ) :
    |‖sph F N w - sph F N w'‖ - tN N * ‖w - w'‖| ≤ 60 * θ * (tN N * ‖w - w'‖) := by
  have h := S.sph_lin' F hw hw'
  have e : ‖Lf F ((tN N : ℂ) * (w - w'))‖ = tN N * ‖w - w'‖ := by
    rw [norm_Lf, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.tpos.le]
  rw [← e]
  exact (abs_norm_sub_norm_le _ _).trans (by rw [e]; exact h)

theorem Sm.unit {w : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ 10 * θ) : ‖sph F N w‖ = 1 := by
  refine F.norm_Ψ (((Complex.abs_im_le_norm _).trans hw).trans_lt (by linarith [S.hθ]))

theorem Sm.coe {w : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ 10 * θ) : (sphPt F N w : Space) = sph F N w := by
  rw [sphPt, dif_pos (S.unit F hw)]

theorem Sm.θpos : 0 < θ := S.tpos.trans_le S.tle

/-- Points of the sphere near the box have coordinates. -/
theorem Sm.exists_preim {w : ℂ} (hw : ‖(tN N : ℂ) * w‖ ≤ θ) {Y : Space} (hY : ‖Y‖ = 1) {r : ℝ} (hr : r ≤ 9)
    (h : ‖Y - sph F N w‖ ≤ r * tN N) : ∃ w', sph F N w' = Y ∧ ‖w' - w‖ ≤ (1 + 700 * θ) * r := by
  have hθ := S.θpos
  have hθ1 := S.hθ
  have ht := S.tpos
  have htθ := S.tle
  have hr0 : 0 ≤ r := by
    by_contra hc; push Not at hc; nlinarith [norm_nonneg (Y - sph F N w)]
  have h0 : sph F N 0 = F.u := by simp [sph, Frame.Ψ, rad]
  have d1 := S.dist F (w := w) (w' := 0) (hw.trans (by linarith)) (by simp; positivity)
  rw [h0, sub_zero] at d1
  have e1 : tN N * ‖w‖ ≤ θ := by rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hw
  have d2 : ‖sph F N w - F.u‖ ≤ 2 * θ := by
    have := (abs_le.1 d1).2
    nlinarith [mul_nonneg ht.le (norm_nonneg w)]
  have d3 : ‖Y - F.u‖ ≤ 11 * θ := by
    have := norm_sub_le_norm_sub_add_norm_sub Y (sph F N w) F.u
    nlinarith
  have in1 : ∀ v : Space, ⟪v, v⟫_ℝ = 1 → |⟪Y - F.u, v⟫_ℝ| ≤ 11 * θ := fun v hv => by
    have := abs_real_inner_le_norm (Y - F.u) v
    rw [real_inner_self_eq_norm_sq] at hv
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hv, mul_one] at this
    exact this.trans d3
  have u1 := in1 F.u F.uu
  have v1 := in1 F.v F.vv
  have w1 := in1 F.w F.ww
  rw [inner_sub_left, F.uu] at u1
  rw [inner_sub_left, F.uv, sub_zero] at v1
  rw [inner_sub_left, F.uw, sub_zero] at w1
  have u2 : 98 / 100 ≤ ⟪Y, F.u⟫_ℝ := by have := (abs_le.1 u1).1; linarith
  obtain ⟨ζ, hζ, hi, hre⟩ := F.exists_preimage hY (by linarith)
  have hr2 : |ζ.re| ≤ 20 * θ := by
    refine hre.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hπ := pi_lt_d2
    have : π / 2 * |⟪Y, F.v⟫_ℝ| ≤ 1.575 * (11 * θ) := mul_le_mul (by linarith) v1 (abs_nonneg _) (by norm_num)
    nlinarith
  have hζn : ‖ζ‖ ≤ 100 * θ := by
    refine (Complex.norm_le_abs_re_add_abs_im ζ).trans ?_
    rw [hi]; linarith
  have htc : (tN N : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : sph F N (ζ / tN N) = Y := by unfold sph; rw [mul_div_cancel₀ _ htc, hζ]
  refine ⟨ζ / tN N, hs, ?_⟩
  -- first a crude bound, then the sharp one
  have k1 := S.sph_lin F (w := ζ / tN N) (w' := w) (by rwa [mul_div_cancel₀ _ htc]) (hw.trans (by linarith))
  rw [hs] at k1
  have e : ‖Lf F ((tN N : ℂ) * (ζ / tN N - w))‖ = tN N * ‖ζ / tN N - w‖ := by
    rw [norm_Lf, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have k2 := norm_sub_norm_le (Lf F ((tN N : ℂ) * (ζ / tN N - w))) (Y - sph F N w)
  rw [e, norm_sub_rev] at k2
  set D := ‖ζ / (tN N : ℂ) - w‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have k0 : ‖Lf F ((tN N : ℂ) * (ζ / tN N - w)) - (Y - sph F N w)‖ ≤ 600 * θ * (tN N * D) := by
    rw [norm_sub_rev]; exact k1
  have e2 : ‖w - ζ / (tN N : ℂ)‖ = D := norm_sub_rev _ _
  rw [e2] at k2
  have k3 : tN N * ((1 - 600 * θ) * D) ≤ tN N * r := by linarith
  have k4 := le_of_mul_le_mul_left k3 ht
  have k5 : 1 ≤ (1 + 700 * θ) * (1 - 600 * θ) := by nlinarith
  calc D ≤ ((1 + 700 * θ) * (1 - 600 * θ)) * D := le_mul_of_one_le_left hD0 k5
    _ = (1 + 700 * θ) * ((1 - 600 * θ) * D) := by ring
    _ ≤ _ := by gcongr

end

/-! ## Cell coordinates -/

theorem densityScale_eq (hN : 0 < N) : densityScale N = (tN N)⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold densityScale tN
  rw [← Real.sqrt_inv]; congr 1; field_simp

/-- The stereographic coordinate at `x`. -/
def stc (x y : Point) : ℂ := centeredCoord x y

/-- The effective site of `y` for the cell of `x`. -/
def site (N : ℕ) (x y : Point) : ℂ := effectiveSite (densityScale N) (stc x y)

theorem stc_spec {x y : Point} (h : dist y x < 2) : chartPoint (-x) (stc x y) = y := by
  refine chartPoint_coordinateExtension (-x) y ?_
  rintro rfl
  rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
    norm_eq_of_mem_sphere] at h
  norm_num at h

theorem stc_dist {x y y' : Point} (h : dist y x < 2) (h' : dist y' x < 2) :
    dist y y' * (chartScale (stc x y) * chartScale (stc x y')) = 2 * ‖stc x y - stc x y'‖ := by
  have e := chartPoint_dist (-x) (stc x y) (stc x y')
  rw [stc_spec h, stc_spec h'] at e
  rw [e]
  have := chartScale_pos (stc x y)
  have := chartScale_pos (stc x y')
  field_simp

theorem stc_self (x : Point) : stc x x = 0 := by
  have h0 : chartPoint (-x) 0 = x := by simp [chartPoint_zero]
  exact chartPoint_injective _ ((stc_spec (by rw [dist_self]; norm_num)).trans h0.symm)

theorem stc_norm {x y : Point} {t : ℝ} (ht1 : t ≤ 1 / 100) (h : dist y x ≤ 9 * t) :
    ‖stc x y‖ ≤ 5 * t ∧ chartScale (stc x y) ≤ 1 + 25 * t ^ 2 := by
  have h2 : dist y x < 2 := by linarith
  have e := stc_dist h2 (show dist x x < 2 by rw [dist_self]; norm_num)
  rw [stc_self, sub_zero, chartScale_zero, mul_one] at e
  have hsq := chartScale_sq (stc x y)
  have hp := chartScale_pos (stc x y)
  have ht : 0 ≤ t := by have := dist_nonneg (x := y) (y := x); linarith
  have h3 : ‖stc x y‖ ≤ 5 * t := by
    have h4 : (2 * ‖stc x y‖) ^ 2 ≤ (9 * t) ^ 2 * (1 + ‖stc x y‖ ^ 2) := by
      rw [← e, mul_pow, hsq]
      gcongr
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h5 : (9 * t) ^ 2 ≤ 81 / 10000 := by nlinarith
    nlinarith [sq_nonneg ‖stc x y‖]
  refine ⟨h3, ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hsq]
  have := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (t ^ 2)]

/-- Distances of sites. -/
theorem site_dist (hN : 0 < N) (ht : 0 < tN N) (ht1 : tN N ≤ 1 / 100) {x y y' : Point} (h : dist y x ≤ 9 * tN N)
    (h' : dist y' x ≤ 9 * tN N) :
    dist y y' / tN N ≤ ‖site N x y - site N x y'‖ ∧
      ‖site N x y - site N x y'‖ ≤ dist y y' / tN N + 1000 * tN N ^ 2 := by
  obtain ⟨-, a1⟩ := stc_norm ht1 h
  obtain ⟨-, a2⟩ := stc_norm ht1 h'
  have b1 := one_le_chartScale (stc x y)
  have b2 := one_le_chartScale (stc x y')
  have e := stc_dist (x := x) (y := y) (y' := y') (by linarith) (by linarith)
  set t := tN N with htd
  have e2 : ‖site N x y - site N x y'‖ = dist y y' / t * (chartScale (stc x y) * chartScale (stc x y')) := by
    rw [site, site, effectiveSite, effectiveSite, ← smul_sub, norm_smul, densityScale_eq hN, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← htd]
    rw [div_mul_eq_mul_div, e]; field_simp
  rw [e2]
  have hd : 0 ≤ dist y y' / t := by positivity
  have hd2 : dist y y' / t ≤ 18 := by
    rw [div_le_iff₀ ht]
    have := dist_triangle_right y y' x
    linarith
  constructor
  · exact le_mul_of_one_le_right hd (one_le_mul_of_one_le_of_one_le b1 b2)
  · have h3 : chartScale (stc x y) * chartScale (stc x y') ≤ 1 + 51 * t ^ 2 := by
      calc _ ≤ (1 + 25 * t ^ 2) * (1 + 25 * t ^ 2) := by gcongr
        _ ≤ _ := by
          have : t ^ 2 ≤ 1 / 10000 := by nlinarith
          nlinarith [sq_nonneg t]
    calc dist y y' / t * (chartScale (stc x y) * chartScale (stc x y')) ≤ dist y y' / t * (1 + 51 * t ^ 2) := by gcongr
      _ = dist y y' / t + dist y y' / t * (51 * t ^ 2) := by ring
      _ ≤ dist y y' / t + 18 * (51 * t ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg t]

theorem site_self (x : Point) : site N x x = 0 := by simp [site, stc_self, effectiveSite]

theorem flat_site (hN : 0 < N) (ht : 0 < tN N) (ht1 : tN N ≤ 1 / 100) {x y : Point} (h : dist y x ≤ 9 * tN N) :
    ‖flatCoordinate (densityScale N) x y - site N x y‖ ≤ 1000 * tN N ^ 2 := by
  obtain ⟨a1, -⟩ := stc_norm ht1 h
  set t := tN N with htd
  set z := stc x y with hz
  have e : flatCoordinate (densityScale N) x y - site N x y = (2 * t⁻¹ * (‖z‖ ^ 2 / (1 - ‖z‖ ^ 2))) • z := by
    have hd : (1 - ‖z‖ ^ 2) ≠ 0 := by
      have : ‖z‖ ^ 2 ≤ (5 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      nlinarith
    change gnomonic (densityScale N) z - effectiveSite (densityScale N) z = _
    rw [gnomonic, effectiveSite, ← sub_smul, densityScale_eq hN, ← htd]
    congr 1; field_simp; ring
  have h2 : ‖z‖ ^ 2 ≤ (5 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have h3 : ‖z‖ ^ 2 ≤ 1 / 100 := h2.trans (by nlinarith)
  have h4 : 0 ≤ ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
  have h5 : ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ 30 * t ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2 * t⁻¹ * (‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * ‖z‖ ≤ 2 * t⁻¹ * (30 * t ^ 2) * (5 * t) := by gcongr
    _ = 300 * t ^ 2 := by field_simp; ring
    _ ≤ _ := by nlinarith [sq_nonneg t]

/-- The sites of the cell of `x_i`. -/
theorem mem_siteSet (hN : 0 < N) {X : Configuration N} {i : Fin N} {a : ℂ} :
    a ∈ siteSet X i (densityScale N) → ‖a‖ ≤ 9 → ∃ j, j ≠ i ∧ a = site N (X i) (X j) ∧ dist (X j) (X i) ≤ ‖a‖ * tN N := by
  intro ha h9
  obtain ⟨w, ⟨j, hji, hw⟩, rfl⟩ := (effectiveSites_finite ..).mem_toFinset.1 ha
  have h0 : chartPoint (-(X i)) 0 = X i := by simp [chartPoint_zero]
  have hne : X j ≠ -(X i) := by
    intro h
    have h1 := chartPoint_dist_pole (-(X i)) w
    rw [hw, h, dist_self] at h1
    have := div_pos (by norm_num : (0 : ℝ) < 2) (chartScale_pos w)
    linarith
  have e : stc (X i) (X j) = w := chartPoint_injective _ ((chartPoint_coordinateExtension (-(X i)) (X j) hne).trans hw.symm)
  refine ⟨j, hji, by rw [site, e], ?_⟩
  have h1 := chartPoint_dist (-(X i)) w 0
  rw [hw, h0, chartScale_zero, mul_one, sub_zero] at h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 < tN N := by unfold tN; positivity
  rw [h1, effectiveSite, norm_smul, densityScale_eq hN, Real.norm_of_nonneg (by positivity)]
  have h2 : 2 / chartScale w ≤ 2 := div_le_self (by norm_num) (one_le_chartScale w)
  calc 2 / chartScale w * ‖w‖ ≤ 2 * ‖w‖ := by gcongr
    _ = _ := by field_simp

theorem site_mem {X : Configuration N} {i j : Fin N} (hij : j ≠ i) (h : dist (X j) (X i) < 2) :
    site N (X i) (X j) ∈ siteSet X i (densityScale N) :=
  (effectiveSites_finite ..).mem_toFinset.2 ⟨stc (X i) (X j), ⟨j, hij, stc_spec h⟩, rfl⟩

end Paper3.SqrtLimit.X.ExcAux
