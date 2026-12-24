import SqrtLimit.X.Piece.Gnom

/-!
# X1, part 4: Archimedes' chart against the gnomonic coordinate

`Ψ` has a Lipschitz derivative (`dΨ_lip`, `Ψ_taylor`), chords are `|u − u'|` up to a factor `1 + O(l²)` in a box of size `l`
(`chord_bounds`). `gm F t p w` is the gnomonic coordinate at `Ψ(tp)` of the point `Ψ(tw)`; for `|w − p| ≤ 1` its derivative
`gmD` is an isometry up to `O(t + l²)` and `gm w = gmD w (w − p) + O(t)|w − p|²`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper.P1 (Frame rad rad' rad_sq rad_pos)

theorem rad_half {y : ℝ} (hy : |y| ≤ 1 / 2) : 17 / 20 ≤ rad y ∧ rad y ≤ 1 := by
  have h1 : |y| < 1 := by linarith
  have h2 := rad_sq h1
  have h3 := rad_pos h1
  have h4 : y ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  constructor <;> nlinarith [sq_nonneg y]

theorem rad_lip {y y' : ℝ} (hy : |y| ≤ 1 / 2) (hy' : |y'| ≤ 1 / 2) : |rad y - rad y'| ≤ |y - y'| := by
  have h1 := rad_half hy
  have h2 := rad_half hy'
  have e1 := rad_sq (show |y| < 1 by linarith)
  have e2 := rad_sq (show |y'| < 1 by linarith)
  have e : (rad y - rad y') * (rad y + rad y') = (y' - y) * (y + y') := by nlinarith
  have h3 : |y + y'| ≤ 1 := (abs_add_le _ _).trans (by linarith)
  have h4 : |rad y - rad y'| * (rad y + rad y') = |y - y'| * |y + y'| := by
    rw [← abs_of_pos (by linarith : 0 < rad y + rad y'), ← abs_mul, e, abs_mul, abs_sub_comm y' y]
  nlinarith [abs_nonneg (rad y - rad y'), abs_nonneg (y - y')]

theorem rad'_half {y : ℝ} (hy : |y| ≤ 1 / 2) : |rad' y| ≤ 1 := by
  have h1 := rad_half hy
  rw [rad', abs_div, abs_neg, abs_of_pos (by linarith : 0 < rad y), div_le_one (by linarith)]; linarith

theorem rad'_lip {y y' : ℝ} (hy : |y| ≤ 1 / 2) (hy' : |y'| ≤ 1 / 2) : |rad' y - rad' y'| ≤ 21 / 10 * |y - y'| := by
  have h1 := rad_half hy
  have h2 := rad_half hy'
  have h0 : 0 < rad y := by linarith
  have h0' : 0 < rad y' := by linarith
  have e : rad' y - rad' y' = ((y' - y) * rad y + y * (rad y - rad y')) / (rad y * rad y') := by
    unfold rad'; field_simp; ring
  have h3 := rad_lip hy hy'
  have h4 : |(y' - y) * rad y + y * (rad y - rad y')| ≤ |y - y'| * 1 + 1 / 2 * |y - y'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm y' y, abs_of_pos h0]
    exact add_le_add (mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)) (mul_le_mul hy h3 (abs_nonneg _) (by norm_num))
  have h5 : (17 / 20 : ℝ) * (17 / 20) ≤ rad y * rad y' := mul_le_mul h1.1 h2.1 (by norm_num) h0.le
  rw [e, abs_div, abs_of_pos (by positivity : 0 < rad y * rad y'), div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (y - y'), mul_le_mul_of_nonneg_left h5 (abs_nonneg (y - y'))]

theorem prod_lip {a b a' b' A B : ℝ} (ha : |a| ≤ 1) (hb' : |b'| ≤ 1) (h1 : |a - a'| ≤ A) (h2 : |b - b'| ≤ B) :
    |a * b - a' * b'| ≤ A + B := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b', abs_nonneg (a - a'), abs_nonneg (b - b')]

theorem norm_comb_le (F : Frame) (a b : ℝ) : ‖a • F.u + b • F.v‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  have hu : ‖F.u‖ = 1 := by have := F.uu; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.u]
  have hv : ‖F.v‖ = 1 := by have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]
  rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

variable (F : Frame)

theorem dΨ_lip {u u' : ℂ} (hu : |u.im| ≤ 1 / 2) (hu' : |u'.im| ≤ 1 / 2) (h : ℂ) :
    ‖F.dΨ u h - F.dΨ u' h‖ ≤ 11 * ‖u - u'‖ * ‖h‖ := by
  set d := ‖u - u'‖ with hd
  have hre : |u.re - u'.re| ≤ d := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have him : |u.im - u'.im| ≤ d := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have h1 : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
  have h2 : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
  have hsin : |sin u.re - sin u'.re| ≤ d := (Real.abs_sin_sub_sin_le _ _).trans hre
  have hcos : |cos u.re - cos u'.re| ≤ d := (Real.abs_cos_sub_cos_le _ _).trans hre
  have r1 := (rad_lip hu hu').trans him
  have r2 : |rad' u.im - rad' u'.im| ≤ 21 / 10 * d := (rad'_lip hu hu').trans (by linarith)
  have r3 : |rad u.im| ≤ 1 := by
    have := rad_half hu; rw [abs_of_pos (by linarith)]; exact this.2
  have r4 := rad'_half hu
  have a1 := prod_lip r3 (abs_sin_le_one u'.re) r1 hsin
  have a2 := prod_lip r4 (abs_cos_le_one u'.re) r2 hcos
  have a3 := prod_lip r3 (abs_cos_le_one u'.re) r1 hcos
  have a4 := prod_lip r4 (abs_sin_le_one u'.re) r2 hsin
  have e : F.dΨ u h - F.dΨ u' h =
      (-(rad u.im * sin u.re - rad u'.im * sin u'.re) * h.re + (rad' u.im * cos u.re - rad' u'.im * cos u'.re) * h.im) • F.u +
      ((rad u.im * cos u.re - rad u'.im * cos u'.re) * h.re + (rad' u.im * sin u.re - rad' u'.im * sin u'.re) * h.im) • F.v := by
    rw [F.dΨ_apply, F.dΨ_apply]; module
  rw [e]
  refine (norm_comb_le F _ _).trans ?_
  have key : ∀ x y : ℝ, |x| ≤ d + d → |y| ≤ 21 / 10 * d + d → |x * h.re + y * h.im| ≤ 11 / 2 * d * ‖h‖ := by
    intro x y hx hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hx h1 (abs_nonneg _) (by positivity)
    have := mul_le_mul hy h2 (abs_nonneg _) (by positivity)
    have : 0 ≤ d * ‖h‖ := by positivity
    linarith
  have b1 := key _ _ (by rw [abs_neg]; exact a1) a2
  have b2 := key _ _ a3 a4
  linarith

theorem convex_strip_half : Convex ℝ {z : ℂ | |z.im| ≤ 1 / 2} := Frame.convex_strip _

theorem Ψ_taylor {u u' : ℂ} (hu : |u.im| ≤ 1 / 2) (hu' : |u'.im| ≤ 1 / 2) :
    ‖F.Ψ u' - F.Ψ u - F.dΨ u (u' - u)‖ ≤ 11 * ‖u' - u‖ ^ 2 := by
  have hs : Convex ℝ ({z : ℂ | |z.im| ≤ 1 / 2} ∩ closedBall u ‖u' - u‖) := convex_strip_half.inter (convex_closedBall _ _)
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F.Ψ) (f' := F.dΨ) (φ := F.dΨ u) (C := 11 * ‖u' - u‖)
    (fun z hz => (F.hasFDerivAt_Ψ (by have : |z.im| ≤ 1 / 2 := hz.1; linarith)).hasFDerivWithinAt)
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
      refine (dΨ_lip F hz.1 hu h).trans ?_
      have : ‖z - u‖ ≤ ‖u' - u‖ := by simpa [dist_eq_norm] using hz.2
      gcongr)
    ⟨hu, by simp⟩ ⟨hu', by simp [dist_eq_norm]⟩
  calc _ ≤ _ := h
    _ = _ := by ring

theorem inner_dΨ_Ψ {u : ℂ} (hu : |u.im| < 1) (h : ℂ) : ⟪F.dΨ u h, F.Ψ u⟫_ℝ = 0 := by
  have h1 := (F.hasFDerivAt_Ψ hu).norm_sq
  have hopen : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const
  have h2 : HasFDerivAt (fun w => ‖F.Ψ w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) u := by
    apply (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hu] with w hw
    rw [F.norm_Ψ hw, one_pow]
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) (h1.unique h2)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h3
  rw [real_inner_comm]; linarith

theorem norm_dΨ_apply_le {u : ℂ} (hu : |u.im| ≤ 1 / 2) (h : ℂ) : ‖F.dΨ u h‖ ≤ 3 / 2 * ‖h‖ :=
  (F.dΨ u).le_of_opNorm_le (F.norm_dΨ_le hu) h

/-! ## Chords -/

theorem chord_sq (u u' : ℂ) : ‖F.Ψ u - F.Ψ u'‖ ^ 2 =
    (rad u.im - rad u'.im) ^ 2 + (u.im - u'.im) ^ 2 + 2 * rad u.im * rad u'.im * (1 - cos (u.re - u'.re)) := by
  have e : F.Ψ u - F.Ψ u' = (rad u.im * cos u.re - rad u'.im * cos u'.re) • F.u +
      (rad u.im * sin u.re - rad u'.im * sin u'.re) • F.v + (u.im - u'.im) • F.w := by unfold Frame.Ψ; module
  rw [e, F.norm_comb, cos_sub]
  linear_combination rad u.im ^ 2 * sin_sq_add_cos_sq u.re + rad u'.im ^ 2 * sin_sq_add_cos_sq u'.re

theorem chord_bounds {l : ℝ} (hl : l ≤ 1 / 10) {u u' : ℂ} (h1 : |u.re| ≤ l) (h2 : |u.im| ≤ l) (h1' : |u'.re| ≤ l)
    (h2' : |u'.im| ≤ l) : (1 - 2 * l ^ 2) * ‖u - u'‖ ^ 2 ≤ ‖F.Ψ u - F.Ψ u'‖ ^ 2 ∧
      ‖F.Ψ u - F.Ψ u'‖ ^ 2 ≤ (1 + 2 * l ^ 2) * ‖u - u'‖ ^ 2 := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans h1
  rw [chord_sq F, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  set ρ := rad u.im
  set ρ' := rad u'.im
  set dx := u.re - u'.re
  set dy := u.im - u'.im
  have r1 := rad_half (show |u.im| ≤ 1 / 2 by linarith)
  have r2 := rad_half (show |u'.im| ≤ 1 / 2 by linarith)
  have e1 := rad_sq (show |u.im| < 1 by linarith)
  have e2 := rad_sq (show |u'.im| < 1 by linarith)
  have y1 : u.im ^ 2 ≤ l ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have y2 : u'.im ^ 2 ≤ l ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
  have hdx : |dx| ≤ 2 * l := (abs_sub _ _).trans (by linarith)
  have hdx2 : dx ^ 2 ≤ 4 * l ^ 2 := by
    rw [← sq_abs]; calc |dx| ^ 2 ≤ (2 * l) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
      _ = _ := by ring
  have hl2 : l ^ 2 ≤ 1 / 100 := by nlinarith
  have hc := abs_le.mp (Real.cos_bound (x := dx) (by linarith))
  have hx4 : |dx| ^ 4 = dx ^ 2 * dx ^ 2 := by rw [← sq_abs]; ring
  rw [hx4] at hc
  have hρρ : 1 - l ^ 2 ≤ ρ * ρ' := by
    have h3 : 1 - l ^ 2 ≤ ρ ^ 2 := by linarith
    have h4 : 1 - l ^ 2 ≤ ρ' ^ 2 := by linarith
    have h5 : (1 - l ^ 2) ^ 2 ≤ (ρ * ρ') ^ 2 := by
      rw [mul_pow, sq]; exact mul_le_mul h3 h4 (by linarith) (by positivity)
    exact (pow_le_pow_iff_left₀ (by linarith) (by nlinarith) two_ne_zero).mp h5
  have hρρ1 : ρ * ρ' ≤ 1 := mul_le_one₀ r1.2 (by linarith) r2.2
  have hq : (ρ - ρ') ^ 2 ≤ 2 * l ^ 2 * dy ^ 2 := by
    have e : (ρ - ρ') * (ρ + ρ') = -dy * (u.im + u'.im) := by simp only [dy]; nlinarith
    have h3 : (ρ - ρ') ^ 2 * (ρ + ρ') ^ 2 = dy ^ 2 * (u.im + u'.im) ^ 2 := by rw [← mul_pow, e]; ring
    have h4 : (u.im + u'.im) ^ 2 ≤ 4 * l ^ 2 := by nlinarith [sq_nonneg (u.im - u'.im)]
    have h6 : 17 / 10 ≤ ρ + ρ' := by linarith [r1.1, r2.1]
    have h5 : 2 ≤ (ρ + ρ') ^ 2 := by nlinarith only [h6]
    have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg dy)
    have h8 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (ρ - ρ'))
    linarith only [h3, h7, h8]
  have hX : 0 ≤ dx ^ 2 := sq_nonneg _
  have hc0 : 0 ≤ 1 - cos dx := by linarith [cos_le_one dx]
  constructor
  · have h3 : dx ^ 2 * (1 - l ^ 2 / 2) ≤ 2 * (1 - cos dx) := by nlinarith [mul_le_mul_of_nonneg_left hdx2 hX]
    have h4 : (1 - l ^ 2) * (2 * (1 - cos dx)) ≤ 2 * ρ * ρ' * (1 - cos dx) := by
      linarith [mul_le_mul_of_nonneg_right hρρ hc0]
    have h5 : (1 - l ^ 2) * (dx ^ 2 * (1 - l ^ 2 / 2)) ≤ (1 - l ^ 2) * (2 * (1 - cos dx)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have k1 : (1 - 2 * l ^ 2) * dx ^ 2 ≤ (1 - l ^ 2) * (dx ^ 2 * (1 - l ^ 2 / 2)) := by
      have k2 := mul_nonneg hX (sq_nonneg l)
      have k3 := mul_nonneg hX (sq_nonneg (l ^ 2))
      have : (1 - l ^ 2) * (dx ^ 2 * (1 - l ^ 2 / 2)) - (1 - 2 * l ^ 2) * dx ^ 2 =
        dx ^ 2 * l ^ 2 / 2 + dx ^ 2 * (l ^ 2) ^ 2 / 2 := by ring
      linarith
    have k4 := mul_nonneg (sq_nonneg dy) (sq_nonneg l)
    have k5 := sq_nonneg (ρ - ρ')
    linarith
  · have h3 : 2 * (1 - cos dx) ≤ dx ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := dx)]
    have h4 : 2 * ρ * ρ' * (1 - cos dx) ≤ dx ^ 2 := by linarith [mul_le_mul_of_nonneg_right hρρ1 hc0]
    linarith [mul_nonneg hX (sq_nonneg l)]

/-- Every point of the sphere close to `Ψ u`, `u` in the box, is `Ψ u'` with `u'` in a slightly larger box. -/
theorem exists_near {l s : ℝ} (hl : l ≤ 1 / 100) (hs0 : 0 ≤ s) (hs : s ≤ l) {u : ℂ} (h1 : |u.re| ≤ l) (h2 : |u.im| ≤ l)
    {y : Point} (hy : ‖(y : Space) - F.Ψ u‖ ≤ s) : ∃ u', F.Ψ u' = y ∧ |u'.re| ≤ 10 * l ∧ |u'.im| ≤ 10 * l ∧
      ‖u' - u‖ ≤ 11 / 10 * s := by
  have hu1 : |u.im| < 1 := by linarith
  have hu : ‖F.u‖ = 1 := by have := F.uu; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.u]
  have hv : ‖F.v‖ = 1 := by have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]
  have hw : ‖F.w‖ = 1 := by have := F.ww; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.w]
  have key : ∀ e : Space, ‖e‖ = 1 → |⟪(y : Space), e⟫_ℝ - ⟪F.Ψ u, e⟫_ℝ| ≤ s := by
    intro e he
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hy)
  have ku := key _ hu
  have kv := key _ hv
  have kw := key _ hw
  rw [F.inner_Ψ_u] at ku
  rw [F.inner_Ψ_v] at kv
  rw [F.inner_Ψ_w] at kw
  have r1 := rad_half (show |u.im| ≤ 1 / 2 by linarith)
  have hcos : 99 / 100 ≤ cos u.re := by
    have := Real.one_sub_sq_div_two_le_cos (x := u.re)
    have : u.re ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hl) 2
    linarith
  have hu0 : 8 / 10 ≤ ⟪(y : Space), F.u⟫_ℝ := by
    have := (abs_le.mp ku).1
    nlinarith [mul_le_mul r1.1 hcos (by norm_num) (by linarith)]
  obtain ⟨z, hz, him, hre⟩ := F.exists_preimage (norm_eq_of_mem_sphere y) (by linarith)
  have hsin : |rad u.im * sin u.re| ≤ l := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < rad u.im)]
    have := (Real.abs_sin_le_abs (x := u.re)).trans h1
    nlinarith [abs_nonneg (sin u.re)]
  have hv0 : |⟪(y : Space), F.v⟫_ℝ| ≤ 2 * l := by
    rw [abs_le] at *; constructor <;> linarith [kv.1, kv.2, hsin.1, hsin.2]
  have hl0 : 0 ≤ l := (abs_nonneg _).trans h1
  have hzre : |z.re| ≤ 10 * l := by
    refine hre.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul (show π / 2 ≤ 2 by linarith [pi_le_four]) hv0 (abs_nonneg _) (by norm_num)
    nlinarith
  have hzim : |z.im| ≤ 10 * l := by
    rw [him]; rw [abs_le] at *; constructor <;> linarith [kw.1, kw.2, h2.1, h2.2]
  refine ⟨z, hz, hzre, hzim, ?_⟩
  have hc := (chord_bounds F (show 10 * l ≤ 1 / 10 by linarith) hzre hzim (h1.trans (by linarith)) (h2.trans (by linarith))).1
  rw [hz] at hc
  have h3 : ‖(y : Space) - F.Ψ u‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h4 : (98 / 100 : ℝ) * ‖z - u‖ ^ 2 ≤ s ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hc.trans h3)
    nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  nlinarith [sq_nonneg s]

end Paper3.SqrtLimit.X.PieceAux
