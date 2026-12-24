import SqrtLimit.X.Assembly

/-!
# Node X2, part 1: the flat box

`Flat F N L`: on the box `|re|, |im| ≤ 5L` the chart `sph F N` is an isometry up to `1/100` of the unit length `tN N`,
it is bi-Lipschitz, and it reaches every unit vector close to the image of the rectangle. `exists_flat`: this holds for
large `N` when `tN N · L ≤ ρ^{2/5}`.
-/

noncomputable section

open Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.ChargeAux

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_pos)
open Paper3.SqrtUpper.P1 (Frame rad rad_sq rad_pos)

/-- The box of the chart. -/
def Bx (L : ℝ) : Set ℂ := {w | |w.re| ≤ 5 * L ∧ |w.im| ≤ 5 * L}

structure Flat (F : Frame) (N : ℕ) (L : ℝ) : Prop where
  tpos : 0 < tN N
  unit : ∀ w ∈ Bx L, ‖sph F N w‖ = 1
  iso : ∀ w ∈ Bx L, ∀ w' ∈ Bx L, |‖sph F N w - sph F N w'‖ - tN N * ‖w - w'‖| ≤ tN N / 100
  lower : ∀ w ∈ Bx L, ∀ w' ∈ Bx L, tN N * ‖w - w'‖ ≤ 2 * ‖sph F N w - sph F N w'‖
  upper : ∀ w ∈ Bx L, ∀ w' ∈ Bx L, ‖sph F N w - sph F N w'‖ ≤ 2 * (tN N * ‖w - w'‖)
  surj : ∀ x : Space, ‖x‖ = 1 → ∀ z ∈ recC (-L) L 0 L, ‖x - sph F N z‖ ≤ tN N * L → ∃ w ∈ Bx L, sph F N w = x

/-- The chord length in Archimedes' chart. -/
theorem norm_Ψ_sub_sq (F : Frame) (u v : ℂ) :
    ‖F.Ψ u - F.Ψ v‖ ^ 2 = (rad u.im - rad v.im) ^ 2 + 2 * rad u.im * rad v.im * (1 - cos (u.re - v.re)) +
      (u.im - v.im) ^ 2 := by
  have e : F.Ψ u - F.Ψ v = (rad u.im * cos u.re - rad v.im * cos v.re) • F.u +
      (rad u.im * sin u.re - rad v.im * sin v.re) • F.v + (u.im - v.im) • F.w := by
    unfold Frame.Ψ; module
  rw [e, F.norm_comb, cos_sub]
  linear_combination rad u.im ^ 2 * sin_sq_add_cos_sq u.re + rad v.im ^ 2 * sin_sq_add_cos_sq v.re

/-- Real part of the estimate: `r, r'` the radii, `d, a` the differences of longitude and height, `s = θ²`. -/
theorem iso_low {r r' d a s κ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (h1 : 1 - s ≤ r) (h2 : 1 - s ≤ r')
    (hκ : d ^ 2 / 2 * (1 - s / 2) ≤ κ) :
    (1 - 2 * s) ^ 2 * (d ^ 2 + a ^ 2) ≤ (r - r') ^ 2 + 2 * r * r' * κ + a ^ 2 := by
  have r1 : (1 - s) ^ 2 ≤ r * r' := by
    rw [sq]; exact mul_le_mul h1 h2 (by linarith) (by linarith)
  have hs2 : 0 ≤ 1 - s / 2 := by linarith
  have m1 : (1 - s) ^ 2 * (d ^ 2 * (1 - s / 2)) ≤ 2 * r * r' * κ := by
    calc (1 - s) ^ 2 * (d ^ 2 * (1 - s / 2)) = (1 - s) ^ 2 * (2 * (d ^ 2 / 2 * (1 - s / 2))) := by ring
      _ ≤ (r * r') * (2 * κ) := by
          refine mul_le_mul r1 (by linarith) (by positivity) ((sq_nonneg _).trans r1)
      _ = _ := by ring
  have m2 : (1 - 2 * s) ^ 2 ≤ (1 - s) ^ 2 * (1 - s / 2) := by
    nlinarith only [mul_nonneg hs0 hs0, hs0, hs, mul_nonneg hs0 (mul_nonneg hs0 hs0)]
  have m3 : (1 - 2 * s) ^ 2 ≤ 1 := by nlinarith only [hs0, hs]
  have m4 := mul_le_mul_of_nonneg_right m2 (sq_nonneg d)
  have m5 := mul_le_mul_of_nonneg_right m3 (sq_nonneg a)
  have m6 := sq_nonneg (r - r')
  linarith

theorem iso_up {r r' y y' d s κ : ℝ} (hs0 : 0 ≤ s) (hr' : 0 < r') (hs : s ≤ 1 / 16) (h1 : 1 - s ≤ r)
    (h2 : 1 - s ≤ r') (c1 : r ≤ 1) (c2 : r' ≤ 1) (e1 : r ^ 2 = 1 - y ^ 2) (e2 : r' ^ 2 = 1 - y' ^ 2) (q1 : y ^ 2 ≤ s)
    (q2 : y' ^ 2 ≤ s) (hκ0 : 0 ≤ κ) (hκ : κ ≤ d ^ 2 / 2) :
    (r - r') ^ 2 + 2 * r * r' * κ + (y - y') ^ 2 ≤ (1 + 2 * s) ^ 2 * (d ^ 2 + (y - y') ^ 2) := by
  have r2 : r * r' ≤ 1 := mul_le_one₀ c1 hr'.le c2
  have m1 : 2 * r * r' * κ ≤ d ^ 2 := by
    calc 2 * r * r' * κ = (r * r') * (2 * κ) := by ring
      _ ≤ 1 * d ^ 2 := mul_le_mul r2 (by linarith) (by linarith) zero_le_one
      _ = _ := one_mul _
  have m2 : (r - r') ^ 2 ≤ 4 * s * (y - y') ^ 2 := by
    have e : (r - r') * (r + r') = -(y - y') * (y + y') := by linear_combination e1 - e2
    have e2 : (r - r') ^ 2 * (r + r') ^ 2 = (y - y') ^ 2 * (y + y') ^ 2 := by rw [← mul_pow, e]; ring
    have f1 : (1 : ℝ) ≤ (r + r') ^ 2 := one_le_pow₀ (by linarith)
    have f2 : (y + y') ^ 2 ≤ 4 * s := by linarith [sq_nonneg (y - y'), show (y + y') ^ 2 + (y - y') ^ 2 = 2 * y ^ 2 + 2 * y' ^ 2 by ring]
    have f3 := mul_le_mul_of_nonneg_left f1 (sq_nonneg (r - r'))
    have f4 := mul_le_mul_of_nonneg_left f2 (sq_nonneg (y - y'))
    linarith
  have g1 : 0 ≤ (4 * s + 4 * s ^ 2) * d ^ 2 := by positivity
  have g2 : 0 ≤ 4 * s ^ 2 * (y - y') ^ 2 := by positivity
  have : (1 + 2 * s) ^ 2 * (d ^ 2 + (y - y') ^ 2) = d ^ 2 + (y - y') ^ 2 + (4 * s + 4 * s ^ 2) * d ^ 2 +
    4 * s ^ 2 * (y - y') ^ 2 + 4 * s * (y - y') ^ 2 := by ring
  linarith

theorem rad_low {y s : ℝ} (hy : |y| < 1) (h : y ^ 2 ≤ s) :
    1 - s ≤ rad y ∧ rad y ≤ 1 := by
  have p := rad_pos hy
  have e := rad_sq hy
  constructor
  · by_contra hc; push Not at hc; nlinarith only [hc, p, e, h]
  · by_contra hc; push Not at hc; nlinarith only [hc, e, sq_nonneg y]

theorem Ψ_iso (F : Frame) {θ : ℝ} (hθ : θ ≤ 1 / 4) {u v : ℂ} (h1 : |u.re| ≤ θ) (h2 : |u.im| ≤ θ)
    (h3 : |v.re| ≤ θ) (h4 : |v.im| ≤ θ) :
    (1 - 2 * θ ^ 2) * ‖u - v‖ ≤ ‖F.Ψ u - F.Ψ v‖ ∧ ‖F.Ψ u - F.Ψ v‖ ≤ (1 + 2 * θ ^ 2) * ‖u - v‖ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans h1
  have hu : |u.im| < 1 := by linarith
  have hv : |v.im| < 1 := by linarith
  have key := norm_Ψ_sub_sq F u v
  have hn : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hθ2 : θ ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hθ0 hθ 2).trans (by norm_num)
  have q2 : u.im ^ 2 ≤ θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have q4 : v.im ^ 2 ≤ θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  obtain ⟨b1, c1⟩ := rad_low hu q2
  obtain ⟨b2, c2⟩ := rad_low hv q4
  have hd1 : |u.re - v.re| ≤ 2 * θ := (abs_sub _ _).trans (by linarith)
  generalize u.re - v.re = d at *
  have hd2 : d ^ 2 ≤ 4 * θ ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hd1 2).trans (by ring_nf; rfl)
  have hcos := abs_le.1 (Real.cos_bound (x := d) (by linarith))
  have e4 : |d| ^ 4 = d ^ 2 * d ^ 2 := by rw [show |d| ^ 4 = |d| ^ 2 * |d| ^ 2 by ring, sq_abs]
  rw [e4] at hcos
  have k1 : d ^ 2 / 2 * (1 - θ ^ 2 / 2) ≤ 1 - cos d := by
    have := mul_le_mul_of_nonneg_left hd2 (sq_nonneg d)
    linarith [hcos.2]
  have k2 : 1 - cos d ≤ d ^ 2 / 2 := by have := one_sub_sq_div_two_le_cos (x := d); linarith
  have k0 : 0 ≤ 1 - cos d := by linarith [cos_le_one d]
  constructor
  · refine abs_le_of_sq_le_sq' (?_ : ((1 - 2 * θ ^ 2) * ‖u - v‖) ^ 2 ≤ _) (norm_nonneg _) |>.2
    rw [mul_pow, hn, key]
    exact iso_low (sq_nonneg θ) hθ2 b1 b2 k1
  · refine abs_le_of_sq_le_sq' (?_ : _ ≤ ((1 + 2 * θ ^ 2) * ‖u - v‖) ^ 2) (by positivity) |>.2
    rw [mul_pow, hn, key]
    exact iso_up (sq_nonneg θ) (rad_pos hv) hθ2 b1 b2 c1 c2 (rad_sq hu) (rad_sq hv) q2 q4 k0 k2

set_option maxHeartbeats 1000000 in
theorem exists_flat : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (F : Frame) (L : ℝ), 1 ≤ L →
    tN N * L ≤ rhoN N ^ (2 / 5 : ℝ) → Flat F N L := by
  have hc : Tendsto (fun N => rhoN N ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_rhoN.rpow_const (p := (1 / 5 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 200000 by norm_num)))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN F L hL1 hl => ?_⟩
  have hN2 : 2 ≤ N := (by norm_num : 2 ≤ 3).trans ((le_max_right _ _).trans hN)
  have hρ := rhoN_pos hN2
  have ht := tN_pos hN2
  set x := rhoN N ^ (1 / 5 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 / 200000 := hN₁ N ((le_max_left _ _).trans hN)
  have e1 : rhoN N ^ (2 / 5 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have e2 : rhoN N = x ^ 5 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  rw [e1] at hl
  set t := tN N with htdef
  have h2 : x ^ 5 ≤ 2 * t := by
    rw [← e2, rhoN_eq_tN]; exact mul_le_mul_of_nonneg_right rhoOf_one_bounds.2 ht.le
  set l := t * L with hldef
  have hl0 : 0 < l := by positivity
  have hls : l ≤ 1 / 10000 := by nlinarith
  have h3 : 75000 * l ^ 3 ≤ t := by
    have a1 : l ^ 3 ≤ (x ^ 2) ^ 3 := pow_le_pow_left₀ hl0.le hl 3
    have a2 : (x ^ 2) ^ 3 = x * x ^ 5 := by ring
    have a3 : x * x ^ 5 ≤ 1 / 200000 * x ^ 5 := mul_le_mul_of_nonneg_right hx1.le (by positivity)
    linarith
  have scale : ∀ w ∈ Bx L, |((t : ℂ) * w).re| ≤ 5 * l ∧ |((t : ℂ) * w).im| ≤ 5 * l := by
    rintro w ⟨hw1, hw2⟩
    have g1 : ((t : ℂ) * w).re = t * w.re := by simp
    have g2 : ((t : ℂ) * w).im = t * w.im := by simp
    rw [g1, g2, abs_mul, abs_mul, abs_of_pos ht, hldef]
    constructor <;> nlinarith
  have dist : ∀ w w' : ℂ, ‖(t : ℂ) * w - (t : ℂ) * w'‖ = t * ‖w - w'‖ := fun w w' => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have bi : ∀ w ∈ Bx L, ∀ w' ∈ Bx L, (1 - 50 * l ^ 2) * (t * ‖w - w'‖) ≤ ‖sph F N w - sph F N w'‖ ∧
      ‖sph F N w - sph F N w'‖ ≤ (1 + 50 * l ^ 2) * (t * ‖w - w'‖) := by
    intro w hw w' hw'
    obtain ⟨g1, g2⟩ := scale w hw
    obtain ⟨g3, g4⟩ := scale w' hw'
    have h := Ψ_iso F (by linarith : 5 * l ≤ 1 / 4) g1 g2 g3 g4
    rw [dist] at h
    have e : 2 * (5 * l) ^ 2 = 50 * l ^ 2 := by ring
    rw [e] at h
    exact h
  have hl2 : 50 * l ^ 2 ≤ 1 / 100 := by nlinarith
  have big : ∀ w ∈ Bx L, ∀ w' ∈ Bx L, ‖w - w'‖ ≤ 15 * L := by
    rintro w ⟨hw1, hw2⟩ w' ⟨hw3, hw4⟩
    have q1 : |(w - w').re| ≤ 10 * L := by rw [Complex.sub_re]; exact (abs_sub _ _).trans (by linarith)
    have q2 : |(w - w').im| ≤ 10 * L := by rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := pow_le_pow_left₀ (abs_nonneg _) q1 2
    have := pow_le_pow_left₀ (abs_nonneg _) q2 2
    rw [sq_abs] at *
    nlinarith
  refine ⟨ht, fun w hw => ?_, fun w hw w' hw' => ?_, fun w hw w' hw' => ?_, fun w hw w' hw' => ?_, ?_⟩
  · exact F.norm_Ψ ((scale w hw).2.trans_lt (by linarith))
  · obtain ⟨b1, b2⟩ := bi w hw w' hw'
    have b3 := big w hw w' hw'
    have b4 : 50 * l ^ 2 * (t * ‖w - w'‖) ≤ t / 100 := by
      calc 50 * l ^ 2 * (t * ‖w - w'‖) ≤ 50 * l ^ 2 * (t * (15 * L)) := by gcongr
        _ = 750 * l ^ 3 := by rw [hldef]; ring
        _ ≤ t / 100 := by linarith
    rw [abs_le]; constructor <;> linarith
  · have b1 := (bi w hw w' hw').1
    have : 0 ≤ t * ‖w - w'‖ := by positivity
    nlinarith
  · have b1 := (bi w hw w' hw').2
    have : 0 ≤ t * ‖w - w'‖ := by positivity
    nlinarith
  · rintro y hy z ⟨z1, z2, z3, z4⟩ hyz
    have hzB : z ∈ Bx L := ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have p0 : 0 ∈ Bx L := by constructor <;> simp <;> linarith
    -- distance from `F.u = sph 0`
    have hF : sph F N 0 = F.u := by
      simp [sph, Frame.Ψ, rad]
    have d1 := (bi z hzB 0 p0).2
    rw [hF, sub_zero] at d1
    have hz2 : ‖z‖ ≤ 3 / 2 * L := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    have d2 : ‖sph F N z - F.u‖ ≤ 1.6 * l := by
      refine d1.trans ?_
      have : t * ‖z‖ ≤ 3 / 2 * l := by rw [hldef]; nlinarith
      have h0 : 0 ≤ t * ‖z‖ := by positivity
      nlinarith
    have d3 : ‖y - F.u‖ ≤ 2.6 * l := by
      have := norm_sub_le_norm_sub_add_norm_sub y (sph F N z) F.u
      linarith
    have in1 : ∀ v : Space, ‖v‖ = 1 → |⟪y - F.u, v⟫_ℝ| ≤ 2.6 * l := fun v hv => by
      have := abs_real_inner_le_norm (y - F.u) v
      rw [hv, mul_one] at this; exact this.trans d3
    have n1 : ∀ v : Space, ⟪v, v⟫_ℝ = 1 → ‖v‖ = 1 := fun v hv => by
      rw [real_inner_self_eq_norm_sq] at hv
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hv
    have u1 := in1 F.u (n1 _ F.uu)
    have v1 := in1 F.v (n1 _ F.vv)
    have w1 := in1 F.w (n1 _ F.ww)
    rw [inner_sub_left, F.uu] at u1
    rw [inner_sub_left, F.uv, sub_zero] at v1
    rw [inner_sub_left, F.uw, sub_zero] at w1
    have u2 : 99 / 100 ≤ ⟪y, F.u⟫_ℝ := by have := (abs_le.1 u1).1; linarith
    obtain ⟨ζ, hζ, hi, hr⟩ := F.exists_preimage hy (by linarith)
    have hr2 : |ζ.re| ≤ 5 * l := by
      refine hr.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have hπ := pi_lt_d2
      have : π / 2 * |⟪y, F.v⟫_ℝ| ≤ 1.575 * (2.6 * l) := by
        refine mul_le_mul (by linarith) v1 (abs_nonneg _) (by norm_num)
      have : 1 * (99 / 100 * l) ≤ l * ⟪y, F.u⟫_ℝ := by rw [one_mul, mul_comm]; gcongr
      linarith
    have hi2 : |ζ.im| ≤ 5 * l := by rw [hi]; linarith
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hre : ζ.re = t * (ζ / t).re := by rw [Complex.div_ofReal_re]; field_simp
    have him : ζ.im = t * (ζ / t).im := by rw [Complex.div_ofReal_im]; field_simp
    refine ⟨ζ / t, ⟨?_, ?_⟩, ?_⟩
    · rw [hre, abs_mul, abs_of_pos ht, hldef] at hr2
      exact le_of_mul_le_mul_left (by linarith) ht
    · rw [him, abs_mul, abs_of_pos ht, hldef] at hi2
      exact le_of_mul_le_mul_left (by linarith) ht
    · change F.Ψ ((t : ℂ) * (ζ / t)) = y
      rw [mul_div_cancel₀ _ htc, hζ]

end Paper3.SqrtLimit.X.ChargeAux
