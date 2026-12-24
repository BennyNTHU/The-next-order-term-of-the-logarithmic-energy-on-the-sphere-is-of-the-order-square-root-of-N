import SqrtLimit.X.Excellent.LatPot
import SqrtLimit.X.Excellent.Local

/-!
# X3, part 7: the trial potential of the configuration is close to the lattice potential

`Reg`: the disk is regular up to `κ` (net, lattice, separation of the sites, distances of the physical facets).
`pot_close`: then `|z_X − latZ| ≤ η` off the points, on the disk of radius `R + 2`.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open SphericalLogEnergy.Triangular (spacing)
open Paper3.SqrtUpper.P1 (Frame)

variable {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ}

/-- Everything that is used about the disk. -/
structure Reg (D : Piece C₀ δ A L) (X : Configuration N) (F : Frame) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (κ : ℝ) : Prop where
  net : Net (↑D.P) w₀ (3 * R + 9) κ
  lat : NearLat (↑D.P) w₀ R α o κ
  sepX : ∀ p, ‖p - w₀‖ ≤ 3 * R + 99 / 10 → ∀ i j, sph F N p = X i → j ≠ i → spacing - κ ≤ dist (X j) (X i) / tN N
  facet : ∀ p, ‖p - w₀‖ ≤ 3 * R + 99 / 10 → ∀ i, sph F N p = X i → ∀ a ∈ siteSet X i (densityScale N),
    0 < facetWidth (↑(siteSet X i (densityScale N))) clipRadius a → |‖a‖ - spacing| ≤ κ

/-! ## The clip -/

theorem clip_of_dist (hN : 0 < N) {x y : Point} (ht1 : tN N ≤ 1 / 100)
    (h : dist y x ≤ clipRadius * tN N * (1 - tN N)) : y ∈ sphericalClip x (densityScale N) clipRadius := by
  have ht : 0 < tN N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    unfold tN; positivity
  have hc := clip_bds
  set t := tN N with htd
  change 1 / √(1 + clipRadius ^ 2 / densityScale N ^ 2) ≤ 1 - dist y x ^ 2 / 2
  rw [densityScale_eq hN, ← htd, inv_pow, div_inv_eq_mul]
  set x' := clipRadius ^ 2 * t ^ 2 with hx
  have hx0 : 0 < x' := by have := clip_pos; positivity
  have hd : dist y x ^ 2 ≤ x' * (1 - t) ^ 2 := by
    have := pow_le_pow_left₀ dist_nonneg h 2
    calc _ ≤ _ := this
      _ = _ := by rw [hx]; ring
  have hq : 0 < √(1 + x') := Real.sqrt_pos.2 (by linarith)
  have hq2 : √(1 + x') ^ 2 = 1 + x' := Real.sq_sqrt (by linarith)
  have hx1 : x' ≤ t ^ 2 / 2 := by
    have : clipRadius ^ 2 ≤ 1 / 2 := by nlinarith
    calc x' ≤ 1 / 2 * t ^ 2 := by rw [hx]; gcongr
      _ = _ := by ring
  have ht2 : t ^ 2 ≤ t / 100 := by nlinarith
  have hd0 : 0 ≤ 1 - dist y x ^ 2 / 2 := by nlinarith [sq_nonneg (1 - t)]
  rw [div_le_iff₀ hq]
  refine abs_le_of_sq_le_sq' (?_ : (1 : ℝ) ^ 2 ≤ _) (by positivity) |>.2
  rw [mul_pow, hq2]
  have h1 : 1 - x' * (1 - t) ^ 2 ≤ (1 - dist y x ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (dist y x ^ 2)]
  have h2 : (1 : ℝ) ≤ (1 - x' * (1 - t) ^ 2) * (1 + x') := by
    have e : (1 - x' * (1 - t) ^ 2) * (1 + x') - 1 = x' * ((2 * t - t ^ 2) - x' * (1 - t) ^ 2) := by ring
    have h3 : x' * (1 - t) ^ 2 ≤ x' := mul_le_of_le_one_right hx0.le (by nlinarith)
    have : 0 ≤ x' * ((2 * t - t ^ 2) - x' * (1 - t) ^ 2) := mul_nonneg hx0.le (by linarith)
    linarith
  rw [one_pow]
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))

/-! ## Comparison of sites and plane -/

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R θ ε : ℝ} (c : Cx X F D w₀ R θ ε)
include c

theorem Cx.t2 : 1000 * tN N ^ 2 ≤ θ := by
  have := c.S.tle; have := c.S.hθ; have := c.tpos
  nlinarith

/-- `dist / t` against the plane. -/
theorem Cx.dq {w w' : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hw' : ‖w' - w₀‖ < 3 * R + 10) (hd : ‖w - w'‖ ≤ 5) {y y' : Point}
    (hy : sph F N w = y) (hy' : sph F N w' = y') : |dist y y' / tN N - ‖w - w'‖| ≤ 300 * θ := by
  have h := c.dst hw hw' hd
  rw [hy, hy', ← dist_eq_norm, ← Subtype.dist_eq] at h
  exact h.trans (le_of_eq (by ring))

theorem Cx.dle {w w' : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hw' : ‖w' - w₀‖ < 3 * R + 10) (hd : ‖w - w'‖ ≤ 5) {y y' : Point}
    (hy : sph F N w = y) (hy' : sph F N w' = y') : dist y y' ≤ 9 * tN N := by
  have h := (abs_le.1 (c.dq hw hw' hd hy hy')).2
  have ht := c.tpos
  rw [← div_le_iff₀ ht]
  linarith [c.S.hθ]

theorem Cx.cmpq {w p : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hp : ‖p - w₀‖ < 3 * R + 10) (hd : ‖w - p‖ ≤ 5) {y x : Point}
    (hy : sph F N w = y) (hx : sph F N p = x) :
    |‖flatCoordinate (densityScale N) x y‖ - ‖w - p‖| ≤ 500 * θ := by
  have h1 := c.dq hw hp hd hy hx
  have h2 := c.dle hw hp hd hy hx
  have ht := c.tpos
  obtain ⟨a1, a2⟩ := site_dist c.N0 ht c.t100 (x := x) (y := y) (y' := x) h2 (by rw [dist_self]; positivity)
  rw [site_self, sub_zero] at a1 a2
  have h3 := (abs_norm_sub_norm_le _ _).trans (flat_site c.N0 ht c.t100 h2)
  have h4 := c.t2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem Cx.cmpa {w p : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hp : ‖p - w₀‖ < 3 * R + 10) (hd : ‖w - p‖ ≤ 5) {y x : Point}
    (hy : sph F N w = y) (hx : sph F N p = x) : |‖site N x y‖ - ‖w - p‖| ≤ 500 * θ := by
  have h1 := c.dq hw hp hd hy hx
  have h2 := c.dle hw hp hd hy hx
  have ht := c.tpos
  obtain ⟨a1, a2⟩ := site_dist c.N0 ht c.t100 (x := x) (y := y) (y' := x) h2 (by rw [dist_self]; positivity)
  rw [site_self, sub_zero] at a1 a2
  have h4 := c.t2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

theorem Cx.cmpqa {w p p' : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hp : ‖p - w₀‖ < 3 * R + 10) (hp' : ‖p' - w₀‖ < 3 * R + 10)
    (hd : ‖w - p‖ ≤ 5) (hd' : ‖p' - p‖ ≤ 5) (hd2 : ‖w - p'‖ ≤ 5) {y x x' : Point}
    (hy : sph F N w = y) (hx : sph F N p = x) (hx' : sph F N p' = x') :
    |‖flatCoordinate (densityScale N) x y - site N x x'‖ - ‖w - p'‖| ≤ 500 * θ := by
  have h1 := c.dq hw hp' hd2 hy hx'
  have h2 := c.dle hw hp hd hy hx
  have h2' := c.dle hp' hp hd' hx' hx
  have ht := c.tpos
  obtain ⟨a1, a2⟩ := site_dist c.N0 ht c.t100 (x := x) (y := y) (y' := x') h2 h2'
  have h3 : |‖flatCoordinate (densityScale N) x y - site N x x'‖ - ‖site N x y - site N x x'‖| ≤ 1000 * tN N ^ 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]; exact flat_site c.N0 ht c.t100 h2
  have h4 := c.t2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- The point of the piece at a site. -/
theorem Cx.site_pt {p : ℂ} (hp : ‖p - w₀‖ ≤ 3 * R + 5) {i : Fin N} (hi : sph F N p = X i) {a : ℂ}
    (ha : a ∈ siteSet X i (densityScale N)) (h : ‖a‖ ≤ 4) :
    ∃ j, j ≠ i ∧ a = site N (X i) (X j) ∧ ∃ p' ∈ D.P, sph F N p' = X j ∧ ‖p' - p‖ ≤ 403 / 100 ∧ ‖p' - w₀‖ < 3 * R + 10 := by
  obtain ⟨j, hj, e, hd⟩ := mem_siteSet c.N0 ha (by linarith)
  have h1 : ‖(X j : Space) - sph F N p‖ ≤ 4 * tN N := by
    rw [hi, ← dist_eq_norm, ← Subtype.dist_eq]
    exact hd.trans (mul_le_mul_of_nonneg_right h c.tpos.le)
  obtain ⟨p', h2, h3⟩ := c.preim (w := p) (by linarith) (norm_eq_of_mem_sphere (X j)) (by norm_num) h1
  have h4 : ‖p' - p‖ ≤ 403 / 100 := h3.trans (by linarith [c.S.hθ])
  have h5 : ‖p' - w₀‖ < 3 * R + 10 := by
    calc ‖p' - w₀‖ = ‖(p' - p) + (p - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  exact ⟨j, hj, e, p', c.idx' h5 h2, h2, h4, h5⟩

end

theorem Cs_vec (q a : ℂ) : ⟪q, a⟫_ℝ / (‖q‖ * ‖a‖) = Cs ‖q‖ ‖a‖ ‖q - a‖ := by
  have := cosA_eq 0 q a
  simpa [cosA] using this

theorem deg_num {r e κ κ₁ s c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (k1 : κ ≤ κ₁ / 20) (hc : 0.6204 ≤ c)
    (hs : s = √3 * c) (h1 : c - 2 * κ ≤ r) (h3 : r - 4 * κ ≤ e) : Cs r s e ≤ √3 / 2 + κ₁ := by
  obtain ⟨a1, a2⟩ := sqrt3_bds
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0.6 ≤ r := by linarith
  have hs1 : 1.07 ≤ s := by rw [hs]; nlinarith
  have h8 : r ^ 2 - 8 * κ * r ≤ e ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ r - 4 * κ) h3 2
    nlinarith [sq_nonneg κ]
  have h9 : s ≤ √3 * r + √3 * (2 * κ) := by
    rw [hs, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h10 : s ^ 2 ≤ s * (√3 * r) + s * (√3 * (2 * κ)) := by
    rw [sq, ← mul_add]; exact mul_le_mul_of_nonneg_left h9 (by linarith)
  have h11 : s * (√3 * (2 * κ)) ≤ 4 * κ * s := by
    have : √3 * (2 * κ) ≤ 4 * κ := by nlinarith
    calc _ ≤ s * (4 * κ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have h12 : κ * r * 20 * s ≤ κ₁ * r * s := by
    have : 20 * κ ≤ κ₁ := by linarith
    have h0 : 0 ≤ r * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h0]
  have h13 : 8 * κ * r + 4 * κ * s ≤ 2 * (κ * r * 20 * s) := by
    have e1 : 0 ≤ κ * r * (s - 1.07) := mul_nonneg (by positivity) (by linarith)
    have e2 : 0 ≤ κ * s * (r - 0.6) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  rw [Cs, div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Closeness of the potential.** -/
theorem pot_close {η : ℝ} (hη : 0 < η) : ∃ κ > 0, κ ≤ 1 / 1000 ∧ ∀ {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ}
    {D : Piece C₀ δ A L} {w₀ : ℂ} {R θ ε : ℝ}, Cx X F D w₀ R θ ε → θ ≤ κ / 10000 → ∀ {α : ℝ} {o : ℂ},
    Reg D X F w₀ R α o κ → ∀ w, ‖w - w₀‖ ≤ R + 2 → (∀ p ∈ D.P, 1 / 20 ≤ ‖w - p‖) → |rawZ X F w - latZ α o w| ≤ η := by
  obtain ⟨κ₁, hκ₁, H1⟩ := Hc_uc (η := η / 2) (by positivity)
  obtain ⟨κ₂, hκ₂, H2⟩ := Cs_uc (η := κ₁ / 2) (by positivity)
  obtain ⟨κ₃, hκ₃, hκ₃', H3⟩ := ray_close (η := η / 2) (by positivity)
  set κ := min (min (κ₁ / 20) (κ₂ / 10)) (min κ₃ (1 / 1000)) with hκd
  have k1 : κ ≤ κ₁ / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κ₂ / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ κ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : κ ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, k4, ?_⟩
  intro N X F C₀ δ A L D w₀ R θ ε c hθκ α o G w hw hoff
  clear_value κ
  have hR := c.hR
  have hs := spacing_bds
  have hcl := clip_bds
  have h3s := sqrt3_bds
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : spacing = √3 * clipRadius := by
    refine (pow_left_inj₀ (by linarith) (mul_nonneg (by linarith) clip_pos.le) two_ne_zero).1 ?_
    rw [spacing_sq, mul_pow, h33]
  have ht := c.tpos
  have hN := c.N0
  have hθ0 := c.S.θpos
  have hθs := c.S.hθ
  have hw10 : ‖w - w₀‖ < 3 * R + 10 := by linarith
  have tri : ∀ a b e : ℂ, ‖a - e‖ ≤ ‖a - b‖ + ‖b - e‖ := fun a b e => norm_sub_le_norm_sub_add_norm_sub _ _ _
  -- the nearest point
  set y := sphPt F N w with hy
  have hyw : sph F N w = (y : Space) := (c.coe hw10).symm
  obtain ⟨i, hi⟩ := voronoi_covers hN X y
  have hinj := Excess.injective_of_separated hN c.hs
  obtain ⟨p₀, hp₀, hp₀w⟩ := G.net.cov w (by linarith)
  obtain ⟨i₀, hi₀⟩ := c.idx hp₀
  have hp₀0 : ‖p₀ - w₀‖ < 3 * R + 10 := by have := tri p₀ w w₀; rw [norm_sub_rev p₀ w] at this; linarith
  have hd0 := (abs_le.1 (c.dq hw10 hp₀0 (by linarith) hyw hi₀)).2
  have hdi : dist y (X i) / tN N ≤ clipRadius + 3 / 2 * κ := by
    have := div_le_div_of_nonneg_right (hi i₀) ht.le
    linarith
  obtain ⟨p, hpX, hpw⟩ := c.preim hw10 (norm_eq_of_mem_sphere (X i)) (r := clipRadius + 3 / 2 * κ) (by linarith) (by
    rw [hyw, ← dist_eq_norm, ← Subtype.dist_eq, dist_comm]; rwa [div_le_iff₀ ht] at hdi)
  have hpw' : ‖w - p‖ ≤ clipRadius + 2 * κ := by
    rw [norm_sub_rev]; refine hpw.trans ?_; nlinarith
  have hpw₀ : ‖p - w₀‖ ≤ R + 27 / 10 := by have := tri p w w₀; rw [norm_sub_rev p w] at this; linarith
  have hp10 : ‖p - w₀‖ < 3 * R + 10 := by linarith
  have hpP := c.idx' hp10 hpX
  obtain ⟨m, hm⟩ := G.lat.lat p hpP (by linarith)
  set l := lp α o m with hl
  -- distances from the lattice point
  have hwl : |‖w - l‖ - ‖w - p‖| ≤ κ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show w - l - (w - p) = p - l by ring]; exact hm
  have hoffp := hoff p hpP
  have b1 := abs_le.1 hwl
  have hwl0 : 1 / 25 ≤ ‖w - l‖ := by linarith [b1.1]
  have hwl1 : ‖w - l‖ ≤ clipRadius + 3 * κ := by linarith [b1.2]
  have hwls : ‖w - l‖ < spacing := by linarith
  have hlw₀ : ‖l - w₀‖ ≤ R + 271 / 100 := by have := tri l p w₀; rw [norm_sub_rev l p] at this; linarith
  -- neighbours of `l`
  have nbr : ∀ m', ‖lp α o m' - l‖ = spacing → ∃ p' ∈ D.P, ‖p' - lp α o m'‖ ≤ κ ∧ ‖p' - w₀‖ < 3 * R + 10 ∧
      |‖p' - p‖ - spacing| ≤ 2 * κ ∧ ‖w - p'‖ ≤ 2 ∧ |‖w - lp α o m'‖ - ‖w - p'‖| ≤ κ := by
    intro m' hm'
    obtain ⟨p', hp', h1⟩ := G.lat.pts m' (by have := tri (lp α o m') l w₀; linarith)
    have h2 : |‖p' - p‖ - spacing| ≤ 2 * κ := by
      rw [← hm']
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show p' - p - (lp α o m' - l) = (p' - lp α o m') - (p - l) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    have h3 := (abs_le.1 h2).2
    refine ⟨p', hp', h1, ?_, h2, ?_, ?_⟩
    · have := tri p' p w₀; linarith
    · have := tri w p p'; rw [norm_sub_rev p p'] at this; linarith
    · refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show w - lp α o m' - (w - p') = p' - lp α o m' by ring]; exact h1
  -- the plane cosine
  have cosn : ∀ m', ‖lp α o m' - l‖ = spacing → cosA l w (lp α o m') = Cs ‖w - l‖ spacing ‖w - lp α o m'‖ := fun m' hm' => by
    rw [cosA_eq, hm']
  have hr1 : ‖w - l‖ ∈ Icc (1 / 100 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc3 : (√3 / 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hraw : rawZ X F w = Excess.trialPot X y := rfl
  rw [hraw, Excess.trialPot_eq hN, placedTrial_on_cell hN hinj c.hs hi]
  unfold cellTrial
  dsimp only
  set q := flatCoordinate (densityScale N) (X i) y with hq
  have hqw := c.cmpq hw10 hp10 (by linarith) hyw hpX
  rw [← hq] at hqw
  have b2 := abs_le.1 hqw
  have hq0 : 1 / 100 ≤ ‖q‖ := by linarith [b2.1]
  have hq1 : ‖q‖ ≤ 1 := by linarith [b2.2]
  have hqne : q ≠ 0 := norm_pos_iff.1 (by linarith)
  set S := siteSet X i (densityScale N) with hSdef
  have hne := c.siteNe i
  rw [← hSdef] at hne
  -- the best neighbour, for the two degenerate cases
  obtain ⟨m₁, hm₁, hc₁⟩ := exists_nb α o m (w := w) (by rw [← hl]; linarith)
  rw [← hl] at hm₁ hc₁
  have deg : cosA l w (lp α o m₁) ≤ √3 / 2 + κ₁ → ∀ r ∈ Icc (1 / 100 : ℝ) 1, |‖w - l‖ - r| ≤ κ₁ →
      |(Hc r (√3 / 2) - vertexValue) - latZ α o w| ≤ η := by
    intro h r hr hrr
    rw [latZ_nb hm₁ (by rw [← hl]; linarith) hwls, ← hl]
    have := H1 r ‖w - l‖ (√3 / 2) (cosA l w (lp α o m₁)) hr hr1 hc3 (cosA_mem _ _ _) (by rw [abs_sub_comm]; exact hrr)
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    rw [show Hc r (√3 / 2) - vertexValue - (Hc ‖w - l‖ (cosA l w (lp α o m₁)) - vertexValue) =
      Hc r (√3 / 2) - Hc ‖w - l‖ (cosA l w (lp α o m₁)) by ring]
    linarith
  split_ifs with hclip
  · -- covered
    have hu := flatDirection_unit hqne
    set u := flatDirection q with hud
    have hqu : ‖q‖ • u = q := flatDirection_recovers q
    have hcell : q ∈ clippedPlanarCell (↑S) clipRadius := by
      have := flatCoordinate_cell X i (Excess.densityScale_pos hN) clip_pos.le hclip hi
      have hco : (↑S : Set ℂ) = effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
      rwa [hco]
    have hexit : ‖q‖ ≤ cellExit S clipRadius u :=
      (clipped_cell_on_ray S hne clip_pos hu (norm_nonneg _)).1 (by rw [hqu]; exact hcell)
    have hcosq : ∀ a : ℂ, ⟪u, a⟫_ℝ / ‖a‖ = Cs ‖q‖ ‖a‖ ‖q - a‖ := fun a => by
      rw [← Cs_vec]
      have e : ⟪q, a⟫_ℝ = ‖q‖ * ⟪u, a⟫_ℝ := by rw [← real_inner_smul_left, hqu]
      rw [e]
      have : ‖q‖ ≠ 0 := by linarith
      by_cases ha : ‖a‖ = 0
      · rw [ha]; simp
      · field_simp
    -- sites at neighbours
    have hqa : ∀ m', ‖lp α o m' - l‖ = spacing → ∀ p' ∈ D.P, ‖p' - w₀‖ < 3 * R + 10 → ‖p' - lp α o m'‖ ≤ κ →
        ∀ j, sph F N p' = X j → |cosA l w (lp α o m') - ⟪u, site N (X i) (X j)⟫_ℝ / ‖site N (X i) (X j)‖| < κ₁ / 2 ∧
          |‖site N (X i) (X j)‖ - spacing| ≤ 3 * κ := by
      intro m' hm' p' hp' hp'w hp'l j hj
      have h2 : |‖p' - p‖ - spacing| ≤ 2 * κ := by
        rw [← hm']
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [show p' - p - (lp α o m' - l) = (p' - lp α o m') - (p - l) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
      have h3 := abs_le.1 h2
      have h4 : ‖w - p'‖ ≤ 2 := by have := tri w p p'; rw [norm_sub_rev p p'] at this; linarith
      have h5 : |‖w - lp α o m'‖ - ‖w - p'‖| ≤ κ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [show w - lp α o m' - (w - p') = p' - lp α o m' by ring]; exact hp'l
      have e1 := abs_le.1 (c.cmpa hp'w hp10 (by linarith) hj hpX)
      have e2 := abs_le.1 (c.cmpqa hw10 hp10 hp'w (by linarith) (by linarith) (by linarith) hyw hpX hj)
      rw [← hq] at e2
      have h6 := abs_le.1 h5
      have hsd : |‖site N (X i) (X j)‖ - spacing| ≤ 3 * κ := by
        rw [abs_le]; constructor <;> linarith [e1.1, e1.2]
      have h7 := abs_le.1 hsd
      refine ⟨?_, hsd⟩
      rw [cosn m' hm', hcosq]
      refine H2 _ _ _ _ _ _ hr1 ⟨hq0, hq1⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨norm_nonneg _, by linarith⟩
        ⟨norm_nonneg _, by linarith [e2.2]⟩ ?_ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      · rw [abs_sub_comm]; linarith
      · rw [abs_le]; constructor <;> linarith [e2.1, e2.2, h6.1, h6.2]
    rcases exit_good hne clip_pos hu with hex | ⟨a, ha, haw⟩
    · -- the ray leaves through the circle
      rw [clippedTrialRay_on_circle hne hu hex (by linarith) (hexit.trans_eq hex),
        vertexTrace_eq (by linarith) (by linarith)]
      refine deg ?_ ‖q‖ ⟨hq0, hq1⟩ (by rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
      obtain ⟨p', hp', g1, g2, g3, g4, g5⟩ := nbr m₁ hm₁
      obtain ⟨j, hj⟩ := c.idx hp'
      obtain ⟨f1, f2⟩ := hqa m₁ hm₁ p' hp' g2 g1 j hj
      set a := site N (X i) (X j) with had
      have hji : j ≠ i := by
        rintro rfl
        have : ‖a‖ = 0 := by rw [had, site_self, norm_zero]
        rw [this] at f2
        have := (abs_le.1 f2).1
        linarith
      have haS : a ∈ S := site_mem hji (by
        have := c.dle g2 hp10 (by linarith [(abs_le.1 g3).2]) hj hpX
        linarith [c.t100])
      have h1 := (clippedPlanarCell_mem.1 (cellExit_mem S hne clip_pos hu)).2 a haS
      rw [hex, real_inner_smul_left] at h1
      have f3 := abs_le.1 f2
      have ha0 : 0 < ‖a‖ := by linarith
      have h2 : ⟪u, a⟫_ℝ / ‖a‖ ≤ ‖a‖ / (2 * clipRadius) := by
        rw [div_le_div_iff₀ ha0 (by linarith)]; nlinarith
      have h3 : ‖a‖ / (2 * clipRadius) ≤ √3 / 2 + 3 * κ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h4 := (abs_lt.1 f1).2
      linarith
    · -- the ray leaves through a regular facet
      have haS := (Finset.mem_filter.1 ha).1
      have hpw₁ : ‖p - w₀‖ ≤ 3 * R + 99 / 10 := by linarith
      have h1 := G.facet p hpw₁ i hpX a haS haw
      have h1' := abs_le.1 h1
      obtain ⟨j, hj, haj, p', hp', hp'X, h5, hp'w⟩ := c.site_pt (p := p) (by linarith) hpX haS (by linarith)
      have h2 := abs_le.1 (c.cmpa hp'w hp10 (by linarith) hp'X hpX)
      rw [← haj] at h2
      have h6 : |‖p' - p‖ - spacing| ≤ 2 * κ := by rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
      have h6' := abs_le.1 h6
      obtain ⟨m', hm'⟩ := G.lat.lat p' hp' (by have := tri p' p w₀; linarith)
      have h7 : ‖lp α o m' - l‖ = spacing := by
        refine nb_of_near ?_
        have h8 : |‖lp α o m' - l‖ - ‖p' - p‖| ≤ 2 * κ := by
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [show lp α o m' - l - (p' - p) = (p - l) - (p' - lp α o m') by ring]
          exact (norm_sub_le _ _).trans (by linarith)
        have h9 := abs_le.1 h8
        rw [← hl, abs_le]; constructor <;> linarith
      obtain ⟨f1, -⟩ := hqa m' h7 p' hp' hp'w hm' j hp'X
      rw [← haj] at f1
      have hlow : ∀ b ∈ S, spacing - κ ≤ ‖b‖ := site_lower hne clip_pos (by linarith) fun b hb hbw => by
        linarith [(abs_le.1 (G.facet p hpw₁ i hpX b hb hbw)).1]
      have hpair : ∀ b ∈ S, ‖b‖ ≤ 2 * clipRadius → b ≠ a → spacing - κ₃ ≤ ‖b - a‖ := by
        intro b hb hbn hba
        obtain ⟨j', hj', hbj, p'', hp'', hp''X, h10, hp''w⟩ := c.site_pt (p := p) (by linarith) hpX hb (by linarith)
        have hjj : j' ≠ j := by rintro rfl; exact hba (hbj.trans haj.symm)
        have h11 := G.sepX p' (by have := tri p' p w₀; linarith) j j' hp'X hjj
        have h12 := (site_dist hN ht c.t100 (x := X i) (y := X j') (y' := X j) (c.dle hp''w hp10 (by linarith) hp''X hpX)
          (c.dle hp'w hp10 (by linarith) hp'X hpX)).1
        rw [← hbj, ← haj] at h12
        linarith
      have h13 := H3 S hne u a hu ha (fun b hb _ => by linarith [hlow b hb]) hpair (h1.trans k3) ‖q‖ hq0 hexit
      have hcu : ⟪u, a⟫_ℝ / ‖a‖ ∈ Icc (-1 : ℝ) 1 := by
        have := abs_real_inner_div_norm_mul_norm_le_one u a
        rw [hu, one_mul] at this
        exact abs_le.1 this
      have h14 := H1 ‖q‖ ‖w - l‖ (⟪u, a⟫_ℝ / ‖a‖) (cosA l w (lp α o m')) ⟨hq0, hq1⟩ hr1 hcu (cosA_mem _ _ _)
        (by rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]) (by rw [abs_sub_comm]; linarith)
      rw [latZ_nb h7 (by rw [← hl]; linarith) hwls, ← hl]
      rw [abs_lt] at h13 h14
      rw [abs_le]; constructor <;> linarith [h13.1, h13.2, h14.1, h14.2]
  · -- not covered
    have h1 : clipRadius * (1 - tN N) ≤ dist y (X i) / tN N := by
      rw [le_div_iff₀ ht]
      by_contra hc
      push Not at hc
      exact hclip (clip_of_dist hN c.t100 (by linarith))
    have h2 := abs_le.1 (c.dq hw10 hp10 (by linarith) hyw hpX)
    have h3 : clipRadius - 2 * κ ≤ ‖w - l‖ := by
      have := c.S.tle
      nlinarith [h2.1, h2.2, b1.1]
    have h0 : Hc clipRadius (√3 / 2) - vertexValue = 0 := by rw [vertexValue_eq, sub_self]
    rw [← h0]
    refine deg ?_ clipRadius ⟨by linarith, by linarith⟩ (by rw [abs_le]; constructor <;> linarith)
    obtain ⟨p', hp', g1, g2, g3, g4, g5⟩ := nbr m₁ hm₁
    obtain ⟨j, hj⟩ := c.idx hp'
    have h4 := div_le_div_of_nonneg_right (hi j) ht.le
    have h5 := abs_le.1 (c.dq hw10 g2 (by linarith) hyw hj)
    have h6 := abs_le.1 g5
    have h7 : ‖w - l‖ - 4 * κ ≤ ‖w - lp α o m₁‖ := by linarith [h2.1, h5.2, h6.1, b1.2]
    rw [cosn m₁ hm₁]
    exact deg_num hκ k4 k1 hcl.1 hs3 (by linarith) h7

end Paper3.SqrtLimit.X.ExcAux
