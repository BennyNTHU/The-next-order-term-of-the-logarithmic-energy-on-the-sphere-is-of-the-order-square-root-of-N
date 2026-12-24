import SqrtLimit.X.Charge.Chart
import SqrtLimit.X.Charge.Cap
import SqrtLimit.X.Charge.Sum
import SqrtLimit.X.Charge.Planar

/-!
# Node X2, part 5: empty caps between two excellent columns

* `col_point`: near an excellent column every disk of radius `2` contains a point of the piece.
* `cap_small`: a cap that is empty of points and meets the neighbourhood of a column has radius `< 3`.
* `cap_medium`: an empty cap that contains a point between the columns has radius `< 2 (xr − xl)`.
* `cap_big`: such a cap of radius `≥ 3` is a disk of the plane that reaches at most `3` beyond the columns.
* `angle_near`: faces near a column are nearly equilateral.
-/

noncomputable section

open Real MeasureTheory Metric
open scoped RealInnerProductSpace

namespace Paper3.SqrtLimit.X.ChargeAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtLimit.O (Zc cE cE_pos edge_le point_mass' N_rho)
open Paper3.SqrtLimit.Excess (excessMeasure pointExcess)

variable {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ}

/-- The standing hypotheses. -/
structure Ctx (X : Configuration N) (F : Frame) (D : Piece C₀ δ A L) : Prop where
  hN : 0 < N
  hs : Separated X (2 / √(N : ℝ))
  hZ : HullConfig (Zc X)
  hρ : rho0 N ≤ 1 / 100
  fl : Flat F N L
  fit : Fits X F D
  hAL : A ≤ L
  hδ : δ ≤ 1

/-- The excellent columns. -/
structure Cols (D : Piece C₀ δ A L) (xl xr R₁ ε : ℝ) : Prop where
  hR : 40 ≤ R₁
  hαR : 16 ≤ alp * R₁
  hε : ε ≤ alp / 4
  hl : -A + R₁ ≤ xl
  hlr : xl < xr
  hr : xr ≤ A - R₁
  col : ∀ y, R₁ ≤ y → y ≤ L - R₁ → D.e.real (ball ⟨xl, y⟩ R₁) ≤ ε ∧ D.e.real (ball ⟨xr, y⟩ R₁) ≤ ε

/-- A cap without points of `X` in its interior. -/
structure Cap (X : Configuration N) (u : Space) (ϱ : ℝ) : Prop where
  unit : ‖u‖ = 1
  nonneg : 0 ≤ ϱ
  sq : ϱ ^ 2 < 2
  empt : ∀ i, ϱ ≤ ‖Zc X i - u‖

variable {D : Piece C₀ δ A L} {xl xr R₁ ε : ℝ}

theorem im_abs (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
theorem re_abs (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z

theorem re_le {z w : ℂ} {b : ℝ} (h : ‖z - w‖ ≤ b) : z.re ≤ w.re + b ∧ w.re - b ≤ z.re := by
  have := abs_le.1 ((re_abs (z - w)).trans h)
  rw [Complex.sub_re] at this
  constructor <;> linarith

theorem im_le {z w : ℂ} {b : ℝ} (h : ‖z - w‖ ≤ b) : z.im ≤ w.im + b ∧ w.im - b ≤ z.im := by
  have := abs_le.1 ((im_abs (z - w)).trans h)
  rw [Complex.sub_im] at this
  constructor <;> linarith

theorem alp_pos : 0 < alp := O.edgePressure_pos

/-- Near an excellent column every disk of radius `2` contains a point. -/
theorem col_point (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {z₀ q : ℂ} (h0 : z₀.re = xl ∨ z₀.re = xr) (h1 : R₁ ≤ z₀.im)
    (h2 : z₀.im ≤ L - R₁) (hq : ‖q - z₀‖ ≤ R₁ - 3) : ∃ p ∈ D.P, ‖p - q‖ < 2 := by
  by_contra hc
  push Not at hc
  have hR := k.hR
  have hα := alp_pos
  obtain ⟨a1, a2⟩ := re_le hq
  obtain ⟨a3, a4⟩ := im_le hq
  have hx : xl ≤ z₀.re ∧ z₀.re ≤ xr := by rcases h0 with h | h <;> rw [h] <;> constructor <;> linarith [k.hlr]
  have hl := k.hl
  have hr := k.hr
  have hsub : ball q 1 ⊆ inner A L := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨b1, b2⟩ := re_le hw.le
    obtain ⟨b3, b4⟩ := im_le hw.le
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsub2 : ball q 1 ⊆ ball z₀ R₁ := by
    refine ball_subset_ball' ?_
    rw [dist_eq_norm]; linarith
  have hcol : D.e.real (ball z₀ R₁) ≤ ε := by
    have := k.col z₀.im h1 h2
    rcases h0 with h | h
    · rw [← h] at this; exact this.1
    · rw [← h] at this; exact this.2
  have hf := D.finite_e
  have he : D.e.real (ball q 1) ≤ ε := (measureReal_mono hsub2).trans hcol
  have hK : ball q 1 \ ⋃ p ∈ D.P, D.K p = ball q 1 := by
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr fun w hw hw' => ?_)
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw'
    have h3 := D.K_sub p hp hwp
    rw [mem_closedBall, dist_eq_norm] at h3
    rw [mem_ball, dist_eq_norm] at hw
    have h4 := norm_sub_le_norm_sub_add_norm_sub p w q
    rw [norm_sub_rev p w] at h4
    linarith [hc p hp]
  have hP : ∀ p ∈ D.P, p ∉ ball q 1 := fun p hp h => by
    rw [mem_ball, dist_eq_norm] at h; linarith [hc p hp]
  have hex := D.excess _ hsub measurableSet_ball
  rw [hK, O.vol_ball _ zero_le_one, Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (hP p hp) _,
    Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (hP p hp) _] at hex
  have h5 : 0 ≤ (∫ w in ball q 1, ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2) / (4 * π) :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have h6 : D.s ≤ alp / 16 := by
    have g1 : D.s * R₁ ≤ 1 := by
      refine le_trans ?_ (D.s_mul_le.trans c.hδ)
      exact mul_le_mul_of_nonneg_left (by linarith [k.hlr]) D.s_nonneg
    have g2 : D.s * R₁ ≤ alp / 16 * R₁ := by linarith [k.hαR]
    exact le_of_mul_le_mul_right g2 (by linarith)
  have h7 : (1 + δ) * D.e.real (ball q 1) ≤ 2 * ε := by
    have : 0 ≤ D.e.real (ball q 1) := measureReal_nonneg
    have := c.hδ
    nlinarith
  have hπ3 := pi_gt_three
  have hπ4 := pi_le_four
  have h8 : D.s * (π * 1 ^ 2 + 0) ≤ alp / 16 * 4 := by
    refine mul_le_mul h6 (by linarith) (by positivity) (by linarith)
  have h9 : alp / 2 * 3 ≤ alp / 2 * (π * 1 ^ 2) := by gcongr; linarith
  linarith [k.hε]

theorem mem_Bx (hAL : A ≤ L) {w : ℂ} (hw : w ∈ recC (-A) A 0 L) : w ∈ Bx L := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem mem_L (hAL : A ≤ L) {w : ℂ} (hw : w ∈ recC (-A) A 0 L) : w ∈ recC (-L) L 0 L := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨by linarith, by linarith, h3, h4⟩

theorem iso_le (f : Flat F N L) {w w' : ℂ} (hw : w ∈ Bx L) (hw' : w' ∈ Bx L) {b : ℝ}
    (h : ‖sph F N w - sph F N w'‖ ≤ tN N * b) : ‖w - w'‖ ≤ b + 1 / 100 := by
  have h1 := (abs_le.1 (f.iso w hw w' hw')).1
  have : tN N * ‖w - w'‖ ≤ tN N * (b + 1 / 100) := by linarith
  exact le_of_mul_le_mul_left this f.tpos

theorem iso_ge (f : Flat F N L) {w w' : ℂ} (hw : w ∈ Bx L) (hw' : w' ∈ Bx L) {b : ℝ}
    (h : tN N * b ≤ ‖sph F N w - sph F N w'‖) : b - 1 / 100 ≤ ‖w - w'‖ := by
  have h1 := (abs_le.1 (f.iso w hw w' hw')).2
  have : tN N * (b - 1 / 100) ≤ tN N * ‖w - w'‖ := by linarith
  exact le_of_mul_le_mul_left this f.tpos

/-- An empty cap contains an empty disk of any smaller radius near any of its points. -/
theorem plan_disk (c : Ctx X F D) {u : Space} {ϱ : ℝ} (hc : Cap X u ϱ) {z : ℂ} (hz : z ∈ recC (-A) A 0 L)
    (hzu : ‖sph F N z - u‖ ≤ ϱ) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L) (hsϱ : tN N * s ≤ ϱ) :
    ∃ q ∈ Bx L, ‖q - z‖ ≤ s + 1 / 100 ∧ ∀ p ∈ D.P, s - 1 / 100 ≤ ‖p - q‖ := by
  have hzB := mem_Bx c.hAL hz
  have ht := c.fl.tpos
  obtain ⟨u', h1, h2, h3⟩ := shrink hc.unit (c.fl.unit z hzB) (by positivity) hsϱ hc.sq (by rwa [norm_sub_rev])
  obtain ⟨q, hq, rfl⟩ := c.fl.surj u' h1 z (mem_L c.hAL hz) (h2.trans (by gcongr))
  refine ⟨q, hq, iso_le c.fl hq hzB h2, fun p hp => ?_⟩
  have hpr := D.mem_P p hp
  obtain ⟨i, hi⟩ := (c.fit.points p hpr).1 hp
  refine iso_ge c.fl (mem_Bx c.hAL hpr) hq ?_
  by_contra h
  push Not at h
  have h4 := h3 _ (c.fl.unit p (mem_Bx c.hAL hpr)) h
  rw [hi] at h4
  exact absurd (hc.empt i) (not_le.mpr h4)

/-- A point of `X` near `z` is a point of the piece. -/
theorem vertex_pt (c : Ctx X F D) {z : ℂ} (hz : z ∈ recC (-A) A 0 L) {i : Fin N} {b : ℝ} (hb : b ≤ L)
    (h : ‖Zc X i - sph F N z‖ ≤ tN N * b) (hr : ∀ w : ℂ, ‖w - z‖ ≤ b + 1 / 100 → w ∈ recC (-A) A 0 L) :
    ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - z‖ ≤ b + 1 / 100 := by
  have ht := c.fl.tpos
  obtain ⟨p, hp, hpi⟩ := c.fl.surj _ (c.hZ.2.1 i) z (mem_L c.hAL hz) (h.trans (by gcongr))
  rw [← hpi] at h
  have h1 := iso_le c.fl hp (mem_Bx c.hAL hz) h
  exact ⟨p, (c.fit.points p (hr p h1)).2 ⟨i, hpi⟩, hpi, h1⟩

/-- `z` lies between the columns, at allowed height. -/
def Mid (L xl xr R₁ : ℝ) (z : ℂ) : Prop := xl ≤ z.re ∧ z.re ≤ xr ∧ R₁ ≤ z.im ∧ z.im ≤ L - R₁

/-- `z` is close to a column. -/
def Near (xl xr : ℝ) (z : ℂ) : Prop := z.re - xl ≤ 6 ∨ xr - z.re ≤ 6

theorem Mid.rect (k : Cols D xl xr R₁ ε) {z : ℂ} (hz : Mid L xl xr R₁ z) : z ∈ recC (-A) A 0 L := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have := k.hR
  have := k.hl
  have := k.hr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Mid.nbd (k : Cols D xl xr R₁ ε) {z : ℂ} (hz : Mid L xl xr R₁ z) {w : ℂ} {b : ℝ} (hb : b ≤ R₁) (h : ‖w - z‖ ≤ b) :
    w ∈ recC (-A) A 0 L := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨a1, a2⟩ := re_le h
  obtain ⟨a3, a4⟩ := im_le h
  have := k.hR
  have := k.hl
  have := k.hr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Near.col {z : ℂ} (hm : Mid L xl xr R₁ z) (hn : Near xl xr z) :
    ∃ z₀ : ℂ, (z₀.re = xl ∨ z₀.re = xr) ∧ R₁ ≤ z₀.im ∧ z₀.im ≤ L - R₁ ∧ ‖z - z₀‖ ≤ 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  have e : ∀ x : ℝ, ‖z - ⟨x, z.im⟩‖ = |z.re - x| := fun x => by
    have : z - ⟨x, z.im⟩ = ((z.re - x : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rcases hn with h | h
  · exact ⟨⟨xl, z.im⟩, Or.inl rfl, h3, h4, by rw [e, abs_of_nonneg (by linarith)]; exact h⟩
  · exact ⟨⟨xr, z.im⟩, Or.inr rfl, h3, h4, by rw [e, abs_of_nonpos (by linarith)]; linarith⟩

theorem cap_small (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {u : Space} {ϱ : ℝ} (hc : Cap X u ϱ) {z : ℂ}
    (hm : Mid L xl xr R₁ z) (hn : Near xl xr z) (hzu : ‖sph F N z - u‖ ≤ ϱ) : ϱ < tN N * 3 := by
  by_contra h
  push Not at h
  obtain ⟨z₀, h0, h1, h2, h3⟩ := hn.col hm
  have hR := k.hR
  obtain ⟨q, -, hq1, hq2⟩ := plan_disk c hc (hm.rect k) hzu (s := 3) (by norm_num)
    (by linarith) h
  have h4 := norm_sub_le_norm_sub_add_norm_sub q z z₀
  obtain ⟨p, hp, hpq⟩ := col_point c k h0 h1 h2 (q := q) (by linarith)
  linarith [hq2 p hp]

/-- The computation for `cap_medium`. -/
theorem quarter {m n d s : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hd : 6 ≤ d) (hs : 2 * d ≤ s)
    (h : m ^ 2 + n ^ 2 ≤ (s + 1 / 100) ^ 2) : (m - d) ^ 2 + (n - d) ^ 2 ≤ (s - 201 / 100) ^ 2 := by
  set M := √(m ^ 2 + n ^ 2) with hM
  have hM2 : M ^ 2 = m ^ 2 + n ^ 2 := Real.sq_sqrt (by positivity)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have h1 : M ≤ s + 1 / 100 := by rw [hM, Real.sqrt_le_left (by linarith)]; exact h
  have h2 : M ≤ m + n := by rw [hM, Real.sqrt_le_left (by linarith)]; nlinarith only [mul_nonneg hm hn]
  have h3 : d * M ≤ d * (m + n) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (M - d) ^ 2 ≤ (s + 1 / 100 - d) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  have h5 : (s + 1 / 100 - d) ^ 2 + d ^ 2 ≤ (s - 201 / 100) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hs), hd, hs, mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd)]
  linarith only [h3, h4, h5, hM2]

/-- The allowed heights. -/
def Ht (L xl xr R₁ y : ℝ) : Prop := 4 * (xr - xl) + 2 * R₁ ≤ y ∧ y ≤ L - 4 * (xr - xl) - 2 * R₁

theorem cap_medium (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {u : Space} {ϱ : ℝ} (hc : Cap X u ϱ) {z : ℂ}
    (hm : Mid L xl xr R₁ z) (hn : ¬ Near xl xr z) (hy : Ht L xl xr R₁ z.im) (hzu : ‖sph F N z - u‖ ≤ ϱ) :
    ϱ < tN N * (2 * (xr - xl)) := by
  by_contra h
  push Not at h
  unfold Near at hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨y1, y2⟩ := hy
  have hR := k.hR
  obtain ⟨q, -, hq1, hq2⟩ := plan_disk c hc (Mid.rect k ⟨h1, h2, h3, h4⟩) hzu (s := 2 * (xr - xl)) (by linarith)
    (by linarith) h
  have hq3 : (q.re - z.re) ^ 2 + (q.im - z.im) ^ 2 ≤ (2 * (xr - xl) + 1 / 100) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq1 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    linarith
  -- a point of a column well inside the disk
  have fin : ∀ z₀ : ℂ, (z₀.re = xl ∨ z₀.re = xr) → R₁ ≤ z₀.im → z₀.im ≤ L - R₁ →
      (q.re - z₀.re) ^ 2 + (q.im - z₀.im) ^ 2 ≤ (2 * (xr - xl) - 201 / 100) ^ 2 → False := by
    intro z₀ g0 g1 g2 g3
    obtain ⟨p, hp, hpz⟩ := col_point c k g0 g1 g2 (q := z₀) (by rw [sub_self, norm_zero]; linarith)
    have g4 : ‖z₀ - q‖ ≤ 2 * (xr - xl) - 201 / 100 := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      linarith
    have := norm_sub_le_norm_sub_add_norm_sub p z₀ q
    linarith [hq2 p hp]
  rcases le_total z.re q.re with hre | hre <;> rcases le_total z.im q.im with him | him
  · have := quarter (m := q.re - z.re) (n := q.im - z.im) (d := xr - z.re) (s := 2 * (xr - xl)) (by linarith) (by linarith)
      hn2.le (by linarith) hq3
    exact fin ⟨xr, z.im + (xr - z.re)⟩ (Or.inr rfl) (by change R₁ ≤ _ + _; linarith) (by change _ + _ ≤ _; linarith)
      (by refine le_trans (le_of_eq ?_) this; change (q.re - xr) ^ 2 + (q.im - (z.im + (xr - z.re))) ^ 2 = _; ring)
  · have := quarter (m := q.re - z.re) (n := z.im - q.im) (d := xr - z.re) (s := 2 * (xr - xl)) (by linarith) (by linarith)
      hn2.le (by linarith) (by linarith)
    exact fin ⟨xr, z.im - (xr - z.re)⟩ (Or.inr rfl) (by change R₁ ≤ _ - _; linarith) (by change _ - _ ≤ _; linarith)
      (by refine le_trans (le_of_eq ?_) this; change (q.re - xr) ^ 2 + (q.im - (z.im - (xr - z.re))) ^ 2 = _; ring)
  · have := quarter (m := z.re - q.re) (n := q.im - z.im) (d := z.re - xl) (s := 2 * (xr - xl)) (by linarith) (by linarith)
      hn1.le (by linarith) (by linarith)
    exact fin ⟨xl, z.im + (z.re - xl)⟩ (Or.inl rfl) (by change R₁ ≤ _ + _; linarith) (by change _ + _ ≤ _; linarith)
      (by refine le_trans (le_of_eq ?_) this; change (q.re - xl) ^ 2 + (q.im - (z.im + (z.re - xl))) ^ 2 = _; ring)
  · have := quarter (m := z.re - q.re) (n := z.im - q.im) (d := z.re - xl) (s := 2 * (xr - xl)) (by linarith) (by linarith)
      hn1.le (by linarith) (by linarith)
    exact fin ⟨xl, z.im - (z.re - xl)⟩ (Or.inl rfl) (by change R₁ ≤ _ - _; linarith) (by change _ - _ ≤ _; linarith)
      (by refine le_trans (le_of_eq ?_) this; change (q.re - xl) ^ 2 + (q.im - (z.im - (z.re - xl))) ^ 2 = _; ring)

/-- The planar disk of a cap of radius `≥ 3` between the columns. -/
theorem cap_big (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {u : Space} {r : ℝ} (hc : Cap X u (tN N * r)) {z : ℂ}
    (hm : Mid L xl xr R₁ z) (hn : ¬ Near xl xr z) (hy : Ht L xl xr R₁ z.im) (hzu : ‖sph F N z - u‖ ≤ tN N * r) :
    ∃ q ∈ Bx L, sph F N q = u ∧ ‖q - z‖ ≤ r + 1 / 100 ∧ (∀ p ∈ D.P, r - 1 / 100 ≤ ‖p - q‖) ∧
      xl - 3 ≤ q.re - r ∧ q.re + r ≤ xr + 3 ∧ r < 2 * (xr - xl) ∧
      ∀ i, ‖Zc X i - u‖ = tN N * r → ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - q‖ ≤ r + 1 / 100 := by
  have ht := c.fl.tpos
  have hR := k.hR
  have hr2 : r < 2 * (xr - xl) := lt_of_mul_lt_mul_left (cap_medium c k hc hm hn hy hzu) ht.le
  have hzr := hm.rect k
  have hzB := mem_Bx c.hAL hzr
  have hzL := mem_L c.hAL hzr
  unfold Near at hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨q, hq, hqu⟩ := c.fl.surj u hc.unit z hzL (by
    rw [norm_sub_rev]; exact hzu.trans (by gcongr; linarith))
  subst hqu
  have hq1 : ‖q - z‖ ≤ r + 1 / 100 := iso_le c.fl hq hzB (by rwa [norm_sub_rev])
  have hemp : ∀ p ∈ D.P, r - 1 / 100 ≤ ‖p - q‖ := fun p hp => by
    have hpr := D.mem_P p hp
    obtain ⟨i, hi⟩ := (c.fit.points p hpr).1 hp
    refine iso_ge c.fl (mem_Bx c.hAL hpr) hq ?_
    rw [hi]; exact hc.empt i
  obtain ⟨a1, a2⟩ := re_le hq1
  obtain ⟨a3, a4⟩ := im_le hq1
  have fin : ∀ x : ℝ, (x = xl ∨ x = xr) → |q.re - x| ≤ r - 201 / 100 → False := by
    intro x hx hxr
    obtain ⟨p, hp, hpz⟩ := col_point c k (z₀ := ⟨x, q.im⟩) hx (by change R₁ ≤ q.im; linarith)
      (by change q.im ≤ _; linarith) (q := ⟨x, q.im⟩) (by rw [sub_self, norm_zero]; linarith)
    have e : (⟨x, q.im⟩ : ℂ) - q = ((x - q.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have g := norm_sub_le_norm_sub_add_norm_sub p ⟨x, q.im⟩ q
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at g
    linarith [hemp p hp]
  have b1 : q.re + r ≤ xr + 3 := by
    by_contra hcon
    push Not at hcon
    exact fin xr (Or.inr rfl) (abs_le.2 ⟨by linarith, by linarith⟩)
  have b2 : xl - 3 ≤ q.re - r := by
    by_contra hcon
    push Not at hcon
    exact fin xl (Or.inl rfl) (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨q, hq, rfl, hq1, hemp, b2, b1, hr2, fun i hi => ?_⟩
  have g1 : ‖Zc X i - sph F N z‖ ≤ tN N * L := by
    have g2 := norm_sub_le_norm_sub_add_norm_sub (Zc X i) (sph F N q) (sph F N z)
    rw [hi, norm_sub_rev (sph F N q)] at g2
    calc _ ≤ tN N * r + tN N * r := g2.trans (by gcongr)
      _ = tN N * (2 * r) := by ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨p, hp, hpi⟩ := c.fl.surj _ (c.hZ.2.1 i) z hzL g1
  have g3 : ‖p - q‖ ≤ r + 1 / 100 := iso_le c.fl hp hq (by rw [hpi, hi])
  obtain ⟨d1, d2⟩ := re_le g3
  obtain ⟨d3, d4⟩ := im_le g3
  have hl := k.hl
  have hr := k.hr
  exact ⟨p, (c.fit.points p ⟨by linarith, by linarith, by linarith, by linarith⟩).2 ⟨i, hpi⟩, hpi, g3⟩

/-! ## Faces near a column -/

theorem point_col (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {z₀ : ℂ} (h0 : z₀.re = xl ∨ z₀.re = xr) (h1 : R₁ ≤ z₀.im)
    (h2 : z₀.im ≤ L - R₁) {p : ℂ} (hp : p ∈ D.P) (hpz : ‖p - z₀‖ < R₁) {i : Fin N} (hi : sph F N p = Zc X i) :
    pointExcess X i ≤ ε := by
  have hcol : D.e.real (ball z₀ R₁) ≤ ε := by
    have := k.col z₀.im h1 h2
    rcases h0 with h | h
    · rw [← h] at this; exact this.1
    · rw [← h] at this; exact this.2
  have hf := D.finite_e
  have e : {y : Point | ∃ w ∈ ({p} : Set ℂ), sph F N w = (y : Space)} = {X i} := by
    ext y
    simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq, hi]
    exact ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
  have h3 := c.fit.excess_eq {p} (Set.singleton_subset_iff.mpr (D.mem_P p hp)) (measurableSet_singleton p)
  rw [e] at h3
  refine (point_mass' c.hN c.hs (measurableSet_singleton (X i)) rfl).trans ?_
  rw [← h3]
  refine (measureReal_mono (Set.singleton_subset_iff.mpr ?_)).trans hcol
  rw [mem_ball, dist_eq_norm]; exact hpz

/-- The vertices of a face with a small cap. -/
theorem small_vertices (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {t : Fin N × Fin N × Fin N} {u : Space} {ϱ : ℝ}
    (hv : ∀ i, MemT i t → ‖Zc X i - u‖ = ϱ) {z : ℂ}
    (hm : Mid L xl xr R₁ z) (hzu : ‖sph F N z - u‖ ≤ ϱ) (hϱ : ϱ < tN N * 3) :
    ∀ i, MemT i t → ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - z‖ ≤ 7 := by
  intro i hi
  have hR := k.hR
  have h1 : ‖Zc X i - sph F N z‖ ≤ tN N * 6 := by
    have := norm_sub_le_norm_sub_add_norm_sub (Zc X i) u (sph F N z)
    rw [hv i hi, norm_sub_rev u] at this
    linarith
  obtain ⟨p, hp, hpi, h2⟩ := vertex_pt c (hm.rect k) (by linarith [hm.2.2.1, hm.2.2.2] : (6 : ℝ) ≤ L) h1
    fun w hw => hm.nbd k (by linarith) hw
  exact ⟨p, hp, hpi, by linarith⟩

theorem angle_near (c : Ctx X F D) (k : Cols D xl xr R₁ ε) {τ η : ℝ} (hτ : cE * ε + errB3c * rho0 N ^ 4 ≤ τ)
    (hτ1 : 3 * τ ≤ etaS ^ 2) (hτ0 : 0 < τ) (hη : 2 * √(3 * τ) + rho0 N ^ 2 ≤ η) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T (Zc X)) {z : ℂ}
    (hm : Mid L xl xr R₁ z) (hn : Near xl xr z) (hz : sph F N z ∈ region (Zc X) t) :
    (∀ i, MemT i t → ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - z‖ ≤ 7) ∧
      ∀ i, MemT i t → sphAngleAt (Zc X) t i ≤ π / 3 + η := by
  obtain ⟨u, ϱ, hu, h0, hsq, hemp, hv, hreg⟩ := exists_cap c.hZ ht
  have hzu := (hreg _ hz).2
  have hR := k.hR
  have hϱ := cap_small c k ⟨hu, h0, hsq, hemp⟩ hm hn hzu
  have hvert := small_vertices c k hv hm hzu hϱ
  refine ⟨hvert, fun i hi => ?_⟩
  obtain ⟨z₀, g0, g1, g2, g3⟩ := hn.col hm
  have hpe : ∀ i, MemT i t → pointExcess X i ≤ ε := by
    intro i hi
    obtain ⟨p, hp, hpi, hpz⟩ := hvert i hi
    refine point_col c k g0 g1 g2 hp ?_ hpi
    have := norm_sub_le_norm_sub_add_norm_sub p z z₀
    linarith
  have herr : errB3c / (N : ℝ) ^ 2 ≤ errB3c * rho0 N ^ 4 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (N_rho c.hN).2 errB3c_nonneg
  have hed : ∀ i j, MemT i t → MemT j t → i ≠ j → eps (Zc X) i j ^ 2 ≤ τ := by
    intro i j hi hj hij
    have h1 := edge_le c.hN c.hs c.hZ ht hi hj hij
    have h2 := mul_le_mul_of_nonneg_left (hpe i hi) cE_pos.le
    have h3 : min (eps (Zc X) i j ^ 2) (etaS ^ 2) ≤ τ := by linarith
    rcases min_le_iff.mp h3 with h | h
    · exact h
    · linarith
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  have hsq3 : triSq (Zc X) t ≤ 3 * τ := by
    unfold triSq
    linarith [hed _ _ (memT_fst t) (memT_snd t) l1.ne, hed _ _ (memT_snd t) (memT_thd t) l2.ne,
      hed _ _ (memT_fst t) (memT_thd t) (l1.trans l2).ne]
  have h4 := angle_le c.hZ c.hρ ht (hsq3.trans hτ1) hi
  have h5 := Real.sqrt_le_sqrt hsq3
  linarith

end Paper3.SqrtLimit.X.ChargeAux
