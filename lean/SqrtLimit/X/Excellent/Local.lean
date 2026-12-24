import SqrtLimit.X.Excellent.Sphere
import SqrtLimit.ExcessLocal

/-!
# X3, part 5: a disk with little excess

`Cx`: the standing hypotheses on the disk `ball w₀ (3R+10)` with excess `≤ ε`. `exists_net`: for small `ε, θ` the points
are separated and covering up to `κ` (`Net`), all physical facets have the regular distance, and the faces of the
triangulation over the disk of radius `R + 1/2` are good, with edges of length `s ± κ`.
-/

noncomputable section

open Metric Set Real Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Strain SphericalLogEnergy.KeptMargin
open SphericalLogEnergy.Strain.SqrtLower
open SphericalLogEnergy.Triangular (spacing)
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN rhoOf σ)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)
open Paper3.SqrtLimit.O (Zc cE cE_pos edge_le point_mass' uncovered_mass' N_rho bad_mass cB cB_pos rhoN_eq chart_near
  gnomF_norm vertex_face)
open Paper3.SqrtLimit.Excess (excessMeasure pointExcess uncovered)

variable {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ}

/-- The standing hypotheses. -/
structure Cx (X : Configuration N) (F : Frame) (D : Piece C₀ δ A L) (w₀ : ℂ) (R θ ε : ℝ) : Prop where
  S : Sm N A L θ
  hs : Separated X (2 / √(N : ℝ))
  hZ : HullConfig (Zc X)
  fit : Fits X F D
  sub : ball w₀ (3 * R + 10) ⊆ inner A L
  ex : D.e.real (ball w₀ (3 * R + 10)) ≤ ε
  hR : 1 ≤ R

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R θ ε : ℝ} (c : Cx X F D w₀ R θ ε)
include c

theorem Cx.N0 : 0 < N := by have := c.S.hN; omega

theorem Cx.mem {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) : w ∈ recC (-A) A 0 L := by
  have h := c.sub (show w ∈ ball w₀ (3 * R + 10) by rwa [mem_ball, dist_eq_norm])
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

theorem Cx.box {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) : ‖(tN N : ℂ) * w‖ ≤ θ := c.S.box w (c.mem hw)

theorem Cx.box' {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) : ‖(tN N : ℂ) * w‖ ≤ 10 * θ :=
  (c.box hw).trans (by linarith [c.S.θpos])

theorem Cx.idx {p : ℂ} (hp : p ∈ D.P) : ∃ i, sph F N p = X i := (c.fit.points p (D.mem_P p hp)).1 hp

theorem Cx.idx' {p : ℂ} (hp : ‖p - w₀‖ < 3 * R + 10) {i : Fin N} (h : sph F N p = X i) : p ∈ D.P :=
  (c.fit.points p (c.mem hp)).2 ⟨i, h⟩

theorem Cx.coe {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) : (sphPt F N w : Space) = sph F N w := c.S.coe F (c.box' hw)

/-- The image of a closed disk. -/
def Om (F : Frame) (N : ℕ) (w₀ : ℂ) (r : ℝ) : Set Point := {y | ∃ w ∈ closedBall w₀ r, sph F N w = (y : Space)}

theorem Cx.Om_meas {r : ℝ} (hr : r < 3 * R + 10) : MeasurableSet (Om F N w₀ r) := by
  have hK : IsCompact (sph F N '' closedBall w₀ r) := by
    refine (isCompact_closedBall w₀ r).image_of_continuousOn fun w hw => ?_
    have h1 : ‖w - w₀‖ < 3 * R + 10 := by rw [← dist_eq_norm]; exact (mem_closedBall.1 hw).trans_lt hr
    have h2 := c.box' h1
    have h3 : ContinuousAt F.Ψ ((tN N : ℂ) * w) :=
      (F.hasFDerivAt_Ψ (((Complex.abs_im_le_norm _).trans h2).trans_lt (by linarith [c.S.hθ]))).continuousAt
    exact (ContinuousAt.comp (g := F.Ψ) (f := fun w => (tN N : ℂ) * w) h3 (by fun_prop)).continuousWithinAt
  have : Om F N w₀ r = Subtype.val ⁻¹' (sph F N '' closedBall w₀ r) := by
    ext y; simp [Om]
  rw [this]
  exact (hK.isClosed.preimage continuous_subtype_val).measurableSet

theorem Cx.Om_mass {r : ℝ} (hr : r < 3 * R + 10) : (excessMeasure X).real (Om F N w₀ r) ≤ ε := by
  haveI := D.finite_e
  have hsub : closedBall w₀ r ⊆ ball w₀ (3 * R + 10) := closedBall_subset_ball hr
  rw [Om, ← c.fit.excess_eq _ (fun w hw => c.mem (by
    have := hsub hw; rwa [mem_ball, dist_eq_norm] at this)) isClosed_closedBall.measurableSet]
  exact (measureReal_mono hsub).trans c.ex

theorem Cx.pt {p : ℂ} (hp : ‖p - w₀‖ ≤ 3 * R + 99 / 10) {i : Fin N} (hi : sph F N p = X i) : pointExcess X i ≤ ε :=
  (point_mass' c.N0 c.hs (c.Om_meas (r := 3 * R + 99 / 10) (by linarith))
    ⟨p, by rwa [mem_closedBall, dist_eq_norm], hi⟩).trans (c.Om_mass (by linarith))

theorem Cx.preim {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) {Y : Space} (hY : ‖Y‖ = 1) {r : ℝ} (hr : r ≤ 9)
    (h : ‖Y - sph F N w‖ ≤ r * tN N) : ∃ w', sph F N w' = Y ∧ ‖w' - w‖ ≤ (1 + 700 * θ) * r :=
  c.S.exists_preim F (c.box hw) hY hr h

theorem Cx.tpos : 0 < tN N := c.S.tpos

theorem Cx.t100 : tN N ≤ 1 / 100 := c.S.tle.trans (c.S.hθ.trans (by norm_num))

/-- Distances on the sphere and in the plane. -/
theorem Cx.dst {w w' : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) (hw' : ‖w' - w₀‖ < 3 * R + 10) {d : ℝ} (hd : ‖w - w'‖ ≤ d) :
    |‖sph F N w - sph F N w'‖ / tN N - ‖w - w'‖| ≤ 60 * θ * d := by
  have h := c.S.dist F (c.box' hw) (c.box' hw')
  have ht := c.tpos
  have e : ‖sph F N w - sph F N w'‖ / tN N - ‖w - w'‖ = (‖sph F N w - sph F N w'‖ - tN N * ‖w - w'‖) / tN N := by
    field_simp
  rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine h.trans ?_
  have := c.S.θpos
  calc 60 * θ * (tN N * ‖w - w'‖) ≤ 60 * θ * (tN N * d) := by gcongr
    _ = _ := by ring

/-! ## Covering -/

theorem Cx.cov {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10) (hθκ : θ ≤ κ / 10000) (hε : ε < alp * π / 32 * κ ^ 2) {w : ℂ}
    (hw : ‖w - w₀‖ ≤ 3 * R + 9) : ∃ p ∈ D.P, ‖w - p‖ ≤ clipRadius + κ := by
  by_contra hc
  push Not at hc
  have ht := c.tpos
  have hθ0 := c.S.θpos
  have hcl := clip_bds
  have hw' : ‖w - w₀‖ < 3 * R + 10 := by linarith
  have hY := c.coe hw'
  have hcov : ball (sphPt F N w) (κ / 4 * tN N) ⊆ uncovered X := by
    intro y hy i hi
    have h1 := Excess.dist_le_of_clip (Excess.densityScale_pos c.N0) clip_pos hi
    rw [densityScale_eq c.N0, div_inv_eq_mul, Subtype.dist_eq, dist_eq_norm] at h1
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm, hY] at hy
    have h2 : ‖(X i : Space) - sph F N w‖ ≤ (clipRadius + κ / 4) * tN N := by
      calc ‖(X i : Space) - sph F N w‖ = ‖((y : Space) - sph F N w) - ((y : Space) - X i)‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    obtain ⟨p, hp, hpw⟩ := c.preim hw' (norm_eq_of_mem_sphere (X i)) (by linarith) h2
    have h3 : ‖p - w‖ ≤ clipRadius + κ := by
      refine hpw.trans ?_
      nlinarith
    have hpw0 : ‖p - w₀‖ < 3 * R + 10 := by
      calc ‖p - w₀‖ = ‖(p - w) + (w - w₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have := hc p (c.idx' hpw0 hp)
    rw [norm_sub_rev] at this; linarith
  have hΩ : ball (sphPt F N w) (κ / 4 * tN N) ⊆ Om F N w₀ (3 * R + 95 / 10) := by
    intro y hy
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm, hY] at hy
    obtain ⟨w', h1, h2⟩ := c.preim hw' (norm_eq_of_mem_sphere y) (by linarith : κ / 4 ≤ 9) hy.le
    refine ⟨w', ?_, h1⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w' - w₀‖ = ‖(w' - w) + (w - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  have hsmall : κ / 4 * tN N ≤ 2 := by nlinarith [c.t100]
  have hm := (uncovered_mass' c.N0 c.hs (by positivity) hsmall (c.Om_meas (by linarith)) hΩ hcov).trans (c.Om_mass (by linarith))
  have hNt : (N : ℝ) * tN N ^ 2 = 4 * π := by
    have : (0 : ℝ) < N := by exact_mod_cast c.N0
    unfold tN; rw [Real.sq_sqrt (by positivity)]; field_simp
  have e : (-edgePressure) * N / 8 * (κ / 4 * tN N) ^ 2 = alp * π / 32 * κ ^ 2 := by
    calc _ = alp / 128 * κ ^ 2 * (N * tN N ^ 2) := by rw [alp]; ring
      _ = _ := by rw [hNt]; ring
  rw [e] at hm; linarith

/-! ## Facets -/

theorem Cx.facet {κ : ℝ} (hκ : 0 < κ) (hε1 : ε ≤ 1 / 100000) (hε : ε ≤ κ ^ 2 / 100) {p : ℂ} (hp : ‖p - w₀‖ ≤ 3 * R + 99 / 10)
    {i : Fin N} (hi : sph F N p = X i) {a : ℂ} (ha : a ∈ physicalFacets X i) : |‖a‖ - spacing| ≤ κ := by
  have h1 := QuadGain.sectorMargin_gainQ QuadGain.perBoxGain_40 (by norm_num) c.N0 c.hs i ha
  have h2 : sectorMargin X i a ≤ cellMargin X i :=
    Finset.single_le_sum (f := fun a => sectorMargin X i a) (fun a ha => Excess.sectorMargin_nonneg c.N0 c.hs i ha) ha
  have h3 : cellMargin X i ≤ 2 * pointExcess X i := by
    have := mul_nonneg Excess.facetCoefficient_neg.le (Excess.lostAt_nonneg c.N0 c.hs i)
    unfold pointExcess; linarith
  have h4 := c.pt hp hi
  have h5 : QuadGain.facetGainQ 40 X i a ≤ 2 * ε := by linarith
  have h6 : (‖a‖ / 2 - inradius) ^ 2 ≤ κ ^ 2 / 4 := by
    unfold QuadGain.facetGainQ QuadGain.gainQ at h5
    split_ifs at h5 with hb
    · nlinarith
    · have h7 : min (4 * √3 * (‖a‖ / 2 - inradius) ^ 2) (etaS ^ 2) ≤ 80 * ε := by
        rw [div_le_iff₀ (by norm_num)] at h5; linarith
      rcases min_le_iff.1 h7 with h8 | h8
      · have := sqrt3_bds.1
        nlinarith [sq_nonneg (‖a‖ / 2 - inradius)]
      · have : etaS ^ 2 = 1 / 400 := by unfold etaS; norm_num
        rw [this] at h8; linarith
  have h7 : |‖a‖ / 2 - inradius| ≤ κ / 2 := abs_le_of_sq_le_sq (by linarith [show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]) (by positivity)
  have : ‖a‖ - spacing = 2 * (‖a‖ / 2 - inradius) := by unfold inradius; ring
  rw [this, abs_mul, abs_two]; linarith

theorem Cx.siteNe (i : Fin N) : ∀ a ∈ siteSet X i (densityScale N), a ≠ 0 := fun _ ha => siteSet_nonzero c.N0 c.hs i ha

theorem Cx.facet' {κ : ℝ} (hκ : 0 < κ) (hε1 : ε ≤ 1 / 100000) (hε : ε ≤ κ ^ 2 / 100) {p : ℂ} (hp : ‖p - w₀‖ ≤ 3 * R + 99 / 10)
    {i : Fin N} (hi : sph F N p = X i) {a : ℂ} (haS : a ∈ siteSet X i (densityScale N))
    (hw : 0 < facetWidth (↑(siteSet X i (densityScale N))) clipRadius a) : |‖a‖ - spacing| ≤ κ := by
  refine c.facet hκ hε1 hε hp hi (Finset.mem_filter.2 ⟨haS, ?_⟩)
  have hco : (↑(siteSet X i (densityScale N)) : Set ℂ) = effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
  rwa [hco] at hw

theorem Cx.site_low {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hε1 : ε ≤ 1 / 100000) (hε : ε ≤ κ ^ 2 / 100) {p : ℂ}
    (hp : ‖p - w₀‖ ≤ 3 * R + 99 / 10) {i : Fin N} (hi : sph F N p = X i) :
    ∀ b ∈ siteSet X i (densityScale N), spacing - κ ≤ ‖b‖ := by
  have h1 := spacing_bds
  have h2 := clip_bds
  refine site_lower (c.siteNe i) clip_pos (by linarith) fun a ha hw => ?_
  linarith [(abs_le.1 (c.facet' hκ hε1 hε hp hi ha hw)).1]

/-- Separation, in chordal distance. -/
theorem Cx.sepX {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hθκ : θ ≤ κ / 10000) (hε1 : ε ≤ 1 / 100000) (hε : ε ≤ κ ^ 2 / 400)
    {p : ℂ} (hp : ‖p - w₀‖ ≤ 3 * R + 99 / 10) {i j : Fin N} (hi : sph F N p = X i) (hij : j ≠ i) :
    spacing - κ ≤ dist (X j) (X i) / tN N := by
  have ht := c.tpos
  have h1 := spacing_bds
  by_cases hd : dist (X j) (X i) ≤ 9 * tN N
  · have h2 := c.site_low (κ := κ / 2) (by positivity) (by linarith) hε1 (by linarith [show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]) hp hi _
      (site_mem hij (by linarith [c.t100]))
    have h3 := (site_dist c.N0 ht c.t100 (x := X i) (y := X j) (y' := X i) hd (by rw [dist_self]; positivity)).2
    rw [site_self, sub_zero] at h3
    have h4 : 1000 * tN N ^ 2 ≤ κ / 2 := by
      have := c.S.tle; have := c.S.hθ
      nlinarith
    linarith
  · push Not at hd
    rw [le_div_iff₀ ht]; nlinarith

theorem Cx.net {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hθκ : θ ≤ κ / 1000000) (hε1 : ε ≤ 1 / 100000) (hε : ε ≤ κ ^ 2 / 1600)
    (hε2 : ε < alp * π / 32 * κ ^ 2) : Net (↑D.P) w₀ (3 * R + 9) κ := by
  have h1 := spacing_bds
  refine ⟨fun p hp q hq hpq hpw hqw => ?_, fun w hw => c.cov hκ (by linarith) (by linarith) hε2 (by linarith)⟩
  obtain ⟨i, hi⟩ := c.idx hp
  obtain ⟨j, hj⟩ := c.idx hq
  by_cases hd : ‖p - q‖ ≤ 2
  swap
  · linarith
  have hij : j ≠ i := by
    rintro rfl
    have h2 := c.dst (w := p) (w' := q) (by linarith) (by linarith) hd
    rw [hi, hj, sub_self, norm_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at h2
    have h3 := D.sep p hp q hq hpq
    linarith [c.S.hθ]
  have h2 := c.sepX (κ := κ / 2) (by positivity) (by linarith) (by linarith) hε1
    (by linarith [show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]) (p := p) (by linarith) hi hij
  have h3 := (abs_le.1 (c.dst (w := p) (w' := q) (by linarith) (by linarith) hd)).2
  rw [hi, hj, ← dist_eq_norm, dist_comm, ← Subtype.dist_eq] at h3
  linarith

/-! ## Faces -/

omit c in
theorem rho_eq : rho0 N = spacing * tN N := by rw [← rhoN_eq, rhoN_eq_tN, rhoOf_one]

theorem Cx.rho_le : rho0 N ≤ 2 * θ := by
  rw [rho_eq]; nlinarith [spacing_bds.2, c.tpos, c.S.tle]

/-- The faces over the disk of radius `R + 1` are good. -/
theorem Cx.good (hθ1 : errB3c * (2 * θ) ^ 4 ≤ etaS ^ 2 / 6) (hε : ε < cB) {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 11 / 10)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) (hK : sph F N w ∈ region (Zc X) t) : triSq (Zc X) t ≤ etaS ^ 2 := by
  by_contra hb
  push Not at hb
  have hR := c.hR
  have hw' : ‖w - w₀‖ < 3 * R + 10 := by linarith
  have ht0 := c.tpos
  have hθ0 := c.S.θpos
  have hθs := c.S.hθ
  have hρ := c.rho_le
  have hρ0 := rho0_pos c.N0
  have h0 : sph F N 0 = F.u := by simp [sph, Frame.Ψ, SqrtUpper.P1.rad]
  have hg0 : gnomF F 0 = F.u := by simp [gnomF]
  have h1 : ‖sph F N w - gnomF F 0‖ ≤ 1 / 100 := by
    have := (abs_le.1 (c.S.dist F (w := w) (w' := 0) (c.box' hw') (by simp; positivity))).2
    have h2 := c.box hw'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le] at h2
    rw [h0, sub_zero] at this
    rw [hg0]
    nlinarith [mul_nonneg ht0.le (norm_nonneg w)]
  obtain ⟨-, g1, g2⟩ := chart_near F (p := 0) (by simp) (c.S.unit F (c.box' hw')) (by norm_num) h1
  rw [sub_zero] at g2
  set z := O.inv F (sph F N w) / (rhoN N : ℂ) with hz
  have hρc : (rhoN N : ℂ) ≠ 0 := by rw [rhoN_eq]; exact_mod_cast hρ0.ne'
  have hz1 : (rhoN N : ℂ) * z = O.inv F (sph F N w) := by rw [hz, mul_div_cancel₀ _ hρc]
  have hch : chartPt N F z = sph F N w := by rw [chartPt, hz1, g1]
  have h2 := bad_mass (by linarith) c.N0 c.hs c.hZ (by
    refine le_trans ?_ hθ1
    have := errB3c_nonneg
    gcongr) F (z := z) (by rw [hz1]; linarith) ht hb (by rw [hch]; exact hK) (r := 8 * rho0 N) le_rfl
  have h3 : excessBall X (chartPt N F z) (8 * rho0 N) ≤ ε := by
    refine le_trans ?_ (c.Om_mass (r := 3 * R + 99 / 10) (by linarith))
    haveI := Excess.excessMeasure_isFinite c.N0 c.hs
    refine measureReal_mono fun y hy => ?_
    have hy' : ‖(y : Space) - sph F N w‖ ≤ 8 * spacing * tN N := by
      have : ‖(y : Space) - chartPt N F z‖ ≤ 8 * rho0 N := hy
      rw [hch, rho_eq] at this; linarith
    obtain ⟨w', e1, e2⟩ := c.preim hw' (norm_eq_of_mem_sphere y) (by linarith [spacing_bds.2]) hy'
    refine ⟨w', ?_, e1⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w' - w₀‖ = ‖(w' - w) + (w - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by nlinarith [spacing_bds.2]
  linarith

theorem Cx.face {w : ℂ} (hw : ‖w - w₀‖ < 3 * R + 10) : ∃ t ∈ T (Zc X), sph F N w ∈ region (Zc X) t :=
  surf_cover c.hZ.2.1 c.hZ.2.2.1 c.hZ.2.2.2 c.hZ.1 (c.S.unit F (c.box' hw))

/-- **One edge of regular length** at every point near `w₀`. -/
theorem Cx.edge {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hθκ : θ ≤ κ / 10000)
    (hθ1 : errB3c * (2 * θ) ^ 4 ≤ etaS ^ 2 / 6) (hε : ε < cB)
    (h : cE * ε + errB3c * (2 * θ) ^ 4 ≤ κ ^ 2 / 100) {p : ℂ} (hp : p ∈ D.P) (hpw : ‖p - w₀‖ ≤ 1) :
    ∃ q ∈ D.P, |‖q - p‖ - spacing| ≤ κ := by
  have hR := c.hR
  have hpw' : ‖p - w₀‖ < 3 * R + 10 := by linarith
  obtain ⟨i, hi⟩ := c.idx hp
  obtain ⟨t, ht, hK⟩ := c.face hpw'
  have hg := c.good hθ1 hε (w := p) (by linarith) ht hK
  rw [hi] at hK
  have hit : MemT i t := vertex_face c.hZ ht hK
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  obtain ⟨j, hj, hij⟩ : ∃ j, MemT j t ∧ i ≠ j := by
    by_cases h1 : i = t.1
    · exact ⟨t.2.1, memT_snd t, by rw [h1]; exact l1.ne⟩
    · exact ⟨t.1, memT_fst t, h1⟩
  have h1 := edge_le c.N0 c.hs c.hZ ht hit hj hij
  have h2 := eps_sq_le_triSq (Zc X) hit hj hij
  rw [min_eq_left (h2.trans hg)] at h1
  have hρ0 := rho0_pos c.N0
  have h3 : eps (Zc X) i j ^ 2 ≤ (κ / 10) ^ 2 := by
    have h4 : errB3c / (N : ℝ) ^ 2 ≤ errB3c * (2 * θ) ^ 4 := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ((N_rho c.N0).2.trans ?_) errB3c_nonneg
      exact pow_le_pow_left₀ hρ0.le c.rho_le 4
    have h5 := mul_le_mul_of_nonneg_left (c.pt (by linarith) hi) cE_pos.le
    linarith [show (κ / 10) ^ 2 = κ ^ 2 / 100 by ring]
  have h4 : |eps (Zc X) i j| ≤ κ / 10 := abs_le_of_sq_le_sq h3 (by positivity)
  have ht0 := c.tpos
  have h5 : ‖(X j : Space) - X i‖ = spacing * tN N * (1 + eps (Zc X) i j) := by
    rw [eps, ← rho_eq, norm_sub_rev]; field_simp; ring
  have hs := spacing_bds
  obtain ⟨a1, a2⟩ := abs_le.1 h4
  have h6 : ‖(X j : Space) - sph F N p‖ ≤ (spacing * (1 + κ / 10)) * tN N := by
    rw [hi, h5]
    calc spacing * tN N * (1 + eps (Zc X) i j) ≤ spacing * tN N * (1 + κ / 10) := by
          have := spacing_pos; gcongr
      _ = _ := by ring
  obtain ⟨q, hq, hqp⟩ := c.preim hpw' (norm_eq_of_mem_sphere (X j)) (by nlinarith) h6
  have hθ0 := c.S.θpos
  have hθs := c.S.hθ
  have hqp2 : ‖q - p‖ ≤ 11 / 10 := by
    have b1 : spacing * (1 + κ / 10) ≤ 1.08 := by nlinarith
    have b2 : 1 + 700 * θ ≤ 1.01 := by linarith
    calc _ ≤ _ := hqp
      _ ≤ 1.01 * 1.08 := mul_le_mul b2 b1 (by have := spacing_pos; positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hqw : ‖q - w₀‖ < 3 * R + 10 := by
    calc ‖q - w₀‖ = ‖(q - p) + (p - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  refine ⟨q, c.idx' hqw hq, ?_⟩
  have h7 := c.dst hqw hpw' hqp2
  rw [hq, hi, h5] at h7
  have e : spacing * tN N * (1 + eps (Zc X) i j) / tN N = spacing + spacing * eps (Zc X) i j := by field_simp
  rw [e] at h7
  have h8 : |spacing * eps (Zc X) i j| ≤ κ / 5 := by
    rw [abs_mul, abs_of_pos spacing_pos]; nlinarith
  rw [abs_le] at h7 h8 ⊢
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

end

end Paper3.SqrtLimit.X.ExcAux
