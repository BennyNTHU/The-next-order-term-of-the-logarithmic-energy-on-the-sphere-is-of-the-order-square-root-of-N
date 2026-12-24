import SqrtLimit.S.Defs
import SqrtLimit.P.Tele
import SqrtLimit.DirMeas
import SqrtUpper.Assembly

/-!
# Node S, sub-node (V): the direction field, mollified at the scale `ρ^{0.43}`

`U(z) = (W ∗ η_s)(z/ρ)` with `ρ s = ρ^{0.43}`, `W` the field of `FieldStatement` in the chart of `F`. This scale lies between the
lattice (`ρ`) and the disks that are used (`a ≥ ρ^{0.425}`), so the gradient of `U` is bounded in `L¹` by the energy.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_eq rhoN_pos kappa0 kappa0_pos)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom gnomF centre)
open Paper3.SqrtLimit.P

/-- `ρ_N^{1/200} ≤ x` for large `N`; every condition "`N` large" below is of this form. -/
theorem rho_small {x : ℝ} (hx : 0 < x) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → 0 < rhoN N ∧ rhoN N ≤ 1 ∧
    ∀ p : ℝ, 1 / 200 ≤ p → rhoN N ^ p ≤ x := by
  have h0 : Tendsto rhoN atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => √kappa0 / √(N : ℝ)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h.congr fun N => rhoN_eq.symm
  have h1 : Tendsto (fun N => rhoN N ^ (1 / 200 : ℝ)) atTop (𝓝 0) := by
    have := h0.rpow_const (p := (1 / 200 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((h0.eventually (ge_mem_nhds one_pos)).and (h1.eventually (ge_mem_nhds hx)))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨a1, a2⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hp := rhoN_pos ((by norm_num : 2 ≤ 3).trans ((le_max_right _ _).trans hN))
  exact ⟨hp, a1, fun p hp' => (Real.rpow_le_rpow_of_exponent_ge hp a1 hp').trans a2⟩

/-- The logarithm is beaten by `ρ^{0.15}`. -/
theorem log_small {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : ρ ^ (1 / 200 : ℝ) ≤ x) :
    ρ ^ (3 / 20 : ℝ) * (1 + log (1 / ρ)) ^ 2 ≤ 441 * x := by
  have h1 : log (1 / ρ) ≤ 20 * ρ ^ (-(1 / 20) : ℝ) := by
    have := Real.log_le_rpow_div (x := 1 / ρ) (by positivity) (show (0 : ℝ) < 1 / 20 by norm_num)
    rw [one_div, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le] at this
    rw [one_div]; linarith
  have h2 : (1 : ℝ) ≤ ρ ^ (-(1 / 20) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by norm_num)
  have h3 : 0 ≤ log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  calc ρ ^ (3 / 20 : ℝ) * (1 + log (1 / ρ)) ^ 2 ≤ ρ ^ (3 / 20 : ℝ) * (21 * ρ ^ (-(1 / 20) : ℝ)) ^ 2 := by
        gcongr; linarith
    _ = 441 * (ρ ^ (3 / 20 : ℝ) * (ρ ^ (-(1 / 20) : ℝ) * ρ ^ (-(1 / 20) : ℝ))) := by ring
    _ = 441 * ρ ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; norm_num
    _ ≤ 441 * x := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)).trans h

theorem contDiff_moll {W : ℂ → ℂ} {Λ s : ℝ} (hW : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ Λ) (hs : 0 < s) :
    ContDiff ℝ 1 (moll W s) := by
  set g : ℂ → ℝ := fun z => (s ^ 2)⁻¹ * eta (s⁻¹ • z) with hg
  have hgC : ContDiff ℝ 1 g :=
    contDiff_const.mul ((contDiff_eta.of_le one_le_two).comp (g := eta) (f := fun z : ℂ => s⁻¹ • z) (by fun_prop))
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) s) fun z hz => by
      by_contra h
      have := eta_supp (right_ne_zero_of_mul h)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one] at this
      exact hz (by simpa using this)
  have hloc : LocallyIntegrable W volume := by
    refine (locallyIntegrable_const (μ := (volume : Measure ℂ)) Λ).mono hW.aestronglyMeasurable
      (ae_of_all _ fun z => (hWb z).trans (le_abs_self Λ))
  have hm : moll W s = (convolution W g (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip volume) := by
    ext x
    simp [moll, etaT_eq, hg, convolution_def]
  rw [hm]
  exact hgc.contDiff_convolution_right _ hloc hgC

/-- Change of variables `w = ρ x` on a disk. -/
theorem integral_scale (f : ℂ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) (a : ℝ) :
    ∫ w in ball z a, f w = ρ ^ 2 * ∫ x in ball (ρ⁻¹ • z) (a / ρ), f (ρ • x) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) f (ball (ρ⁻¹ • z) (a / ρ)) hρ
  rw [h, Complex.finrank_real_complex, _root_.smul_ball hρ.ne', smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
    Real.norm_of_nonneg hρ.le, mul_div_cancel₀ _ hρ.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul]

set_option maxHeartbeats 4000000 in
/-- **Sub-node (V).** -/
theorem bvStatement (hF : FieldStatement) : BVStatement := by
  obtain ⟨Λ, κ₀, N₁, hΛ, -, hF⟩ := hF
  have hΛ0 : 0 < Λ := by linarith
  have hCd := Cdist_nonneg hΛ
  have hCm := Cmoll_nonneg hΛ
  have hπ := pi_pos
  set C' : ℝ := Cdist Λ + 2 * √π * √Λ + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨12 * π * Cmoll Λ * Λ + Λ, by nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * π) hCm) hΛ0.le],
    fun δ hδ => ?_⟩
  -- the small constant
  obtain ⟨d, hd0, hd1, hd2, hd3⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ δ ∧ C' * Λ * 4 * d ≤ δ := by
    refine ⟨min 1 (min δ (δ / (C' * Λ * 4))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc C' * Λ * 4 * _ ≤ C' * Λ * 4 * (δ / (C' * Λ * 4)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = δ := by field_simp
  obtain ⟨N₂, hN₂, hsm⟩ := rho_small (show 0 < min (d ^ 2 / 441) (min (d / 10 ^ 12) (1 / (100 * (10 + Λ)))) by positivity)
  refine ⟨max N₁ N₂, fun N hN X hX F => ?_⟩
  have hN3 : 3 ≤ N := hN₂.trans ((le_max_right _ _).trans hN)
  obtain ⟨hρ, hρ1, hp⟩ := hsm N ((le_max_right _ _).trans hN)
  set ρ := rhoN N with hρd
  have p1 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ d ^ 2 / 441 := fun p h => (hp p h).trans (min_le_left _ _)
  have p2 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ d / 10 ^ 12 := fun p h =>
    (hp p h).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p3 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ 1 / (100 * (10 + Λ)) := fun p h =>
    (hp p h).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hadd : ∀ p r : ℝ, ρ ^ p * ρ ^ r = ρ ^ (p + r) := fun p r => (Real.rpow_add hρ p r).symm
  -- the radius of the chart
  set R : ℝ := 100 * ρ ^ (2 / 5 : ℝ) / ρ with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hρ, one_mul]
    have : ρ ^ (1 : ℝ) ≤ ρ ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)
    rw [Real.rpow_one] at this
    linarith [Real.rpow_nonneg hρ.le (2 / 5 : ℝ)]
  have hρR : ρ * R = 100 * ρ ^ (2 / 5 : ℝ) := by rw [hR]; field_simp
  have hRΛ : ρ * R ≤ 1 / Λ := by
    rw [hρR]
    calc 100 * ρ ^ (2 / 5 : ℝ) ≤ 100 * (1 / (100 * (10 + Λ))) := by gcongr; exact p3 _ (by norm_num)
      _ = 1 / (10 + Λ) := by field_simp
      _ ≤ 1 / Λ := one_div_le_one_div_of_le hΛ0 (by linarith)
  obtain ⟨O, hO1, hO2⟩ := hF N ((le_max_left _ _).trans hN) X hX F R hR1 hRΛ
  haveI := O.finite_e
  haveI := Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer hN3 hX)
  -- the scale of the mollification
  set s : ℝ := ρ ^ (43 / 100 : ℝ) / ρ with hs
  have hρs : ρ * s = ρ ^ (43 / 100 : ℝ) := by rw [hs]; field_simp
  have hs5 : 5 ≤ s := by
    rw [hs, le_div_iff₀ hρ]
    have h1 : ρ = ρ ^ (43 / 100 : ℝ) * ρ ^ (57 / 100 : ℝ) := by rw [hadd]; norm_num
    have h2 : ρ ^ (57 / 100 : ℝ) ≤ 1 / 5 := by
      refine (p3 _ (by norm_num)).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h3 := Real.rpow_nonneg hρ.le (43 / 100 : ℝ)
    calc 5 * ρ = 5 * (ρ ^ (43 / 100 : ℝ) * ρ ^ (57 / 100 : ℝ)) := by rw [← h1]
      _ ≤ 5 * (ρ ^ (43 / 100 : ℝ) * (1 / 5)) := by gcongr
      _ = _ := by ring
  have hs0 : 0 < s := by linarith
  have hWm := O.measurable_W
  have hWb := O.norm_W
  set U : ℂ → ℂ := fun z => moll O.W s (ρ⁻¹ • z) with hU
  have hUC : ContDiff ℝ 1 U := (contDiff_moll hWm hWb hs0).comp (by fun_prop)
  have hUb : ∀ z, ‖U z‖ ≤ 12 * π * Cmoll Λ * Λ + Λ := fun z => by
    have h1 : 0 ≤ 12 * π * Cmoll Λ * Λ := by positivity
    exact (norm_moll_le hWb hs0 _).trans (by linarith)
  refine ⟨U, hUC, hUb, fun z a ha hza => ?_⟩
  -- the disk in lattice units
  have ha0 : 0 < a := (Real.rpow_pos_of_pos hρ _).trans_le ha
  set L : ℝ := a / ρ with hL
  set ζ : ℂ := ρ⁻¹ • z with hζ
  have hρL : ρ * L = a := by rw [hL]; field_simp
  have hρζ : ρ • ζ = z := by rw [hζ, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hchart : ∀ x : ℂ, chartPt N F x = gnomF F (ρ • x) := fun x => by
    rw [chartPt, ← hρd, Complex.real_smul]
  have h43 : ρ ^ (43 / 100 : ℝ) = ρ ^ (1 / 200 : ℝ) * ρ ^ (17 / 40 : ℝ) := by rw [hadd]; norm_num
  have hsa : ρ ^ (43 / 100 : ℝ) ≤ d / 10 ^ 12 * a := by
    rw [h43]; exact mul_le_mul (p2 _ le_rfl) ha (Real.rpow_nonneg hρ.le _) (by positivity)
  have hsa1 : ρ ^ (43 / 100 : ℝ) ≤ a / 100 := by
    refine hsa.trans ?_
    have : d / 10 ^ 12 ≤ 1 / 100 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    nlinarith
  have hsL : s ≤ L := by
    rw [hs, hL]; gcongr; linarith
  have hL1 : 1 ≤ L := by linarith
  have hζL : ‖ζ‖ + L ≤ R / 10 := by
    have e1 : ‖ζ‖ = ‖z‖ / ρ := by rw [hζ, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]; field_simp
    rw [e1, hL, ← add_div, hR]
    rw [show 100 * ρ ^ (2 / 5 : ℝ) / ρ / 10 = (10 * ρ ^ (2 / 5 : ℝ)) / ρ by ring]
    gcongr
  have hζ0 := norm_nonneg ζ
  have hsub : ∀ r : ℝ, r ≤ 9 * L → ball ζ r ⊆ ball (0 : ℂ) R := fun r hr => by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]; linarith
  have ha1 : a ≤ 1 := by
    have h1 : 10 * ρ ^ (2 / 5 : ℝ) ≤ 10 * (1 / (100 * (10 + Λ))) := by gcongr; exact p3 _ (by norm_num)
    have h2 : 10 * (1 / (100 * (10 + Λ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith [norm_nonneg z]
  have hρa : (10 + Λ) * ρ ≤ a / 100 := by
    have h1 : ρ = ρ ^ (23 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ) := by rw [hadd]; norm_num
    calc (10 + Λ) * ρ = (10 + Λ) * (ρ ^ (23 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by rw [← h1]
      _ ≤ (10 + Λ) * (1 / (100 * (10 + Λ)) * a) := by gcongr; exact p3 _ (by norm_num)
      _ = a / 100 := by field_simp
  -- the energy
  have hen : ∀ r r' : ℝ, 1 ≤ r → r ≤ 9 * L → ρ * (2 * r + Λ) ≤ r' →
      ρ * O.e.real (ball ζ r) ≤ Λ * (enB X (gnomF F z) r' + d / 10 * a ^ 2) := by
    intro r r' hr1 hr hr'
    have h1 := hO2 ζ r hr1 (hsub r hr)
    rw [hchart, hρζ, hρR] at h1
    have h2 : excessBall X (gnomF F z) (ρ * (2 * r + Λ)) ≤ excessBall X (gnomF F z) r' :=
      measureReal_mono fun x hx => le_trans (show ‖(x : Space) - gnomF F z‖ ≤ _ from hx) hr'
    have h3 : ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * r ^ 2) ≤ d / 10 * a ^ 2 := by
      have e1 : (ρ ^ (2 / 5 : ℝ)) ^ 4 = ρ ^ (8 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
      have e2 : ρ * ρ ^ (8 / 5 : ℝ) = ρ ^ (3 / 5 : ℝ) * ρ ^ 2 := by
        rw [← Real.rpow_natCast ρ 2, hadd]
        nth_rewrite 1 [← Real.rpow_one ρ]
        rw [hadd]; norm_num
      calc ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * r ^ 2) ≤ ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * (9 * L) ^ 2) := by gcongr
        _ = 81 * 10 ^ 8 * (ρ * (ρ ^ (2 / 5 : ℝ)) ^ 4) * L ^ 2 := by ring
        _ = 81 * 10 ^ 8 * ρ ^ (3 / 5 : ℝ) * (ρ * L) ^ 2 := by rw [e1, e2]; ring
        _ ≤ 81 * 10 ^ 8 * (d / 10 ^ 12) * a ^ 2 := by rw [hρL]; gcongr; exact p2 _ (by norm_num)
        _ ≤ _ := by nlinarith [sq_nonneg a, mul_nonneg hd0.le (sq_nonneg a)]
    calc ρ * O.e.real (ball ζ r) ≤ ρ * (Λ * (excessBall X (gnomF F z) (ρ * (2 * r + Λ)) +
          (100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * r ^ 2)) := by gcongr
      _ = Λ * (ρ * excessBall X (gnomF F z) (ρ * (2 * r + Λ)) + ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * r ^ 2)) := by ring
      _ ≤ Λ * (ρ * excessBall X (gnomF F z) r' + d / 10 * a ^ 2) := by gcongr
      _ = _ := rfl
  have henB : ∀ r', 0 ≤ enB X (gnomF F z) r' := fun r' => mul_nonneg hρ.le measureReal_nonneg
  rw [← and_assoc]
  constructor
  · -- distance to the direction field, and the modulus
    set E := O.e.real (ball ζ (8 * L)) with hE
    have hE0 : 0 ≤ E := measureReal_nonneg
    have hEn : ρ * E ≤ Λ * (enB X (gnomF F z) (20 * a) + d / 10 * a ^ 2) :=
      hen (8 * L) _ (by linarith) (by linarith) (by nlinarith)
    have h1 := (dist_moll O hΛ hL1 (by linarith : 1 / 2 ≤ s) hsL (hsub (8 * L) (by linarith))).1
    rw [← hE] at h1
    obtain ⟨M, hM⟩ := exists_norm_dir6_le X F
    have hdm : Measurable fun x : ℂ => dir6 X F (gnomF F (ρ • x)) :=
      (measurable_dir6_gnomF X F).comp (measurable_const_smul ρ)
    have hgm : Measurable fun x => ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ := (hWm.sub hdm).norm
    have hgb : ∀ x, |‖O.W x - dir6 X F (gnomF F (ρ • x))‖| ≤ Λ + M := fun x => by
      rw [abs_norm]; exact (norm_sub_le _ _).trans (add_le_add (hWb _) (hM _))
    have h2 : ∫ x in ball ζ L, ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ ≤ 2 * √π * √Λ * (L * √E) := by
      refine (integral_ball_le_sqrt hgm (fun _ => norm_nonneg _) hgb ζ (by linarith)).trans ?_
      have h3 := hO1 (ball ζ L) (hsub L (by linarith)) measurableSet_ball
      simp only [hchart] at h3
      have h4 : O.e.real (ball ζ L) ≤ E := measureReal_mono (ball_subset_ball (by linarith))
      have h5 : √(∫ x in ball ζ L, ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ ^ 2) ≤ √Λ * √E := by
        rw [← Real.sqrt_mul hΛ0.le]
        exact Real.sqrt_le_sqrt (h3.trans (by gcongr))
      rw [Real.sqrt_mul hπ.le, Real.sqrt_sq (by linarith)]
      calc √π * L * _ ≤ √π * L * (√Λ * √E) := by gcongr
        _ ≤ 2 * (√π * L * (√Λ * √E)) := by
            have : 0 ≤ √π * L * (√Λ * √E) := by positivity
            linarith
        _ = _ := by ring
    have hℓ : 1 + log L ≤ 1 + log (1 / ρ) := by
      gcongr; rw [hL]; gcongr
    have hℓ1 : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL1]
    have i1 : IntegrableOn (fun x => ‖O.W x - moll O.W s x‖) (ball ζ L) :=
      integrableOn_ball (measurable_diff O hs0) (abs_diff_le O hs0) ζ L
    have i2 := integrableOn_ball hgm hgb ζ L
    have hUx : ∀ x : ℂ, U (ρ • x) = moll O.W s x := fun x => by
      simp only [hU, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have hkm : Measurable fun x => |‖O.W x‖ - 1| := (hWm.norm.sub_const 1).norm
    have hkb : ∀ x, |(|‖O.W x‖ - 1|)| ≤ Λ + 1 := fun x => by
      rw [abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_norm, abs_one]; linarith [hWb x]
    have h2' : ∫ x in ball ζ L, |‖O.W x‖ - 1| ≤ 2 * √π * √Λ * (L * √E) := by
      refine (integral_ball_le_sqrt hkm (fun _ => abs_nonneg _) hkb ζ (by linarith)).trans ?_
      have h3 := O.sq_W (ball ζ L) (hsub L (by linarith)) measurableSet_ball
      simp only [sq_abs]
      have h4 : O.e.real (ball ζ L) ≤ E := measureReal_mono (ball_subset_ball (by linarith))
      have h5 : √(∫ x in ball ζ L, (‖O.W x‖ - 1) ^ 2) ≤ √Λ * √E := by
        rw [← Real.sqrt_mul hΛ0.le]
        exact Real.sqrt_le_sqrt (h3.trans (by gcongr))
      rw [Real.sqrt_mul hπ.le, Real.sqrt_sq (by linarith)]
      calc √π * L * _ ≤ √π * L * (√Λ * √E) := by gcongr
        _ ≤ 2 * (√π * L * (√Λ * √E)) := by
            have : 0 ≤ √π * L * (√Λ * √E) := by positivity
            linarith
        _ = _ := by ring
    have i2' := integrableOn_ball hkm hkb ζ L
    -- a function that is bounded by the distance of `W` to `W_s` plus an `L²`-small term
    have h3 : ∀ f k : ℂ → ℝ, (∀ x, 0 ≤ f (ρ • x)) → (∀ x, f (ρ • x) ≤ ‖O.W x - moll O.W s x‖ + k x) →
        IntegrableOn k (ball ζ L) → ∫ x in ball ζ L, k x ≤ 2 * √π * √Λ * (L * √E) →
        ∫ x in ball ζ L, f (ρ • x) ≤ C' * (L * (1 + log L) * √E + s * E) := by
      intro f k hf0 hf hk h2
      calc _ ≤ ∫ x in ball ζ L, (‖O.W x - moll O.W s x‖ + k x) :=
            integral_mono_of_nonneg (Eventually.of_forall hf0) (i1.add hk) (Eventually.of_forall hf)
        _ = _ + _ := integral_add i1 hk
        _ ≤ Cdist Λ * (L * (1 + log L) * √E + s * E) + 2 * √π * √Λ * (L * √E) := add_le_add h1 h2
        _ ≤ Cdist Λ * (L * (1 + log L) * √E + s * E) + 2 * √π * √Λ * (L * (1 + log L) * √E + s * E) := by
            gcongr
            have : L * √E ≤ L * (1 + log L) * √E := by
              have : L * 1 * √E ≤ L * (1 + log L) * √E := by gcongr
              linarith
            have : 0 ≤ s * E := by positivity
            linarith
        _ ≤ _ := by
            have : 0 ≤ L * (1 + log L) * √E + s * E := by positivity
            rw [hC']; nlinarith
    -- the two error terms
    have t1 : ρ * (1 + log L) * √E ≤ d * (ρ * E) + d * a ^ 2 := by
      have h4 : ρ * (1 + log L) ^ 2 ≤ d ^ 2 * a ^ 2 := by
        have h5 := log_small hρ hρ1 (p1 _ le_rfl)
        have h6 : ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ) ≤ a ^ 2 := by
          rw [sq]; exact mul_le_mul ha ha (Real.rpow_nonneg hρ.le _) ha0.le
        have h7 : ρ = ρ ^ (3 / 20 : ℝ) * (ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by rw [hadd, hadd]; norm_num
        calc ρ * (1 + log L) ^ 2 ≤ ρ * (1 + log (1 / ρ)) ^ 2 := by gcongr
          _ = (ρ ^ (3 / 20 : ℝ) * (1 + log (1 / ρ)) ^ 2) * (ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by
              nth_rewrite 1 [h7]; ring
          _ ≤ (441 * (d ^ 2 / 441)) * a ^ 2 := by gcongr
          _ = _ := by ring
      have h8 : (ρ * (1 + log L) * √E) ^ 2 ≤ (d * (ρ * E) + d * a ^ 2) ^ 2 := by
        have e1 : (ρ * (1 + log L) * √E) ^ 2 = (ρ * (1 + log L) ^ 2) * (ρ * E) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hE0]; ring
        rw [e1]
        have hq : 0 ≤ ρ * E := by positivity
        calc _ ≤ (d ^ 2 * a ^ 2) * (ρ * E) := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (d * (ρ * E) - d * a ^ 2), mul_nonneg (mul_nonneg (sq_nonneg d) (sq_nonneg a)) hq]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h8
    have t2 : ρ * s ≤ d * a := by
      rw [hρs]; refine hsa.trans ?_
      have : d / 10 ^ 12 ≤ d := div_le_self hd0.le (by norm_num)
      gcongr
    have fin : ∀ f : ℂ → ℝ, ∫ x in ball ζ L, f (ρ • x) ≤ C' * (L * (1 + log L) * √E + s * E) →
        ∫ w in ball z a, f w ≤ δ * a * (enB X (gnomF F z) (20 * a) + a ^ 2) := by
     intro f hf
     rw [integral_scale _ hρ z a, ← hζ, ← hL]
     calc ρ ^ 2 * _ ≤ ρ ^ 2 * (C' * (L * (1 + log L) * √E + s * E)) := by gcongr
      _ = C' * ((ρ * L) * (ρ * (1 + log L) * √E) + (ρ * s) * (ρ * E)) := by ring
      _ ≤ C' * (a * (d * (ρ * E) + d * a ^ 2) + (d * a) * (ρ * E)) := by rw [hρL]; gcongr
      _ = C' * d * a * (2 * (ρ * E) + a ^ 2) := by ring
      _ ≤ C' * d * a * (2 * (Λ * (enB X (gnomF F z) (20 * a) + d / 10 * a ^ 2)) + a ^ 2) := by gcongr
      _ ≤ C' * d * a * (4 * Λ * (enB X (gnomF F z) (20 * a) + a ^ 2)) := by
          gcongr
          have h4 := henB (20 * a)
          have h5 : 0 ≤ a ^ 2 := by positivity
          have h6 : d / 10 * a ^ 2 ≤ a ^ 2 := by nlinarith
          have h7 : a ^ 2 ≤ Λ * a ^ 2 := by nlinarith
          nlinarith [mul_nonneg hΛ0.le h4, mul_le_mul_of_nonneg_left h6 hΛ0.le]
      _ = (C' * Λ * 4 * d) * a * (enB X (gnomF F z) (20 * a) + a ^ 2) := by ring
      _ ≤ _ := by
          have := henB (20 * a)
          gcongr
    refine ⟨fin _ (h3 (fun w => ‖U w - dir6 X F (gnomF F w)‖) _ (fun _ => norm_nonneg _) (fun x => ?_) i2 h2),
      fin _ (h3 (fun w => |‖U w‖ - 1|) _ (fun _ => abs_nonneg _) (fun x => ?_) i2' h2')⟩
    · rw [hUx, norm_sub_rev (O.W x) (moll O.W s x)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    · rw [hUx]
      have a1 := abs_norm_sub_norm_le (moll O.W s x) (O.W x)
      rw [norm_sub_rev] at a1
      calc |‖moll O.W s x‖ - 1| = |(‖moll O.W s x‖ - ‖O.W x‖) + (‖O.W x‖ - 1)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr)
  · -- the gradient
    set T : ℝ := L + (s + 5) with hT
    set E := O.e.real (ball ζ T) with hE
    have hE0 : 0 ≤ E := measureReal_nonneg
    have hT3 : T ≤ 3 * L := by linarith
    have hEn : ρ * E ≤ Λ * (enB X (gnomF F z) (4 * a) + d / 10 * a ^ 2) := by
      refine hen T _ (by linarith) (by linarith) ?_
      calc ρ * (2 * T + Λ) = 2 * (ρ * L) + 2 * (ρ * s) + (10 + Λ) * ρ := by rw [hT]; ring
        _ ≤ 2 * a + 2 * (a / 100) + a / 100 := by rw [hρL, hρs]; linarith
        _ ≤ _ := by linarith
    have h1 : ∀ x ∈ ball ζ L, ‖fderiv ℝ (moll O.W s) x‖ ≤ 2 * (Cmoll Λ / s ^ 2) * mm O.e (s + 5) x := by
      intro x hx
      have hx' : ball x (s + 5) ⊆ ball (0 : ℂ) R :=
        (ball_subset_ball' (by rw [mem_ball] at hx; linarith)).trans (hsub T (by linarith))
      refine (norm_fderiv_le_pd _ x).trans ?_
      have a1 := pd_moll_le O hΛ (by linarith : 1 / 4 ≤ s) hx' 0
      have a2 := pd_moll_le O hΛ (by linarith : 1 / 4 ≤ s) hx' 1
      linarith
    have hfd : Continuous (fderiv ℝ (moll O.W s)) := (contDiff_moll hWm hWb hs0).continuous_fderiv one_ne_zero
    have i1 : IntegrableOn (fun x => mm O.e (s + 5) x) (ball ζ L) :=
      integrableOn_ball (measurable_mm O.e (s + 5)) (abs_mm_le O.e (s + 5)) ζ L
    have h2 : ∫ x in ball ζ L, ‖fderiv ℝ (moll O.W s) x‖ ≤
        2 * (Cmoll Λ / s ^ 2) * (π * (L * (s + 5) * √E + (s + 5) ^ 2 * E)) := by
      calc _ ≤ ∫ x in ball ζ L, 2 * (Cmoll Λ / s ^ 2) * mm O.e (s + 5) x := by
            refine setIntegral_mono_on ?_ (i1.const_mul _) measurableSet_ball h1
            exact (hfd.norm.continuousOn.integrableOn_compact (isCompact_closedBall ζ L)).mono_set ball_subset_closedBall
        _ = 2 * (Cmoll Λ / s ^ 2) * ∫ x in ball ζ L, mm O.e (s + 5) x := integral_const_mul _ _
        _ ≤ _ := by
            gcongr
            exact integral_mm_le O.e (by linarith) (by linarith) fun x hx =>
              ball_subset_ball' (by rw [mem_ball] at hx; linarith)
    have hUd : ∀ x : ℂ, ‖fderiv ℝ U (ρ • x)‖ = ρ⁻¹ * ‖fderiv ℝ (moll O.W s) x‖ := by
      intro x
      have h3 : fderiv ℝ U (ρ • x) = ρ⁻¹ • fderiv ℝ (moll O.W s) (ρ⁻¹ • (ρ • x)) := fderiv_comp_smul _
      rw [h3, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    rw [integral_scale _ hρ z a, ← hζ, ← hL]
    simp_rw [hUd]
    rw [integral_const_mul]
    -- the elastic term
    have t1 : ρ * (L / s) ^ 2 ≤ d / 10 * a ^ 2 := by
      have e1 : ρ * (L / s) ^ 2 = ρ ^ (7 / 50 : ℝ) * a ^ 2 := by
        have h3 : L / s = a / ρ ^ (43 / 100 : ℝ) := by rw [hL, hs]; field_simp
        have h4 : ρ = ρ ^ (7 / 50 : ℝ) * (ρ ^ (43 / 100 : ℝ) * ρ ^ (43 / 100 : ℝ)) := by rw [hadd, hadd]; norm_num
        have h5 : 0 < ρ ^ (43 / 100 : ℝ) := Real.rpow_pos_of_pos hρ _
        rw [h3]
        nth_rewrite 1 [h4]
        field_simp
      rw [e1]
      gcongr
      refine (p2 _ (by norm_num)).trans ?_
      exact div_le_div_of_nonneg_left hd0.le (by norm_num) (by norm_num)
    have t2 : 2 * (L / s) * √E ≤ E + (L / s) ^ 2 := by
      nlinarith [sq_nonneg (√E - L / s), Real.sq_sqrt hE0]
    have hs5' : s + 5 ≤ 2 * s := by linarith
    calc ρ ^ 2 * (ρ⁻¹ * ∫ x in ball ζ L, ‖fderiv ℝ (moll O.W s) x‖)
        = ρ * ∫ x in ball ζ L, ‖fderiv ℝ (moll O.W s) x‖ := by field_simp
      _ ≤ ρ * (2 * (Cmoll Λ / s ^ 2) * (π * (L * (2 * s) * √E + (2 * s) ^ 2 * E))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hρ.le
          gcongr
      _ = 2 * π * Cmoll Λ * (ρ * (2 * (L / s) * √E) + 4 * (ρ * E)) := by field_simp; ring
      _ ≤ 2 * π * Cmoll Λ * (ρ * (E + (L / s) ^ 2) + 4 * (ρ * E)) := by gcongr
      _ = 2 * π * Cmoll Λ * (5 * (ρ * E) + ρ * (L / s) ^ 2) := by ring
      _ ≤ 2 * π * Cmoll Λ * (5 * (Λ * (enB X (gnomF F z) (4 * a) + d / 10 * a ^ 2)) + d / 10 * a ^ 2) := by gcongr
      _ ≤ 2 * π * Cmoll Λ * (6 * Λ * (enB X (gnomF F z) (4 * a) + δ * a ^ 2)) := by
          gcongr
          have h4 := henB (4 * a)
          have h5 : 0 ≤ a ^ 2 := by positivity
          have h6 : d / 10 * a ^ 2 ≤ δ * a ^ 2 := by gcongr; linarith
          have h8 : 0 ≤ δ * a ^ 2 := by positivity
          have h7 : δ * a ^ 2 ≤ Λ * (δ * a ^ 2) := by nlinarith
          nlinarith [mul_nonneg hΛ0.le h4, mul_le_mul_of_nonneg_left h6 hΛ0.le]
      _ = 12 * π * Cmoll Λ * Λ * (enB X (gnomF F z) (4 * a) + δ * a ^ 2) := by ring
      _ ≤ _ := by
          have h4 := henB (4 * a)
          gcongr
          linarith

end Paper3.SqrtLimit.S
