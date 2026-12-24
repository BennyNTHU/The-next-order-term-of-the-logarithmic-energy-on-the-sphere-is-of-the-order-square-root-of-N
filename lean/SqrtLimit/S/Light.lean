import SqrtLimit.S.BV
import SqrtLimit.S.Chart
import SqrtUpper.A.CompatGeom
import SqrtLimit.U.CubeMis

/-!
# Node S, sub-node (L): squares with little energy

`gain_local`: Node G in the gnomonic chart of any frame, for the direction field instead of the field `W`, with a constant of
modulus `1`. `lightStatement`: the same on a square in face coordinates (`Chart.integral_chart`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A
open Paper3.SqrtLimit.P

/-- The nearest unit number. -/
theorem exists_unit (c : ℂ) : ∃ α : ℝ, ‖c - Complex.exp ((6 * α : ℝ) * Complex.I)‖ = |‖c‖ - 1| := by
  refine ⟨Complex.arg c / 6, ?_⟩
  rw [show ((6 * (Complex.arg c / 6) : ℝ) : ℂ) = (Complex.arg c : ℂ) by push_cast; ring]
  set u := Complex.exp (Complex.arg c * Complex.I) with hu
  have hc : c = ((‖c‖ : ℝ) : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I c).symm
  have h1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have : c - u = ((‖c‖ - 1 : ℝ) : ℂ) * u := by
    nth_rewrite 1 [hc]; push_cast; ring
  rw [this, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 4000000 in
/-- **The gain for the direction field.** -/
theorem gain_local (hF : FieldStatement) (hG : GainStatement) : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ δ : ℝ, 0 < δ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (F : Frame) (a : ℝ),
      rhoN N ^ (17 / 40 : ℝ) ≤ a → a ≤ 2 * rhoN N ^ (2 / 5 : ℝ) → enB X F.u (50 * a) ≤ t * a →
      ∃ α : ℝ, ∫ z in ball (0 : ℂ) a, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * α : ℝ) * Complex.I)‖ ≤
        a * (η * enB X F.u (50 * a) + δ * a ^ 2) := by
  obtain ⟨Λ, κ₀, N₁, hΛ, hκ, hF⟩ := hF
  have hΛ0 : 0 < Λ := by linarith
  have hπ := pi_pos
  intro η hη
  obtain ⟨t₁, CG, ht₁, hCG, hG⟩ := hG Λ κ₀ hΛ hκ (η / (4 * Λ)) (by positivity)
  refine ⟨t₁ / (2 * Λ), by positivity, fun δ hδ => ?_⟩
  set B : ℝ := 2 * √π * √Λ with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨d, hd0, hd1, hd2, hd3, hd4⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ B * Λ * d ≤ η / 2 ∧ d * (η + B + 2 * CG) ≤ δ ∧
      Λ * d ≤ t₁ / 2 := by
    refine ⟨min 1 (min (η / (2 * (B * Λ))) (min (δ / (η + B + 2 * CG)) (t₁ / (2 * Λ)))), by positivity, min_le_left _ _,
      ?_, ?_, ?_⟩
    · calc B * Λ * _ ≤ B * Λ * (η / (2 * (B * Λ))) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = _ := by field_simp
    · calc _ ≤ δ / (η + B + 2 * CG) * (η + B + 2 * CG) := by
            gcongr; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        _ = _ := by field_simp
    · calc Λ * _ ≤ Λ * (t₁ / (2 * Λ)) := by
            gcongr; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        _ = _ := by field_simp
  obtain ⟨N₂, hN₂, hsm⟩ := rho_small (show 0 < min (d ^ 2 / 441) (min (d / 10 ^ 12) (1 / (100 * (10 + Λ)))) by positivity)
  refine ⟨max N₁ N₂, fun N hN X hX F a ha ha2 hent => ?_⟩
  have hN3 : 3 ≤ N := hN₂.trans ((le_max_right _ _).trans hN)
  obtain ⟨hρ, hρ1, hp⟩ := hsm N ((le_max_right _ _).trans hN)
  set ρ := rhoN N with hρd
  have p1 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ d ^ 2 / 441 := fun p h => (hp p h).trans (min_le_left _ _)
  have p2 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ d / 10 ^ 12 := fun p h =>
    (hp p h).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p3 : ∀ p : ℝ, 1 / 200 ≤ p → ρ ^ p ≤ 1 / (100 * (10 + Λ)) := fun p h =>
    (hp p h).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hadd : ∀ p r : ℝ, ρ ^ p * ρ ^ r = ρ ^ (p + r) := fun p r => (Real.rpow_add hρ p r).symm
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
  have ha0 : 0 < a := (Real.rpow_pos_of_pos hρ _).trans_le ha
  set L : ℝ := a / ρ with hL
  have hρL : ρ * L = a := by rw [hL]; field_simp
  have hρa' : ρ ≤ a := by
    have : ρ ^ (1 : ℝ) ≤ ρ ^ (17 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hρ]; linarith
  have hLR : 16 * L ≤ R := by
    rw [hL, hR, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hρ.le (2 / 5 : ℝ)]) hρ.le
  have hsub : ball (0 : ℂ) (16 * L) ⊆ ball 0 R := ball_subset_ball hLR
  have hsub1 : ball (0 : ℂ) L ⊆ ball 0 (16 * L) := ball_subset_ball (by linarith)
  have hchart : ∀ x : ℂ, chartPt N F x = gnomF F (ρ • x) := fun x => by
    rw [chartPt, ← hρd, Complex.real_smul]
  have ha1 : a ≤ 1 := by
    have h1 : 2 * ρ ^ (2 / 5 : ℝ) ≤ 2 * (1 / (100 * (10 + Λ))) := by gcongr; exact p3 _ (by norm_num)
    have h2 : 2 * (1 / (100 * (10 + Λ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hρa : (10 + Λ) * ρ ≤ a / 100 := by
    have h1 : ρ = ρ ^ (23 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ) := by rw [hadd]; norm_num
    calc (10 + Λ) * ρ = (10 + Λ) * (ρ ^ (23 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by rw [← h1]
      _ ≤ (10 + Λ) * (1 / (100 * (10 + Λ)) * a) := by gcongr; exact p3 _ (by norm_num)
      _ = a / 100 := by field_simp
  -- the energy
  set E := O.e.real (ball 0 (16 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  set en := enB X F.u (50 * a) with hen
  have hen0 : 0 ≤ en := mul_nonneg hρ.le measureReal_nonneg
  have hEn : ρ * E ≤ Λ * (en + d / 10 * a ^ 2) := by
    have h1 := hO2 0 (16 * L) (by linarith) hsub
    rw [hchart, smul_zero, gnomF_zero, hρR] at h1
    have h2 : excessBall X F.u (ρ * (2 * (16 * L) + Λ)) ≤ excessBall X F.u (50 * a) := by
      refine measureReal_mono fun x hx => le_trans (show ‖(x : Space) - F.u‖ ≤ _ from hx) ?_
      calc ρ * (2 * (16 * L) + Λ) = 32 * (ρ * L) + Λ * ρ := by ring
        _ ≤ _ := by rw [hρL]; linarith
    have h3 : ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * (16 * L) ^ 2) ≤ d / 10 * a ^ 2 := by
      have e1 : (ρ ^ (2 / 5 : ℝ)) ^ 4 = ρ ^ (8 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
      have e2 : ρ * ρ ^ (8 / 5 : ℝ) = ρ ^ (3 / 5 : ℝ) * ρ ^ 2 := by
        rw [← Real.rpow_natCast ρ 2, hadd]
        nth_rewrite 1 [← Real.rpow_one ρ]
        rw [hadd]; norm_num
      calc ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * (16 * L) ^ 2)
          = 256 * 10 ^ 8 * (ρ * (ρ ^ (2 / 5 : ℝ)) ^ 4) * L ^ 2 := by ring
        _ = 256 * 10 ^ 8 * ρ ^ (3 / 5 : ℝ) * (ρ * L) ^ 2 := by rw [e1, e2]; ring
        _ ≤ 256 * 10 ^ 8 * (d / 10 ^ 12) * a ^ 2 := by rw [hρL]; gcongr; exact p2 _ (by norm_num)
        _ ≤ _ := by nlinarith [sq_nonneg a, mul_nonneg hd0.le (sq_nonneg a)]
    calc ρ * E ≤ ρ * (Λ * (excessBall X F.u (ρ * (2 * (16 * L) + Λ)) +
          (100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * (16 * L) ^ 2)) := by gcongr
      _ = Λ * (ρ * excessBall X F.u (ρ * (2 * (16 * L) + Λ)) + ρ * ((100 * ρ ^ (2 / 5 : ℝ)) ^ 4 * (16 * L) ^ 2)) := by ring
      _ ≤ Λ * (ρ * excessBall X F.u (50 * a) + d / 10 * a ^ 2) := by gcongr
      _ = _ := rfl
  have hEt : E ≤ t₁ * L := by
    have h1 : ρ * E ≤ ρ * (t₁ * L) := by
      calc ρ * E ≤ Λ * (en + d / 10 * a ^ 2) := hEn
        _ ≤ Λ * (t₁ / (2 * Λ) * a + d * a) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hent ?_) hΛ0.le
            have : a ^ 2 ≤ a := by nlinarith
            have : d * a ^ 2 ≤ d * a := by gcongr
            nlinarith [mul_nonneg hd0.le (sq_nonneg a)]
        _ = t₁ / 2 * a + Λ * d * a := by field_simp
        _ ≤ t₁ / 2 * a + t₁ / 2 * a := by gcongr
        _ = ρ * (t₁ * L) := by rw [show ρ * (t₁ * L) = t₁ * (ρ * L) by ring, hρL]; ring
    exact le_of_mul_le_mul_left h1 hρ
  obtain ⟨c, hc, h1⟩ := hG R O 0 L hL1 hsub hEt
  obtain ⟨α, hα⟩ := exists_unit c
  refine ⟨α, ?_⟩
  set u := Complex.exp ((6 * α : ℝ) * Complex.I) with hu
  -- integrals in lattice units
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F
  have hWm := O.measurable_W
  have hWb := O.norm_W
  have hdm : Measurable fun x : ℂ => dir6 X F (gnomF F (ρ • x)) :=
    (measurable_dir6_gnomF X F).comp (measurable_const_smul ρ)
  have hgm : Measurable fun x => ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ := (hWm.sub hdm).norm
  have hgb : ∀ x, |‖O.W x - dir6 X F (gnomF F (ρ • x))‖| ≤ Λ + M := fun x => by
    rw [abs_norm]; exact (norm_sub_le _ _).trans (add_le_add (hWb _) (hM _))
  have hkm : Measurable fun x => |‖O.W x‖ - 1| := (hWm.norm.sub_const 1).norm
  have hkb : ∀ x, |(|‖O.W x‖ - 1|)| ≤ Λ + 1 := fun x => by
    rw [abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_norm, abs_one]; linarith [hWb x]
  have hcm : Measurable fun x => ‖O.W x - c‖ := (hWm.sub_const c).norm
  have hcb : ∀ x, |‖O.W x - c‖| ≤ Λ + ‖c‖ := fun x => by
    rw [abs_norm]; exact (norm_sub_le _ _).trans (by gcongr; exact hWb _)
  have h4 : O.e.real (ball 0 L) ≤ E := measureReal_mono hsub1
  have i1 := integrableOn_ball hgm hgb 0 L
  have i2 := integrableOn_ball hkm hkb 0 L
  have i3 := integrableOn_ball hcm hcb 0 L
  have hsq : ∀ I : ℝ, I ≤ Λ * O.e.real (ball 0 L) → √(π * L ^ 2) * √I ≤ B / 2 * (L * √E) := by
    intro I hI
    have h5 : √I ≤ √Λ * √E := by
      rw [← Real.sqrt_mul hΛ0.le]
      exact Real.sqrt_le_sqrt (hI.trans (by gcongr))
    rw [Real.sqrt_mul hπ.le, Real.sqrt_sq (by linarith)]
    calc √π * L * _ ≤ √π * L * (√Λ * √E) := by gcongr
      _ = _ := by rw [hB]; ring
  have j1 : ∫ x in ball (0 : ℂ) L, ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ ≤ B / 2 * (L * √E) := by
    refine (integral_ball_le_sqrt hgm (fun _ => norm_nonneg _) hgb 0 (by linarith)).trans (hsq _ ?_)
    have h3 := hO1 (ball 0 L) (hsub1.trans hsub) measurableSet_ball
    simpa only [hchart] using h3
  have j2 : ∫ x in ball (0 : ℂ) L, |‖O.W x‖ - 1| ≤ B / 2 * (L * √E) := by
    refine (integral_ball_le_sqrt hkm (fun _ => abs_nonneg _) hkb 0 (by linarith)).trans (hsq _ ?_)
    simpa only [sq_abs] using O.sq_W (ball 0 L) (hsub1.trans hsub) measurableSet_ball
  have hvol : volume.real (ball (0 : ℂ) L) = π * L ^ 2 := area_ball 0 (by linarith)
  have ic : ∀ r : ℝ, IntegrableOn (fun _ : ℂ => r) (ball 0 L) := fun r => integrableOn_const measure_ball_lt_top.ne
  have j3 : ∫ _ in ball (0 : ℂ) L, |‖c‖ - 1| ≤
      (∫ x in ball (0 : ℂ) L, ‖O.W x - c‖) + ∫ x in ball (0 : ℂ) L, |‖O.W x‖ - 1| := by
    rw [← integral_add i3 i2]
    refine integral_mono (ic _) (i3.add i2) fun x => ?_
    have a1 := abs_norm_sub_norm_le c (O.W x)
    rw [norm_sub_rev] at a1
    calc |‖c‖ - 1| = |(‖c‖ - ‖O.W x‖) + (‖O.W x‖ - 1)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by simpa using a1)
  have j4 : ∫ x in ball (0 : ℂ) L, ‖dir6 X F (gnomF F (ρ • x)) - u‖ ≤
      B * (L * √E) + 2 * (L * (η / (4 * Λ) * E + CG * (1 + log L) ^ 2)) := by
    calc _ ≤ ∫ x in ball (0 : ℂ) L, ((‖O.W x - dir6 X F (gnomF F (ρ • x))‖ + ‖O.W x - c‖) + |‖c‖ - 1|) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ((i1.add i3).add (ic _))
            (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← hα]
          have e : dir6 X F (gnomF F (ρ • x)) - u = -(O.W x - dir6 X F (gnomF F (ρ • x))) + (O.W x - c) + (c - u) := by ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
      _ = ((∫ x in ball (0 : ℂ) L, ‖O.W x - dir6 X F (gnomF F (ρ • x))‖) + ∫ x in ball (0 : ℂ) L, ‖O.W x - c‖) +
            ∫ _ in ball (0 : ℂ) L, |‖c‖ - 1| := by
          have i13 : IntegrableOn (fun x => ‖O.W x - dir6 X F (gnomF F (ρ • x))‖ + ‖O.W x - c‖) (ball 0 L) := i1.add i3
          rw [integral_add i13 (ic _), integral_add i1 i3]
      _ ≤ _ := by linarith
  rw [integral_scale (fun z => ‖dir6 X F (gnomF F z) - u‖) hρ 0 a, smul_zero, ← hL]
  -- the error terms
  have hℓ : 1 + log L ≤ 1 + log (1 / ρ) := by
    gcongr; rw [hL]; gcongr
  have hℓ1 : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL1]
  have h6 : ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ) ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul ha ha (Real.rpow_nonneg hρ.le _) ha0.le
  have h7 : ρ = ρ ^ (3 / 20 : ℝ) * (ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by rw [hadd, hadd]; norm_num
  have t1 : ρ * (1 + log L) ^ 2 ≤ d * a ^ 2 := by
    have h5 := log_small hρ hρ1 (p1 _ le_rfl)
    calc ρ * (1 + log L) ^ 2 ≤ ρ * (1 + log (1 / ρ)) ^ 2 := by gcongr
      _ = (ρ ^ (3 / 20 : ℝ) * (1 + log (1 / ρ)) ^ 2) * (ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := by
          nth_rewrite 1 [h7]; ring
      _ ≤ (441 * (d ^ 2 / 441)) * a ^ 2 := by gcongr
      _ = d * d * a ^ 2 := by ring
      _ ≤ 1 * d * a ^ 2 := by gcongr
      _ = _ := by ring
  have t2 : ρ * √E ≤ d * (ρ * E) + d * a ^ 2 := by
    have h8 : ρ ≤ d * (d * a ^ 2) := by
      calc ρ = ρ ^ (3 / 20 : ℝ) * (ρ ^ (17 / 40 : ℝ) * ρ ^ (17 / 40 : ℝ)) := h7
        _ ≤ (d ^ 2 / 441) * a ^ 2 := by gcongr; exact p1 _ (by norm_num)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg a)]
    have h9 : (ρ * √E) ^ 2 ≤ (d * (ρ * E) + d * a ^ 2) ^ 2 := by
      have e1 : (ρ * √E) ^ 2 = ρ * (ρ * E) := by rw [mul_pow, Real.sq_sqrt hE0]; ring
      rw [e1]
      have hq : 0 ≤ ρ * E := by positivity
      calc _ ≤ (d * (d * a ^ 2)) * (ρ * E) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (d * (ρ * E) - d * a ^ 2), mul_nonneg (mul_nonneg (sq_nonneg d) (sq_nonneg a)) hq]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h9
  have hq : 0 ≤ ρ * E := by positivity
  have ha2' : 0 ≤ a ^ 2 := by positivity
  calc ρ ^ 2 * _ ≤ ρ ^ 2 * (B * (L * √E) + 2 * (L * (η / (4 * Λ) * E + CG * (1 + log L) ^ 2))) := by gcongr
    _ = (ρ * L) * (B * (ρ * √E) + 2 * (η / (4 * Λ) * (ρ * E) + CG * (ρ * (1 + log L) ^ 2))) := by ring
    _ ≤ a * (B * (d * (ρ * E) + d * a ^ 2) + 2 * (η / (4 * Λ) * (ρ * E) + CG * (d * a ^ 2))) := by rw [hρL]; gcongr
    _ = a * ((B * d + η / (2 * Λ)) * (ρ * E) + (B + 2 * CG) * d * a ^ 2) := by field_simp; ring
    _ ≤ a * ((B * d + η / (2 * Λ)) * (Λ * (en + d / 10 * a ^ 2)) + (B + 2 * CG) * d * a ^ 2) := by gcongr
    _ = a * ((B * Λ * d + η / 2) * (en + d / 10 * a ^ 2) + (B + 2 * CG) * d * a ^ 2) := by field_simp
    _ ≤ a * ((η / 2 + η / 2) * (en + d * a ^ 2) + (B + 2 * CG) * d * a ^ 2) := by
        have : d / 10 * a ^ 2 ≤ d * a ^ 2 := by gcongr; linarith
        gcongr
    _ = a * (η * en + d * (η + B + 2 * CG) * a ^ 2) := by ring
    _ ≤ _ := by gcongr

/-! ## Squares -/

/-- The coordinates of the points of a square, in the chart of its frame. -/
theorem coo_square {J : ℕ} (hJ : (1 / 2 : ℝ) ^ J ≤ 1 / 4) (R : Frame) {q : Sq J} {z : ℂ} (hz : z ∈ sqBox q) :
    1 / 2 ≤ ⟪gnomF (rot R (face q.1)) z, (rot R (frameQ q)).u⟫_ℝ ∧
      coo (rot R (frameQ q)) (gnomF (rot R (face q.1)) z) ∈ ball (0 : ℂ) (2 * (1 / 2) ^ J) := by
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  set F' := rot R (frameQ q)
  set x := gnomF (rot R (face q.1)) z with hx
  have hx1 : ‖x‖ = 1 := norm_gnomF _ _
  have hd : ‖x - F'.u‖ ^ 2 ≤ 2 * h ^ 2 := by
    have h1 := U.CubeMis.dist_centre_sq (q := q) (x := gnom q.1 z) ⟨z, hz, rfl⟩
    have e : ((1 : ℝ) / 4) ^ J = h ^ 2 := by rw [hh, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e] at h1
    have e2 : x - F'.u = act R (gnom q.1 z - (frameQ q).u) := by
      rw [act_sub, gnom, act_gnomF]; rfl
    rw [e2, norm_act, norm_sub_rev]; exact h1
  set u := ⟪x, F'.u⟫_ℝ with hu
  have e1 : ‖x - F'.u‖ ^ 2 = 2 - 2 * u := by
    rw [norm_sub_sq_real, hx1, U.CubeMis.norm_u]; ring
  have hu1 : 1 - h ^ 2 ≤ u := by linarith
  have hh2 : h ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨by linarith, ?_⟩
  rw [mem_ball_zero_iff]
  have hu0 : 0 < u := by linarith
  have hsq := Paper3.SqrtUpper.A3.Defect.frame_sq F' hx1
  have e2 : ‖coo F' x‖ ^ 2 * u ^ 2 = 1 - u ^ 2 := by
    rw [normSq_eq]
    simp only [coo]
    rw [← hu] at hsq ⊢
    field_simp
    linarith
  have hule : u ≤ 1 := by linarith [sq_nonneg ‖x - F'.u‖]
  by_contra hc
  push Not at hc
  have h3 : (2 * h) ^ 2 ≤ ‖coo F' x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
  have h4 : (2 * h) ^ 2 * u ^ 2 ≤ 1 - u ^ 2 := by rw [← e2]; gcongr
  have h5 : 1 / 2 < u ^ 2 := by nlinarith
  nlinarith [sq_nonneg h, mul_pos h0 h0]

theorem sqBox_norm {J : ℕ} {q : Sq J} {z : ℂ} (hz : z ∈ sqBox q) : ‖z‖ ^ 2 ≤ 2 := by
  have h1 := Paper3.SqrtUpper.A3.Compat.odd_abs (J := J) q.2.1.isLt
  have h2 := Paper3.SqrtUpper.A3.Compat.odd_abs (J := J) q.2.2.isLt
  rw [← Paper3.SqrtUpper.A3.Compat.centre_re' q] at h1
  rw [← Paper3.SqrtUpper.A3.Compat.centre_im' q] at h2
  obtain ⟨h3, h4⟩ := hz
  rw [← Paper3.SqrtUpper.A3.eps_eq] at h3 h4
  have k1 : |z.re| ≤ 1 := by
    have := abs_add_le (z.re - (centre q).re) (centre q).re
    rw [sub_add_cancel] at this; linarith
  have k2 : |z.im| ≤ 1 := by
    have := abs_add_le (z.im - (centre q).im) (centre q).im
    rw [sub_add_cancel] at this; linarith
  rw [normSq_eq]
  have := sq_le_one_iff_abs_le_one z.re |>.2 k1
  have := sq_le_one_iff_abs_le_one z.im |>.2 k2
  linarith

theorem measurableSet_sqBox {J : ℕ} (q : Sq J) : MeasurableSet (sqBox q) := by
  have h1 : Measurable fun z : ℂ => |z.re - (centre q).re| := by fun_prop
  have h2 : Measurable fun z : ℂ => |z.im - (centre q).im| := by fun_prop
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

theorem lightStatement (hF : FieldStatement) (hG : GainStatement) : LightStatement := by
  intro η hη
  obtain ⟨t, ht, hg⟩ := gain_local hF hG (η / 512) (by positivity)
  refine ⟨2 * t, by positivity, fun δ hδ => ?_⟩
  obtain ⟨N₁, hg⟩ := hg (δ / 2048) (by positivity)
  obtain ⟨N₂, hN₂, hsm⟩ := rho_small (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨max N₁ N₂, fun N hN X hX R J hJ q hq => ?_⟩
  obtain ⟨hρ, hρ1, hp⟩ := hsm N ((le_max_right _ _).trans hN)
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have h4 : h ≤ 1 / 4 := hJ.2.trans (hp _ (by norm_num))
  set F' := rot R (frameQ q) with hF'
  have e0 : enB X F'.u (50 * (2 * h)) = enQ X R q := by
    unfold enQ; congr 1; ring
  obtain ⟨α, hα⟩ := hg N ((le_max_left _ _).trans hN) X hX F' (2 * h)
    ((Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)).trans (hJ.1.trans (by linarith)))
    (by gcongr; exact hJ.2) (by rw [e0]; linarith)
  rw [e0] at hα
  refine ⟨⟨frameQ q, α, α⟩, rfl, ?_⟩
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F'
  set c := Complex.exp ((6 * α : ℝ) * Complex.I) with hc
  have h1 := integral_chart (F := rot R (face q.1)) (F' := F') (S := sqBox q) (S' := ball (0 : ℂ) (2 * h))
    (measurableSet_sqBox q) measure_ball_lt_top.ne (fun _ hz => sqBox_norm hz)
    (fun z hz => by linarith [(coo_square h4 R hz).1]) (fun z hz => (coo_square h4 R hz).2)
    (g := fun x => ‖dir6 X F' x - c‖) ((measurable_dir6 X F').sub_const c).norm (fun _ => norm_nonneg _)
    (M := M + ‖c‖) (fun x => (norm_sub_le _ _).trans (by gcongr; exact hM x))
  have e1 : dev X R q ⟨frameQ q, α, α⟩ = ∫ z in sqBox q, ‖dir6 X F' (gnomF (rot R (face q.1)) z) - c‖ := by
    unfold dev
    refine setIntegral_congr_fun (measurableSet_sqBox q) fun z _ => ?_
    simp only [Bi.ang, ite_self]
    rw [gnom, act_gnomF]
  rw [e1]
  refine h1.trans ((mul_le_mul_of_nonneg_left hα (by norm_num)).trans (le_of_eq ?_))
  ring

end Paper3.SqrtLimit.S
