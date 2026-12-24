import SqrtLimit.X.Excellent.Field

/-!
# X3, part 12: the two integrals of `Piece.Close`

`field_close`: if the potential is `κ`-close to the lattice potential off the points and `∫ |E − ∇z|² ≤ κ`, then the
field and the potential are `η`-close in `L²` off the balls of radius `1/10` around the lattice points.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy.Triangular (spacing)
open SphericalLogEnergy.Sector (vertexValue)

variable {C₀ δ A L : ℝ}

/-- The disk without the balls around the lattice points. -/
def Off (α : ℝ) (o w₀ : ℂ) (R : ℝ) : Set ℂ := ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10)

theorem mem_Off {α : ℝ} {o w₀ : ℂ} {R : ℝ} {w : ℂ} (hw : w ∈ Off α o w₀ R) :
    ‖w - w₀‖ < R ∧ ∀ m, 1 / 10 ≤ ‖w - lp α o m‖ := by
  refine ⟨by have := hw.1; rwa [mem_ball, dist_eq_norm] at this, fun m => ?_⟩
  by_contra h
  push Not at h
  exact hw.2 (mem_iUnion₂.2 ⟨lp α o m, mem_Lat.2 ⟨m, rfl⟩, by rwa [mem_ball, dist_eq_norm]⟩)

theorem Off_meas (α : ℝ) (o w₀ : ℂ) (R : ℝ) : MeasurableSet (Off α o w₀ R) :=
  measurableSet_ball.diff (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet

theorem Off_fin (α : ℝ) (o w₀ : ℂ) (R : ℝ) : volume (Off α o w₀ R) ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne

theorem Off_vol (α : ℝ) (o w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) : volume.real (Off α o w₀ R) ≤ π * R ^ 2 := by
  rw [← vol_ball w₀ hR]; exact measureReal_mono sdiff_subset measure_ball_lt_top.ne

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R α : ℝ} {o : ℂ} {κ : ℝ} (h : Fh D w₀ R α o κ)
  {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ} (M : Mt D w₀ R α o κ I p)
include h M

/-- `ξ` is small off the poles. -/
theorem Mt.xi_small {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 2) (hoff : ∀ m, 1 / 5 ≤ ‖w - lp α o m‖) {x : ℝ}
    (hx : x = (logPot D.P D.Z w - latZ α o w) + ∑ m ∈ I, (log ‖w - p m‖ - log ‖w - lp α o m‖)) :
    |x| ≤ κ + I.card * (10 * κ) := by
  have h1 := M.far h (w := w) (by linarith) (b := 1 / 10) (by norm_num) (fun m _ => by linarith [hoff m, h.hκ1])
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add (h.pot w hw h1) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
  refine (log_sub_le (b := 1 / 10) (by norm_num) (h1 _ (M.pP m hm)) (by linarith [hoff m])).trans ?_
  have h2 : |‖w - p m‖ - ‖w - lp α o m‖| ≤ κ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show w - p m - (w - lp α o m) = -(p m - lp α o m) by ring, norm_neg]; exact M.near m hm
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- **The energy estimate.** -/
theorem Mt.V_energy (hv : ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 ≤ κ) :
    (∫ w, cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2 ≤
      10 * κ + 1280 * (κ + I.card * (10 * κ)) ^ 2 * (π * (R + 2) ^ 2)) ∧
    Integrable fun w => cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2 := by
  classical
  have hR := h.hR
  obtain ⟨B, hB0, hB⟩ := M.V_bound h
  obtain ⟨ξ, K, hK, hξ⟩ := M.exists_xi h
  have hcut0 : ∀ w, R + 2 ≤ ‖w - w₀‖ → cutU α o w₀ R w = 0 := fun w hw => cutU_zero hR hw
  constructor
  · have hc := cacc (V := Vf D w₀ R α o I p) Vf_meas hB (r := R + 5 / 2) (r' := R + 2) (w₀ := w₀) (by linarith)
      (fun φ h1 h2 h3 => M.Vweak h h1 h2 h3) hK (χ := cutU α o w₀ R) cutU_lip cutU_nonneg cutU_le hcut0
      (a := κ + I.card * (10 * κ)) (by have := h.hκ; positivity) (Eventually.of_forall fun w hw => by
        have h1 : ‖w - w₀‖ ≤ R + 2 := by
          by_contra hc
          push Not at hc
          refine hw (grad_zero (c := 0) ?_)
          have : ∀ᶠ y in 𝓝 w, R + 2 < ‖y - w₀‖ :=
            (by fun_prop : Continuous fun y : ℂ => ‖y - w₀‖).continuousAt.eventually (lt_mem_nhds hc)
          filter_upwards [this] with y hy using hcut0 y hy.le
        have h2 : ∀ m, 1 / 5 ≤ ‖w - lp α o m‖ := fun m => by
          by_contra hc
          exact hw (cutU_near hR (not_le.1 hc))
        refine M.xi_small h h1 h2 ?_
        rw [hξ w (by rw [mem_closedBall, dist_eq_norm]; linarith)]
        refine M.xi_eq h (by linarith) fun m _ e => ?_
        have := h2 m
        rw [e, sub_self, norm_zero] at this; linarith)
    refine hc.trans ?_
    rw [vol_ball w₀ (by linarith)]
    have e : ∫ w in ball w₀ (R + 2), ‖Vf D w₀ R α o I p w - gradient ξ w‖ ^ 2 =
        ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (M.grad_xi h hξ), ae_restrict_mem measurableSet_ball] with w h1 h2
      rw [h1 (ball_subset_ball (by linarith) h2)]
    rw [e]
    linarith
  · refine Integrable.mono' ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const (C := B ^ 2)
      (measure_ball_lt_top (x := w₀) (r := R + 2)).ne))
      ((cutU_lip.continuous.measurable.pow_const 2).mul (Vf_meas.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hB] with w hw
    by_cases hwb : w ∈ ball w₀ (R + 2)
    · rw [indicator_of_mem hwb, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * B ^ 2 := mul_le_mul (pow_le_one₀ (cutU_nonneg w) (cutU_le w)) (pow_le_pow_left₀ (norm_nonneg _) hw 2)
            (by positivity) zero_le_one
        _ = _ := one_mul _
    · rw [mem_ball, dist_eq_norm, not_lt] at hwb
      rw [hcut0 w hwb]; simp; exact indicator_nonneg (fun _ _ => by positivity) _

theorem Mt.field_int (hv : ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 ≤ κ) :
    ∫ w in Off α o w₀ R, ‖D.E w - latE α o w‖ ^ 2 ≤
      2 * (10 * κ + 1280 * (κ + I.card * (10 * κ)) ^ 2 * (π * (R + 2) ^ 2)) + 2 * (I.card * (400 * κ)) ^ 2 * (π * R ^ 2) := by
  have hR := h.hR
  obtain ⟨e1, e2⟩ := M.V_energy h hv
  have pt : ∀ w ∈ Off α o w₀ R, ‖D.E w - latE α o w‖ ^ 2 ≤
      2 * (cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2) + 2 * (I.card * (400 * κ)) ^ 2 := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_Off hw
    have h1' : ‖w - w₀‖ ≤ R + 5 / 2 := by linarith
    obtain ⟨m₀, hm₀, hmw⟩ := M.close h1'
    have hne : w ≠ lp α o m₀ := fun e => by
      have := h2 m₀
      rw [e, sub_self, norm_zero] at this; linarith
    have hfar := M.far h h1' (b := 1 / 20) (by norm_num) (fun m _ => by linarith [h2 m, h.hκ1])
    have e3 : D.E w - latE α o w = Vf D w₀ R α o I p w - ∑ m ∈ I, (polU (p m) w - polU (lp α o m) w) := by
      rw [Vf, indicator_of_mem (by rw [mem_closedBall, dist_eq_norm]; exact h1'), Eb, hg_grad hmw hne, Finset.sum_sub_distrib]
      ring
    have h3 : ‖∑ m ∈ I, (polU (p m) w - polU (lp α o m) w)‖ ≤ I.card * (400 * κ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
      refine (polU_sub_le (b := 1 / 20) (by norm_num) (hfar _ (M.pP m hm)) (by linarith [h2 m])).trans ?_
      have := M.near m hm
      rw [div_le_iff₀ (by norm_num)]; linarith
    rw [e3, cutU_one h1, one_pow, one_mul]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (Vf D w₀ R α o I p w) (∑ m ∈ I, (polU (p m) w - polU (lp α o m) w)))) 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖Vf D w₀ R α o I p w‖ - ‖∑ m ∈ I, (polU (p m) w - polU (lp α o m) w)‖)]
  have hm := Off_meas α o w₀ R
  have i2 : IntegrableOn (fun _ => 2 * ((I.card : ℝ) * (400 * κ)) ^ 2) (Off α o w₀ R) := integrableOn_const (Off_fin α o w₀ R)
  have i1 : IntegrableOn (fun w => 2 * (cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2)) (Off α o w₀ R) :=
    (e2.const_mul 2).integrableOn
  calc ∫ w in Off α o w₀ R, ‖D.E w - latE α o w‖ ^ 2
      ≤ ∫ w in Off α o w₀ R, (2 * (cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2) + 2 * (I.card * (400 * κ)) ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (i1.add i2) ?_
        filter_upwards [ae_restrict_mem hm] with w hw using pt w hw
    _ = 2 * (∫ w in Off α o w₀ R, cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2) +
        volume.real (Off α o w₀ R) * (2 * (I.card * (400 * κ)) ^ 2) := by
        rw [integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
        have h1 : ∫ w in Off α o w₀ R, cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2 ≤
            ∫ w, cutU α o w₀ R w ^ 2 * ‖Vf D w₀ R α o I p w‖ ^ 2 :=
          setIntegral_le_integral e2 (Eventually.of_forall fun _ => by positivity)
        have h2 := mul_le_mul_of_nonneg_right (Off_vol α o w₀ (R := R) (by linarith))
          (by positivity : 0 ≤ 2 * ((I.card : ℝ) * (400 * κ)) ^ 2)
        linarith

theorem Mt.pot_int {CH : ℝ} (hCH : ∀ r ∈ Icc (1 / 100 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, |Hc r x - vertexValue| ≤ CH) :
    ∫ w in Off α o w₀ R, (logPot D.P D.Z w - latZ α o w) ^ 2 ≤ κ ^ 2 * (π * R ^ 2) + (C₀ + 21 + CH) ^ 2 * (I.card * κ) := by
  have hR := h.hR
  have hκ := h.hκ
  have hκ1 := h.hκ1
  set Sh : Set ℂ := ⋃ m ∈ I, (ball (p m) (1 / 10) \ ball (lp α o m) (1 / 10)) with hSh
  have hShm : MeasurableSet Sh := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball.diff measurableSet_ball
  have hShfin : volume Sh ≠ ⊤ := (measure_biUnion_lt_top I.finite_toSet fun m _ =>
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hvol : volume.real Sh ≤ I.card * κ := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
    have h1 : ball (p m) (1 / 10) \ ball (lp α o m) (1 / 10) ⊆ ball (p m) (1 / 10) \ ball (p m) (1 / 10 - κ) := by
      refine sdiff_subset_sdiff_right (ball_subset_ball' ?_)
      rw [dist_eq_norm]; linarith [M.near m hm]
    refine (measureReal_mono h1 ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).trans ?_
    rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball measure_ball_lt_top.ne, vol_ball _ (by norm_num),
      vol_ball _ (by linarith)]
    nlinarith [pi_pos, pi_lt_d2, mul_pos hκ hκ]
  have pt : ∀ᵐ w, w ∈ Off α o w₀ R → (logPot D.P D.Z w - latZ α o w) ^ 2 ≤
      κ ^ 2 + (C₀ + 21 + CH) ^ 2 * Sh.indicator (fun _ => (1 : ℝ)) w := by
    filter_upwards [not_mem_P D.P] with w hwP hw
    obtain ⟨h1, h2⟩ := mem_Off hw
    by_cases hc : ∀ q ∈ D.P, 1 / 10 ≤ ‖w - q‖
    · have h3 := h.pot w (by linarith) hc
      have h4 : 0 ≤ (C₀ + 21 + CH) ^ 2 * Sh.indicator (fun _ => (1 : ℝ)) w :=
        mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h5
      linarith
    · push Not at hc
      obtain ⟨q, hq, hqw⟩ := hc
      have h3 := norm_sub_le_norm_sub_add_norm_sub q w w₀
      rw [norm_sub_rev q w] at h3
      obtain ⟨m, hm, rfl⟩ := M.matched h hq (by linarith)
      have hS : w ∈ Sh := mem_iUnion₂.2 ⟨m, hm, by rwa [mem_ball, dist_eq_norm], by
        rw [mem_ball, dist_eq_norm, not_lt]; exact h2 m⟩
      rw [indicator_of_mem hS, mul_one]
      have h4 := M.near m hm
      have h5 : 1 / 20 ≤ ‖w - p m‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub w (p m) (lp α o m)
        linarith [h2 m]
      have h6 : ‖w - lp α o m‖ ≤ 2 / 10 := by
        have := norm_sub_le_norm_sub_add_norm_sub w (p m) (lp α o m)
        linarith
      have h7 := D.z_pole (p m) hq (h.sub (by rw [mem_ball, dist_eq_norm]; linarith)) w (fun e => hwP (by rw [e]; exact hq)) hqw.le
      have h8 : |log ‖w - p m‖| ≤ 21 := by
        refine (abs_log_le (by linarith)).trans ?_
        have : ‖w - p m‖⁻¹ ≤ (1 / 20)⁻¹ := inv_anti₀ (by norm_num) h5
        linarith [show ((1 : ℝ) / 20)⁻¹ = 20 by norm_num]
      have h9 : |latZ α o w| ≤ CH := by
        have h0 : 0 < ‖w - lp α o m‖ := by linarith [h2 m]
        obtain ⟨m', hm', -⟩ := exists_nb α o m h0
        rw [latZ_nb hm' h0 (by linarith [spacing_bds.1])]
        exact hCH _ ⟨by linarith [h2 m], by linarith⟩ _ (cosA_mem _ _ _)
      have h10 : |logPot D.P D.Z w - latZ α o w| ≤ C₀ + 21 + CH := by
        rw [abs_le] at *
        constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
      have h11 := pow_le_pow_left₀ (abs_nonneg _) h10 2
      rw [sq_abs] at h11
      linarith [sq_nonneg κ]
  have i2 : IntegrableOn (fun _ => κ ^ 2) (Off α o w₀ R) := integrableOn_const (Off_fin α o w₀ R)
  have i1 : Integrable (Sh.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hShm).2 (integrableOn_const hShfin)
  have i1' : IntegrableOn (fun w => (C₀ + 21 + CH) ^ 2 * Sh.indicator (fun _ => (1 : ℝ)) w) (Off α o w₀ R) :=
    (i1.const_mul _).integrableOn
  calc ∫ w in Off α o w₀ R, (logPot D.P D.Z w - latZ α o w) ^ 2
      ≤ ∫ w in Off α o w₀ R, (κ ^ 2 + (C₀ + 21 + CH) ^ 2 * Sh.indicator (fun _ => (1 : ℝ)) w) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (i2.add i1') ?_
        filter_upwards [ae_restrict_mem (Off_meas α o w₀ R), ae_restrict_of_ae pt] with w h1 h2 using h2 h1
    _ = volume.real (Off α o w₀ R) * κ ^ 2 + (C₀ + 21 + CH) ^ 2 * ∫ w in Off α o w₀ R, Sh.indicator (fun _ => (1 : ℝ)) w := by
        rw [integral_add i2 i1', integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
        have h1 : ∫ w in Off α o w₀ R, Sh.indicator (fun _ => (1 : ℝ)) w ≤ volume.real Sh := by
          refine (setIntegral_le_integral i1 (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)).trans ?_
          rw [integral_indicator hShm]; simp
        have h2 := mul_le_mul_of_nonneg_right (Off_vol α o w₀ (R := R) (by linarith)) (sq_nonneg κ)
        have h3 := mul_le_mul_of_nonneg_left (h1.trans hvol) (sq_nonneg (C₀ + 21 + CH))
        linarith

end

theorem exists_CH : ∃ CH : ℝ, 0 ≤ CH ∧ ∀ r ∈ Icc (1 / 100 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, |Hc r x - vertexValue| ≤ CH := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (Hc_cont.sub (continuousOn_const (c := vertexValue)))
  exact ⟨max B 0, le_max_right _ _, fun r hr x hx => (hB (r, x) ⟨hr, hx⟩).trans (le_max_left _ _)⟩

/-- **The two integrals.** -/
theorem field_close {R η : ℝ} (C₀ : ℝ) (hR : 1 ≤ R) (hη : 0 < η) : ∃ κ > 0, κ ≤ 1 / 1000 ∧ ∀ {δ A L : ℝ}
    {D : Piece C₀ δ A L} {w₀ : ℂ} {α : ℝ} {o : ℂ}, Fh D w₀ R α o κ →
    ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 ≤ κ →
    ∫ w in Off α o w₀ R, ‖D.E w - latE α o w‖ ^ 2 ≤ η ∧ ∫ w in Off α o w₀ R, (logPot D.P D.Z w - latZ α o w) ^ 2 ≤ η := by
  obtain ⟨CH, -, hCH⟩ := exists_CH
  set n : ℝ := 4 * (R + 5) ^ 2 with hn
  set K1 : ℝ := 20 + 2560 * (1 + n * 10) ^ 2 * (π * (R + 2) ^ 2) + 2 * (n * 400) ^ 2 * (π * R ^ 2) with hK1
  set K2 : ℝ := π * R ^ 2 + (C₀ + 21 + CH) ^ 2 * n with hK2
  have hn0 : 0 ≤ n := by positivity
  have hK1' : 0 ≤ K1 := by positivity
  have hK2' : 0 ≤ K2 := by positivity
  refine ⟨min (1 / 1000) (η / (K1 + K2 + 1)), by positivity, min_le_left _ _, fun {δ A L D w₀ α o} h hv => ?_⟩
  set κ := min (1 / 1000) (η / (K1 + K2 + 1)) with hκd
  have hκ := h.hκ
  have hκ1 := h.hκ1
  have hκη : κ * (K1 + K2 + 1) ≤ η := by
    have := min_le_right (1 / 1000) (η / (K1 + K2 + 1))
    rwa [← hκd, le_div_iff₀ (by positivity)] at this
  obtain ⟨I, p, M⟩ := h.exists_mt
  have hc : (I.card : ℝ) ≤ n := M.card
  have hc0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  clear_value κ
  have hκ2 : κ ^ 2 ≤ κ := by nlinarith
  constructor
  · refine (M.field_int h hv).trans ?_
    have h1 : (κ + I.card * (10 * κ)) ^ 2 ≤ (1 + n * 10) ^ 2 * κ := by
      calc (κ + I.card * (10 * κ)) ^ 2 = (1 + I.card * 10) ^ 2 * κ ^ 2 := by ring
        _ ≤ (1 + n * 10) ^ 2 * κ := by gcongr
    have h2 : (I.card * (400 * κ)) ^ 2 ≤ (n * 400) ^ 2 * κ := by
      calc (I.card * (400 * κ)) ^ 2 = (I.card * 400) ^ 2 * κ ^ 2 := by ring
        _ ≤ (n * 400) ^ 2 * κ := by gcongr
    have h3 : 0 ≤ π * (R + 2) ^ 2 := by positivity
    have h4 : 0 ≤ π * R ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 h3
    have h6 := mul_le_mul_of_nonneg_right h2 h4
    have h7 : κ * K1 ≤ η := by nlinarith [mul_nonneg hκ.le hK2']
    refine le_trans (le_of_eq_of_le ?_ (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2560)) (20 * κ))
      (mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 2)))) (le_of_eq_of_le ?_ h7)
    · ring
    · rw [hK1]; ring
  · refine (M.pot_int h hCH).trans ?_
    have h4 : 0 ≤ π * R ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hκ2 h4
    have h6 : (C₀ + 21 + CH) ^ 2 * (I.card * κ) ≤ (C₀ + 21 + CH) ^ 2 * (n * κ) := by gcongr
    have h7 : κ * K2 ≤ η := by nlinarith [mul_nonneg hκ.le hK1']
    refine (add_le_add h5 h6).trans (le_of_eq_of_le ?_ h7)
    rw [hK2]; ring

end Paper3.SqrtLimit.X.ExcAux
