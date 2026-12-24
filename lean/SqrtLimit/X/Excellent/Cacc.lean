import SqrtLimit.X.Excellent.Smooth

/-!
# X3, part 10: the energy estimate (Caccioppoli)

`cacc`: `V` is bounded and weakly divergence-free on a disk, `ξ` Lipschitz, `χ` a cut-off. If `|ξ| ≤ a` where `∇χ ≠ 0`,
then `∫ χ² |V|² ≤ 10 ∫ |V − ∇ξ|² + 1280 a² |disk|`. `cutU`: a cut-off that is constant near the lattice points.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy.Triangular (spacing)

theorem cacc {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ} (hM : ∀ᵐ w, ‖V w‖ ≤ M) {w₀ : ℂ} {r r' : ℝ} (hr : r' < r)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball w₀ r → ∫ w, ⟪V w, gradient φ w⟫_ℝ = 0)
    {ξ : ℂ → ℝ} {K : ℝ≥0} (hξ : LipschitzWith K ξ) {χ : ℂ → ℝ} (hχ : LipschitzWith 8 χ) (h0 : ∀ w, 0 ≤ χ w)
    (h1 : ∀ w, χ w ≤ 1) (hs : ∀ w, r' ≤ ‖w - w₀‖ → χ w = 0) {a : ℝ} (ha : 0 ≤ a)
    (hξa : ∀ᵐ w, gradient χ w ≠ 0 → |ξ w| ≤ a) :
    ∫ w, χ w ^ 2 * ‖V w‖ ^ 2 ≤
      10 * (∫ w in ball w₀ r', ‖V w - gradient ξ w‖ ^ 2) + 1280 * a ^ 2 * volume.real (ball w₀ r') := by
  -- the test function
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ w ∈ closedBall w₀ r', |ξ w| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ r').exists_bound_of_continuousOn hξ.continuous.continuousOn
    exact ⟨B, fun w hw => by simpa using hB w hw⟩
  have hin : ∀ w, χ w ≠ 0 → w ∈ ball w₀ r' := fun w hw' => by
    by_contra h
    rw [mem_ball, dist_eq_norm, not_lt] at h
    exact hw' (hs w h)
  have hφ : LipschitzWith (K + 16 * B.toNNReal) fun w => χ w * (χ w * ξ w) := by
    have key : ∀ w w', χ w' ≠ 0 → |χ w * (χ w * ξ w) - χ w' * (χ w' * ξ w')| ≤ (K + 16 * max B 0) * dist w w' := by
      intro w w' hw'
      have e : χ w * (χ w * ξ w) - χ w' * (χ w' * ξ w') =
          χ w ^ 2 * (ξ w - ξ w') + (χ w + χ w') * (χ w - χ w') * ξ w' := by ring
      have b1 := hB w' (ball_subset_closedBall (hin w' hw'))
      have b2 := hξ.dist_le_mul w w'
      have b3 := hχ.dist_le_mul w w'
      rw [Real.dist_eq] at b2 b3
      have c1 := h0 w; have c2 := h1 w; have c3 := h0 w'; have c4 := h1 w'
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ w)), abs_of_nonneg (add_nonneg c1 c3)]
      have d1 : χ w ^ 2 ≤ 1 := pow_le_one₀ c1 c2
      calc χ w ^ 2 * |ξ w - ξ w'| + (χ w + χ w') * |χ w - χ w'| * |ξ w'|
          ≤ 1 * (K * dist w w') + 2 * (8 * dist w w') * max B 0 := by
            gcongr
            · linarith
            · exact_mod_cast b3
            · exact b1.trans (le_max_left _ _)
        _ = _ := by ring
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [Real.dist_eq]
    push_cast
    rw [Real.coe_toNNReal']
    by_cases h : χ w' = 0
    · by_cases h' : χ w = 0
      · rw [h, h']; simp; positivity
      · have := key w' w h'
        rwa [abs_sub_comm, dist_comm] at this
    · exact key w w' h
  have hz := weak_lip hV hM hr hw hφ (fun w hw' => by rw [hs w hw', zero_mul])
  set F : ℂ → ℝ := fun w => ⟪V w, gradient (fun w => χ w * (χ w * ξ w)) w⟫_ℝ with hF
  have hbm : MeasurableSet (ball w₀ r') := measurableSet_ball
  have hfin : volume (ball w₀ r') ≠ ⊤ := measure_ball_lt_top.ne
  -- integrability
  have hgF : ∀ w, ‖gradient (fun w => χ w * (χ w * ξ w)) w‖ ≤ (K + 16 * B.toNNReal : ℝ≥0) := X.norm_gradient_le hφ
  have offg : ∀ w, w ∉ closedBall w₀ r' → gradient (fun w => χ w * (χ w * ξ w)) w = 0 := by
    intro w hw'
    refine grad_zero (c := 0) ?_
    have : ∀ᶠ y in 𝓝 w, y ∉ closedBall w₀ r' := isClosed_closedBall.isOpen_compl.mem_nhds hw'
    filter_upwards [this] with y hy
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    rw [hs y hy.le, zero_mul]
  have hcfin : volume (closedBall w₀ r') ≠ ⊤ := (isCompact_closedBall w₀ r').measure_lt_top.ne
  have iF : Integrable F := by
    refine Integrable.mono' ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (integrableOn_const (C := M * (K + 16 * B.toNNReal : ℝ≥0)) hcfin))
      (hV.inner (X.measurable_gradient _)).aestronglyMeasurable ?_
    filter_upwards [hM] with w hw'
    by_cases h : w ∈ closedBall w₀ r'
    · rw [indicator_of_mem h]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hw' (hgF w) (norm_nonneg _) ((norm_nonneg _).trans hw'))
    · rw [indicator_of_notMem h]; simp only [hF, offg w h, inner_zero_right, norm_zero]; exact le_rfl
  have iv : IntegrableOn (fun w => ‖V w - gradient ξ w‖ ^ 2) (ball w₀ r') := by
    refine Integrable.mono' (integrableOn_const (C := (M + K) ^ 2) hfin)
      ((hV.sub (X.measurable_gradient ξ)).norm.pow_const 2).aestronglyMeasurable (ae_restrict_of_ae ?_)
    filter_upwards [hM] with w hw'
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hw' (X.norm_gradient_le hξ w))) 2
  have iv' : Integrable ((ball w₀ r').indicator fun w => ‖V w - gradient ξ w‖ ^ 2) := (integrable_indicator_iff hbm).2 iv
  have i1 : Integrable ((ball w₀ r').indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hbm).2 (integrableOn_const hfin)
  -- the pointwise estimate
  have pt : ∀ᵐ w, χ w ^ 2 * ‖V w‖ ^ 2 ≤ 4 * F w + 10 * (ball w₀ r').indicator (fun w => ‖V w - gradient ξ w‖ ^ 2) w +
      1280 * a ^ 2 * (ball w₀ r').indicator (fun _ => (1 : ℝ)) w := by
    filter_upwards [hξ.ae_differentiableAt, hχ.ae_differentiableAt, hξa] with w d1 d2 d3
    by_cases hχw : χ w = 0
    · have : F w = 0 := by
        simp only [hF]
        rw [grad_mul d2 (show DifferentiableAt ℝ (fun w => χ w * ξ w) w from d2.mul d1), grad_mul d2 d1, hχw]; simp
      rw [this, hχw]
      have : 0 ≤ (ball w₀ r').indicator (fun w => ‖V w - gradient ξ w‖ ^ 2) w := indicator_nonneg (fun _ _ => by positivity) _
      have : 0 ≤ (ball w₀ r').indicator (fun _ => (1 : ℝ)) w := indicator_nonneg (fun _ _ => by positivity) _
      simp; positivity
    · rw [indicator_of_mem (hin w hχw), indicator_of_mem (hin w hχw)]
      set g := gradient ξ w with hg
      set v := V w - g with hv
      have eV : V w = v + g := by rw [hv]; ring
      have eF : F w = χ w ^ 2 * (‖g‖ ^ 2 + ⟪v, g⟫_ℝ) + 2 * χ w * (ξ w * ⟪v + g, gradient χ w⟫_ℝ) := by
        simp only [hF]
        rw [grad_mul d2 (show DifferentiableAt ℝ (fun w => χ w * ξ w) w from d2.mul d1), grad_mul d2 d1, eV]
        simp only [inner_add_right, inner_add_left, real_inner_smul_right, ← hg, real_inner_self_eq_norm_sq]
        ring
      have hc1 : |ξ w * ⟪v + g, gradient χ w⟫_ℝ| ≤ 8 * a * (‖v‖ + ‖g‖) := by
        by_cases hgχ : gradient χ w = 0
        · rw [hgχ, inner_zero_right, mul_zero, abs_zero]; positivity
        · rw [abs_mul]
          have e1 := (abs_real_inner_le_norm (v + g) (gradient χ w)).trans
            (mul_le_mul (norm_add_le v g) (X.norm_gradient_le hχ w) (norm_nonneg _) (by positivity))
          have e2 : ((8 : ℝ≥0) : ℝ) = 8 := rfl
          rw [e2] at e1
          calc _ ≤ a * ((‖v‖ + ‖g‖) * 8) := mul_le_mul (d3 hgχ) e1 (abs_nonneg _) ha
            _ = _ := by ring
      have hc2 : -(‖v‖ * ‖g‖) ≤ ⟪v, g⟫_ℝ := (abs_le.1 (abs_real_inner_le_norm v g)).1
      have hn : ‖V w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
        rw [eV]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v g) 2
        nlinarith [sq_nonneg (‖v‖ - ‖g‖)]
      have c0 := h0 w; have c1 := h1 w
      set x := χ w
      set A := ‖v‖
      set G := ‖g‖
      have hA : 0 ≤ A := norm_nonneg _
      have hG : 0 ≤ G := norm_nonneg _
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ c0 c1
      have f1 := (abs_le.1 hc1).1
      have f2 : F w ≥ x ^ 2 * (G ^ 2 - A * G) - 2 * x * (8 * a * (A + G)) := by
        rw [eF]
        have := mul_le_mul_of_nonneg_left hc2 (sq_nonneg x)
        have := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 2 * x)
        nlinarith
      have f3 : x ^ 2 * A ^ 2 ≤ A ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hx2
      have f4 := mul_le_mul_of_nonneg_left hn (sq_nonneg x)
      nlinarith [sq_nonneg (x * G - 2 * (x * A)), sq_nonneg (x * G - 32 * a), sq_nonneg (x * A - 8 * a)]
  have iL : Integrable fun w => χ w ^ 2 * ‖V w‖ ^ 2 := by
    refine Integrable.mono' ((integrable_indicator_iff hbm).2 (integrableOn_const (C := M ^ 2) hfin))
      ((hχ.continuous.measurable.pow_const 2).mul (hV.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hM] with w hw'
    by_cases h : χ w = 0
    · rw [h]; simp; exact indicator_nonneg (fun _ _ => by positivity) _
    · rw [indicator_of_mem (hin w h), Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * M ^ 2 := mul_le_mul (pow_le_one₀ (h0 w) (h1 w)) (pow_le_pow_left₀ (norm_nonneg _) hw' 2) (by positivity) zero_le_one
        _ = _ := one_mul _
  have hI := integral_mono_ae iL (((iF.const_mul 4).add (iv'.const_mul 10)).add (i1.const_mul (1280 * a ^ 2))) pt
  refine hI.trans (le_of_eq ?_)
  have e1 := integral_add ((iF.const_mul 4).add (iv'.const_mul 10)) (i1.const_mul (1280 * a ^ 2))
  have e2 := integral_add (iF.const_mul 4) (iv'.const_mul 10)
  simp only [Pi.add_apply] at e1 e2 ⊢
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, hz, integral_indicator hbm, integral_indicator hbm]
  simp

/-! ## The cut-off -/

/-- The lattice points in the disk of radius `R + 1`, and the others. -/
def Uin (α : ℝ) (o w₀ : ℂ) (R : ℝ) : Set ℂ := {l | (∃ m, l = lp α o m) ∧ ‖l - w₀‖ < R + 1}
def Uout (α : ℝ) (o w₀ : ℂ) (R : ℝ) : Set ℂ := {l | (∃ m, l = lp α o m) ∧ R + 1 ≤ ‖l - w₀‖}

def cutU (α : ℝ) (o w₀ : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  max 0 (min 1 (1 / 2 + 4 * (infDist w (Uout α o w₀ R) - infDist w (Uin α o w₀ R))))

section
variable {α : ℝ} {o w₀ : ℂ} {R : ℝ} (hR : 1 ≤ R)

theorem cutU_lip : LipschitzWith 8 (cutU α o w₀ R) := by
  have h1 : LipschitzWith 8 fun w => 1 / 2 + 4 * (infDist w (Uout α o w₀ R) - infDist w (Uin α o w₀ R)) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    have a1 := (lipschitz_infDist_pt (Uout α o w₀ R)).dist_le_mul w w'
    have a2 := (lipschitz_infDist_pt (Uin α o w₀ R)).dist_le_mul w w'
    rw [Real.dist_eq, abs_le] at *
    push_cast at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 := (h1.const_min 1).const_max 0
  exact h2

theorem cutU_nonneg (w : ℂ) : 0 ≤ cutU α o w₀ R w := le_max_left _ _
theorem cutU_le (w : ℂ) : cutU α o w₀ R w ≤ 1 := max_le zero_le_one (min_le_left _ _)

include hR

theorem Uin_ne : (Uin α o w₀ R).Nonempty := by
  obtain ⟨m, hm⟩ := exists_lp_near α o w₀
  exact ⟨lp α o m, ⟨m, rfl⟩, by rw [norm_sub_rev]; linarith⟩

omit hR in
theorem Uout_ne : (Uout α o w₀ R).Nonempty := by
  obtain ⟨m, hm⟩ := exists_lp_near α o (w₀ + (R + 2 : ℝ))
  by_cases hR : 0 ≤ R + 2
  · refine ⟨lp α o m, ⟨m, rfl⟩, ?_⟩
    have h1 : ‖((R + 2 : ℝ) : ℂ)‖ = R + 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hR]
    have h2 : ‖((R + 2 : ℝ) : ℂ)‖ ≤ ‖w₀ + (R + 2 : ℝ) - lp α o m‖ + ‖lp α o m - w₀‖ := by
      calc _ = ‖(w₀ + (R + 2 : ℝ) - lp α o m) + (lp α o m - w₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  · exact ⟨lp α o m, ⟨m, rfl⟩, by linarith [norm_nonneg (lp α o m - w₀)]⟩

/-- The cut-off is locally constant near the lattice points. -/
theorem cutU_near {w : ℂ} {m : ℤ × ℤ} (h : ‖w - lp α o m‖ < 1 / 5) : gradient (cutU α o w₀ R) w = 0 := by
  have hs := spacing_bds
  have hopen : ∀ᶠ y in 𝓝 w, ‖y - lp α o m‖ < 1 / 5 :=
    (by fun_prop : Continuous fun y : ℂ => ‖y - lp α o m‖).continuousAt.eventually (gt_mem_nhds h)
  have far : ∀ {T : Set ℂ}, T.Nonempty → (∀ l ∈ T, ∃ m', l = lp α o m') → lp α o m ∉ T → ∀ y, ‖y - lp α o m‖ < 1 / 5 →
      8 / 10 ≤ infDist y T := by
    intro T hT hl hn y hy
    rw [le_infDist hT]
    intro l hlT
    obtain ⟨m', rfl⟩ := hl l hlT
    have h1 := lp_sep (α := α) (o := o) (m := m) (m' := m') (by rintro rfl; exact hn hlT)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (lp α o m) y (lp α o m')
    rw [norm_sub_rev (lp α o m) y] at h2
    rw [dist_eq_norm]; linarith
  have near : ∀ {T : Set ℂ}, lp α o m ∈ T → ∀ y, ‖y - lp α o m‖ < 1 / 5 → infDist y T ≤ 1 / 5 := fun hT y hy =>
    (infDist_le_dist_of_mem hT).trans (by rw [dist_eq_norm]; exact hy.le)
  by_cases hin : ‖lp α o m - w₀‖ < R + 1
  · refine grad_zero (c := 1) ?_
    filter_upwards [hopen] with y hy
    have a1 := near (T := Uin α o w₀ R) ⟨⟨m, rfl⟩, hin⟩ y hy
    have a2 := far (T := Uout α o w₀ R) Uout_ne (fun l hl => hl.1) (fun h => absurd h.2 (not_le.2 hin)) y hy
    unfold cutU
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · refine grad_zero (c := 0) ?_
    filter_upwards [hopen] with y hy
    have a1 := near (T := Uout α o w₀ R) ⟨⟨m, rfl⟩, not_lt.1 hin⟩ y hy
    have a2 := far (T := Uin α o w₀ R) (Uin_ne hR) (fun l hl => hl.1) (fun h => hin h.2) y hy
    unfold cutU
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)

theorem cutU_zero {w : ℂ} (h : R + 2 ≤ ‖w - w₀‖) : cutU α o w₀ R w = 0 := by
  obtain ⟨m, hm⟩ := exists_lp_near α o w
  have h1 := norm_sub_le_norm_sub_add_norm_sub w (lp α o m) w₀
  have hmem : lp α o m ∈ Uout α o w₀ R := ⟨⟨m, rfl⟩, by linarith⟩
  have a1 : infDist w (Uout α o w₀ R) ≤ 87 / 100 := (infDist_le_dist_of_mem hmem).trans (by rw [dist_eq_norm]; exact hm)
  have a2 : 1 ≤ infDist w (Uin α o w₀ R) := by
    rw [le_infDist (Uin_ne hR)]
    rintro l ⟨-, hl⟩
    have := norm_sub_le_norm_sub_add_norm_sub w l w₀
    rw [dist_eq_norm]; linarith
  unfold cutU
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

omit hR in
theorem cutU_one {w : ℂ} (h : ‖w - w₀‖ < R) : cutU α o w₀ R w = 1 := by
  obtain ⟨m, hm⟩ := exists_lp_near α o w
  have h1 := norm_sub_le_norm_sub_add_norm_sub (lp α o m) w w₀
  rw [norm_sub_rev (lp α o m) w] at h1
  have hmem : lp α o m ∈ Uin α o w₀ R := ⟨⟨m, rfl⟩, by linarith⟩
  have a1 : infDist w (Uin α o w₀ R) ≤ 87 / 100 := (infDist_le_dist_of_mem hmem).trans (by rw [dist_eq_norm]; exact hm)
  have a2 : 1 ≤ infDist w (Uout α o w₀ R) := by
    rw [le_infDist Uout_ne]
    rintro l ⟨-, hl⟩
    have := norm_sub_le_norm_sub_add_norm_sub l w w₀
    rw [norm_sub_rev l w] at this
    rw [dist_eq_norm]; linarith
  unfold cutU
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end

end Paper3.SqrtLimit.X.ExcAux
