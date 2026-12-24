import SqrtLimit.S.Fan
import SqrtLimit.S.Chart

/-!
# Node S, sub-node (B), part 1: blocks with larger `m`, and the part of a chord inside the square

* `raise`: the tolerance `m` of a block may be raised (`left`, `right` are monotone in `m`);
* `exists_hRS`: `h(m) ≤ η` for some small `m > 0`;
* `chord_int`: a chord that meets `(1 − 1/n) q` contains an arc of length `≥ (1 − ε) arcLen`, at depth `≥ c ε h / n`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S.Bk

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (Closed mem_cellS_iff mem_sqo_iff)

variable {J : ℕ}

/-! ## Blocks -/

/-- `m` may be raised. -/
theorem raise (b : Block) {M : ℝ} (h1 : b.m ≤ M) (h2 : M ≤ 1) :
    ∃ b' : Block, b'.βl = b.βl ∧ b'.βr = b.βr ∧ b'.m = M ∧ b'.eLen = b.eLen ∧ b'.tol ≤ hRS M + b.tol := by
  have hm := b.m_pos
  have hM : 0 < M := hm.trans_le h1
  refine ⟨{ b with
    m := M
    m_pos := hM
    m_le := h2
    right := fun i hi => ⟨(b.right i hi).1.trans h1, (b.right i hi).2⟩
    left := fun i hi => ⟨(b.left i hi).1.trans h1, (b.left i hi).2⟩ }, rfl, rfl, rfl, rfl, ?_⟩
  have hR : 0 < b.R := by linarith [b.R_ge]
  have hl : 0 < b.len := by
    have : (0 : ℝ) < b.win := by exact_mod_cast b.win_pos
    unfold Block.len; positivity
  have h0 : 0 ≤ hRS b.m := hRS_nonneg hm.le b.m_le
  have hx : 0 ≤ (b.bad.card : ℝ) * b.R + (b.xr - b.xl) := by
    have : 0 ≤ b.xr - b.xl := by linarith [b.xl_lt]
    positivity
  have e1 : 1 / (M ^ 4 * √b.R) ≤ 1 / (b.m ^ 4 * √b.R) := by
    have : 0 < √b.R := Real.sqrt_pos.2 hR
    gcongr
  have e2 : ((b.bad.card : ℝ) * b.R + (b.xr - b.xl)) / (M * b.len) ≤
      ((b.bad.card : ℝ) * b.R + (b.xr - b.xl)) / (b.m * b.len) := by gcongr
  change hRS M + 1 / (M ^ 4 * √b.R) + ((b.bad.card : ℝ) * b.R + (b.xr - b.xl)) / (M * b.len) ≤ _
  unfold Block.tol
  linarith

theorem exists_hRS {η c : ℝ} (hη : 0 < η) (hc : 0 < c) : ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ hRS m ≤ η := by
  refine ⟨min c ((η / 2) ^ 2), lt_min hc (by positivity), min_le_left _ _, ?_⟩
  set m := min c ((η / 2) ^ 2) with hm
  have h0 : 0 < m := lt_min hc (by positivity)
  have hs : 0 < √m := Real.sqrt_pos.2 h0
  have h1 : √m ≤ η / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  have h2 : √m ^ 2 = m := Real.sq_sqrt h0.le
  have h3 : log (1 / m) = 2 * log (1 / √m) := by
    rw [← Real.log_rpow (by positivity)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, h2, one_pow]
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 / √m by positivity)
  have h5 : m * (1 / √m) = √m := by rw [← h2]; field_simp; rw [Real.sqrt_sq hs.le]
  unfold hRS
  rw [h3]
  calc m * (1 + 2 * log (1 / √m)) ≤ m * (1 + 2 * (1 / √m - 1)) := by gcongr
    _ = 2 * (m * (1 / √m)) - m := by ring
    _ ≤ η := by rw [h5]; linarith

/-! ## The chord -/

/-- The points of the chord between a deep point and a point of the square are deep. -/
theorem chord_ball {n : ℕ} (hn : 8 ≤ n) {q : Sq J} {z : ℂ} (hz : z ∈ inner n q) {E : Frame} {s₀ : ℝ}
    (hp : gnom q.1 z = cp E s₀) {θ u t ε : ℝ} (hθ : |θ| ≤ 1 / 2) (hθq : cp E (s₀ + θ) ∈ cellS q) (hu : 0 ≤ u)
    (hu1 : u ≤ 1 - ε) (ht : 0 < t) (htε : t + θ ^ 2 ≤ ε) (hε : ε ≤ 1) {e : Space}
    (he : ‖e‖ ≤ t / 2 * ((1 / 2) ^ J / (6 * n))) : Closed q (cp E (s₀ + u * θ) + e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hu2 : u ≤ 1 := by linarith
  set p₀ := cp E s₀ with hp₀
  set τ₀ := cp E (s₀ + π / 2) with hτ₀
  set s := u * θ with hs
  have hs1 : |s| ≤ 1 / 2 := by
    rw [hs, abs_mul, abs_of_nonneg hu]
    calc u * |θ| ≤ 1 * |θ| := by gcongr
      _ ≤ _ := by linarith
  have hc : 1 / 2 ≤ cos s := by
    have h1 := one_sub_sq_div_two_le_cos (x := s)
    have h2 : s ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
    linarith
  -- the coefficient of the end point
  obtain ⟨l, hl0, hl1, hl2⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ (1 - t) * cos s ∧ sin s = l * sin θ := by
    have key : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → t + x ^ 2 ≤ ε →
        ∃ l : ℝ, 0 ≤ l ∧ l ≤ (1 - t) * cos (u * x) ∧ sin (u * x) = l * sin x := by
      intro x h0 h1 h2
      have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
      have a0 : 0 ≤ u * x := by positivity
      have a1 : u * x ≤ (1 - ε) * x := by gcongr
      have a2 : (1 - ε) * x ≤ x := by
        have : 0 ≤ ε := by nlinarith [sq_nonneg x]
        nlinarith
      refine ⟨sin (u * x) / sin x, div_nonneg (sin_nonneg_of_nonneg_of_le_pi a0 (by linarith [pi_gt_three])) hsx.le, ?_,
        by field_simp⟩
      rw [div_le_iff₀ hsx]
      have b1 : sin (u * x) ≤ sin ((1 - ε) * x) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) a1
      have b2 := trig_shrink h0 h1 ht.le (by nlinarith [sq_nonneg x]) h2 hε
      have b3 : cos ((1 - ε) * x) ≤ cos (u * x) := cos_le_cos_of_nonneg_of_le_pi a0 (by linarith [pi_gt_three]) a1
      have b4 : 0 ≤ (1 - t) * sin x := mul_nonneg (by nlinarith [sq_nonneg x]) hsx.le
      calc _ ≤ _ := b1.trans b2
        _ ≤ (1 - t) * sin x * cos (u * x) := by gcongr
        _ = _ := by ring
    rcases lt_trichotomy θ 0 with h | h | h
    · obtain ⟨l, h1, h2, h3⟩ := key (-θ) (by linarith) (by linarith [(abs_le.1 hθ).1]) (by rw [neg_sq]; exact htε)
      rw [mul_neg, cos_neg] at h2
      rw [mul_neg, sin_neg, sin_neg] at h3
      exact ⟨l, h1, h2, by linarith⟩
    · refine ⟨0, le_rfl, mul_nonneg (by nlinarith) (by linarith), ?_⟩
      rw [hs, h]; simp
    · exact key θ h (abs_le.1 hθ).2 htε
  set μ := cos s - l * cos θ with hμ
  have hμ1 : t / 2 ≤ μ := by
    have : l * cos θ ≤ l * 1 := by gcongr; exact cos_le_one θ
    have : t * (1 / 2) ≤ t * cos s := by gcongr
    linarith
  have hμ0 : 0 < μ := by linarith
  have e1 : cp E (s₀ + s) + e = l • cp E (s₀ + θ) + μ • (p₀ + μ⁻¹ • e) := by
    rw [cp_add E s₀ s, cp_add E s₀ θ, hl2, smul_add μ, smul_smul μ, mul_inv_cancel₀ hμ0.ne', hμ]; module
  have h1 := (mem_cellS_iff q (norm_cp _ _)).1 hθq
  have h2 : Closed q (p₀ + μ⁻¹ • e) := by
    rw [← hp]
    refine deep_ball hn hz ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hμ0.le, inv_mul_le_iff₀ hμ0]
    exact he.trans (by gcongr)
  intro k
  rw [e1, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have a1 := mul_nonpos_of_nonneg_of_nonpos hl0 (h1 k)
  have a2 := mul_nonpos_of_nonneg_of_nonpos hμ0.le (h2 k)
  linarith

/-- **The deep part of the chord.** -/
theorem chord_int {n : ℕ} (hn : 8 ≤ n) {q : Sq J} {E : Frame} (hD : Deep n q E) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hh1 : (1 / 2 : ℝ) ^ J ≤ 1 / 100) (hh2 : 50 * ((1 / 2 : ℝ) ^ J) ^ 2 ≤ ε) :
    ∃ s₁ L : ℝ, (1 - ε) * arcLen E q ≤ L ∧ (1 / 2) ^ J / (4 * n) ≤ L ∧ L ≤ 10 * (1 / 2) ^ J ∧
      ∀ s ∈ Icc s₁ (s₁ + L), ∀ e : Space, ‖e‖ ≤ ε / 4 * ((1 / 2) ^ J / (6 * n)) → Closed q (cp E s + e) := by
  obtain ⟨z, hz, hz0⟩ := hD
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨s₀, hp⟩ := phase E (norm_gnomF _ _) hz0
  replace hp : gnom q.1 z = cp E s₀ := hp
  have hball : ∀ e : Space, ‖e‖ ≤ h / (6 * n) → Closed q (cp E s₀ + e) := fun e he => by
    rw [← hp]; exact deep_ball hn hz he
  have hp0 : cp E s₀ ∈ cellS q := by
    rw [mem_cellS_iff q (norm_cp _ _)]
    have := hball 0 (by rw [norm_zero]; positivity)
    rwa [add_zero] at this
  -- parameters are small
  have hdist : ∀ s : ℝ, ‖cp E (s₀ + s) - cp E s₀‖ ^ 2 = 2 - 2 * cos s := fun s => by
    rw [norm_sub_sq_real, norm_cp, norm_cp, inner_cp_cp, show s₀ + s - s₀ = s by ring]; ring
  have hsmall : ∀ s : ℝ, |s| ≤ π → cp E (s₀ + s) ∈ cellS q → |s| ≤ 5 * h := by
    intro s hs hsq
    have d1 : ‖cp E (s₀ + s) - cp E s₀‖ ≤ 3 * h := dist_cell hsq hp0
    have d2 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    rw [hdist] at d2
    have h3 := cos_le_one_sub_mul_cos_sq hs
    have h5 : 4 / π ^ 2 * s ^ 2 ≤ 9 * h ^ 2 := by
      have : 4 / π ^ 2 * s ^ 2 = 2 * (2 / π ^ 2 * s ^ 2) := by ring
      rw [this]; nlinarith
    have h6 : s ^ 2 ≤ (5 * h) ^ 2 := by
      have hπ2 : π ^ 2 ≤ 11 := by nlinarith [pi_lt_d2, pi_pos]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
      nlinarith [sq_nonneg h]
    exact abs_le_of_sq_le_sq h6 (by positivity)
  set A : Set ℝ := {s | s ∈ Icc (-1 : ℝ) 1 ∧ cp E (s₀ + s) ∈ cellS q} with hA
  have hAc : IsCompact A := by
    refine isCompact_Icc.inter_right ?_
    exact (isClosed_cellS q).preimage ((continuous_cp E).comp (continuous_const.add continuous_id))
  have hnear : ∀ s : ℝ, |s| ≤ h / (6 * n) → s ∈ A := by
    intro s hs
    have h1 : h / (6 * n) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    refine ⟨abs_le.1 (hs.trans h1), ?_⟩
    rw [mem_cellS_iff q (norm_cp _ _)]
    have := hball (cp E (s₀ + s) - cp E s₀) (by
      refine le_trans ?_ hs
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      rw [hdist, sq_abs]
      linarith [one_sub_sq_div_two_le_cos (x := s)])
    rwa [add_sub_cancel] at this
  have hd0 : 0 < h / (6 * n) := by positivity
  have hAne : A.Nonempty := ⟨0, hnear 0 (by rw [abs_zero]; exact hd0.le)⟩
  obtain ⟨a, haA, ha⟩ := hAc.exists_isLeast hAne
  obtain ⟨b, hbA, hb⟩ := hAc.exists_isGreatest hAne
  have ha1 : a ≤ -(h / (6 * n)) := ha (hnear _ (by rw [abs_neg, abs_of_pos hd0]))
  have hb1 : h / (6 * n) ≤ b := hb (hnear _ (by rw [abs_of_pos hd0]))
  have h1π : ∀ s ∈ A, |s| ≤ 5 * h := fun s hs =>
    hsmall s ((abs_le.2 hs.1).trans (by linarith [pi_gt_three])) hs.2
  have ha5 := h1π a haA
  have hb5 := h1π b hbA
  have hlen : arcLen E q ≤ b - a := by
    rw [arcLen_eq E q s₀]
    have hsub : {s : ℝ | s ∈ Ioc (-π) π ∧ cp E (s₀ + s) ∈ cellS q} ⊆ Icc a b := by
      rintro s ⟨h1, h2⟩
      have h3 := hsmall s (abs_le.2 ⟨h1.1.le, h1.2⟩) h2
      have h4 : s ∈ A := ⟨abs_le.1 (h3.trans (by linarith)), h2⟩
      exact ⟨ha h4, hb h4⟩
    refine (measureReal_mono hsub (by simp)).trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  have hh6 : h / (4 * n) ≤ (1 - ε) * (2 * (h / (6 * n))) := by
    rw [show h / (4 * (n : ℝ)) = 3 / 2 * (h / (6 * n)) by field_simp; norm_num]
    nlinarith
  refine ⟨s₀ + (1 - ε) * a, (1 - ε) * (b - a), by gcongr; linarith, ?_, ?_, ?_⟩
  · refine hh6.trans ?_
    gcongr
    · linarith
    · linarith
  · have := (abs_le.1 ha5).1
    have := (abs_le.1 hb5).2
    calc (1 - ε) * (b - a) ≤ 1 * (b - a) := by
          gcongr
          · linarith
          · linarith
      _ ≤ _ := by linarith
  · intro s hs e he
    have a0 : a < 0 := by linarith
    have b0 : 0 < b := by linarith
    have hsq : ∀ x : ℝ, |x| ≤ 5 * h → ε / 2 + x ^ 2 ≤ ε := fun x hx => by
      have : x ^ 2 ≤ (5 * h) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      nlinarith
    have he' : ‖e‖ ≤ ε / 2 / 2 * ((1 / 2) ^ J / (6 * n)) := by
      rw [← hh, show ε / 2 / 2 = ε / 4 by ring]; exact he
    obtain ⟨h1, h2⟩ := hs
    rcases le_total s₀ s with h3 | h3
    · have := chord_ball hn hz hp (θ := b) (u := (s - s₀) / b) (t := ε / 2) (ε := ε) (by linarith) hbA.2
        (div_nonneg (by linarith) b0.le) (by rw [div_le_iff₀ b0]; linarith) (by positivity) (hsq b hb5) (by linarith) he'
      rwa [div_mul_cancel₀ _ b0.ne', add_sub_cancel] at this
    · have := chord_ball hn hz hp (θ := a) (u := (s - s₀) / a) (t := ε / 2) (ε := ε) (by linarith) haA.2
        (div_nonneg_of_nonpos (by linarith) a0.le) (by rw [div_le_iff_of_neg a0]; linarith) (by positivity) (hsq a ha5)
        (by linarith) he'
      rwa [div_mul_cancel₀ _ a0.ne, add_sub_cancel] at this

/-- A point with a ball in the closed cone is in the open cone. -/
theorem sqo_of_ball {q : Sq J} {x : Space} {d : ℝ} (h : ∀ e : Space, ‖e‖ ≤ d → Closed q (x + e)) {e : Space}
    (he : ‖e‖ < d) : x + e ∈ sqo q := by
  rw [mem_sqo_iff]
  intro k
  set w := (U.Skel.S q k).w
  have hw : ‖w‖ = 1 := U.CubeMis.norm_w _
  have h1 := h (e + (d - ‖e‖) • w) (by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hw, Real.norm_of_nonneg (by linarith)]; linarith) k
  rw [← add_assoc, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hw] at h1
  simp only [RCLike.conj_to_real] at h1
  linarith

end Paper3.SqrtLimit.S.Bk
