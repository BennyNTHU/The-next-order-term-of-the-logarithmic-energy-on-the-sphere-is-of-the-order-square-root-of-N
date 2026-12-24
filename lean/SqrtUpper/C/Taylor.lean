/-
Node C, sphere side: Taylor estimates for `Ψ` at the centre `p` of the hexagon, and condition
(c) of a regular cell (`E − poleGradient x` bounded near `x`) for any planar field with the
pole `−w/|DΨ(p)w|²`.
-/
import SqrtUpper.C.Sphere

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace

variable {A : ℝ}

/-- `C²` at `p`: `DΨ` is Lipschitz near `p`, first- and second-order Taylor bounds. -/
theorem taylor_data (c : CellChart A) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ z, ‖z - c.p‖ < δ → z ∈ c.U ∧
      ‖fderiv ℝ c.Ψ z - fderiv ℝ c.Ψ c.p‖ ≤ K * ‖z - c.p‖ ∧
      ‖c.Ψ z - c.Ψ c.p - fderiv ℝ c.Ψ c.p (z - c.p)‖ ≤ K * ‖z - c.p‖ ^ 2 := by
  have hpU : c.p ∈ c.U := c.hex_subset (center_mem_hexAt c.p)
  have hCD : ContDiffAt ℝ 2 c.Ψ c.p := c.contDiffOn.contDiffAt (c.isOpen_U.mem_nhds hpU)
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ c.Ψ) c.p := hCD.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hL⟩ := hD1.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (c.isOpen_U.mem_nhds hpU))
  refine ⟨K, min ε 1, K.2, lt_min hε one_pos, min_le_right _ _, fun z hz => ?_⟩
  have hzε : ‖z - c.p‖ < ε := hz.trans_le (min_le_left _ _)
  have hlip : ∀ x, ‖x - c.p‖ < ε → ‖fderiv ℝ c.Ψ x - fderiv ℝ c.Ψ c.p‖ ≤ K * ‖x - c.p‖ := by
    intro x hx
    have hxb : x ∈ ball c.p ε := by rwa [mem_ball, dist_eq_norm]
    have h := hL.dist_le_mul x (hball hxb).1 c.p (hball (mem_ball_self hε)).1
    rwa [dist_eq_norm, dist_eq_norm] at h
  refine ⟨(hball (by rwa [mem_ball, dist_eq_norm])).2, hlip z hzε, ?_⟩
  set r := ‖z - c.p‖
  have hsub : closedBall c.p r ⊆ ball c.p ε := closedBall_subset_ball hzε
  have hder : ∀ x ∈ closedBall c.p r, HasFDerivWithinAt c.Ψ (fderiv ℝ c.Ψ x) (closedBall c.p r) x :=
    fun x hx => (differentiableAt_Ψ c (hball (hsub hx)).2).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ x ∈ closedBall c.p r, ‖fderiv ℝ c.Ψ x - fderiv ℝ c.Ψ c.p‖ ≤ K * r := by
    intro x hx
    have hx' : ‖x - c.p‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
    exact (hlip x (hx'.trans_lt hzε)).trans (mul_le_mul_of_nonneg_left hx' K.2)
  have h := (convex_closedBall c.p r).norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbd
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  calc _ ≤ K * r * ‖z - c.p‖ := h
    _ = K * r ^ 2 := by ring

/-- `|Ψ(z) − Ψ(p)|² = |DΨ(p)(z − p)|² + O(|z − p|³)`. -/
theorem taylor_sq (c : CellChart A) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ z, ‖z - c.p‖ < δ → z ∈ c.U ∧
      |‖c.Ψ z - c.Ψ c.p‖ ^ 2 - ‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2| ≤ K * ‖z - c.p‖ ^ 3 := by
  obtain ⟨K, δ, hK, hδ, hδ1, h⟩ := taylor_data c
  set L := fderiv ℝ c.Ψ c.p
  refine ⟨K * (2 * ‖L‖ + K), δ, by positivity, hδ, fun z hz => ⟨(h z hz).1, ?_⟩⟩
  set r := ‖z - c.p‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := (hz.trans_le hδ1).le
  set a := c.Ψ z - c.Ψ c.p
  set b := L (z - c.p)
  have hab : ‖a - b‖ ≤ K * r ^ 2 := (h z hz).2.2
  have hb : ‖b‖ ≤ ‖L‖ * r := L.le_opNorm _
  have hd : |‖a‖ - ‖b‖| ≤ K * r ^ 2 := (abs_norm_sub_norm_le a b).trans hab
  have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * ((‖a‖ - ‖b‖) + 2 * ‖b‖) := by ring
  rw [e, abs_mul]
  have h2 : |(‖a‖ - ‖b‖) + 2 * ‖b‖| ≤ K * r ^ 2 + 2 * (‖L‖ * r) := by
    refine (abs_add_le _ _).trans (add_le_add hd ?_)
    rw [abs_of_nonneg (by positivity)]; linarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  calc |‖a‖ - ‖b‖| * |(‖a‖ - ‖b‖) + 2 * ‖b‖| ≤ (K * r ^ 2) * (K * r ^ 2 + 2 * (‖L‖ * r)) :=
        mul_le_mul hd h2 (abs_nonneg _) (by positivity)
    _ = K * r ^ 3 * (K * r + 2 * ‖L‖) := by ring
    _ ≤ K * r ^ 3 * (K * 1 + 2 * ‖L‖) := by gcongr
    _ = _ := by ring

theorem norm_fderiv_apply_le (c : CellChart A) (hs : c.s ≤ 1 / 2) {z : ℂ} (hz : z ∈ hexAt A c.p)
    (v : ℂ) : ‖fderiv ℝ c.Ψ z v‖ ≤ 2 * ‖v‖ := by
  have h := c.strain z hz v
  have h1 : ‖fderiv ℝ c.Ψ z v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have := (abs_le.mp h).2
    nlinarith [c.s_nonneg, sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h1

theorem poleGradient_eq {x y : Point} (h : y ≠ x) :
    poleGradient x y = -((dist y x ^ 2)⁻¹ • ((y : Space) - x)) + (1 / 2 : ℝ) • (y : Space) := by
  have hd := spherical_chord_sq x y
  have hn : dist y x ^ 2 ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr h)
  have hi : ⟪(y : Space), (x : Space)⟫_ℝ = 1 - dist y x ^ 2 / 2 := by linarith
  rw [poleGradient, hi, sub_smul, one_smul, smul_sub, smul_sub]
  rw [show (dist y x ^ 2 / 2) • (y : Space) = (dist y x ^ 2) • ((1 / 2 : ℝ) • (y : Space)) by
    rw [smul_smul]; congr 1; ring]
  rw [smul_smul (dist y x ^ 2)⁻¹, inv_mul_cancel₀ hn, one_smul, smul_sub]
  abel

theorem aux_t1 {K ρ d X : ℝ} (hK : 0 ≤ K) (hd : ρ ^ 2 / 4 ≤ d) (hX : X ≤ K * ρ ^ 2) :
    X ≤ d * (4 * K) := by nlinarith

theorem aux_t2 {d Q ρ K' e l : ℝ} (hρ : 0 < ρ) (hd : ρ ^ 2 / 4 ≤ d) (hQ : ρ ^ 2 / 2 ≤ Q)
    (he : e ≤ K' * ρ ^ 3) (hl : l ≤ 2 * ρ) (he0 : 0 ≤ e) (hl0 : 0 ≤ l) :
    e * l ≤ 16 * K' * (d * Q) := by
  have hK' : 0 ≤ K' := by
    by_contra h; rw [not_le] at h; nlinarith [pow_pos hρ 3]
  have h1 : e * l ≤ K' * ρ ^ 3 * (2 * ρ) := mul_le_mul he hl hl0 (by positivity)
  have h2 : ρ ^ 2 / 4 * (ρ ^ 2 / 2) ≤ d * Q :=
    mul_le_mul hd hQ (by positivity) ((by positivity : (0 : ℝ) ≤ ρ ^ 2 / 4).trans hd)
  nlinarith [mul_le_mul_of_nonneg_left h2 hK']

theorem aux_t3 {K ρ Q X : ℝ} (hK : 0 ≤ K) (hQ : ρ ^ 2 / 2 ≤ Q) (hX : X ≤ K * ρ * ρ) :
    X ≤ Q * (2 * K) := by nlinarith

theorem norm_five (u₁ u₂ u₃ u₄ u₅ : Space) :
    ‖u₁ + u₂ - u₃ + u₄ - u₅‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by
  have h1 := norm_sub_le (u₁ + u₂ - u₃ + u₄) u₅
  have h2 := norm_add_le (u₁ + u₂ - u₃) u₄
  have h3 := norm_sub_le (u₁ + u₂) u₃
  have h4 := norm_add_le u₁ u₂
  linarith

/-- **Condition (c).** A planar field `F = −w/|DΨ(p)w|² + O(1)` pushes forward to a field
`DΨ(z)F(z)` with `DΨ(z)F(z) − poleGradient x (Ψ z)` bounded near `x = Ψ p`. -/
theorem pole_bound_of_expansion (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 2) {F : ℂ → ℂ}
    {M δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ z, z ≠ c.p → ‖z - c.p‖ < δ →
      ‖F z + ((‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2)⁻¹ : ℝ) • (z - c.p)‖ ≤ M) :
    ∃ r > 0, ∃ M' : ℝ, ∀ z ∈ hexAt A c.p, z ≠ c.p → dist (toPoint c z) (toPoint c c.p) < r →
      ‖fderiv ℝ c.Ψ z (F z) - poleGradient (toPoint c c.p) (toPoint c z)‖ ≤ M' := by
  obtain ⟨K, δ₁, hK, hδ₁, -, hT⟩ := taylor_data c
  obtain ⟨K', δ₂, hK', hδ₂, hS⟩ := taylor_sq c
  set δ₀ := min (min δ δ₁) (min δ₂ (1 / (4 * K' + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ hδ₁) (lt_min hδ₂ (by positivity))
  obtain ⟨r, hr, hclose⟩ := exists_close hA c δ₀ hδ₀
  refine ⟨r, hr, 6 * K + 16 * K' + 2 * M + 1, fun z hz hzp hd => ?_⟩
  have hpH : c.p ∈ hexAt A c.p := center_mem_hexAt c.p
  have hpU := c.hex_subset hpH
  have hzU := c.hex_subset hz
  have hρ := hclose z hz hd
  set w := z - c.p with hw
  set ρ := ‖w‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hρδ : ρ < δ := hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρδ₁ : ρ < δ₁ := hρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρδ₂ : ρ < δ₂ := hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ < 1 / (4 * K' + 1) := hρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKρ : K' * ρ ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hρK
    nlinarith
  set L := fderiv ℝ c.Ψ c.p
  set D := fderiv ℝ c.Ψ z
  set Q := ‖L w‖ ^ 2 with hQdef
  have hQ : ρ ^ 2 / 2 ≤ Q := by
    have h := (abs_le.mp (c.strain c.p hpH w)).1
    nlinarith [c.s_nonneg, sq_nonneg ρ]
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  -- the sphere points
  set x := toPoint c c.p
  set y := toPoint c z
  have hx : (x : Space) = c.Ψ c.p := coe_toPoint c hpU
  have hy : (y : Space) = c.Ψ z := coe_toPoint c hzU
  set a := c.Ψ z - c.Ψ c.p with ha
  have hdist : dist y x = ‖a‖ := by
    rw [show dist y x = dist (y : Space) (x : Space) from rfl, dist_eq_norm, hx, hy]
  set d := ‖a‖ ^ 2 with hddef
  have hdQ : |d - Q| ≤ K' * ρ ^ 3 := (hS z hρδ₂).2
  have hd4 : ρ ^ 2 / 4 ≤ d := by
    have h1 := (abs_le.mp hdQ).1
    have : K' * ρ ^ 3 ≤ ρ ^ 2 / 4 := by nlinarith [sq_nonneg ρ]
    linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd4
  have hyx : y ≠ x := by
    intro e; rw [e, dist_self] at hdist
    have : ‖a‖ ^ 2 = 0 := by rw [← hdist]; ring
    linarith
  rw [poleGradient_eq hyx, hdist, ← hddef]
  -- the field
  set R := F z + (Q⁻¹ : ℝ) • w with hR
  have hRM : ‖R‖ ≤ M := hF z hzp hρδ
  have hFz : F z = -((Q⁻¹ : ℝ) • w) + R := by rw [hR]; abel
  have hTz := hT z hρδ₁
  have hDL : ‖D - L‖ ≤ K * ρ := hTz.2.1
  have haL : ‖a - L w‖ ≤ K * ρ ^ 2 := hTz.2.2
  have hLw : ‖L w‖ ≤ 2 * ρ := norm_fderiv_apply_le c hs hpH w
  have hDR : ‖D R‖ ≤ 2 * M := (norm_fderiv_apply_le c hs hz R).trans (by linarith)
  have hyn : ‖(y : Space)‖ = 1 := norm_eq_of_mem_sphere y
  have hdecomp : D (F z) - (-(d⁻¹ • ((y : Space) - x)) + (1 / 2 : ℝ) • (y : Space)) =
      d⁻¹ • (a - L w) + (d⁻¹ - Q⁻¹) • L w - Q⁻¹ • ((D - L) w) + D R - (1 / 2 : ℝ) • (y : Space) := by
    rw [hFz, map_add, map_neg, map_smul, hy, hx, ← ha, sub_apply]
    simp only [smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have t1 : ‖d⁻¹ • (a - L w)‖ ≤ 4 * K := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, inv_mul_le_iff₀ hd0]
    exact aux_t1 hK hd4 haL
  have t2 : ‖(d⁻¹ - Q⁻¹) • L w‖ ≤ 16 * K' := by
    rw [norm_smul, Real.norm_eq_abs]
    have e : d⁻¹ - Q⁻¹ = (Q - d) / (d * Q) := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hd0 hQ0), abs_sub_comm, div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hd0 hQ0)]
    exact aux_t2 hρ0 hd4 hQ hdQ hLw (abs_nonneg _) (norm_nonneg _)
  have t3 : ‖Q⁻¹ • ((D - L) w)‖ ≤ 2 * K := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hQ0.le, inv_mul_le_iff₀ hQ0]
    have h1 : ‖(D - L) w‖ ≤ K * ρ * ρ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hDL (norm_nonneg _))
    exact aux_t3 hK hQ h1
  have t4 : ‖(1 / 2 : ℝ) • (y : Space)‖ = 1 / 2 := by
    rw [norm_smul, hyn, Real.norm_of_nonneg (by norm_num)]; ring
  refine (norm_five _ _ _ _ _).trans ?_
  rw [t4]
  linarith

end Paper3.SqrtUpper.C
