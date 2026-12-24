import SqrtLimit.U.CubeMis
import SqrtLimit.U.SkelRaw

/-!
# Node U, (K), part 3: `h(t) = t(1 + log(1/t))`, and the choice of the block on a side

`exists_side_block`: between two lattices with misorientation `≤ μ + 160·4^{−J}` one lays either a perfect-lattice block
with `m = μ + D·4^{−J}`, or (if this `m` is too large) nothing, i.e. a lump arc. In both cases the price per length is at
most `K'(h(μ) + (J+1)4^{−J})`, up to `κ`.
-/

noncomputable section

open Set Real Filter Topology

namespace Paper3.SqrtLimit.U.Skel

open CubeMis

/-! ## The function `h` -/

theorem hRS_zero : hRS 0 = 0 := by simp [hRS]

theorem hRS_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ hRS t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [hRS_zero]
  have : 0 ≤ log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  unfold hRS; nlinarith

theorem hRS_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ hRS t := h0.trans (hRS_ge h0 h1)

theorem hRS_le_one {t : ℝ} (h0 : 0 ≤ t) : hRS t ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [hRS_zero]; norm_num
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
  have h2 : t * (1 / t) = 1 := by field_simp
  unfold hRS; nlinarith

theorem hRS_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : hRS (x + y) ≤ hRS x + hRS y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hRS_zero]
  rcases hy.eq_or_lt with rfl | hy
  · simp [hRS_zero]
  have h1 : log (1 / (x + y)) ≤ log (1 / x) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx (by linarith))
  have h2 : log (1 / (x + y)) ≤ log (1 / y) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy (by linarith))
  unfold hRS; nlinarith

theorem measurable_hRS : Measurable hRS := by unfold hRS; fun_prop

theorem hRS_misor (t : ℝ) : 0 ≤ hRS (misor t) ∧ hRS (misor t) ≤ 1 :=
  ⟨hRS_nonneg (misor_nonneg t) (misor_lt_one t).le, hRS_le_one (misor_nonneg t)⟩

/-- `h(D 4^{−J}) ≤ 2D (J+1) 4^{−J}`. -/
theorem hRS_pow {D : ℝ} (hD : 1 ≤ D) (J : ℕ) : hRS (D * (1 / 4) ^ J) ≤ 2 * D * ((J + 1) * (1 / 4) ^ J) := by
  have hp : (0 : ℝ) < (1 / 4) ^ J := by positivity
  have h1 : log (1 / (D * (1 / 4) ^ J)) ≤ 2 * J := by
    calc log (1 / (D * (1 / 4) ^ J)) ≤ log (4 ^ J) := by
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ (by positivity), show (4 : ℝ) ^ J * (D * (1 / 4) ^ J) = D * (4 * (1 / 4)) ^ J by
            rw [mul_pow]; ring]
          norm_num; exact hD
      _ = J * log 4 := Real.log_pow _ _
      _ ≤ J * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have := Real.log_two_lt_d9; push_cast; linarith
      _ = 2 * J := by ring
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hq : 0 < D * (1 / 4) ^ J := by positivity
  calc hRS (D * (1 / 4) ^ J) = D * (1 / 4) ^ J * (1 + log (1 / (D * (1 / 4) ^ J))) := rfl
    _ ≤ D * (1 / 4) ^ J * (2 * (J + 1)) := mul_le_mul_of_nonneg_left (by linarith) hq.le
    _ = _ := by ring

theorem tol_nonneg (b : Block) : 0 ≤ b.tol := by
  have h1 := hRS_nonneg b.m_pos.le b.m_le
  have h2 : 0 ≤ b.R := by linarith [b.R_ge]
  have h3 := b.m_pos
  have h4 : 0 ≤ b.len := mul_nonneg (Nat.cast_nonneg _) h2
  have h5 : 0 ≤ b.xr - b.xl := by linarith [b.xl_lt]
  unfold Block.tol; positivity

theorem dens_nonneg {K : ℝ} (hK : 0 ≤ K) (o : Option Block) : 0 ≤ dens K o := by
  cases o with
  | none => exact hK
  | some b => exact le_max_left _ _

/-! ## The block of a side -/

/-- **Choice on a side.** `αr`, `αl`: the lattice angles right and left, `μ` the misorientation of the pattern. -/
theorem exists_side_block (hF : FlatBlocks) {K₁ Λ m₁ : ℝ} (hK : 0 ≤ K₁) (hΛ : 0 ≤ Λ) (hm : 0 < m₁) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (J : ℕ) (αr αl μ : ℝ), 0 ≤ μ → μ ≤ 1 → misor (αl - αr) ≤ μ + 160 * (1 / 4) ^ J →
      ∀ κ : ℝ, 0 < κ → ∃ o : Option Block,
        (∀ b ∈ o, misor (αr - b.βr - 3 * b.m) ≤ 21 / 20 * b.m ∧ misor (αl - b.βl - 3 * b.m) ≤ 21 / 20 * b.m ∧
          b.m ≤ m₁ ∧ Λ * (1 / 4) ^ J ≤ b.m) ∧
        dens K₁ o ≤ K' * (hRS μ + (J + 1) * (1 / 4) ^ J) + κ := by
  set D := 160 + Λ with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  set m₂ := min m₁ 1 with hm₂
  have hm₂0 : 0 < m₂ := lt_min hm one_pos
  refine ⟨2 * D * (K₁ + K₁ / m₂), by positivity, fun J αr αl μ h0 h1 hμ κ hκ => ?_⟩
  have hp : (0 : ℝ) < (1 / 4) ^ J := by positivity
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hhμ := hRS_ge h0 h1
  set X := ((J : ℝ) + 1) * (1 / 4) ^ J with hX
  have hX1 : (1 / 4 : ℝ) ^ J ≤ X := by rw [hX]; nlinarith
  have hq : 0 ≤ K₁ / m₂ := by positivity
  have hhμ0 : 0 ≤ hRS μ := h0.trans hhμ
  have hX0 : 0 ≤ X := by linarith
  set m := μ + D * (1 / 4) ^ J with hmdef
  have hm0 : 0 < m := by positivity
  rcases le_or_gt m m₂ with h | h
  · obtain ⟨b, h2, h3, h4, h5, h6⟩ := hF (αr - 3 * m) m (κ / (1 + K₁)) hm0 (h.trans (min_le_right _ _))
      (by positivity)
    refine ⟨some b, ?_, ?_⟩
    · intro b' hb'
      rw [Option.mem_def, Option.some.injEq] at hb'
      subst hb'
      rw [h2, h3, h4]
      refine ⟨?_, ?_, h.trans (min_le_left _ _), ?_⟩
      · rw [show αr - (αr - 3 * m) - 3 * m = 0 by ring, misor_zero]; positivity
      · rw [show αl - (αr - 3 * m) - 3 * m = αl - αr by ring]
        have : 160 * (1 / 4 : ℝ) ^ J ≤ D * (1 / 4) ^ J := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) hp.le
        linarith
      · have : Λ * (1 / 4 : ℝ) ^ J ≤ D * (1 / 4) ^ J := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) hp.le
        linarith
    · have hh : hRS m ≤ hRS μ + 2 * D * X := (hRS_add h0 (by positivity)).trans (by linarith [hRS_pow hD1 J])
      have e : κ / (1 + K₁) * (1 + K₁) = κ := by field_simp
      have h7 : K₁ * b.tol ≤ K₁ * (hRS m + κ / (1 + K₁)) := mul_le_mul_of_nonneg_left h6 hK
      have h8 : K₁ * hRS m ≤ K₁ * (hRS μ + 2 * D * X) := mul_le_mul_of_nonneg_left hh hK
      have h9 : K₁ * hRS μ ≤ 2 * D * K₁ * hRS μ := by
        have := mul_nonneg hK hhμ0
        nlinarith
      have h10 : 0 ≤ 2 * D * (K₁ / m₂) * (hRS μ + X) := by positivity
      refine max_le (by positivity) ?_
      nlinarith
  · refine ⟨none, by simp, ?_⟩
    have h2 : K₁ ≤ K₁ / m₂ * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₂0]
      exact mul_le_mul_of_nonneg_left h.le hK
    have h3 : m ≤ 2 * D * (hRS μ + X) := by
      have : D * (1 / 4 : ℝ) ^ J ≤ D * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ D) hX0]
    have h4 : 0 ≤ 2 * D * K₁ * (hRS μ + X) := by positivity
    change K₁ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h3 hq]

end Paper3.SqrtLimit.U.Skel
