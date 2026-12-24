import SqrtLimit.P.Tele

/-!
# Node P (telescoping)

`W` is within `C L (E + (1 + log L)²)` of a constant in `L¹(B_L)`, and within
`C (1 + log L)² (E + E²)` in the square of `L²(B_L)`. The constant is `W_L(z)`. The ingredients are in `SqrtLimit/P/`:
`Kernel` (kernel estimate), `Bump` (mollifier), `Moll` (pointwise estimates), `Tele` (`dist_moll`, `moll_sub_center`).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit

open P in
/-- **Node P (telescoping).** -/
theorem nodeP : NodeP := by
  intro Λ hΛ
  have hC := Cmoll_nonneg hΛ
  have hD := Cdist_nonneg hΛ
  refine ⟨2 * Cdist Λ + 4 * π * Cmoll Λ + 16 * π * Cmoll Λ ^ 2, by positivity, ?_⟩
  intro κ₀ R O z L hL hR
  have hL0 : 0 < L := by linarith
  refine ⟨moll O.W L z, norm_moll_le O.norm_W hL0 z, ?_⟩
  obtain ⟨h1, h2⟩ := dist_moll O hΛ hL (by linarith) le_rfl hR
  have h3 := fun x hx => moll_sub_center O hΛ hL (by linarith) le_rfl hR (x := x) hx
  have hℓ : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  set ℓ := 1 + log L with hℓd
  set E := O.e.real (ball z (8 * L)) with hE
  have hE0 : 0 ≤ E := measureReal_nonneg
  have hs0 := Real.sqrt_nonneg E
  have hs2 := Real.sq_sqrt hE0
  set δ := 2 * (Cmoll Λ / L ^ 2 * (√E + E)) * L with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ' : δ = 2 * Cmoll Λ * (√E + E) / L := by rw [hδ]; field_simp
  have hm := measurable_diff O hL0
  have hb := abs_diff_le O hL0
  have hcm : Measurable fun x => ‖O.W x - moll O.W L z‖ := (O.measurable_W.sub_const _).norm
  have hcb : ∀ x, |‖O.W x - moll O.W L z‖| ≤ 2 * Λ := fun x => by
    rw [abs_norm]
    exact (norm_sub_le _ _).trans (by linarith [O.norm_W x, norm_moll_le O.norm_W hL0 z])
  have hsq : ∀ {f : ℂ → ℝ}, Measurable f → (∀ x, |f x| ≤ 2 * Λ) → IntegrableOn (fun x => f x ^ 2) (ball z L) :=
    fun hf hf' => integrableOn_ball (hf.pow_const 2) (M := (2 * Λ) ^ 2)
      (fun x => by rw [abs_pow]; gcongr; exact hf' x) z L
  have hcst : ∀ c : ℝ, IntegrableOn (fun _ : ℂ => c) (ball z L) := fun c => integrableOn_const measure_ball_lt_top.ne
  have hpt : ∀ x ∈ ball z L, ‖O.W x - moll O.W L z‖ ≤ ‖O.W x - moll O.W L x‖ + δ := fun x hx =>
    (norm_sub_le_norm_sub_add_norm_sub _ (moll O.W L x) _).trans (add_le_add le_rfl (h3 x hx))
  constructor
  · calc _ ≤ ∫ x in ball z L, (‖O.W x - moll O.W L x‖ + δ) :=
          setIntegral_mono_on (integrableOn_ball hcm hcb z L) ((integrableOn_ball hm hb z L).add (hcst δ))
            measurableSet_ball hpt
      _ = (∫ x in ball z L, ‖O.W x - moll O.W L x‖) + π * L ^ 2 * δ := by
          rw [integral_add (integrableOn_ball hm hb z L) (hcst δ), setIntegral_const, area_ball z hL0.le, smul_eq_mul]
      _ ≤ Cdist Λ * (L * ℓ * √E + L * E) + π * L ^ 2 * δ := by gcongr
      _ = Cdist Λ * L * (ℓ * √E + E) + 2 * π * Cmoll Λ * L * (√E + E) := by rw [hδ']; field_simp
      _ ≤ Cdist Λ * L * (2 * (E + ℓ ^ 2)) + 2 * π * Cmoll Λ * L * (2 * (E + ℓ ^ 2)) := by
          have e1 : ℓ * √E + E ≤ 2 * (E + ℓ ^ 2) := by nlinarith [sq_nonneg (ℓ - √E)]
          have e2 : √E + E ≤ 2 * (E + ℓ ^ 2) := by nlinarith
          gcongr
      _ = (2 * Cdist Λ + 4 * π * Cmoll Λ) * L * (E + ℓ ^ 2) := by ring
      _ ≤ _ := by
          have : 2 * Cdist Λ + 4 * π * Cmoll Λ ≤ 2 * Cdist Λ + 4 * π * Cmoll Λ + 16 * π * Cmoll Λ ^ 2 :=
            le_add_of_nonneg_right (by positivity)
          gcongr
  · calc _ ≤ ∫ x in ball z L, (2 * ‖O.W x - moll O.W L x‖ ^ 2 + 2 * δ ^ 2) := by
          refine setIntegral_mono_on (hsq hcm hcb) (((hsq hm hb).const_mul 2).add (hcst _)) measurableSet_ball
            fun x hx => ?_
          have h4 : ‖O.W x - moll O.W L z‖ ^ 2 ≤ (‖O.W x - moll O.W L x‖ + δ) ^ 2 := by gcongr; exact hpt x hx
          nlinarith [sq_nonneg (‖O.W x - moll O.W L x‖ - δ)]
      _ = 2 * (∫ x in ball z L, ‖O.W x - moll O.W L x‖ ^ 2) + π * L ^ 2 * (2 * δ ^ 2) := by
          rw [integral_add ((hsq hm hb).const_mul 2) (hcst _), integral_const_mul, setIntegral_const,
            area_ball z hL0.le, smul_eq_mul]
      _ ≤ 2 * (Cdist Λ * ℓ ^ 2 * (E + E ^ 2)) + π * L ^ 2 * (2 * δ ^ 2) := by gcongr
      _ = 2 * Cdist Λ * ℓ ^ 2 * (E + E ^ 2) + 8 * π * Cmoll Λ ^ 2 * (√E + E) ^ 2 := by
          rw [hδ']; field_simp; ring
      _ ≤ 2 * Cdist Λ * ℓ ^ 2 * (E + E ^ 2) + 8 * π * Cmoll Λ ^ 2 * (ℓ ^ 2 * (2 * (E + E ^ 2))) := by
          have e1 : (√E + E) ^ 2 ≤ 2 * (E + E ^ 2) := by nlinarith [sq_nonneg (√E - E)]
          have e2 : 2 * (E + E ^ 2) ≤ ℓ ^ 2 * (2 * (E + E ^ 2)) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hℓ)
          gcongr
          exact e1.trans e2
      _ = (2 * Cdist Λ + 16 * π * Cmoll Λ ^ 2) * ℓ ^ 2 * (E + E ^ 2) := by ring
      _ ≤ _ := by
          have : 0 ≤ 4 * π * Cmoll Λ := by positivity
          gcongr
          linarith

end Paper3.SqrtLimit
