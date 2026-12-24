import SqrtUpper.A.Grid

/-!
# Node A: the interface between the holonomy and transition maps and the lenses, atlas and counting

* `Ψ_Ξ`: Archimedes' chart `Ξ F` is inverse to `F.Ψ` on the open hemisphere `⟨p, F.u⟩ > 0`.
* `WallHyps`: the transition maps `Tm, Tp` of a wall satisfy the hypotheses of `NodeW` up to the
  choice of the constants. It is proved in
  `A/Holonomy.lean` and `A/Transition.lean`, and used in `A/Domains.lean` and later files.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A

open SphericalLogEnergy P1

theorem Ψ_Ξ (F : Frame) {p : Space} (hp : ‖p‖ = 1) (hu : 0 < ⟪p, F.u⟫_ℝ) : F.Ψ (Ξ F p) = p := by
  set a := ⟪p, F.u⟫_ℝ with ha
  set b := ⟪p, F.v⟫_ℝ with hb
  set c := ⟪p, F.w⟫_ℝ with hc
  have hs : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h := F.norm_comb a b c
    rw [← F.expand p, hp] at h; linarith
  have hre : (Ξ F p).re = arctan (b / a) := by
    simp only [Ξ, ← ha, ← hb, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
  have him : (Ξ F p).im = c := by
    simp only [Ξ, ← hc, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add]
  have hrad : rad c = a * √(1 + (b / a) ^ 2) := by
    rw [rad, show 1 - c ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) by field_simp; linarith,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hu.le]
  have hq : √(1 + (b / a) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : rad c * cos (arctan (b / a)) = a := by
    rw [hrad, Real.cos_arctan]; field_simp
  have h2 : rad c * sin (arctan (b / a)) = b := by
    rw [hrad, Real.sin_arctan]; field_simp
  have e1 : ⟪F.Ψ (Ξ F p), F.u⟫_ℝ = a := by rw [F.inner_Ψ_u, him, hre, h1]
  have e2 : ⟪F.Ψ (Ξ F p), F.v⟫_ℝ = b := by rw [F.inner_Ψ_v, him, hre, h2]
  have e3 : ⟪F.Ψ (Ξ F p), F.w⟫_ℝ = c := by rw [F.inner_Ψ_w, him]
  rw [F.expand (F.Ψ (Ξ F p)), e1, e2, e3]
  exact (F.expand p).symm

/-- The hypotheses on the walls: with `ε = 2^{−J}` and `θ = (C'/2) 4^{−level}`, the maps `Tm, Tp` of a wall
are `C²` and area preserving near `wallRect (100ρ/θ) len`, they are the transitions between the
wall chart and the two square charts, `DTm` is within `Kε²` of the identity, and `DTp` is within
`Kε²` of one rotation `e^{−id}`, `d = ς C' 4^{−level} + O((C'/3 + C₁) 4^{−level})`. -/
def WallHyps : Prop :=
  ∃ (C₁ K : ℝ) (J₀ : ℕ), 1 ≤ C₁ ∧ 1 ≤ K ∧ ∀ C' : ℝ, 1 ≤ C' → ∀ J : ℕ, J₀ ≤ J → ∀ e : Edge J,
    ∀ θ : ℝ, θ = C' / 2 * (1 / 4) ^ e.level → θ ≤ 1 / 10 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 16 * ((1 / 2 : ℝ) ^ J) ^ 4 →
    (∃ O : Set ℂ, IsOpen O ∧ wallRect (100 * (ρ / θ)) e.len ⊆ O ∧
      ContDiffOn ℝ 2 (Tm C' e) O ∧ ContDiffOn ℝ 2 (Tp C' e) O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ (Tm C' e) z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ (Tp C' e) z).toLinearMap = 1 ∧
        |z.re| < 1 ∧
        0 < ⟪Ψe e z, (frameOf C' J e.left).u⟫_ℝ ∧ 0 < ⟪Ψe e z, (frameOf C' J e.right).u⟫_ℝ) ∧
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * C' * (1 / 4) ^ e.level| ≤ (C' / 3 + C₁) * (1 / 4) ^ e.level ∧
      ∀ z ∈ wallRect (100 * (ρ / θ)) e.len,
        ‖fderiv ℝ (Tm C' e) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * ((1 / 2 : ℝ) ^ J) ^ 2 ∧
        ‖fderiv ℝ (Tp C' e) z -
          Complex.exp (-(d : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ‖ ≤
            K * ((1 / 2 : ℝ) ^ J) ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (Tm C' e)) z‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ (Tp C' e)) z‖ ≤ K

end Paper3.SqrtUpper.A
