import SqrtUpper.Statements

/-!
# Node W: covering by the triangular lattice

Every point of `ℂ` lies within distance `ρ` of the lattice `triLattice ρ α`: write
`w / (ρ e^{iα}) = s + t τ` with real `s, t` and round `s, t` to the nearest integers; the error is
`≤ ½ + ½ |τ| = 1`, times `ρ`.
-/

noncomputable section

open SphericalLogEnergy.Triangular

namespace Paper3.SqrtUpper.W

theorem norm_tau_eq_one : ‖tau‖ = 1 := by
  rw [tau_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem exists_triLattice_near (ρ α : ℝ) (hρ : 0 < ρ) (w : ℂ) :
    ∃ l ∈ triLattice ρ α, ‖l - w‖ ≤ ρ := by
  set e : ℂ := (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) with he_def
  have hne : ‖e‖ = ρ := by
    rw [he_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ.le]
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at hne; exact hρ.ne' hne.symm
  set z : ℂ := w / e
  have htim : tau.im ≠ 0 := by
    change Real.sqrt 3 / 2 ≠ 0; positivity
  set t : ℝ := z.im / tau.im
  set s : ℝ := z.re - t * tau.re
  have hz : z = (s : ℂ) + (t : ℂ) * tau := by
    apply Complex.ext
    · simp [s]
    · simp [t]; field_simp
  refine ⟨e * ((round s : ℤ) + (round t : ℤ) * tau), ⟨round s, round t, by rw [he_def]⟩, ?_⟩
  have hw : w = e * z := by rw [mul_div_cancel₀ _ he0]
  have hdiff : e * ((round s : ℤ) + (round t : ℤ) * tau) - w =
      e * ((((round s : ℝ) - s : ℝ) : ℂ) + (((round t : ℝ) - t : ℝ) : ℂ) * tau) := by
    rw [hw, hz]; push_cast; ring
  rw [hdiff, norm_mul, hne]
  have h1 : |(round s : ℝ) - s| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round s
  have h2 : |(round t : ℝ) - t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round t
  have hb : ‖((((round s : ℝ) - s : ℝ) : ℂ) + (((round t : ℝ) - t : ℝ) : ℂ) * tau)‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_tau_eq_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  calc ρ * ‖_‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hb hρ.le
    _ = ρ := mul_one ρ

end Paper3.SqrtUpper.W
