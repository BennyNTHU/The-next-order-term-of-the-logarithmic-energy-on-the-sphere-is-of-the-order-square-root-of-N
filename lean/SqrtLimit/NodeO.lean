import SqrtLimit.O.Axioms

/-!
# Limit theorem, Node O: the field of a minimiser

`nodeO : NodeO`, that is `NodeP → FieldStatement`. Files in `SqrtLimit/O/`:

* `Alg`: the affine map of a triangle onto the unit triangle, and the finite form of the weak curl equation;
* `Green`: Green's formula on a triangle; `Curl`: the edge terms cancel;
* `Faces`, `Mass`: hull faces, and the excess measure near good and bad faces (also long ones);
* `Chart`, `Field`: the gnomonic chart, `W`, `H`, `e` and their pointwise bounds; `UpperE`: `e` against the excess measure;
* `Local`, `Osc`, `Core`, `Cover`, `Axioms`: the integral axioms.

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Real MeasureTheory Metric

namespace Paper3.SqrtLimit

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtLimit.O

/-- **Node O.** The lattice direction of a minimiser satisfies the axioms `OField`. -/
theorem nodeO : NodeO := by
  intro hNP
  obtain ⟨CP, hCP, hP⟩ := hNP (10 ^ 30) (by norm_num)
  obtain ⟨CE, hCE, hE⟩ := e_upper
  set C := 2 * 10 ^ 7 * CP + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7) hCP]
  set Λ := 10 ^ 30 * C + CE with hΛ
  have hΛ30 : 10 ^ 30 ≤ Λ := by rw [hΛ]; nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ30
  refine ⟨Λ, fun τ => 1 / 10 ^ 7 / (C * (1 + (1 + log τ) ^ 2)), 2 ^ 21, le_trans (by norm_num) hΛ30,
    fun τ => by positivity, ?_⟩
  intro N hN X hX F R hR hρR
  have hN3 : 3 ≤ N := le_trans (by norm_num) hN
  have hN0 : 0 < N := by omega
  have hρ := rho0_pos hN0
  rw [rhoN_eq] at hρR
  have h220 : rho0 N * R ≤ 1 / 220 :=
    hρR.trans (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hΛ30))
  have hρ220 : rho0 N ≤ 1 / 220 := (le_mul_of_one_le_right hρ.le hR).trans h220
  have c : Ctx X R :=
    { hN := hN0
      hs := KeptMargin.separated_of_minimizer hN3 hX
      hZ := hull_of_minimizer hN X hX
      hρ := by linarith
      herr := by
        have h1 := six_errB3c_le
        have h2 := errB3c_nonneg
        have h3 : rho0 N ^ 4 ≤ (1 / 220) ^ 4 := pow_le_pow_left₀ hρ.le hρ220 4
        have h4 : errB3c * rho0 N ^ 4 ≤ 16 * (1 / 220) ^ 4 := by gcongr; linarith
        refine h4.trans ?_
        unfold etaS; norm_num
      hR := hR
      hRρ := by nlinarith }
  have hlogK : ∀ τ : ℝ, 0 ≤ (1 + log τ) ^ 2 := fun τ => sq_nonneg _
  let O := mkField (X := X) (R := R) c F hΛ30 (fun τ => 1 / 10 ^ 7 / (C * (1 + (1 + log τ) ^ 2))) (by
    intro τ hτ x hx he φ hφ hs ℓ hl i
    have hl0 : 0 ≤ ℓ := (norm_nonneg _).trans (hl 0)
    have he0 : 0 ≤ (eM X F R).real (ball x (4 * τ)) := measureReal_nonneg
    by_cases h5 : τ ≤ 5
    · refine (weak_small c F hτ h5 hx hφ hs hl i).trans ?_
      have h1 : 1 ≤ (1 + log τ) ^ 2 := one_le_pow₀ (by have := Real.log_nonneg hτ; linarith)
      have h2 : 10 ^ 30 * 1 ≤ Λ * (1 + log τ) ^ 2 := by gcongr
      rw [mul_one] at h2
      gcongr
    · push Not at h5
      have he' : C * (1 + log τ) ^ 2 * (eM X F R).real (ball x (4 * τ)) ≤ 1 / 10 ^ 7 := by
        rw [le_div_iff₀ (by have := hlogK τ; positivity)] at he
        refine le_trans ?_ he
        have : 0 ≤ C * (eM X F R).real (ball x (4 * τ)) := by positivity
        linarith
      refine (weak_large c F hCP hP h5.le hx he' hφ hs hl i).trans ?_
      have h2 : 10 ^ 8 * C ≤ Λ := by rw [hΛ]; linarith
      have := hlogK τ
      gcongr)
  refine ⟨O, fun S hS hm => ?_, fun z s hs hsub => ?_⟩
  · refine (dir_axiom c F S hS hm).trans ?_
    change 10 ^ 30 * (eM X F R).real S ≤ Λ * (eM X F R).real S
    gcongr
  · refine (hE c F z s hs hsub).trans ?_
    have hE0 := excessBall_nonneg X (chartPt N F z) (rhoN N * (2 * s + 12))
    have hmono : excessBall X (chartPt N F z) (rhoN N * (2 * s + 12)) ≤
        excessBall X (chartPt N F z) (rhoN N * (2 * s + Λ)) := by
      refine excessBall_mono c ?_
      rw [sub_self, norm_zero, zero_add]
      have := c.ρpos
      gcongr
      exact le_trans (by norm_num) hΛ30
    have h3 : 0 ≤ (rhoN N * R) ^ 4 * s ^ 2 := by positivity
    have h4 : CE ≤ Λ := by rw [hΛ]; linarith
    gcongr

end Paper3.SqrtLimit
