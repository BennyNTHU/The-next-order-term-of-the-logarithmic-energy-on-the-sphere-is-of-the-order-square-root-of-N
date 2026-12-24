import SqrtLower.AssemblyBasic

/-!
# Paper 3, lower bound, Node K: fact (G1)

Fact (G1): the region of a good face lies within great-circle distance `c_D ρ₀` of
each of its vertices. Here `c_D = 4` (paper: `1.06`).

Proof. A point of the region is `x = B/‖B‖` with `B` a point of the planar triangle. All chords of a
good face are `≤ (21/20)ρ₀` (`chord_le_of_good`), so `‖B − x_v‖ ≤ (21/20)ρ₀` (convexity), and
`‖x − B‖ = |1 − ‖B‖| ≤ ‖B − x_v‖`. Hence `‖x − x_v‖ ≤ (21/10)ρ₀` and the angle is
`≤ (π/2)(21/10)ρ₀ ≤ 4ρ₀` (`angle_le_chord`).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Real

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (MemT region)

variable {N : ℕ}

/-- A point of the planar triangle of a good face is within `(21/20)ρ₀` of each vertex. -/
theorem bary_near_vertex {Z : Fin N → Space} (hN : 0 < N) {t : Fin N × Fin N × Fin N}
    (hg : triSq Z t ≤ etaS ^ 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) {v : Fin N}
    (hv : MemT v t) :
    ‖Smale7.ErrorControl.RouteAGL.Bary Z t a b - Z v‖ ≤ 21 / 20 * rho0 N := by
  set r := 21 / 20 * rho0 N
  have c1 := chord_le_of_good hN hg (memT_fst t) hv
  have c2 := chord_le_of_good hN hg (memT_snd t) hv
  have c3 := chord_le_of_good hN hg (memT_thd t) hv
  have e : Smale7.ErrorControl.RouteAGL.Bary Z t a b - Z v =
      (1 - a - b) • (Z t.1 - Z v) + a • (Z t.2.1 - Z v) + b • (Z t.2.2 - Z v) := by
    simp only [Smale7.ErrorControl.RouteAGL.Bary, Smale7.ErrorControl.RouteAGL.bary]
    module
  rw [e]
  have h0 : 0 ≤ 1 - a - b := by linarith
  calc ‖(1 - a - b) • (Z t.1 - Z v) + a • (Z t.2.1 - Z v) + b • (Z t.2.2 - Z v)‖
      ≤ ‖(1 - a - b) • (Z t.1 - Z v)‖ + ‖a • (Z t.2.1 - Z v)‖ + ‖b • (Z t.2.2 - Z v)‖ :=
        norm_add₃_le
    _ = (1 - a - b) * ‖Z t.1 - Z v‖ + a * ‖Z t.2.1 - Z v‖ + b * ‖Z t.2.2 - Z v‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
    _ ≤ (1 - a - b) * r + a * r + b * r := by
        gcongr
    _ = r := by ring

/-- **(G1)** with `c_D = 4`. -/
theorem g1 (N : ℕ) (Z : Fin N → Space) (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) :
    ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ x ∈ region Z t, ∀ v, MemT v t →
      InnerProductGeometry.angle x (Z v) ≤ 4 * rho0 N := by
  intro t _ hg x hx v hv
  have hN : 0 < N := by have := hZ.1; omega
  have hρ0 := rho0_pos hN
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  set B := Smale7.ErrorControl.RouteAGL.Bary Z t a b
  have hB := bary_near_vertex hN hg ha hb hab hv
  have hv1 : ‖Z v‖ = 1 := hZ.2.1 v
  have hBn : |1 - ‖B‖| ≤ ‖B - Z v‖ := by
    have h := abs_norm_sub_norm_le (Z v) B
    rw [hv1] at h
    rwa [norm_sub_rev B (Z v)]
  have hBpos : 0 < ‖B‖ := by
    have := (abs_le.mp hBn).2; linarith
  have hx1 : ‖‖B‖⁻¹ • B‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hBpos.ne']
  have hxB : ‖‖B‖⁻¹ • B - B‖ = |1 - ‖B‖| := by
    have e : ‖B‖⁻¹ • B - B = (‖B‖⁻¹ - 1) • B := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    have : (‖B‖⁻¹ - 1) * ‖B‖ = 1 - ‖B‖ := by field_simp
    rw [← abs_of_pos hBpos, ← abs_mul, abs_of_pos hBpos, this]
  have hchord : ‖‖B‖⁻¹ • B - Z v‖ ≤ 21 / 10 * rho0 N := by
    calc ‖‖B‖⁻¹ • B - Z v‖ ≤ ‖‖B‖⁻¹ • B - B‖ + ‖B - Z v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 21 / 10 * rho0 N := by rw [hxB]; linarith
  calc InnerProductGeometry.angle (‖B‖⁻¹ • B) (Z v) ≤ π / 2 * ‖‖B‖⁻¹ • B - Z v‖ :=
        angle_le_chord hx1 hv1
    _ ≤ π / 2 * (21 / 10 * rho0 N) := by gcongr
    _ ≤ 4 * rho0 N := by nlinarith [pi_lt_d2]

end SphericalLogEnergy.Strain.SqrtLower
