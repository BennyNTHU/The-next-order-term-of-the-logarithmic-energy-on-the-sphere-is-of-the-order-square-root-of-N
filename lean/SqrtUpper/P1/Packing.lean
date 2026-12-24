import SqrtUpper.P1.Chart
import SqrtUpper.P1.Null

/-!
# Lattice points and hexagons: elementary facts
-/

noncomputable section

open Real MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy SphericalLogEnergy.Triangular

theorem zero_mem_refHex : (0 : ℂ) ∈ referenceHexagon := by
  have := spacing_pos'
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> positivity

theorem self_mem_hexAt (A : ℝ) (p : ℂ) : p ∈ hexAt A p := by
  show (p - p) / _ ∈ referenceHexagon
  rw [sub_self, zero_div]; exact zero_mem_refHex

theorem normSq_latPt (A : ℝ) (k l : ℤ) :
    ‖latPt A k l‖ ^ 2 = rhoOf A ^ 2 * ((k : ℝ) ^ 2 + k * l + (l : ℝ) ^ 2) := by
  rw [latPt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, tau_re', tau_im']
  have := sqrt3_sq
  linear_combination (rhoOf A ^ 2 * (l : ℝ) ^ 2 / 4) * this

section

variable {A ε : ℝ}

end

end Paper3.SqrtUpper.P1
