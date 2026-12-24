import LowerBound.S3Sph
import HullGeometry.RouteAGLMetric

/-!
# Node G, part 3: the algebra of a spherical triangle

For unit vectors `x₁, x₂, x₃` with `D = ⟪x₁ × x₂, x₃⟫ ≠ 0` the edge normals are
`n₁ = D (x₂ × x₃)`, `n₂ = D (x₃ × x₁)`, `n₃ = D (x₁ × x₂)`, with `⟪nᵢ, xⱼ⟫ = D² δᵢⱼ`. The closed region
of the triangle (radial projection of the chord triangle, `region`) is the set of unit vectors with
`⟪nᵢ, y⟫ ≥ 0` for all `i` (`mem_region_iff`); a point with all `⟪nᵢ, y⟫ > 0` has interior
barycentric coordinates (`interior_coords`).
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy.Strain (cr inner_eq_dot)

lemma inner_coords (a b : Space) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three]

lemma cr_coords (a b : Space) :
    cr a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cr a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cr a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cr, crossProduct]

/-- The triple product `D = ⟪x₁ × x₂, x₃⟫`. -/
def tripD (x₁ x₂ x₃ : Space) : ℝ := ⟪cr x₁ x₂, x₃⟫

lemma inner_cr_left (a b : Space) : ⟪cr a b, a⟫ = 0 := by
  rw [inner_coords]; obtain ⟨h0, h1, h2⟩ := cr_coords a b; rw [h0, h1, h2]; ring

lemma inner_cr_right (a b : Space) : ⟪cr a b, b⟫ = 0 := by
  rw [inner_coords]; obtain ⟨h0, h1, h2⟩ := cr_coords a b; rw [h0, h1, h2]; ring

lemma tripD_cyc₁ (x₁ x₂ x₃ : Space) : ⟪cr x₂ x₃, x₁⟫ = tripD x₁ x₂ x₃ := by
  unfold tripD; rw [inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords x₂ x₃; obtain ⟨b0, b1, b2⟩ := cr_coords x₁ x₂
  rw [a0, a1, a2, b0, b1, b2]; ring

lemma tripD_cyc₂ (x₁ x₂ x₃ : Space) : ⟪cr x₃ x₁, x₂⟫ = tripD x₁ x₂ x₃ := by
  unfold tripD; rw [inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords x₃ x₁; obtain ⟨b0, b1, b2⟩ := cr_coords x₁ x₂
  rw [a0, a1, a2, b0, b1, b2]; ring

/-- **Cramer.** `D v = ⟪x₂×x₃, v⟫ x₁ + ⟪x₃×x₁, v⟫ x₂ + ⟪x₁×x₂, v⟫ x₃`. -/
lemma cramer (x₁ x₂ x₃ v : Space) :
    tripD x₁ x₂ x₃ • v = ⟪cr x₂ x₃, v⟫ • x₁ + ⟪cr x₃ x₁, v⟫ • x₂ + ⟪cr x₁ x₂, v⟫ • x₃ := by
  unfold tripD
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [inner_coords, inner_coords, inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords x₂ x₃
  obtain ⟨b0, b1, b2⟩ := cr_coords x₃ x₁
  obtain ⟨c0, c1, c2⟩ := cr_coords x₁ x₂
  rw [a0, a1, a2, b0, b1, b2, c0, c1, c2]
  fin_cases i <;> simp <;> ring

/-! ## Non-degeneracy of a face -/

lemma tripD_diff (x₁ x₂ x₃ : Space) : tripD x₁ x₂ x₃ = ⟪cr (x₂ - x₁) (x₃ - x₁), x₁⟫ := by
  unfold tripD; rw [inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords x₁ x₂
  obtain ⟨b0, b1, b2⟩ := cr_coords (x₂ - x₁) (x₃ - x₁)
  rw [a0, a1, a2, b0, b1, b2]
  simp only [PiLp.sub_apply]; ring

/-- `‖u‖² (a × b) − ⟪u, a × b⟫ u = ⟪u, b⟫ (a × u) − ⟪u, a⟫ (b × u)`. -/
lemma cr_perp (u a b : Space) :
    ⟪u, u⟫ • cr a b - ⟪u, cr a b⟫ • u = ⟪u, b⟫ • cr a u - ⟪u, a⟫ • cr b u := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [inner_coords, inner_coords, inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords a b
  obtain ⟨b0, b1, b2⟩ := cr_coords a u
  obtain ⟨c0, c1, c2⟩ := cr_coords b u
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [a0, a1, a2, b0, b1, b2, c0, c1, c2] <;> ring

/-- `(a × b) × a = ‖a‖² b − ⟪a, b⟫ a`. -/
lemma cr_cr_left (a b : Space) : cr (cr a b) a = ⟪a, a⟫ • b - ⟪a, b⟫ • a := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [inner_coords, inner_coords]
  obtain ⟨a0, a1, a2⟩ := cr_coords a b
  obtain ⟨b0, b1, b2⟩ := cr_coords (cr a b) a
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [b0, b1, b2, a0, a1, a2] <;> ring

lemma cr_zero_left (a : Space) : cr 0 a = 0 := by
  ext i; obtain ⟨a0, a1, a2⟩ := cr_coords 0 a
  fin_cases i <;> simp [a0, a1, a2]

/-- **Faces are non-degenerate.** Three distinct unit vectors on a plane `⟪u, ·⟫ = h > 0` are
linearly independent: `D ≠ 0`. -/
lemma tripD_ne_zero {x₁ x₂ x₃ u : Space} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (hu2 : ⟪u, x₂⟫ = ⟪u, x₁⟫)
    (hu3 : ⟪u, x₃⟫ = ⟪u, x₁⟫) (hpos : 0 < ⟪u, x₁⟫) : tripD x₁ x₂ x₃ ≠ 0 := by
  intro hD
  set a := x₂ - x₁
  set b := x₃ - x₁
  set e := cr a b
  have hua : ⟪u, a⟫ = 0 := by simp only [a, inner_sub_right, hu2, sub_self]
  have hub : ⟪u, b⟫ = 0 := by simp only [b, inner_sub_right, hu3, sub_self]
  have hperp := cr_perp u a b
  rw [hua, hub, zero_smul, zero_smul, sub_zero] at hperp
  -- `‖u‖² e = ⟪u,e⟫ u`, so `‖u‖² D = ⟪u, e⟫ ⟪u, x₁⟫`
  have hue : ⟪u, e⟫ = 0 := by
    have h1 : ⟪u, u⟫ * tripD x₁ x₂ x₃ = ⟪u, e⟫ * ⟪u, x₁⟫ := by
      have := congrArg (fun w => ⟪w, x₁⟫) (sub_eq_zero.mp hperp)
      simp only [inner_smul_left, conj_trivial] at this
      rw [tripD_diff, this, real_inner_comm]
    rw [hD, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hpos.ne'
  have hu0 : ⟪u, u⟫ ≠ 0 := by
    intro h; rw [inner_self_eq_zero] at h; rw [h, inner_zero_left] at hpos; exact lt_irrefl _ hpos
  have he : e = 0 := by
    rw [hue, zero_smul, sub_zero] at hperp
    exact (smul_eq_zero.mp hperp).resolve_left hu0
  -- `a × b = 0`: `‖a‖² b = ⟪a,b⟫ a`
  have ha0 : ⟪a, a⟫ ≠ 0 := by
    rw [ne_eq, inner_self_eq_zero, sub_eq_zero]; exact h12.symm
  have hab := cr_cr_left a b
  rw [show cr a b = e from rfl, he, cr_zero_left] at hab
  set τ := ⟪a, b⟫ / ⟪a, a⟫
  have hb : b = τ • a := by
    have := sub_eq_zero.mp hab.symm
    apply smul_right_injective _ ha0
    simp only [smul_smul]
    rw [this, show ⟪a, a⟫ * τ = ⟪a, b⟫ by simp only [τ]; field_simp]
  -- unit norms force `τ ∈ {0, 1}`
  have n1 : ⟪x₁, x₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  have n2 : ⟪x₁ + a, x₁ + a⟫ = 1 := by
    rw [show x₁ + a = x₂ by simp [a], real_inner_self_eq_norm_sq, h₂]; norm_num
  have n3 : ⟪x₁ + τ • a, x₁ + τ • a⟫ = 1 := by
    rw [← hb, show x₁ + b = x₃ by simp [b], real_inner_self_eq_norm_sq, h₃]; norm_num
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_comm x₁ a, n1] at n2 n3
  have hτ : τ * (τ - 1) * ⟪a, a⟫ = 0 := by linear_combination n3 - τ * n2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hτ).resolve_right ha0) with h | h
  · apply h13; rw [show x₃ = x₁ + b by simp [b], hb, h, zero_smul, add_zero]
  · apply h23
    rw [show x₃ = x₁ + b by simp [b], hb, show τ = 1 by linarith, one_smul]; simp [a]

open Smale7.ErrorControl.RouteAGL (region OnTri Bary bary)

section Region

variable {ι : Type*} {V : ι → Space} {t : ι × ι × ι}

lemma bary_div (x₁ x₂ x₃ : Space) {μ₁ μ₂ μ₃ : ℝ} (hs : μ₁ + μ₂ + μ₃ ≠ 0) :
    x₁ + (μ₂ / (μ₁ + μ₂ + μ₃)) • (x₂ - x₁) + (μ₃ / (μ₁ + μ₂ + μ₃)) • (x₃ - x₁) =
      (μ₁ + μ₂ + μ₃)⁻¹ • (μ₁ • x₁ + μ₂ • x₂ + μ₃ • x₃) := by
  match_scalars <;> field_simp; ring

/-- Barycentric coordinates of a unit vector in the cone of a nondegenerate triangle. -/
lemma onTri_of_nonneg (hD : tripD (V t.1) (V t.2.1) (V t.2.2) ≠ 0) {y : Space} (hy : ‖y‖ = 1)
    (h1 : 0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.1) (V t.2.2), y⟫)
    (h2 : 0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.2) (V t.1), y⟫)
    (h3 : 0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.1) (V t.2.1), y⟫) :
    ∃ a b, OnTri V t y a b ∧
      ((0 < tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.1) (V t.2.2), y⟫ ∧
        0 < tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.2) (V t.1), y⟫ ∧
        0 < tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.1) (V t.2.1), y⟫) →
        0 < a ∧ 0 < b ∧ a + b < 1) := by
  set x₁ := V t.1
  set x₂ := V t.2.1
  set x₃ := V t.2.2
  set D := tripD x₁ x₂ x₃
  have hD2 : 0 < D * D := mul_self_pos.mpr hD
  set μ₁ := ⟪cr x₂ x₃, y⟫ / D
  set μ₂ := ⟪cr x₃ x₁, y⟫ / D
  set μ₃ := ⟪cr x₁ x₂, y⟫ / D
  have hμ : ∀ c : ℝ, 0 ≤ D * c → 0 ≤ c / D := fun c hc => by
    have : c / D = (D * c) / (D * D) := by field_simp
    rw [this]; exact div_nonneg hc hD2.le
  have hμ' : ∀ c : ℝ, 0 < D * c → 0 < c / D := fun c hc => by
    have : c / D = (D * c) / (D * D) := by field_simp
    rw [this]; exact div_pos hc hD2
  have hy' : y = μ₁ • x₁ + μ₂ • x₂ + μ₃ • x₃ := by
    have hc := cramer x₁ x₂ x₃ y
    have : y = D⁻¹ • (D • y) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    rw [this, hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [μ₁, μ₂, μ₃, div_eq_inv_mul]
  have m1 := hμ _ h1
  have m2 := hμ _ h2
  have m3 := hμ _ h3
  set s := μ₁ + μ₂ + μ₃ with hs
  have hspos : 0 < s := by
    rcases (add_nonneg (add_nonneg m1 m2) m3).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : μ₁ = 0 := by linarith
      have e2 : μ₂ = 0 := by linarith
      have e3 : μ₃ = 0 := by linarith
      rw [e1, e2, e3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hy'
      rw [hy', norm_zero] at hy
      exact zero_ne_one hy
  refine ⟨μ₂ / s, μ₃ / s, ⟨div_nonneg m2 hspos.le, div_nonneg m3 hspos.le, ?_, ?_⟩, ?_⟩
  · rw [← add_div, div_le_one hspos]; linarith
  · have hB : Bary V t (μ₂ / s) (μ₃ / s) = s⁻¹ • y := by
      simp only [Bary, bary]
      rw [hy', hs]
      exact bary_div x₁ x₂ x₃ (hs ▸ hspos.ne')
    rw [hB, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hspos, inv_inv, smul_smul,
      mul_inv_cancel₀ hspos.ne', one_smul]
  · rintro ⟨k1, k2, k3⟩
    have p1 := hμ' _ k1
    have p2 := hμ' _ k2
    have p3 := hμ' _ k3
    refine ⟨div_pos p2 hspos, div_pos p3 hspos, ?_⟩
    rw [← add_div, div_lt_one hspos]; linarith

/-- **The region of a nondegenerate triangle** is cut out by the three edge half-spaces. -/
lemma mem_region_iff (hD : tripD (V t.1) (V t.2.1) (V t.2.2) ≠ 0) {y : Space} (hy : ‖y‖ = 1) :
    y ∈ region V t ↔
      0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.1) (V t.2.2), y⟫ ∧
      0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.2.2) (V t.1), y⟫ ∧
      0 ≤ tripD (V t.1) (V t.2.1) (V t.2.2) * ⟪cr (V t.1) (V t.2.1), y⟫ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    set x₁ := V t.1
    set x₂ := V t.2.1
    set x₃ := V t.2.2
    set D := tripD x₁ x₂ x₃
    have hB : Bary V t a b = (1 - a - b) • x₁ + a • x₂ + b • x₃ := by
      simp only [Bary, bary]; module
    have hk : 0 ≤ ‖Bary V t a b‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hDD : 0 ≤ D * D := mul_self_nonneg D
    have i1 : ⟪cr x₂ x₃, Bary V t a b⟫ = (1 - a - b) * D := by
      rw [hB]; simp only [inner_add_right, inner_smul_right, inner_cr_left, inner_cr_right]
      rw [tripD_cyc₁]; ring
    have i2 : ⟪cr x₃ x₁, Bary V t a b⟫ = a * D := by
      rw [hB]; simp only [inner_add_right, inner_smul_right, inner_cr_left, inner_cr_right]
      rw [tripD_cyc₂]; ring
    have i3 : ⟪cr x₁ x₂, Bary V t a b⟫ = b * D := by
      rw [hB]; simp only [inner_add_right, inner_smul_right, inner_cr_left, inner_cr_right]
      show _ = b * tripD x₁ x₂ x₃
      unfold tripD; ring
    simp only [inner_smul_right, i1, i2, i3]
    refine ⟨?_, ?_, ?_⟩
    · have : D * (‖Bary V t a b‖⁻¹ * ((1 - a - b) * D)) = ‖Bary V t a b‖⁻¹ * (1 - a - b) * (D * D) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg hk (by linarith)) hDD
    · have : D * (‖Bary V t a b‖⁻¹ * (a * D)) = ‖Bary V t a b‖⁻¹ * a * (D * D) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg hk ha) hDD
    · have : D * (‖Bary V t a b‖⁻¹ * (b * D)) = ‖Bary V t a b‖⁻¹ * b * (D * D) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg hk hb) hDD
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a, b, h, -⟩ := onTri_of_nonneg hD hy h1 h2 h3
    exact ⟨a, b, h⟩

end Region

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
