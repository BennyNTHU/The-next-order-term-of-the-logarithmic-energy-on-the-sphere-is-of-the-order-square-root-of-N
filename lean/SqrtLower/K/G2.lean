import SqrtLower.G.Tiling
import LowerBound.S3Caps

/-!
# Node K, fact (G2): good faces are not thin

Fact (G2) in the weak form needed for (G3): the region of a good face contains a cap of
chord radius `ρ₀/10`, hence has area `≥ π(ρ₀/10)²` (paper: `0.342ρ₀²`; any constant will do).

Proof. With `a = x₂ − x₁`, `b = x₃ − x₁` and `A = ‖a‖², B = ‖b‖², C = ‖x₂ − x₃‖²` (all in
`[(19/20)², (21/20)²]ρ₀²`), Lagrange's identity gives `D² = AB − ((A+B−C)/2)² − ABC/4 ≥ ρ₀⁴/9`. The
edge normals `cᵢ` have `‖cᵢ‖ ≤ (21/20)ρ₀` and `⟪cᵢ, x₁+x₂+x₃⟫ = D`, so with `w = g/‖g‖`,
`g = x₁ + x₂ + x₃`, every unit `y` with `‖y − w‖ < ρ₀/10` has `D⟪cᵢ, y⟫ ≥ D²/3 − |D|(21/200)ρ₀² ≥ 0`.
-/

noncomputable section

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (sphereArea)
open SphericalLogEnergy.Strain (cr inner_cr sphereArea_ball)

/-- `‖u × v‖ ≤ ‖u − v‖` for unit vectors. -/
lemma norm_cr_le {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖cr u v‖ ≤ ‖u - v‖ := by
  have h1 : ‖cr u v‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cr, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]; ring
  have h2 : ‖u - v‖ ^ 2 = 2 - 2 * ⟪u, v⟫ := by
    rw [norm_sub_sq_real, hu, hv]; ring
  have h3 : ‖cr u v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by rw [h1, h2]; nlinarith [sq_nonneg (1 - ⟪u, v⟫)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- Lagrange's identity: `⟪a×b, x⟫² = ‖x‖²‖a×b‖² − ‖⟪x,b⟫a − ⟪x,a⟫b‖²`, in inner products. -/
lemma lagrange (x a b : Space) :
    ⟪cr a b, x⟫ ^ 2 = ⟪x, x⟫ * (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) -
      (⟪x, b⟫ ^ 2 * ⟪a, a⟫ - 2 * ⟪x, a⟫ * ⟪x, b⟫ * ⟪a, b⟫ + ⟪x, a⟫ ^ 2 * ⟪b, b⟫) := by
  simp only [inner_coords]
  obtain ⟨c0, c1, c2⟩ := cr_coords a b
  rw [c0, c1, c2]; ring

/-- The numerical core of `tripD_sq_ge`. -/
lemma num_bound {A B C s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 100)
    (la : 361 / 400 * s ^ 2 ≤ A) (ua : A ≤ 441 / 400 * s ^ 2)
    (lb : 361 / 400 * s ^ 2 ≤ B) (ub : B ≤ 441 / 400 * s ^ 2)
    (lc : 361 / 400 * s ^ 2 ≤ C) (uc : C ≤ 441 / 400 * s ^ 2) :
    (s ^ 2 / 3) ^ 2 ≤ A * B - ((A + B - C) / 2) ^ 2 - A * B * C / 4 := by
  have s2 : 0 < s ^ 2 := by positivity
  have k1 : 7 / 10 * s ^ 2 ≤ B + C - A := by linarith
  have k2 : 7 / 10 * s ^ 2 ≤ A + C - B := by linarith
  have k3 : 7 / 10 * s ^ 2 ≤ A + B - C := by linarith
  have m1 : 9 / 10 * s ^ 2 * (7 / 10 * s ^ 2) ≤ A * (B + C - A) :=
    mul_le_mul (by linarith) k1 (by positivity) (by linarith)
  have m2 : 9 / 10 * s ^ 2 * (7 / 10 * s ^ 2) ≤ B * (A + C - B) :=
    mul_le_mul (by linarith) k2 (by positivity) (by linarith)
  have m3 : 9 / 10 * s ^ 2 * (7 / 10 * s ^ 2) ≤ C * (A + B - C) :=
    mul_le_mul (by linarith) k3 (by positivity) (by linarith)
  have hAB : A * B ≤ (2 * s ^ 2) * (2 * s ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hABC : A * B * C ≤ (2 * s ^ 2) * (2 * s ^ 2) * (2 * s ^ 2) :=
    mul_le_mul hAB (by linarith) (by linarith) (by positivity)
  have hs4 : 8 * s ^ 6 ≤ 8 / 10000 * s ^ 4 := by
    have : s ^ 2 ≤ 1 / 10000 := by
      calc s ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hs.le hs1 2
        _ = 1 / 10000 := by norm_num
    have h4 : 0 < s ^ 4 := by positivity
    calc 8 * s ^ 6 = 8 * s ^ 4 * s ^ 2 := by ring
      _ ≤ 8 * s ^ 4 * (1 / 10000) := by gcongr
      _ = 8 / 10000 * s ^ 4 := by ring
  have key : A * B - ((A + B - C) / 2) ^ 2 - A * B * C / 4 =
      (A * (B + C - A) + B * (A + C - B) + C * (A + B - C)) / 4 - A * B * C / 4 := by ring
  have e1 : 9 / 10 * s ^ 2 * (7 / 10 * s ^ 2) = 63 / 100 * s ^ 4 := by ring
  have e2 : (2 * s ^ 2) * (2 * s ^ 2) * (2 * s ^ 2) = 8 * s ^ 6 := by ring
  have e3 : (s ^ 2 / 3) ^ 2 = s ^ 4 / 9 := by ring
  have h4 : 0 < s ^ 4 := by positivity
  rw [e1] at m1 m2 m3
  rw [e2] at hABC
  rw [key, e3]
  linarith only [m1, m2, m3, hABC, hs4, h4]

/-- The triple product of a near-equilateral unit triangle of side `≈ s` is `≥ s²/3`. -/
lemma tripD_sq_ge {x₁ x₂ x₃ : Space} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1 / 100)
    (l12 : 19 / 20 * s ≤ ‖x₁ - x₂‖) (u12 : ‖x₁ - x₂‖ ≤ 21 / 20 * s)
    (l13 : 19 / 20 * s ≤ ‖x₁ - x₃‖) (u13 : ‖x₁ - x₃‖ ≤ 21 / 20 * s)
    (l23 : 19 / 20 * s ≤ ‖x₂ - x₃‖) (u23 : ‖x₂ - x₃‖ ≤ 21 / 20 * s) :
    s ^ 2 / 3 ≤ |tripD x₁ x₂ x₃| := by
  set a := x₂ - x₁
  set b := x₃ - x₁
  have hD := lagrange x₁ a b
  rw [← tripD_diff] at hD
  have n1 : ⟪x₁, x₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  set A := ⟪a, a⟫ with hA
  set B := ⟪b, b⟫ with hB
  set C := ‖x₂ - x₃‖ ^ 2 with hC
  have eA : A = ‖x₁ - x₂‖ ^ 2 := by rw [hA, real_inner_self_eq_norm_sq, norm_sub_rev]
  have eB : B = ‖x₁ - x₃‖ ^ 2 := by rw [hB, real_inner_self_eq_norm_sq, norm_sub_rev]
  have eab : ⟪a, b⟫ = (A + B - C) / 2 := by
    have : x₂ - x₃ = a - b := by simp only [a, b]; abel
    rw [hC, this, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    ring
  have eα : ⟪x₁, a⟫ = -A / 2 := by
    have h1 : A = 2 - 2 * ⟪x₁, x₂⟫ := by
      rw [eA, norm_sub_sq_real, h₁, h₂]; ring
    have h2 : ⟪x₁, a⟫ = ⟪x₁, x₂⟫ - 1 := by
      simp only [a, inner_sub_right, n1]
    rw [h2, h1]; ring
  have eβ : ⟪x₁, b⟫ = -B / 2 := by
    have h1 : B = 2 - 2 * ⟪x₁, x₃⟫ := by
      rw [eB, norm_sub_sq_real, h₁, h₃]; ring
    have h2 : ⟪x₁, b⟫ = ⟪x₁, x₃⟫ - 1 := by
      simp only [b, inner_sub_right, n1]
    rw [h2, h1]; ring
  rw [n1, eab, eα, eβ] at hD
  have hD' : tripD x₁ x₂ x₃ ^ 2 = A * B - ((A + B - C) / 2) ^ 2 - A * B * C / 4 := by
    rw [hD]; ring
  have bnd : ∀ r : ℝ, 19 / 20 * s ≤ r → r ≤ 21 / 20 * s →
      361 / 400 * s ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ 441 / 400 * s ^ 2 := fun r h1 h2 => by
    constructor <;> nlinarith
  obtain ⟨la, ua⟩ := bnd _ l12 u12
  obtain ⟨lb, ub⟩ := bnd _ l13 u13
  obtain ⟨lc, uc⟩ := bnd _ l23 u23
  rw [← eA] at la ua
  rw [← eB] at lb ub
  have hsq : (s ^ 2 / 3) ^ 2 ≤ tripD x₁ x₂ x₃ ^ 2 := by
    rw [hD']
    exact num_bound hs hs1 la ua lb ub lc uc
  rw [← sq_abs (tripD x₁ x₂ x₃)] at hsq
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).mp hsq

/-- A near-equilateral unit triangle of side `≈ s` contains the cap of chord radius `s/10` around
its normalised centroid. -/
lemma cap_sub {x₁ x₂ x₃ : Space} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1 / 100)
    (l12 : 19 / 20 * s ≤ ‖x₁ - x₂‖) (u12 : ‖x₁ - x₂‖ ≤ 21 / 20 * s)
    (l13 : 19 / 20 * s ≤ ‖x₁ - x₃‖) (u13 : ‖x₁ - x₃‖ ≤ 21 / 20 * s)
    (l23 : 19 / 20 * s ≤ ‖x₂ - x₃‖) (u23 : ‖x₂ - x₃‖ ≤ 21 / 20 * s) :
    ∃ w : Point, ball w (s / 10) ⊆ {y : Point | 0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₂ x₃, (y : Space)⟫ ∧
      0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₃ x₁, (y : Space)⟫ ∧ 0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₁ x₂, (y : Space)⟫} := by
  have hD := tripD_sq_ge h₁ h₂ h₃ hs hs1 l12 u12 l13 u13 l23 u23
  have i1 : ⟪cr x₂ x₃, x₁ + x₂ + x₃⟫ = tripD x₁ x₂ x₃ := by
    rw [inner_add_right, inner_add_right, inner_cr_left, inner_cr_right, tripD_cyc₁]; ring
  have i2 : ⟪cr x₃ x₁, x₁ + x₂ + x₃⟫ = tripD x₁ x₂ x₃ := by
    rw [inner_add_right, inner_add_right, inner_cr_left, inner_cr_right, tripD_cyc₂]; ring
  have i3 : ⟪cr x₁ x₂, x₁ + x₂ + x₃⟫ = tripD x₁ x₂ x₃ := by
    rw [inner_add_right, inner_add_right, inner_cr_left, inner_cr_right]; simp [tripD]
  set D := tripD x₁ x₂ x₃
  set g := x₁ + x₂ + x₃
  have hDpos : 0 < |D| := lt_of_lt_of_le (by positivity) hD
  have hg0 : g ≠ 0 := by
    intro h; rw [h, inner_zero_right] at i1; rw [← i1, abs_zero] at hDpos; exact lt_irrefl _ hDpos
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hg3 : ‖g‖ ≤ 3 := norm_add₃_le.trans (by rw [h₁, h₂, h₃]; norm_num)
  set w : Space := ‖g‖⁻¹ • g
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn.ne']
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
  have key : ∀ c : Space, ⟪c, g⟫ = D → ‖c‖ ≤ 21 / 20 * s → ∀ y : Space, ‖y - w‖ < s / 10 →
      0 ≤ D * ⟪c, y⟫ := by
    intro c hc hcn y hy
    have hcw : ⟪c, w⟫ = D / ‖g‖ := by
      simp only [w, inner_smul_right, hc]; field_simp
    have e : D * ⟪c, y⟫ = D ^ 2 / ‖g‖ + D * ⟪c, y - w⟫ := by
      rw [inner_sub_right, hcw]; field_simp; ring
    have h1 : D ^ 2 / 3 ≤ D ^ 2 / ‖g‖ := div_le_div_of_nonneg_left (sq_nonneg D) hgn hg3
    have h2 : |D * ⟪c, y - w⟫| ≤ |D| * (21 / 20 * s * (s / 10)) := by
      rw [abs_mul]
      gcongr
      calc |⟪c, y - w⟫| ≤ ‖c‖ * ‖y - w‖ := abs_real_inner_le_norm _ _
        _ ≤ 21 / 20 * s * (s / 10) := mul_le_mul hcn hy.le (norm_nonneg _) (by positivity)
    have H := mul_le_mul_of_nonneg_left hD (abs_nonneg D)
    have H2 : 0 ≤ |D| * s ^ 2 := by positivity
    have h3 : |D| * (21 / 20 * s * (s / 10)) ≤ D ^ 2 / 3 := by
      rw [← sq_abs D]; nlinarith
    rw [e]; linarith [(abs_le.mp h2).1]
  intro y hy
  have hy' : ‖(y : Space) - w‖ < s / 10 := by
    rwa [mem_ball, Subtype.dist_eq, dist_eq_norm] at hy
  refine ⟨key _ i1 ?_ _ hy', key _ i2 ?_ _ hy', key _ i3 ?_ _ hy'⟩
  · exact (norm_cr_le h₂ h₃).trans u23
  · exact (norm_cr_le h₃ h₁).trans (by rw [norm_sub_rev]; exact u13)
  · exact (norm_cr_le h₁ h₂).trans u12

/-- **(G2), weak form.** A near-equilateral unit triangle of side `≈ s` has area `≥ π(s/10)²`. -/
theorem area_tri_ge (q : Point) {x₁ x₂ x₃ : Space} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1) (h₃ : ‖x₃‖ = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 100)
    (l12 : 19 / 20 * s ≤ ‖x₁ - x₂‖) (u12 : ‖x₁ - x₂‖ ≤ 21 / 20 * s)
    (l13 : 19 / 20 * s ≤ ‖x₁ - x₃‖) (u13 : ‖x₁ - x₃‖ ≤ 21 / 20 * s)
    (l23 : 19 / 20 * s ≤ ‖x₂ - x₃‖) (u23 : ‖x₂ - x₃‖ ≤ 21 / 20 * s) :
    π * (s / 10) ^ 2 ≤ (sphereArea q).real {y : Point |
      0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₂ x₃, (y : Space)⟫ ∧ 0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₃ x₁, (y : Space)⟫ ∧
        0 ≤ tripD x₁ x₂ x₃ * ⟪cr x₁ x₂, (y : Space)⟫} := by
  obtain ⟨w, hw⟩ := cap_sub h₁ h₂ h₃ hs hs1 l12 u12 l13 u13 l23 u23
  rw [← sphereArea_ball q w (by positivity) (by linarith)]
  exact measureReal_mono hw

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
