import SqrtUpper.Statements

/-!
# Tools for the atlas: positive orthonormal frames of `R³`

For every unit vector `b` a frame `(u, v, w)` with `u = b`, orthonormal, `det[u, v, w] = 1`,
and the expansion `x = ⟨x,u⟩u + ⟨x,v⟩v + ⟨x,w⟩w`. Everything is done in coordinates.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy

theorem inner3 (x y : Space) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The cross product. -/
def cross (a b : Space) : Space :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] theorem cross0 (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp] theorem cross1 (a b : Space) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp] theorem cross2 (a b : Space) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem ext3 {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

/-- A positive orthonormal frame. -/
structure Frame where
  u : Space
  v : Space
  w : Space
  uu : ⟪u, u⟫_ℝ = 1
  vv : ⟪v, v⟫_ℝ = 1
  ww : ⟪w, w⟫_ℝ = 1
  uv : ⟪u, v⟫_ℝ = 0
  uw : ⟪u, w⟫_ℝ = 0
  vw : ⟪v, w⟫_ℝ = 0
  det : tripleProduct u v w = 1
  expand : ∀ x : Space, x = ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v + ⟪x, w⟫_ℝ • w

/-- The frame `(b, w × b, w)` for orthonormal `b, w`. -/
def frameOf (b w : Space) (hb : ⟪b, b⟫_ℝ = 1) (hw : ⟪w, w⟫_ℝ = 1) (hbw : ⟪b, w⟫_ℝ = 0) :
    Frame where
  u := b
  v := cross w b
  w := w
  uu := hb
  vv := by
    rw [inner3] at *; simp only [cross0, cross1, cross2]
    linear_combination (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * hw + hb -
      (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * hbw
  ww := hw
  uv := by rw [inner3]; simp only [cross0, cross1, cross2]; ring
  uw := hbw
  vw := by rw [inner3]; simp only [cross0, cross1, cross2]; ring
  det := by
    rw [inner3] at *; unfold tripleProduct; simp only [cross0, cross1, cross2]
    linear_combination (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * hw + hb -
      (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * hbw
  expand := by
    intro x
    rw [inner3] at hb hw hbw
    simp only [inner3, cross0, cross1, cross2]
    apply ext3 <;> simp
    · linear_combination (-x 0 + (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * w 0) * hb + (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * x 0 + (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * b 0) * hw + ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 0 - (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * w 0 - (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * b 0) * hbw
    · linear_combination (-x 1 + (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * w 1) * hb + (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * x 1 + (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * b 1) * hw + ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 1 - (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * w 1 - (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * b 1) * hbw
    · linear_combination (-x 2 + (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * w 2) * hb + (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * x 2 + (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * b 2) * hw + ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 2 - (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * w 2 - (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * b 2) * hbw

theorem exists_frame (b : Space) (hb : ‖b‖ = 1) : ∃ F : Frame, F.u = b := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  obtain ⟨y, hy0, hby⟩ : ∃ y : Space, y ≠ 0 ∧ ⟪b, y⟫_ℝ = 0 := by
    by_cases h : b 0 = 0 ∧ b 1 = 0
    · refine ⟨!₂[0, -b 2, b 1], fun h0 => ?_, ?_⟩
      · have h2 := congrArg (fun z : Space => z 1) h0
        have hb2 : b 2 ≠ 0 := by
          intro h2'
          rw [inner3, h.1, h.2, h2'] at hbb; norm_num at hbb
        simp at h2; exact hb2 h2
      · rw [inner3]; simp; ring
    · refine ⟨!₂[-b 1, b 0, 0], fun h0 => h ?_, ?_⟩
      · have h0' := congrArg (fun z : Space => z 0) h0
        have h1' := congrArg (fun z : Space => z 1) h0
        simp at h0' h1'
        exact ⟨h1', h0'⟩
      · rw [inner3]; simp; ring
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  set w : Space := ‖y‖⁻¹ • y
  have hww : ⟪w, w⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn]; norm_num
  have hbw : ⟪b, w⟫_ℝ = 0 := by rw [inner_smul_right, hby, mul_zero]
  exact ⟨frameOf b w hbb hww hbw, rfl⟩

namespace Frame

variable (F : Frame)

theorem norm_comb (a b c : ℝ) : ‖a • F.u + b • F.v + c • F.w‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, F.uu, F.vv,
    F.ww, F.uv, F.uw, F.vw, real_inner_comm F.u F.v, real_inner_comm F.u F.w,
    real_inner_comm F.v F.w, RCLike.conj_to_real]
  ring

theorem inner_comb_u (a b c : ℝ) : ⟪a • F.u + b • F.v + c • F.w, F.u⟫_ℝ = a := by
  simp only [inner_add_left, inner_smul_left, F.uu, real_inner_comm F.u F.v,
    real_inner_comm F.u F.w, F.uv, F.uw, RCLike.conj_to_real]
  ring

theorem inner_comb_v (a b c : ℝ) : ⟪a • F.u + b • F.v + c • F.w, F.v⟫_ℝ = b := by
  simp only [inner_add_left, inner_smul_left, F.vv, F.uv, real_inner_comm F.v F.w, F.vw,
    RCLike.conj_to_real]
  ring

theorem inner_comb_w (a b c : ℝ) : ⟪a • F.u + b • F.v + c • F.w, F.w⟫_ℝ = c := by
  simp only [inner_add_left, inner_smul_left, F.ww, F.uw, F.vw, RCLike.conj_to_real]
  ring

/-- `det[Σ aᵢ eᵢ, Σ bᵢ eᵢ, Σ cᵢ eᵢ] = det(a, b, c)` in a positive orthonormal frame. -/
theorem triple_comb (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) :
    tripleProduct (a₁ • F.u + a₂ • F.v + a₃ • F.w) (b₁ • F.u + b₂ • F.v + b₃ • F.w)
      (c₁ • F.u + c₂ • F.v + c₃ • F.w) =
    a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) + a₃ * (b₁ * c₂ - b₂ * c₁) := by
  have h := F.det
  unfold tripleProduct at *
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) +
    a₃ * (b₁ * c₂ - b₂ * c₁)) * h

end Frame

end Paper3.SqrtUpper.P1
