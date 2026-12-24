import SqrtUpper.A.Atlas

/-!
# Node A: inverses of near-identity maps of the plane

For a `C²` map `T : ℂ → ℂ` with `‖DT − I‖ ≤ 1/10` on a convex open set `S`: `T` is injective on
`S`, `T(S)` is open, the inverse is `C²` with derivative `(DT)⁻¹`, it is `10/9`-Lipschitz, and
`T(S)` contains the ball of radius `9r/10` about `T z` when `S ⊇ closedBall z r`
(Mathlib's `ApproximatesLinearOn.toOpenPartialHomeomorph`).
-/

noncomputable section

open Real Metric Set
open scoped NNReal

namespace Paper3.SqrtUpper.A3

/-- `T` is `C²` and `1/10`-close to the identity on the convex open set `S`. -/
structure NearId (T : ℂ → ℂ) (S : Set ℂ) : Prop where
  isOpen : IsOpen S
  convex : Convex ℝ S
  contDiff : ContDiffOn ℝ 2 T S
  near : ∀ z ∈ S, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10

/-- A linear map `1/10`-close to the identity, as an equivalence. -/
def nearEquiv (L : ℂ →L[ℝ] ℂ) (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.ofNearby 1 L (by
    rw [Units.val_one, inv_one, Units.val_one, norm_one, inv_one]
    exact lt_of_le_of_lt h (by norm_num)))

@[simp] theorem nearEquiv_coe (L : ℂ →L[ℝ] ℂ) (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10) :
    (nearEquiv L h : ℂ →L[ℝ] ℂ) = L := rfl

theorem norm_apply_ge (L : ℂ →L[ℝ] ℂ) (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10) (v : ℂ) :
    9 / 10 * ‖v‖ ≤ ‖L v‖ := by
  have h1 : ‖L v - v‖ ≤ 1 / 10 * ‖v‖ := by
    have := (L - ContinuousLinearMap.id ℝ ℂ).le_opNorm v
    simp only [sub_apply, ContinuousLinearMap.id_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have := norm_sub_norm_le v (v - L v)
  rw [show v - (v - L v) = L v by abel] at this
  rw [norm_sub_rev] at h1
  linarith [norm_sub_norm_le v (v - L v)]

theorem nearEquiv_symm_le (L : ℂ →L[ℝ] ℂ) (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10)
    (v : ℂ) : ‖(nearEquiv L h).symm v‖ ≤ 10 / 9 * ‖v‖ := by
  have := norm_apply_ge L h ((nearEquiv L h).symm v)
  have e : L ((nearEquiv L h).symm v) = v := by
    have := (nearEquiv L h).apply_symm_apply v
    exact this
  rw [e] at this
  linarith

theorem nearEquiv_symm_sub (L : ℂ →L[ℝ] ℂ) (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 10)
    (v : ℂ) : ‖(nearEquiv L h).symm v - v‖ ≤ 10 / 9 * ‖L - ContinuousLinearMap.id ℝ ℂ‖ * ‖v‖ := by
  set u := (nearEquiv L h).symm v
  have e : L u = v := by
    have := (nearEquiv L h).apply_symm_apply v
    exact this
  have h1 : u - v = -((L - ContinuousLinearMap.id ℝ ℂ) u) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, e]; abel
  rw [h1, norm_neg]
  refine ((L - ContinuousLinearMap.id ℝ ℂ).le_opNorm u).trans ?_
  have := nearEquiv_symm_le L h v
  calc ‖L - ContinuousLinearMap.id ℝ ℂ‖ * ‖u‖ ≤ ‖L - ContinuousLinearMap.id ℝ ℂ‖ * (10 / 9 * ‖v‖) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

namespace NearId

variable {T : ℂ → ℂ} {S : Set ℂ} (h : NearId T S)
include h

theorem differentiableAt {z : ℂ} (hz : z ∈ S) : DifferentiableAt ℝ T z :=
  (h.contDiff.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

theorem hasFDerivAt {z : ℂ} (hz : z ∈ S) : HasFDerivAt T (fderiv ℝ T z) z :=
  (h.differentiableAt hz).hasFDerivAt

theorem sub_le {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖T x - T y - (x - y)‖ ≤ 1 / 10 * ‖x - y‖ := by
  have hg : ∀ z ∈ S, DifferentiableAt ℝ (fun z => T z - z) z := fun z hz =>
    (h.differentiableAt hz).sub differentiableAt_id
  have hb : ∀ z ∈ S, ‖fderiv ℝ (fun z => T z - z) z‖ ≤ 1 / 10 := by
    intro z hz
    show ‖fderiv ℝ (fun y => T y - id y) z‖ ≤ _
    rw [fderiv_fun_sub (h.differentiableAt hz) differentiableAt_id, fderiv_id]
    exact h.near z hz
  have := h.convex.norm_image_sub_le_of_norm_fderiv_le hg hb hy hx
  have e : T x - x - (T y - y) = T x - T y - (x - y) := by abel
  rwa [e] at this

theorem dist_ge {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : 9 / 10 * ‖x - y‖ ≤ ‖T x - T y‖ := by
  have h1 := h.sub_le hx hy
  have h2 := norm_sub_norm_le (x - y) (-(T x - T y - (x - y)))
  rw [norm_neg, show x - y - -(T x - T y - (x - y)) = T x - T y by abel] at h2
  linarith [norm_sub_norm_le (x - y) (x - y - (T x - T y))]

theorem dist_le {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : ‖T x - T y‖ ≤ 11 / 10 * ‖x - y‖ := by
  have h1 := h.sub_le hx hy
  have e : T x - T y = (T x - T y - (x - y)) + (x - y) := by abel
  rw [e]; linarith [norm_add_le (T x - T y - (x - y)) (x - y)]

theorem approx : ApproximatesLinearOn T
    ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) S ((1 / 10 : ℝ≥0)) := by
  intro x hx y hy
  have := h.sub_le hx hy
  simpa using this

omit h in
theorem hc : Subsingleton ℂ ∨
    (1 / 10 : ℝ≥0) < ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
  right
  have : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
    ext
    simp
  rw [this, inv_one]
  exact_mod_cast (by norm_num : (1 / 10 : ℝ) < 1)

/-- The open partial homeomorphism `T : S → T(S)`. -/
def ph : OpenPartialHomeomorph ℂ ℂ := h.approx.toOpenPartialHomeomorph T S hc h.isOpen

/-- The inverse map. -/
def inv : ℂ → ℂ := h.ph.symm

theorem isOpen_image : IsOpen (T '' S) := h.ph.open_target

theorem inv_mem {ζ : ℂ} (hζ : ζ ∈ T '' S) : h.inv ζ ∈ S := h.ph.map_target hζ

theorem apply_inv {ζ : ℂ} (hζ : ζ ∈ T '' S) : T (h.inv ζ) = ζ := h.ph.right_inv hζ

theorem inv_apply {z : ℂ} (hz : z ∈ S) : h.inv (T z) = z := h.ph.left_inv hz

theorem inv_lip {ζ ζ' : ℂ} (hζ : ζ ∈ T '' S) (hζ' : ζ' ∈ T '' S) :
    ‖h.inv ζ - h.inv ζ'‖ ≤ 10 / 9 * ‖ζ - ζ'‖ := by
  have := h.dist_ge (h.inv_mem hζ) (h.inv_mem hζ')
  rw [h.apply_inv hζ, h.apply_inv hζ'] at this
  linarith

theorem ball_subset {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : closedBall z r ⊆ S) :
    closedBall (T z) (9 / 10 * r) ⊆ T '' S := by
  have := h.approx.closedBall_subset_target hc h.isOpen hr hS
  have h1 : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
    ext; simp
  rw [h1] at this
  norm_num at this
  exact this

/-- The derivative of `T` at a point of `S`, as an equivalence. -/
def dEquiv {z : ℂ} (hz : z ∈ S) : ℂ ≃L[ℝ] ℂ := nearEquiv (fderiv ℝ T z) (h.near z hz)

theorem hasFDerivAt_inv {ζ : ℂ} (hζ : ζ ∈ T '' S) :
    HasFDerivAt h.inv ((h.dEquiv (h.inv_mem hζ)).symm : ℂ →L[ℝ] ℂ) ζ :=
  h.ph.hasFDerivAt_symm hζ (h.hasFDerivAt (h.inv_mem hζ))

theorem contDiffAt_inv {ζ : ℂ} (hζ : ζ ∈ T '' S) : ContDiffAt ℝ 2 h.inv ζ :=
  h.ph.contDiffAt_symm (f₀' := h.dEquiv (h.inv_mem hζ)) hζ (h.hasFDerivAt (h.inv_mem hζ))
    (h.contDiff.contDiffAt (h.isOpen.mem_nhds (h.inv_mem hζ)))

end NearId

end Paper3.SqrtUpper.A3
