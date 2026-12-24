import SqrtLimit.U.TransferField

/-!
# Node U, (T), part 4: weak identity, poles, interior points

For `D = T '' S`: the area (`area_T`), the weak Neumann identity (`weak_T`: `φ ∘ T` is cut off outside `B(0, R₀)` and
inserted into `Block.weak_div`), interior points (`nhd_T`) and the poles (`pole_T`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Transfer

open SphericalLogEnergy SphericalLogEnergy.Triangular
open Paper3.SqrtUpper
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.C (toPoint pushField cellF)
open Paper3.SqrtLimit.U.Flat

namespace Su

variable {b : Block} {A l M R₀ : ℝ} (S : Su b A l M R₀) (F : Frame) (t : ℝ)
include S

theorem area_T : σ.real (T F t A '' b.S) = b.pts.card * A := by
  have h := S.integral_T F t b.measurableSet_S subset_rfl (fun _ => 1)
  rw [setIntegral_const, setIntegral_const, volume_S] at h
  simpa [mul_comm] using h

/-- A `C¹` function on the plane that agrees with `φ ∘ T` on `B(0, R₀)`. -/
theorem exists_ext {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ ∧ ∀ z, ‖z‖ < R₀ → ψ z = φ (Psi F t ((√A : ℂ) * z)) := by
  have hR0 : 0 < R₀ := by linarith [S.one_le]
  let χ : ContDiffBump (0 : ℂ) := ⟨R₀, 2 * R₀, hR0, by linarith⟩
  refine ⟨fun z => χ z * φ (Psi F t ((√A : ℂ) * z)), ?_, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 3 * R₀
    · have h1 : |((√A : ℂ) * z).re| < 1 := by
        refine (Complex.abs_re_le_norm _).trans_lt ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.sq_pos.le]
        nlinarith [S.sm, S.sq_pos]
      have h2 : ContDiffAt ℝ 1 (fun z : ℂ => Psi F t ((√A : ℂ) * z)) z :=
        ((contDiffAt_Psi F t h1).of_le (by norm_num)).comp z (contDiffAt_const.mul contDiffAt_id)
      exact χ.contDiffAt.mul (hφ.contDiffAt.comp z h2)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have ho : IsOpen {w : ℂ | 2 * R₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds (show 2 * R₀ < ‖z‖ by linarith)] with w hw
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hw), zero_mul]
  · simp only
    rw [χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz.le), one_mul]

/-- **The weak Neumann identity on the sphere.** -/
theorem weak_T (φ : Space → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫ y in T F t A '' b.S, ⟪Es b F t A l y, gradient φ (y : Space)⟫_ℝ ∂σ =
      2 * π * ∑ p ∈ b.pts, φ (T F t A p) - 2 * π / A * ∫ y in T F t A '' b.S, φ y ∂σ := by
  obtain ⟨ψ, hψ, hψe⟩ := S.exists_ext F t hφ
  have hA := S.hA
  have hSm := b.measurableSet_S
  have hval : ∀ z ∈ b.S, φ (T F t A z) = ψ z := fun z hz => by rw [S.coe_T F t hz, hψe z (S.hR z hz)]
  have hder : ∀ z ∈ b.S, ∀ v, fderiv ℝ ψ z v = fderiv ℝ φ (T F t A z) (D F t A z ((√A : ℝ) • v)) := by
    intro z hz v
    have h1 : ψ =ᶠ[𝓝 z] fun z => φ (Psi F t ((√A : ℂ) * z)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (S.hR z hz)] with w hw using hψe w hw
    have h2 : HasFDerivAt (Psi F t) (D F t A z) ((√A : ℂ) * z) :=
      ((contDiffAt_Psi F t (S.re_lt hz)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 := (hφ.differentiable one_ne_zero (Psi F t ((√A : ℂ) * z))).hasFDerivAt.comp z
      (h2.comp z ((ContinuousLinearMap.mul ℝ ℂ (√A : ℂ)).hasFDerivAt (x := z)))
    rw [h1.fderiv_eq, S.coe_T F t hz]
    have h4 := h3.fderiv
    change fderiv ℝ (fun z => φ (Psi F t ((√A : ℂ) * z))) z = _ at h4
    rw [h4, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      Complex.real_smul]
  rw [S.integral_T F t hSm subset_rfl, S.integral_T F t hSm subset_rfl]
  have e1 : ∫ z in b.S, ⟪Es b F t A l (T F t A z), gradient φ (T F t A z : Space)⟫_ℝ =
      ∫ z in b.S, A⁻¹ * fderiv ℝ ψ z (V₀ b F t A l z) := by
    refine setIntegral_congr_fun hSm fun z hz => ?_
    rw [S.Es_T F t hz, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hder z hz, map_smul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, C.sqrt_inv_eq hA, mul_assoc]
  rw [e1, integral_const_mul, setIntegral_congr_fun hSm (fun z hz => hval z hz)]
  -- the planar identity
  have hE : IntegrableOn (fun z => fderiv ℝ ψ z (b.E z)) b.S := by
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      (hψ.continuous_fderiv one_ne_zero).continuousOn
    refine (S.P.E_integrable.norm.const_mul K).mono' ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((measurable_fderiv ℝ ψ).aestronglyMeasurable.prodMk (PoleData.aesm_E subset_rfl))
    · filter_upwards [ae_restrict_mem hSm] with z hz
      exact ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hK z (mem_closedBall_zero_iff.mpr (S.hR z hz).le)) (norm_nonneg _))
  have hCr : ∀ p ∈ b.pts, IntegrableOn (fun z => fderiv ℝ ψ z (Cr l p (al F t A p) (be F t A p) z)) b.S ∧
      ∫ z in b.S, fderiv ℝ ψ z (Cr l p (al F t A p) (be F t A p) z) = 0 := by
    intro p hp
    have hadm := (S.small_adm F t hp).1
    have hz : ∀ z ∈ b.S \ Hx l p, fderiv ℝ ψ z (Cr l p (al F t A p) (be F t A p) z) = 0 := fun z hz => by
      rw [Cr_zero hz.2, map_zero]
    have hi := Cr_integrable (p := p) S.P.pos hadm hψ
    refine ⟨hi.of_forall_sdiff_eq_zero hSm hz, ?_⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm (S.P.sub p hp) hz]
    exact Cr_weak S.P.pos hadm hψ
  have e2 : ∫ z in b.S, fderiv ℝ ψ z (V₀ b F t A l z) = ∫ z in b.S, fderiv ℝ ψ z (b.E z) := by
    simp only [V₀, map_add, map_sum]
    rw [integral_add hE (integrable_finsetSum _ fun p hp => (hCr p hp).1),
      integral_finsetSum _ (fun p hp => (hCr p hp).1), Finset.sum_eq_zero fun p hp => (hCr p hp).2, add_zero]
  have e3 : ∫ z in b.S, fderiv ℝ ψ z (b.E z) = ∫ z in b.S, ⟪b.E z, gradient ψ z⟫_ℝ := by
    refine setIntegral_congr_fun hSm fun z _ => ?_
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [e2, e3, b.weak_div ψ hψ]
  have e4 : ∑ p ∈ b.pts, φ (T F t A p) = ∑ p ∈ b.pts, ψ p := Finset.sum_congr rfl fun p hp => by
    obtain ⟨r, hr, h⟩ := b.pts_interior p hp
    exact hval p (h (mem_ball_self hr))
  rw [e4]
  field_simp

omit S in
theorem pts_mem {p : ℂ} (hp : p ∈ b.pts) : p ∈ b.S := by
  obtain ⟨r, hr, h⟩ := b.pts_interior p hp
  exact h (mem_ball_self hr)

/-- The images of the small hexagons are neighbourhoods of the poles. -/
theorem nhd_T : ∃ r > 0, ∀ p ∈ b.pts, ball (T F t A p) r ⊆ T F t A '' Hx l p := by
  obtain ⟨r, hr, -, h⟩ := uniform b.pts (Q := fun p r _ => ball (T F t A p) r ⊆ T F t A '' Hx l p)
    (fun p r r' _ _ h h1 _ => (ball_subset_ball h1).trans h)
    (fun p hp => by
      obtain ⟨r, hr, h⟩ := C.mem_interior (pow_pos (mul_pos S.P.pos S.sq_pos) 2) (S.small F t hp)
      refine ⟨r, hr, 0, fun y hy => ?_⟩
      rw [← S.small_image F t hp]
      exact h y hy)
  exact ⟨r, hr, h⟩

/-- **The poles.** -/
theorem pole_T : ∃ r > 0, ∃ K : ℝ, ∀ p ∈ b.pts, ∀ y : Point, y ∈ T F t A '' b.S → y ≠ T F t A p →
    dist y (T F t A p) < r → ‖Es b F t A l y - poleGradient (T F t A p) y‖ ≤ K := by
  obtain ⟨r₀, hr₀, h0⟩ := S.nhd_T F t
  refine uniform b.pts (Q := fun p r K => ∀ y : Point, y ∈ T F t A '' b.S → y ≠ T F t A p →
    dist y (T F t A p) < r → ‖Es b F t A l y - poleGradient (T F t A p) y‖ ≤ K)
    (fun p r r' K K' h h1 h2 y hy hne hd => (h y hy hne (hd.trans_le h1)).trans h2) fun p hp => ?_
  have hadm := (S.small_adm F t hp).1
  obtain ⟨r₁, hr₁, K, h1⟩ := C.cell_pole (pow_pos (mul_pos S.P.pos S.sq_pos) 2) (S.small F t hp)
    (by rw [S.small_s F t hp]; linarith [S.s_le]) hadm
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, K + 2 * ((√A)⁻¹ * M), fun y _ hne hd => ?_⟩
  obtain ⟨z, hz, rfl⟩ := h0 p hp (mem_ball.mpr (hd.trans_le (min_le_left _ _)))
  have hzS := S.P.sub p hp hz
  have hzp : z ≠ p := fun h => hne (by rw [h])
  have h2 := h1 (T F t A z) (by rw [S.small_image F t hp]; exact mem_image_of_mem _ hz) hne
    (hd.trans_le (min_le_right _ _))
  rw [S.push_small F t hp hz] at h2
  have e : Es b F t A l (T F t A z) - poleGradient (T F t A p) (T F t A z) =
      (D F t A z (((√A)⁻¹ : ℝ) • (Ef l p z + Cr l p (al F t A p) (be F t A p) z)) -
        poleGradient (T F t A p) (T F t A z)) + D F t A z (((√A)⁻¹ : ℝ) • (b.E z - Ef l p z)) := by
    rw [S.Es_T F t hzS, S.V₀_cell F t hp hz, smul_add _ (Ef l p z + _), map_add]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h2 ((S.norm_D F t hzS _).trans ?_))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr S.sq_pos.le)]
  have := S.P.bound p hp z hz hzp
  have := inv_pos.mpr S.sq_pos
  gcongr

end Su

end Paper3.SqrtLimit.U.Transfer
