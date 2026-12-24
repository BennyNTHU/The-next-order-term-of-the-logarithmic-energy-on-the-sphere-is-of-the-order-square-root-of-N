/-
Node C, the cell: conditions (a)+(b) (`cell_weak`), (c) (`cell_pole`) and the local square
integrability (`cell_sq_integrable`) of the cell field `E = pushField c (cellF c)`.
-/
import SqrtUpper.C.CellBasic

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace ComplexConjugate
open Paper3.SqrtUpper.H SphericalLogEnergy.Sector SphericalLogEnergy.Sector.Stationarity

variable {A : ℝ}

theorem continuous_gradient {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have : gradient φ = fun y => (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ φ y) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hφ.continuous_fderiv (by norm_num))

theorem affine_hasFDerivAt (A : ℝ) (p u : ℂ) :
    HasFDerivAt (fun u : ℂ => p + (√A : ℂ) * u) ((√A : ℝ) • ContinuousLinearMap.id ℝ ℂ) u := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (√A)).const_add p
  have e : (fun u : ℂ => p + (√A : ℂ) * u) = fun u => p + (√A : ℝ) • id u := by
    funext u; rw [Complex.real_smul]; rfl
  rw [e]; exact h

theorem sqrt_inv_eq (hA : 0 < A) : (√A)⁻¹ = A⁻¹ * √A := by
  have h := mul_self_sqrt hA.le
  have hs := (Real.sqrt_pos.mpr hA).ne'
  field_simp
  linarith

theorem inv_mul_sqrt (hA : 0 < A) (Q : ℝ) : (A * Q)⁻¹ * √A = (√A)⁻¹ * Q⁻¹ := by
  rw [mul_inv, sqrt_inv_eq hA]; ring

/-- **(a)+(b): the weak Neumann identity of the cell.** -/
theorem cell_weak (hA : 0 < A) (c : CellChart A) (hadm : Adm (alphaOf c) (betaOf c))
    (φ : Space → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫ y in c.image, ⟪pushField c (cellF c) y, gradient φ (y : Space)⟫_ℝ ∂σ =
      2 * π * φ (toPoint c c.p) - 2 * π / A * ∫ y in c.image, φ y ∂σ := by
  have hH := (hexAt_isClosed A c.p).measurableSet
  have hsA := Real.sqrt_pos.mpr hA
  have hmE := measurable_pushField hA c (measurable_cellF c)
  have hm1 : Measurable fun y : Point => ⟪pushField c (cellF c) y, gradient φ (y : Space)⟫_ℝ :=
    hmE.inner ((continuous_gradient hφ).measurable.comp measurable_subtype_coe)
  have hm2 : Measurable fun y : Point => φ (y : Space) :=
    hφ.continuous.measurable.comp measurable_subtype_coe
  rw [integral_image hA c _ hm1.aestronglyMeasurable, integral_image hA c _ hm2.aestronglyMeasurable]
  have hcomp : ∀ z ∈ c.U, fderiv ℝ (φ ∘ c.Ψ) z = (fderiv ℝ φ (c.Ψ z)).comp (fderiv ℝ c.Ψ z) :=
    fun z hz => fderiv_comp z (hφ.differentiable (by norm_num) _) (differentiableAt_Ψ c hz)
  have e1 : ∫ z in hexAt A c.p, ⟪pushField c (cellF c) (toPoint c z), gradient φ (toPoint c z : Space)⟫_ℝ =
      ∫ z in hexAt A c.p, fderiv ℝ (φ ∘ c.Ψ) z (cellF c z) := setIntegral_congr_fun hH (fun z hz => by
    beta_reduce
    rw [pushField_apply c _ hz, coe_toPoint c (c.hex_subset hz), real_inner_comm, gradient,
      InnerProductSpace.toDual_symm_apply, hcomp z (c.hex_subset hz), ContinuousLinearMap.comp_apply])
  have e2 : ∫ z in hexAt A c.p, φ (toPoint c z : Space) = ∫ z in hexAt A c.p, φ (c.Ψ z) :=
    setIntegral_congr_fun hH (fun z hz => by rw [coe_toPoint c (c.hex_subset hz)])
  rw [e1, e2]
  rw [integral_hexAt hA, integral_hexAt hA]
  set ψ : ℂ → ℝ := fun u => φ (c.Ψ (c.p + (√A : ℂ) * u)) with hψdef
  set U' := (fun u : ℂ => c.p + (√A : ℂ) * u) ⁻¹' c.U
  have hU' : IsOpen U' := c.isOpen_U.preimage (by fun_prop)
  have hsub' : referenceHexagon ⊆ U' := fun u hu => c.hex_subset ((mem_hexAt_affine hA c.p u).mpr hu)
  have hψd : ∀ u ∈ U', HasFDerivAt ψ ((fderiv ℝ (φ ∘ c.Ψ) (c.p + (√A : ℂ) * u)).comp
      ((√A : ℝ) • ContinuousLinearMap.id ℝ ℂ)) u := fun u hu => by
    have h1 : HasFDerivAt (φ ∘ c.Ψ) (fderiv ℝ (φ ∘ c.Ψ) (c.p + (√A : ℂ) * u)) (c.p + (√A : ℂ) * u) :=
      ((hφ.differentiable (by norm_num) _).comp _ (differentiableAt_Ψ c hu)).hasFDerivAt
    exact h1.comp u (affine_hasFDerivAt A c.p u)
  have hψ : ContDiffOn ℝ 1 ψ U' := by
    have h1 : ContDiffOn ℝ 1 (φ ∘ c.Ψ) c.U := hφ.comp_contDiffOn (c.contDiffOn.of_le (by norm_num))
    have h2 : ContDiff ℝ 1 (fun u : ℂ => c.p + (√A : ℂ) * u) := by fun_prop
    exact h1.comp h2.contDiffOn (fun u hu => hu)
  have hw := field_weak hU' hsub' hψ hadm
  have hint : ∀ u ∈ referenceHexagon, fderiv ℝ (φ ∘ c.Ψ) (c.p + (√A : ℂ) * u)
      (cellF c (c.p + (√A : ℂ) * u)) = A⁻¹ * fderiv ℝ ψ u (field (alphaOf c) (betaOf c) u) := by
    intro u hu
    rw [cellF_affine hA c u, (hψd u (hsub' hu)).fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    generalize fderiv ℝ (φ ∘ c.Ψ) (c.p + (√A : ℂ) * u) (field (alphaOf c) (betaOf c) u) = X
    rw [sqrt_inv_eq hA]; ring
  rw [setIntegral_congr_fun referenceHexagon_closed.measurableSet hint, integral_const_mul, hw]
  have h0 : ψ 0 = φ (toPoint c c.p) := by
    simp only [hψdef, mul_zero, add_zero]; rw [coe_toPoint c (c.hex_subset (center_mem_hexAt c.p))]
  rw [h0]
  field_simp

/-- **(c): `E − poleGradient x` is bounded near `x`.** -/
theorem cell_pole (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40)
    (hadm : Adm (alphaOf c) (betaOf c)) :
    ∃ r > 0, ∃ M : ℝ, ∀ y : Point, y ∈ c.image → y ≠ toPoint c c.p → dist y (toPoint c c.p) < r →
      ‖pushField c (cellF c) y - poleGradient (toPoint c c.p) y‖ ≤ M := by
  have hrs : rIn < spacing := rIn_lt_rOut.trans (rOut_lt_inradius.trans inradius_lt_spacing)
  obtain ⟨Kh, hKh⟩ := (isCompact_closedBall (0 : ℂ) rIn).exists_bound_of_continuousOn
    (f := deriv harmonicField) (fun z hz => (H.continuousAt_deriv_harmonicField
      (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hrs)).continuousWithinAt)
  have hsA := Real.sqrt_pos.mpr hA
  have hF : ∀ z, z ≠ c.p → ‖z - c.p‖ < √A * rIn →
      ‖cellF c z + ((‖fderiv ℝ c.Ψ c.p (z - c.p)‖ ^ 2)⁻¹ : ℝ) • (z - c.p)‖ ≤
        (√A)⁻¹ * (π * rIn + Kh) := by
    intro z hzp hzδ
    set u := (z - c.p) / (√A : ℂ) with hu
    have hzu : z - c.p = (√A : ℝ) • u := by
      rw [Complex.real_smul, hu]; field_simp [sqrtA_ne hA]
    have hu0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzp) (sqrtA_ne hA)
    have hur : ‖u‖ < rIn := by
      rw [hu, norm_div_sqrt, div_lt_iff₀ hsA]; linarith
    have hQ : 0 < Qf (alphaOf c) (betaOf c) u :=
      lt_of_lt_of_le (by have := norm_pos_iff.mpr hu0; positivity) (Qf_ge hadm u)
    have hcF : cellF c z = ((√A)⁻¹ : ℝ) • field (alphaOf c) (betaOf c) u := rfl
    rw [normSq_L, hzu, Qf_smul, sq_sqrt hA.le, hcF]
    have key : ((√A)⁻¹ : ℝ) • field (alphaOf c) (betaOf c) u +
        ((A * Qf (alphaOf c) (betaOf c) u)⁻¹ : ℝ) • ((√A : ℝ) • u) =
        ((√A)⁻¹ : ℝ) • (field (alphaOf c) (betaOf c) u + ((Qf (alphaOf c) (betaOf c) u)⁻¹ : ℝ) • u) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      exact inv_mul_sqrt hA _
    rw [key, field_pole hadm hu0 hur, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsA.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsA.le)
    calc ‖(π : ℂ) * u + conj (deriv harmonicField u)‖ ≤ π * ‖u‖ + Kh := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
          · rw [Complex.norm_conj]; exact hKh u (mem_closedBall_zero_iff.mpr hur.le)
      _ ≤ π * rIn + Kh := by gcongr
  obtain ⟨r, hr, M', hM'⟩ := pole_bound_of_expansion hA c (by linarith) (F := cellF c)
    (mul_pos hsA rIn_pos) hF
  refine ⟨r, hr, M', fun y hy hyx hd => ?_⟩
  rw [image_eq] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hzp : z ≠ c.p := fun h => hyx (by rw [h])
  rw [pushField_apply c _ hz]
  exact hM' z hz hzp hd

theorem measurable_DF (c : CellChart A) : Measurable fun z => fderiv ℝ c.Ψ z (cellF c z) :=
  isBoundedBilinearMap_apply.continuous.measurable.comp ((measurable_fderiv ℝ c.Ψ).prodMk (measurable_cellF c))

/-- Bound of the cell field away from the pole. -/
theorem DF_bound (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40) (hadm : Adm (alphaOf c) (betaOf c))
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z ∈ hexAt A c.p)
    (hd : η ≤ dist (toPoint c z) (toPoint c c.p)) :
    ‖cellF c z‖ ≤ 2 * Cf / η ∧ ‖fderiv ℝ c.Ψ z (cellF c z)‖ ≤ 4 * Cf / η := by
  have hfar := far_of_dist hA c (by linarith) hz hd
  have hw : 0 < ‖z - c.p‖ := lt_of_lt_of_le (by linarith) hfar
  have hzp : z ≠ c.p := fun h => by rw [h, sub_self, norm_zero] at hw; exact lt_irrefl _ hw
  have h1 : ‖cellF c z‖ ≤ 2 * Cf / η := by
    refine (cellF_bound hA c hadm hfb hz hzp).trans ?_
    rw [div_le_div_iff₀ hw hη]; nlinarith
  refine ⟨h1, (norm_fderiv_apply_le c (by linarith) hz _).trans ?_⟩
  calc 2 * ‖cellF c z‖ ≤ 2 * (2 * Cf / η) := by linarith
    _ = 4 * Cf / η := by ring

/-- **Local square integrability.** -/
theorem cell_sq_integrable (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40)
    (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖) :
    ∀ η > 0, IntegrableOn (fun y => ‖pushField c (cellF c) y‖ ^ 2)
      (c.image \ ball (toPoint c c.p) η) σ := by
  intro η hη
  have hmE := measurable_pushField hA c (measurable_cellF c)
  rw [sdiff_eq, integrableOn_image_inter_iff hA c measurableSet_ball.compl
    (hmE.norm.pow_const 2).aestronglyMeasurable]
  have hS := measurableSet_preimage c (measurableSet_ball (x := toPoint c c.p) (ε := η)).compl
  refine IntegrableOn.congr_fun (f := fun z => ‖fderiv ℝ c.Ψ z (cellF c z)‖ ^ 2) ?_
    (fun z hz => by simp only [pushField_apply c _ hz.1]) hS
  have hfin : volume (hexAt A c.p ∩ toPoint c ⁻¹' (ball (toPoint c c.p) η)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hexAt_compact hA c.p).measure_lt_top.ne (measure_mono inter_subset_left)
  have hmeas : AEStronglyMeasurable (fun z => ‖fderiv ℝ c.Ψ z (cellF c z)‖ ^ 2) volume :=
    ((measurable_DF c).norm.pow_const 2).aestronglyMeasurable
  refine Measure.integrableOn_of_bounded (M := (4 * Cf / η) ^ 2) hfin hmeas ?_
  refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun z hz => ?_)
  have hd : η ≤ dist (toPoint c z) (toPoint c c.p) := by
    have h2 : toPoint c z ∉ ball (toPoint c c.p) η := hz.2
    rw [mem_ball, not_lt] at h2; exact h2
  have hb := (DF_bound hA c hs hadm hCf hfb hη hz.1 hd).2
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end Paper3.SqrtUpper.C
