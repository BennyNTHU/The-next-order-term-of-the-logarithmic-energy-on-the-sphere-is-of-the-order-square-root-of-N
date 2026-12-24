import Mathlib

/-!
# Node W: the inverse of a `C²` map near the identity

If `Φ` is `C²` on an open convex set `U` and `‖DΦ − I‖ ≤ 1/2` on `U`, then `Φ` is injective
on `U`, `Φ(U)` is open, and the inverse `Ψ : Φ(U) → U` is `C²` with
`‖DΨ‖ ≤ 2`, `‖DΨ − I‖ ≤ 2‖DΦ(Ψ) − I‖`, `‖D²Ψ‖ ≤ 8‖D²Φ(Ψ)‖`.

Proof: `Φ − id` is `1/2`-Lipschitz on `U` (mean value theorem), so `Φ` approximates the
identity on `U` and `ApproximatesLinearOn.toOpenPartialHomeomorph` gives the inverse; it is
`C²` by `OpenPartialHomeomorph.contDiffAt_symm`. Near `z`, `DΨ = Ring.inverse ∘ DΦ ∘ Ψ`, which
is differentiated by `hasFDerivAt_ringInverse`.
-/

noncomputable section

open Filter Topology NNReal

namespace Paper3.SqrtUpper.W

/-- Neumann-type bounds: if `A ∘ B = I` and `‖A − I‖ ≤ 1/2`, then `‖B‖ ≤ 2` and
`‖B − I‖ ≤ 2‖A − I‖`. -/
theorem norm_right_inverse_le {A B : ℂ →L[ℝ] ℂ} (hAB : A.comp B = ContinuousLinearMap.id ℝ ℂ)
    (hA : ‖A - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ‖B‖ ≤ 2 ∧ ‖B - ContinuousLinearMap.id ℝ ℂ‖ ≤ 2 * ‖A - ContinuousLinearMap.id ℝ ℂ‖ := by
  set I := ContinuousLinearMap.id ℝ ℂ
  have hBI : B - I = (I - A).comp B := by
    rw [ContinuousLinearMap.sub_comp, hAB, ContinuousLinearMap.id_comp]
  have hIA : ‖I - A‖ = ‖A - I‖ := norm_sub_rev _ _
  have h1 : ‖B - I‖ ≤ ‖A - I‖ * ‖B‖ := by
    rw [hBI, ← hIA]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB2 : ‖B‖ ≤ 2 := by
    have : ‖B‖ ≤ ‖B - I‖ + ‖I‖ := norm_le_norm_sub_add B I
    have h3 : ‖A - I‖ * ‖B‖ ≤ 1 / 2 * ‖B‖ :=
      mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    linarith
  refine ⟨hB2, ?_⟩
  calc ‖B - I‖ ≤ ‖A - I‖ * ‖B‖ := h1
    _ ≤ ‖A - I‖ * 2 := mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)
    _ = 2 * ‖A - I‖ := mul_comm _ _

theorem exists_inverse_near_id {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) {Φ : ℂ → ℂ}
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hD : ∀ u ∈ U, ‖fderiv ℝ Φ u - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ Ψ : ℂ → ℂ, IsOpen (Φ '' U) ∧ Set.InjOn Φ U ∧
      (∀ u ∈ U, Ψ (Φ u) = u) ∧ (∀ z ∈ Φ '' U, Ψ z ∈ U ∧ Φ (Ψ z) = z) ∧
      ContDiffOn ℝ 2 Ψ (Φ '' U) ∧
      (∀ z ∈ Φ '' U, (fderiv ℝ Φ (Ψ z)).comp (fderiv ℝ Ψ z) = ContinuousLinearMap.id ℝ ℂ ∧
        (fderiv ℝ Ψ z).comp (fderiv ℝ Φ (Ψ z)) = ContinuousLinearMap.id ℝ ℂ) ∧
      (∀ z ∈ Φ '' U, ‖fderiv ℝ Ψ z‖ ≤ 2 ∧
        ‖fderiv ℝ Ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤
          2 * ‖fderiv ℝ Φ (Ψ z) - ContinuousLinearMap.id ℝ ℂ‖ ∧
        ‖fderiv ℝ (fderiv ℝ Ψ) z‖ ≤ 8 * ‖fderiv ℝ (fderiv ℝ Φ) (Ψ z)‖) := by
  set I := ContinuousLinearMap.id ℝ ℂ
  have hcd : ∀ u ∈ U, ContDiffAt ℝ 2 Φ u := fun u hu => hΦ.contDiffAt (hU.mem_nhds hu)
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ Φ u := fun u hu =>
    (hcd u hu).differentiableAt (by norm_num)
  have hdiff2 : ∀ u ∈ U, HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) u) u := fun u hu =>
    (((hcd u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  -- `Φ` approximates the identity on `U`
  set R : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.refl ℝ ℂ
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (Φ - ⇑(R : ℂ →L[ℝ] ℂ)) U := by
    have hd : ∀ u ∈ U, HasFDerivAt (Φ - ⇑(R : ℂ →L[ℝ] ℂ)) (fderiv ℝ Φ u - I) u := fun u hu =>
      (hdiff u hu).hasFDerivAt.sub (R : ℂ →L[ℝ] ℂ).hasFDerivAt
    refine hUc.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun u hu => (hd u hu).differentiableAt)
      (fun u hu => ?_)
    rw [(hd u hu).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    simpa using hD u hu
  have happrox : ApproximatesLinearOn Φ (R : ℂ →L[ℝ] ℂ) U (1 / 2) :=
    hlip.approximatesLinearOn
  have hc : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) < ‖((R.symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    have : ((R.symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = I := rfl
    rw [this, ← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnnorm, ContinuousLinearMap.norm_id]
    norm_num
  set e := happrox.toOpenPartialHomeomorph Φ U hc hU
  have he_src : e.source = U := rfl
  have he_tgt : e.target = Φ '' U := rfl
  -- basic properties of the inverse
  have hmaps : ∀ z ∈ Φ '' U, e.symm z ∈ U ∧ Φ (e.symm z) = z := fun z hz => by
    rw [← he_tgt] at hz
    exact ⟨he_src ▸ e.map_target hz, e.right_inv hz⟩
  have hleft : ∀ u ∈ U, e.symm (Φ u) = u := fun u hu => e.left_inv (he_src ▸ hu)
  have hopen : IsOpen (Φ '' U) := he_tgt ▸ e.open_target
  -- the derivative of `Φ` is invertible
  have hunit : ∀ u ∈ U, IsUnit (fderiv ℝ Φ u) := fun u hu => by
    have h1 : ‖(1 : ℂ →L[ℝ] ℂ) - fderiv ℝ Φ u‖ < 1 := by
      have : (1 : ℂ →L[ℝ] ℂ) = I := rfl
      rw [this, norm_sub_rev]; linarith [hD u hu]
    simpa using isUnit_one_sub_of_norm_lt_one h1
  have hcdΨ : ∀ z ∈ Φ '' U, ContDiffAt ℝ 2 e.symm z := fun z hz => by
    obtain ⟨u, hu⟩ := hunit _ (hmaps z hz).1
    have hder : HasFDerivAt e
        ((ContinuousLinearEquiv.unitsEquiv ℝ ℂ u : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (e.symm z) := by
      have : ((ContinuousLinearEquiv.unitsEquiv ℝ ℂ u : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) =
          fderiv ℝ Φ (e.symm z) := by
        rw [← hu]; ext x; rfl
      rw [this]
      exact (hdiff _ (hmaps z hz).1).hasFDerivAt
    exact e.contDiffAt_symm (he_tgt ▸ hz) hder (hcd _ (hmaps z hz).1)
  have hdΨ : ∀ z ∈ Φ '' U, DifferentiableAt ℝ e.symm z := fun z hz =>
    (hcdΨ z hz).differentiableAt (by norm_num)
  -- the two chain-rule identities
  have hinv : ∀ z ∈ Φ '' U,
      (fderiv ℝ Φ (e.symm z)).comp (fderiv ℝ e.symm z) = I ∧
        (fderiv ℝ e.symm z).comp (fderiv ℝ Φ (e.symm z)) = I := fun z hz => by
    obtain ⟨hzU, hz'⟩ := hmaps z hz
    constructor
    · have hev : (Φ ∘ e.symm) =ᶠ[𝓝 z] id := by
        filter_upwards [hopen.mem_nhds hz] with y hy
        exact (hmaps y hy).2
      rw [← fderiv_comp z (hdiff _ hzU) (hdΨ z hz), hev.fderiv_eq, fderiv_id]
    · have hev : (e.symm ∘ Φ) =ᶠ[𝓝 (e.symm z)] id := by
        filter_upwards [hU.mem_nhds hzU] with y hy
        exact hleft y hy
      have hd' : DifferentiableAt ℝ e.symm (Φ (e.symm z)) := by rw [hz']; exact hdΨ z hz
      have := fderiv_comp (e.symm z) hd' (hdiff _ hzU)
      rw [hev.fderiv_eq, fderiv_id, hz'] at this
      exact this.symm
  -- the unit `DΦ(Ψ y)` with inverse `DΨ(y)`
  let unitAt : ∀ y ∈ Φ '' U, (ℂ →L[ℝ] ℂ)ˣ := fun y hy =>
    ⟨fderiv ℝ Φ (e.symm y), fderiv ℝ e.symm y, (hinv y hy).1, (hinv y hy).2⟩
  have hring : ∀ y (hy : y ∈ Φ '' U),
      Ring.inverse (fderiv ℝ Φ (e.symm y)) = fderiv ℝ e.symm y := fun y hy => by
    have := Ring.inverse_unit (unitAt y hy)
    exact this
  refine ⟨e.symm, hopen, he_src ▸ e.injOn, hleft, hmaps,
    fun z hz => (hcdΨ z hz).contDiffWithinAt, hinv, fun z hz => ?_⟩
  obtain ⟨hzU, -⟩ := hmaps z hz
  obtain ⟨hB2, hBI⟩ := norm_right_inverse_le (hinv z hz).1 (hD _ hzU)
  refine ⟨hB2, hBI, ?_⟩
  -- second derivative
  have hev : fderiv ℝ e.symm =ᶠ[𝓝 z] fun y => Ring.inverse (fderiv ℝ Φ (e.symm y)) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact (hring y hy).symm
  set B := fderiv ℝ e.symm z
  set D2 := fderiv ℝ (fderiv ℝ Φ) (e.symm z)
  have hcomp : HasFDerivAt (fun y => fderiv ℝ Φ (e.symm y)) (D2.comp B) z :=
    (hdiff2 _ hzU).comp z (hdΨ z hz).hasFDerivAt
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) (unitAt z hz)
  have hRB : ((unitAt z hz)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) = (B : ℂ →L[ℝ] ℂ) := rfl
  rw [hRB] at hR
  have hfull := hR.comp z hcomp
  rw [hev.fderiv_eq]
  change ‖fderiv ℝ (Ring.inverse ∘ fun y => fderiv ℝ Φ (e.symm y)) z‖ ≤ _
  rw [hfull.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, norm_neg]
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  calc ‖B * D2 (B v) * B‖ ≤ ‖B‖ * (‖D2‖ * (‖B‖ * ‖v‖)) * ‖B‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = ‖B‖ ^ 3 * ‖D2‖ * ‖v‖ := by ring
    _ ≤ 2 ^ 3 * ‖D2‖ * ‖v‖ := by gcongr
    _ = 8 * ‖D2‖ * ‖v‖ := by norm_num

end Paper3.SqrtUpper.W
