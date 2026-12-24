import Mathlib
import SqrtUpper.Statements
import SqrtUpper.W.Calculus
import SqrtUpper.W.Inverse
import SqrtUpper.W.Generated

/-!
# Node W: the generating pair of a near-identity area-preserving map

For a `C²` area-preserving map `T` near the wall rectangle `𝓡 = wallRect a L` with
`‖DT − I‖ ≤ η ≤ 1/10` and `‖D²T‖ ≤ κ` on `𝓡`, the map `Φ_T(z) = re z + i im T(z)` (the
coordinates `(x, Y)`) is invertible on the open rectangle with `C²` inverse `Ψ`, and
`p(u) = im Ψ(u) − im u`, `q(u) = re T(Ψ(u)) − re u` form a closed pair generating `T`
(`genΦ p = Ψ`, `genΨ q = T ∘ Ψ`) with `‖Dp‖ ≤ 2η`, `‖Dq‖ ≤ 4η`, `‖D²p‖ ≤ 8κ`, `‖D²q‖ ≤ 13κ`.
-/

noncomputable section

open Filter Topology

namespace Paper3.SqrtUpper.W

open Complex in
/-- The open interior of the wall rectangle. -/
def wallRectInt (a L : ℝ) : Set ℂ := {z | |z.re| < a ∧ -a < z.im ∧ z.im < L + a}

/-- `Φ_T(z) = re z + i·im T(z)` (the coordinates `(x, Y)` of the paper). -/
def vertMap (T : ℂ → ℂ) (z : ℂ) : ℂ := ⟨z.re, (T z).im⟩

theorem wallRect_eq_preimage (a L : ℝ) :
    wallRect a L = Complex.reCLM ⁻¹' Set.Icc (-a) a ∩ Complex.imCLM ⁻¹' Set.Icc (-a) (L + a) := by
  ext z; simp [wallRect, abs_le]

theorem wallRectInt_eq_preimage (a L : ℝ) :
    wallRectInt a L =
      Complex.reCLM ⁻¹' Set.Ioo (-a) a ∩ Complex.imCLM ⁻¹' Set.Ioo (-a) (L + a) := by
  ext z; simp [wallRectInt, abs_lt]

theorem convex_wallRect (a L : ℝ) : Convex ℝ (wallRect a L) := by
  rw [wallRect_eq_preimage]
  exact ((convex_Icc _ _).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).inter
    ((convex_Icc _ _).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ))

theorem convex_wallRectInt (a L : ℝ) : Convex ℝ (wallRectInt a L) := by
  rw [wallRectInt_eq_preimage]
  exact ((convex_Ioo _ _).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).inter
    ((convex_Ioo _ _).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ))

theorem isOpen_wallRectInt (a L : ℝ) : IsOpen (wallRectInt a L) := by
  rw [wallRectInt_eq_preimage]
  exact (isOpen_Ioo.preimage Complex.reCLM.continuous).inter
    (isOpen_Ioo.preimage Complex.imCLM.continuous)

theorem wallRectInt_subset_wallRect (a L : ℝ) : wallRectInt a L ⊆ wallRect a L :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

/-- Calculus of `u ↦ L(f u) − L u` for a real-linear `L : ℂ → ℝ` of norm `≤ 1`. -/
theorem clm_sub_props {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f U)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ContDiffOn ℝ 2 (fun u => L (f u) - L u) U ∧
      ∀ u ∈ U, fderiv ℝ (fun u => L (f u) - L u) u =
          L.comp (fderiv ℝ f u - ContinuousLinearMap.id ℝ ℂ) ∧
        ‖fderiv ℝ (fun u => L (f u) - L u) u‖ ≤
          ‖fderiv ℝ f u - ContinuousLinearMap.id ℝ ℂ‖ ∧
        ‖fderiv ℝ (fderiv ℝ (fun u => L (f u) - L u)) u‖ ≤ ‖fderiv ℝ (fderiv ℝ f) u‖ := by
  have hcd : ∀ u ∈ U, ContDiffAt ℝ 2 f u := fun u hu => hf.contDiffAt (hU.mem_nhds hu)
  have hder : ∀ u ∈ U, HasFDerivAt (fun u => L (f u) - L u)
      (L.comp (fderiv ℝ f u - ContinuousLinearMap.id ℝ ℂ)) u := fun u hu => by
    have := (L.hasFDerivAt.comp u
      ((hcd u hu).differentiableAt (by norm_num)).hasFDerivAt).sub L.hasFDerivAt
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    exact this
  refine ⟨(L.contDiff.comp_contDiffOn hf).sub L.contDiff.contDiffOn, fun u hu => ?_⟩
  have hD := (hder u hu).fderiv
  refine ⟨hD, ?_, ?_⟩
  · rw [hD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (one_mul _).le)
  · have hev : fderiv ℝ (fun u => L (f u) - L u) =ᶠ[𝓝 u]
        fun y => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L
          (fderiv ℝ f y - ContinuousLinearMap.id ℝ ℂ) := by
      filter_upwards [hU.mem_nhds hu] with y hy
      exact (hder y hy).fderiv
    have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u) u :=
      (((hcd u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hfull := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).hasFDerivAt.comp u
      (h2.sub_const (ContinuousLinearMap.id ℝ ℂ))
    rw [hev.fderiv_eq, show (fun y => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L
        (fderiv ℝ f y - ContinuousLinearMap.id ℝ ℂ)) =
        ⇑(ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L) ∘
          (fun y => fderiv ℝ f y - ContinuousLinearMap.id ℝ ℂ) from rfl, hfull.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.compL_apply]
    calc ‖L.comp (fderiv ℝ (fderiv ℝ f) u v)‖ ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) u v‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ f) u‖ * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ f) u‖ * ‖v‖ := one_mul _

/-- Calculus of `Φ_T`. -/
theorem vertMap_props {O : Set ℂ} (hO : IsOpen O) {T : ℂ → ℂ} (hT : ContDiffOn ℝ 2 T O) :
    ContDiffOn ℝ 2 (vertMap T) O ∧ ∀ z ∈ O,
      fderiv ℝ (vertMap T) z = ContinuousLinearMap.id ℝ ℂ +
          mulICLM.comp (Complex.imCLM.comp (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ)) ∧
      ‖fderiv ℝ (vertMap T) z - ContinuousLinearMap.id ℝ ℂ‖ ≤
        ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ∧
      ‖fderiv ℝ (fderiv ℝ (vertMap T)) z‖ ≤ ‖fderiv ℝ (fderiv ℝ T) z‖ := by
  obtain ⟨hrC, hrd⟩ := clm_sub_props hO hT Complex.imCLM Complex.imCLM_norm.le
  have h := add_clm_comp_props hO hrC mulICLM norm_mulICLM_le
  have heq : (fun u => u + mulICLM (Complex.imCLM (T u) - Complex.imCLM u)) = vertMap T := by
    funext u; apply Complex.ext <;> simp [vertMap, mulICLM_apply]
  beta_reduce at h
  rw [heq] at h
  obtain ⟨hΦC, hΦd⟩ := h
  refine ⟨hΦC, fun z hz => ?_⟩
  have hD : fderiv ℝ (vertMap T) z = ContinuousLinearMap.id ℝ ℂ +
      mulICLM.comp (Complex.imCLM.comp (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ)) := by
    rw [(hΦd z hz).1, (hrd z hz).1]
  refine ⟨hD, ?_, (hΦd z hz).2.trans (hrd z hz).2.2⟩
  rw [hD, add_sub_cancel_left]
  have h2 := ContinuousLinearMap.opNorm_comp_le Complex.imCLM
    (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ)
  rw [Complex.imCLM_norm, one_mul] at h2
  exact (norm_clm_comp_le' _ norm_mulICLM_le _).trans h2

/-- Expansion of a real-linear map of `ℂ` in the basis `1, i`. -/
theorem clm_apply_eq (A : ℂ →L[ℝ] ℂ) (x : ℂ) : A x = x.re • A 1 + x.im • A Complex.I := by
  have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by apply Complex.ext <;> simp
  calc A x = A (x.re • (1 : ℂ) + x.im • Complex.I) := congrArg A hx
    _ = _ := by rw [map_add, map_smul, map_smul]

theorem exists_pair {a L η κ : ℝ} {T : ℂ → ℂ} (ha : 0 < a) (hL : 0 ≤ L) (hη : η ≤ 1 / 10)
    (hT : ∃ O : Set ℂ, IsOpen O ∧ wallRect a L ⊆ O ∧ ContDiffOn ℝ 2 T O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ T z).toLinearMap = 1)
    (hD : ∀ z ∈ wallRect a L, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η ∧
      ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ κ) :
    ∃ (Ψ : ℂ → ℂ) (p q : ℂ → ℝ) (W : Set ℂ), IsOpen W ∧
      (∀ z ∈ wallRectInt a L, vertMap T z ∈ W ∧ Ψ (vertMap T z) = z) ∧
      (∀ u ∈ W, Ψ u ∈ wallRectInt a L ∧ vertMap T (Ψ u) = u) ∧
      (∀ u ∈ W, genΦ p u = Ψ u ∧ genΨ q u = T (Ψ u)) ∧
      ContDiffOn ℝ 2 p W ∧ ContDiffOn ℝ 2 q W ∧
      (∀ u ∈ W, fderiv ℝ p u Complex.I = fderiv ℝ q u 1) ∧
      (∀ u ∈ W, ‖fderiv ℝ p u‖ ≤ 2 * η ∧ ‖fderiv ℝ q u‖ ≤ 4 * η ∧
        ‖fderiv ℝ (fderiv ℝ p) u‖ ≤ 8 * κ ∧ ‖fderiv ℝ (fderiv ℝ q) u‖ ≤ 13 * κ) ∧
      (∀ u ∈ W, fderiv ℝ q u Complex.I * (fderiv ℝ T (Ψ u) Complex.I).im =
        (fderiv ℝ T (Ψ u) Complex.I).re) ∧
      (∀ x Y : ℝ, |x| ≤ a / 2 → (T ⟨0, -(a / 2)⟩).im ≤ Y → Y ≤ (T ⟨0, L + a / 2⟩).im →
        (⟨x, Y⟩ : ℂ) ∈ W) := by
  set Id := ContinuousLinearMap.id ℝ ℂ with hId
  obtain ⟨O, hO, hRO, hTC, hdet⟩ := hT
  set R := wallRect a L
  set U := wallRectInt a L
  have hUR : U ⊆ R := wallRectInt_subset_wallRect a L
  have hUO : U ⊆ O := hUR.trans hRO
  have h0R : (0 : ℂ) ∈ R := ⟨by simp [ha.le], by simp [ha.le], by simp; linarith⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hD 0 h0R).1
  have hκ0 : 0 ≤ κ := le_trans (by positivity) (hD 0 h0R).2
  have hTdiff : ∀ z ∈ O, DifferentiableAt ℝ T z := fun z hz =>
    (hTC.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  -- the map `Φ = vertMap T` and its inverse
  obtain ⟨hΦC, hΦd⟩ := vertMap_props hO hTC
  set Φ := vertMap T with hΦ_def
  have hDΦ : ∀ z ∈ R, ‖fderiv ℝ Φ z - Id‖ ≤ η := fun z hz =>
    (hΦd z (hRO hz)).2.1.trans (hD z hz).1
  have hD2Φ : ∀ z ∈ R, ‖fderiv ℝ (fderiv ℝ Φ) z‖ ≤ κ := fun z hz =>
    (hΦd z (hRO hz)).2.2.trans (hD z hz).2
  obtain ⟨Ψ, hopen, -, hleft, hmaps, hΨC, hinv, hbd⟩ :=
    exists_inverse_near_id (isOpen_wallRectInt a L) (convex_wallRectInt a L) (hΦC.mono hUO)
      (fun u hu => (hDΦ u (hUR hu)).trans (by linarith))
  set W := Φ '' U
  have hTΨC : ContDiffOn ℝ 2 (T ∘ Ψ) W := hTC.comp hΨC fun z hz => hUO (hmaps z hz).1
  obtain ⟨hpC, hpd⟩ := clm_sub_props hopen hΨC Complex.imCLM Complex.imCLM_norm.le
  obtain ⟨hqC, hqd⟩ := clm_sub_props hopen hTΨC Complex.reCLM Complex.reCLM_norm.le
  -- pointwise facts at `u ∈ W`
  have hcoord : ∀ u ∈ W, (Ψ u).re = u.re ∧ (T (Ψ u)).im = u.im := fun u hu => by
    have h := (hmaps u hu).2
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    exact ⟨h1, h2⟩
  have hΨdiff : ∀ u ∈ W, DifferentiableAt ℝ Ψ u := fun u hu =>
    (hΨC.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by norm_num)
  have hDTΨ : ∀ u ∈ W, fderiv ℝ (T ∘ Ψ) u = (fderiv ℝ T (Ψ u)).comp (fderiv ℝ Ψ u) :=
    fun u hu => fderiv_comp u (hTdiff _ (hUO (hmaps u hu).1)) (hΨdiff u hu)
  -- the linear algebra of `DΦ ∘ DΨ = I`
  have hlin : ∀ u ∈ W, ∀ x : ℂ, (fderiv ℝ Ψ u x).re = x.re ∧
      (fderiv ℝ T (Ψ u) (fderiv ℝ Ψ u x)).im = x.im := fun u hu x => by
    have h : fderiv ℝ Φ (Ψ u) (fderiv ℝ Ψ u x) = x := by
      rw [← ContinuousLinearMap.comp_apply, (hinv u hu).1]; rfl
    rw [(hΦd _ (hUO (hmaps u hu).1)).1] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [mulICLM_apply] at hre him
    exact ⟨hre, by linarith⟩
  refine ⟨Ψ, fun u => Complex.imCLM (Ψ u) - Complex.imCLM u,
    fun u => Complex.reCLM ((T ∘ Ψ) u) - Complex.reCLM u, W, hopen,
    fun z hz => ⟨Set.mem_image_of_mem _ hz, hleft z hz⟩, hmaps, ?_, hpC, hqC, ?_, ?_, ?_, ?_⟩
  · -- the generating identities
    intro u hu
    obtain ⟨h1, h2⟩ := hcoord u hu
    constructor
    · apply Complex.ext <;> simp [genΦ, h1]
    · apply Complex.ext <;> simp [genΨ, h2]
  · -- closedness
    intro u hu
    rw [(hpd u hu).1, (hqd u hu).1, hDTΨ u hu]
    obtain ⟨hv1, hv2⟩ := hlin u hu 1
    obtain ⟨hw1, hw2⟩ := hlin u hu Complex.I
    have hdetA := hdet (Ψ u) (hUO (hmaps u hu).1)
    rw [det_clm_complex] at hdetA
    set A := fderiv ℝ T (Ψ u)
    set B := fderiv ℝ Ψ u
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, Complex.sub_im, Complex.sub_re,
      ContinuousLinearMap.id_apply]
    rw [clm_apply_eq A (B 1)] at hv2 ⊢
    rw [clm_apply_eq A (B Complex.I)] at hw2
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      hv1, hw1, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add] at hv2 hw2 ⊢
    linear_combination -((B Complex.I).im * (A Complex.I).re) * hv2 +
      ((A 1).re + (B 1).im * (A Complex.I).re) * hw2 - (B Complex.I).im * hdetA
  · -- the bounds
    intro u hu
    have hzR : Ψ u ∈ R := hUR (hmaps u hu).1
    obtain ⟨hB2, hBI, hD2Ψ⟩ := hbd u hu
    have hBI' : ‖fderiv ℝ Ψ u - Id‖ ≤ 2 * η := hBI.trans (by linarith [hDΦ _ hzR])
    have hD2Ψ' : ‖fderiv ℝ (fderiv ℝ Ψ) u‖ ≤ 8 * κ := hD2Ψ.trans (by linarith [hD2Φ _ hzR])
    obtain ⟨hAI, hD2T⟩ := hD _ hzR
    refine ⟨(hpd u hu).2.1.trans hBI', (hqd u hu).2.1.trans ?_,
      (hpd u hu).2.2.trans hD2Ψ', (hqd u hu).2.2.trans ?_⟩
    · rw [hDTΨ u hu]
      set A := fderiv ℝ T (Ψ u)
      set B := fderiv ℝ Ψ u
      have hsplit : A.comp B - Id = (A - Id).comp B + (B - Id) := by
        rw [ContinuousLinearMap.sub_comp, hId, ContinuousLinearMap.id_comp]; abel
      rw [hsplit]
      have h1 : ‖(A - Id).comp B‖ ≤ η * 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hAI hB2 (norm_nonneg _) hη0)
      linarith [norm_add_le ((A - Id).comp B) (B - Id)]
    · have hchain := norm_fderiv_fderiv_comp_le hopen hO hu (fun z hz => hUO (hmaps z hz).1)
        hΨC hTC
      have hA : ‖fderiv ℝ T (Ψ u)‖ ≤ 11 / 10 := by
        have := norm_le_norm_sub_add (fderiv ℝ T (Ψ u)) Id
        have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
        linarith
      have hB4 : ‖fderiv ℝ Ψ u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (fderiv ℝ Ψ u)]
      have h1 : ‖fderiv ℝ (fderiv ℝ T) (Ψ u)‖ * ‖fderiv ℝ Ψ u‖ ^ 2 ≤ κ * 4 :=
        mul_le_mul hD2T hB4 (by positivity) hκ0
      have h2 : ‖fderiv ℝ T (Ψ u)‖ * ‖fderiv ℝ (fderiv ℝ Ψ) u‖ ≤ 11 / 10 * (8 * κ) :=
        mul_le_mul hA hD2Ψ' (by positivity) (by norm_num)
      linarith
  · -- `∂_Y q`
    intro u hu
    rw [(hqd u hu).1, hDTΨ u hu]
    obtain ⟨hw1, hw2⟩ := hlin u hu Complex.I
    set A := fderiv ℝ T (Ψ u)
    set B := fderiv ℝ Ψ u
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
      Complex.reCLM_apply, Complex.sub_re, ContinuousLinearMap.id_apply]
    rw [clm_apply_eq A (B Complex.I)] at hw2 ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      hw1, Complex.I_re, Complex.I_im, zero_mul, zero_add, sub_zero] at hw2 ⊢
    linear_combination (A Complex.I).re * hw2
  · -- the parameter rectangle lies in `W`
    intro x Y hx hY1 hY2
    have hxa : |x| < a := by linarith
    have hmemR : ∀ x' y : ℝ, |x'| ≤ a → -a ≤ y → y ≤ L + a → (⟨x', y⟩ : ℂ) ∈ R :=
      fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩
    -- `T − id` is `η`-Lipschitz on `R`
    have hgd : ∀ z ∈ R, HasFDerivAt (fun z => T z - z) (fderiv ℝ T z - Id) z := fun z hz =>
      (hTdiff z (hRO hz)).hasFDerivAt.sub (hasFDerivAt_id z)
    have hlip : ∀ z ∈ R, ∀ z' ∈ R, ‖(T z - z) - (T z' - z')‖ ≤ η * ‖z - z'‖ :=
      fun z hz z' hz' => (convex_wallRect a L).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hgd w hw).differentiableAt)
        (fun w hw => by rw [(hgd w hw).fderiv]; exact (hD w hw).1) hz' hz
    have hest : ∀ z ∈ R, ∀ z' ∈ R, ‖z - z'‖ ≤ a →
        |((T z).im - z.im) - ((T z').im - z'.im)| ≤ a / 10 := fun z hz z' hz' hzz => by
      have h := (Complex.abs_im_le_norm _).trans (hlip z hz z' hz')
      simp only [Complex.sub_im] at h
      have : η * ‖z - z'‖ ≤ 1 / 10 * a := mul_le_mul hη hzz (norm_nonneg _) (by norm_num)
      linarith
    have hnorm : ∀ y y' : ℝ, |y - y'| ≤ a / 2 → ‖(⟨x, y⟩ : ℂ) - ⟨0, y'⟩‖ ≤ a := fun y y' h => by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, sub_zero]
      linarith
    have hlo : (T ⟨x, -a⟩).im < Y := by
      have h := hest ⟨x, -a⟩ (hmemR _ _ (by linarith) le_rfl (by linarith)) ⟨0, -(a / 2)⟩
        (hmemR _ _ (by simp; linarith) (by linarith) (by linarith))
        (hnorm _ _ (by rw [abs_le]; constructor <;> linarith))
      rw [abs_le] at h
      simp only at h
      linarith
    have hhi : Y < (T ⟨x, L + a⟩).im := by
      have h := hest ⟨x, L + a⟩ (hmemR _ _ (by linarith) (by linarith) le_rfl) ⟨0, L + a / 2⟩
        (hmemR _ _ (by simp; linarith) (by linarith) (by linarith))
        (hnorm _ _ (by rw [abs_le]; constructor <;> linarith))
      rw [abs_le] at h
      simp only at h
      linarith
    have hpath : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := by
      have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
        funext y; apply Complex.ext <;> simp
      rw [this]; fun_prop
    have hcont : ContinuousOn (fun y : ℝ => (T ⟨x, y⟩).im) (Set.Icc (-a) (L + a)) :=
      Complex.continuous_im.comp_continuousOn
        ((hTC.continuousOn.mono hRO).comp hpath.continuousOn
          fun y hy => hmemR x y hxa.le hy.1 hy.2)
    obtain ⟨y, hy, hyY⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo, hhi⟩
    refine ⟨⟨x, y⟩, ⟨hxa, hy.1, hy.2⟩, ?_⟩
    simp only at hyY
    rw [hΦ_def, vertMap, hyY]

end Paper3.SqrtUpper.W
