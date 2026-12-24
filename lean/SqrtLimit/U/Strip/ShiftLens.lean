import SqrtUpper.A.Lens

/-!
# Strips, part 1: the charts of a lens whose wall line is shifted

Copy of the last part of `SqrtUpper/A/Lens.lean` for the wall chart `z ↦ wallChart E (z + s)`, `|re s| ≤ 1/100`: the wall
line is `re = re s` instead of the great circle `re = 0`. The strain gets `(|re s| + 4D)²` instead of `(4D)²`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Lens

/-- The shifted wall chart. -/
def swall (E : P1.Frame) (s z : ℂ) : Space := wallChart E (z + s)

theorem hasFDerivAt_swall (E : P1.Frame) {s z : ℂ} (hz : |(z + s).re| < 1) :
    HasFDerivAt (swall E s) (dWall E (z + s)) z :=
  ((hasFDerivAt_wall E hz).comp z ((hasFDerivAt_id z).add_const s)).congr_fderiv (by ext v; rfl)

theorem contDiffAt_swall (E : P1.Frame) {s z : ℂ} (hz : |(z + s).re| < 1) :
    ContDiffAt ℝ 2 (swall E s) z :=
  (contDiffAt_wall E hz).comp z (contDiffAt_id.add contDiffAt_const)

variable (E : P1.Frame) {ρ D C₃ C₄ δ δ' s₀ : ℝ} (L : Lens ρ D C₃ C₄ δ δ' s₀)
variable (hP : LensParams ρ D C₃ C₄ δ δ' s₀) {s : ℂ} (hs : |s.re| ≤ 1 / 100)

include hP hs in
theorem sre_le {z : ℂ} (hz : z ∈ L.Vb) : |(z + s).re| ≤ 1 / 20 := by
  have := hz.1; have h2 := abs_add_le z.re s.re
  rw [Complex.add_re]; linarith [hP.D_le]

include hP hs in
theorem sre_lt_one {z : ℂ} (hz : z ∈ L.Vb) : |(z + s).re| < 1 := by
  linarith [sre_le L hP hs hz]

include hP hs in
theorem sre_sq {z : ℂ} (hz : z ∈ L.Vb) : (z + s).re ^ 2 ≤ 1 / 400 := by
  have h := sre_le L hP hs hz
  rw [← sq_abs]; nlinarith [abs_nonneg (z + s).re]

omit hP in
theorem sre_B {B : ℝ} (hB : |s.re| + 4 * D ≤ B) {z : ℂ} (hz : z ∈ L.Vb) : |(z + s).re| ≤ B := by
  have := hz.1; have h2 := abs_add_le z.re s.re
  rw [Complex.add_re]; linarith

/-- The inverse chart `ζ ↦ ψ(T⁻¹(a ζ))`. -/
def schart (s a : ℂ) (ζ : ℂ) : Space := swall E s ((L.nearId hP).inv (a * ζ))

include hP hs in
theorem hasFDerivAt_schart {a ζ : ℂ} (hζ : ζ ∈ L.U a) :
    HasFDerivAt (schart E L hP s a)
      ((dWall E ((L.nearId hP).inv (a * ζ) + s)).comp
        ((((L.nearId hP).dEquiv (L.inv_mem_Vb hP hζ)).symm : ℂ →L[ℝ] ℂ).comp (mulL a))) ζ := by
  have h1 := hasFDerivAt_swall E (sre_lt_one L hP hs (L.inv_mem_Vb hP hζ))
  have h2 := (L.nearId hP).hasFDerivAt_inv hζ
  have h3 := hasFDerivAt_mul a ζ
  exact h1.comp ζ (h2.comp ζ h3)

include hP hs in
theorem contDiffOn_schart (a : ℂ) : ContDiffOn ℝ 2 (schart E L hP s a) (L.U a) := by
  intro ζ hζ
  have h1 := contDiffAt_swall E (sre_lt_one L hP hs (L.inv_mem_Vb hP hζ))
  have h2 := (L.nearId hP).contDiffAt_inv hζ
  have h3 : ContDiffAt ℝ 2 (fun ζ : ℂ => a * ζ) ζ := (contDiff_const.mul contDiff_id).contDiffAt
  exact (h1.comp ζ (h2.comp ζ h3)).contDiffWithinAt

include hP hs in
theorem injOn_schart {a : ℂ} (ha : a ≠ 0) : InjOn (schart E L hP s a) (L.U a) := by
  intro ζ hζ ζ' hζ' h
  have hz := L.inv_mem_Vb hP hζ
  have hz' := L.inv_mem_Vb hP hζ'
  have h1 := L.im_mem hP hz
  have h2 := L.im_mem hP hz'
  have hsp := L.span
  have hD := hP.D_le
  have hpi : (16 : ℝ) * D < 2 * π := by nlinarith [pi_gt_three]
  have hzz := wall_injective E (sre_lt_one L hP hs hz) (by
    rw [Complex.add_im, Complex.add_im, abs_lt]; constructor <;> linarith) h
  have e1 := (L.nearId hP).apply_inv hζ
  have e2 := (L.nearId hP).apply_inv hζ'
  rw [add_right_cancel hzz, e2] at e1
  exact mul_left_cancel₀ ha e1.symm

include hP hs in
theorem norm_schart {a ζ : ℂ} (hζ : ζ ∈ L.U a) : ‖schart E L hP s a ζ‖ = 1 :=
  norm_wall E (sre_lt_one L hP hs (L.inv_mem_Vb hP hζ))

include hP hs in
theorem area_schart {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ L.U a) :
    tripleProduct (schart E L hP s a ζ) (fderiv ℝ (schart E L hP s a) ζ 1)
      (fderiv ℝ (schart E L hP s a) ζ Complex.I) = 1 := by
  rw [(hasFDerivAt_schart E L hP hs hζ).fderiv]
  set z := (L.nearId hP).inv (a * ζ)
  have hz := L.inv_mem_Vb hP hζ
  set e := (L.nearId hP).dEquiv hz
  set M : ℂ →L[ℝ] ℂ := ((e.symm : ℂ →L[ℝ] ℂ).comp (mulL a))
  show tripleProduct (wallChart E (z + s)) (dWall E (z + s) (M 1)) (dWall E (z + s) (M Complex.I)) = 1
  rw [triple_comp (wallChart E (z + s)) (dWall E (z + s)) M, triple_wall E (sre_lt_one L hP hs hz), mul_one]
  -- the determinant of `M`
  have hdet : LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have hT : LinearMap.det ((e : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := L.det z (L.sub hz)
    have hid : ((e : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.id := by
      ext v; simp
    have h1 : LinearMap.det ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := by
      have := congrArg LinearMap.det hid
      rw [LinearMap.det_comp, LinearMap.det_id, hT, one_mul] at this
      exact this
    have e2 : (M : ℂ →ₗ[ℝ] ℂ) =
        ((e.symm : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((mulL a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := rfl
    rw [e2, LinearMap.det_comp, h1, one_mul, det_eq]
    exact det_mulL ha
  rw [det_eq] at hdet
  simpa [M] using hdet

include hP hs in
theorem fderiv_schart_apply {a ζ : ℂ} (hζ : ζ ∈ L.U a) (v : ℂ) :
    fderiv ℝ (schart E L hP s a) ζ v = dWall E ((L.nearId hP).inv (a * ζ) + s)
      (((L.nearId hP).dEquiv (L.inv_mem_Vb hP hζ)).symm (a * v)) := by
  rw [(hasFDerivAt_schart E L hP hs hζ).fderiv]
  simp

include hP hs in
theorem norm_fderiv_schart {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ L.U a) :
    ‖fderiv ℝ (schart E L hP s a) ζ‖ ≤ 6 / 5 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [fderiv_schart_apply E L hP hs hζ]
  have hz := L.inv_mem_Vb hP hζ
  have h1 := norm_dWall_le E (sre_sq L hP hs hz)
    (((L.nearId hP).dEquiv hz).symm (a * v))
  have h2 := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v)
  have h3 : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  rw [h3] at h2
  have : ‖((L.nearId hP).dEquiv hz).symm (a * v)‖ ≤ 10 / 9 * ‖v‖ := h2
  nlinarith [norm_nonneg v]

/-- The strain of the cell at `p`. -/
def sLs (B : ℝ) (a p : ℂ) : ℝ := 4 * C₄ * (ρ / |L.w ((L.nearId hP).inv (a * p))| + δ) + 4 * B ^ 2

/-- The strain gradient of the cell at `p`. -/
def oLs (B : ℝ) (a p : ℂ) : ℝ :=
  ρ * (6 * B + 7 * C₄ * (ρ / |L.w ((L.nearId hP).inv (a * p))| ^ 2 + δ'))

theorem sLs_nonneg (B : ℝ) (a p : ℂ) : 0 ≤ sLs L hP B a p := by
  have := hP.C₄_ge; have := hP.δ_nonneg; have := hP.ρ_pos
  unfold sLs; positivity

theorem oLs_nonneg {B : ℝ} (hB : 0 ≤ B) (a p : ℂ) : 0 ≤ oLs L hP B a p := by
  have := hP.C₄_ge; have := hP.δ'_nonneg; have := hP.ρ_pos
  unfold oLs; positivity

include hP hs in
theorem strain_schart {A B : ℝ} (hB : |s.re| + 4 * D ≤ B) (hA : 0 < A) (hρA : rhoOf A = ρ) {a p : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) {ζ : ℂ} (hζ : ζ ∈ hexAt A p) (v : ℂ) :
    |‖fderiv ℝ (schart E L hP s a) ζ v‖ ^ 2 - ‖v‖ ^ 2| ≤ sLs L hP B a p * ‖v‖ ^ 2 := by
  have hζU := L.W_sub_U hP a (hW hζ)
  rw [fderiv_schart_apply E L hP hs hζU]
  set zp := (L.nearId hP).inv (a * p)
  set z := (L.nearId hP).inv (a * ζ)
  have hz : z ∈ L.Vb := L.inv_mem_Vb hP hζU
  have hzp : zp ∈ L.Vb := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW (P1.self_mem_hexAt A p)))
  set e := (L.nearId hP).dEquiv hz
  set u := e.symm (a * v)
  have hav : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  have hwp := L.w_ge hP hzp
  have hwp0 := L.w_pos hP hzp
  have hwz := L.w_cell hP hA hρA ha hW hζ
  have hρ := hP.ρ_pos
  have hC := hP.C₄_ge
  have hδ := hP.δ_nonneg
  -- `η = ‖DT − I‖`
  set η := ‖fderiv ℝ L.T z - ContinuousLinearMap.id ℝ ℂ‖
  have hη : η ≤ 15 / 11 * (C₄ * (ρ / L.w zp + δ)) := by
    have h1 := L.dT z (L.sub hz)
    have h2 : ρ / L.w z ≤ 15 / 11 * (ρ / L.w zp) := by
      have := div_le_div_of_nonneg_left hρ.le (by positivity) hwz
      refine this.trans_eq ?_
      show ρ / (11 / 15 * L.w zp) = _
      field_simp
    have h3 : 0 ≤ ρ / L.w zp := by positivity
    nlinarith
  have hu : ‖u‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hu2 : ‖u - a * v‖ ≤ 10 / 9 * η * ‖v‖ := by
    have := nearEquiv_symm_sub _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hA1 : |‖dWall E (z + s) u‖ ^ 2 - ‖u‖ ^ 2| ≤ 2 * B ^ 2 * ‖u‖ ^ 2 := by
    have := strain_wall E (z := z + s) (by linarith [sre_sq L hP hs hz]) u
    have h2 : (z + s).re ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (sre_B L hB hz) 2
    have := sq_nonneg ‖u‖
    nlinarith
  have hA4 : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 10 / 9 * η * ‖v‖ * (19 / 9 * ‖v‖) := by
    have h1 : |‖u‖ - ‖v‖| ≤ 10 / 9 * η * ‖v‖ := by
      have := abs_norm_sub_norm_le u (a * v); rw [hav] at this; exact this.trans hu2
    have h2 : ‖u‖ + ‖v‖ ≤ 19 / 9 * ‖v‖ := by linarith
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hfin : |‖dWall E (z + s) u‖ ^ 2 - ‖v‖ ^ 2| ≤
      2 * B ^ 2 * ‖u‖ ^ 2 + 10 / 9 * η * ‖v‖ * (19 / 9 * ‖v‖) := by
    have := abs_add_le (‖dWall E (z + s) u‖ ^ 2 - ‖u‖ ^ 2) (‖u‖ ^ 2 - ‖v‖ ^ 2)
    rw [show ‖dWall E (z + s) u‖ ^ 2 - ‖u‖ ^ 2 + (‖u‖ ^ 2 - ‖v‖ ^ 2) =
      ‖dWall E (z + s) u‖ ^ 2 - ‖v‖ ^ 2 by ring] at this
    linarith
  refine hfin.trans ?_
  have hu' : ‖u‖ ^ 2 ≤ 100 / 81 * ‖v‖ ^ 2 := by
    have := norm_nonneg u; nlinarith
  unfold sLs
  rw [abs_of_pos hwp0]
  have hv := sq_nonneg ‖v‖
  have hD2 := sq_nonneg B
  have hη0 : 0 ≤ η := norm_nonneg _
  nlinarith

include hP hs in
theorem strain_lip_schart {A B : ℝ} (hB : |s.re| + 4 * D ≤ B) (hA : 0 < A) (hρA : rhoOf A = ρ) {a p : ℂ} (ha : ‖a‖ = 1)
    (hW : hexAt A p ⊆ L.W a) {ζ ζ' : ℂ} (hζ : ζ ∈ hexAt A p) (hζ' : ζ' ∈ hexAt A p) (v : ℂ) :
    |‖fderiv ℝ (schart E L hP s a) ζ v‖ ^ 2 - ‖fderiv ℝ (schart E L hP s a) ζ' v‖ ^ 2| ≤
      oLs L hP B a p / rhoOf A * ‖ζ - ζ'‖ * ‖v‖ ^ 2 := by
  have hζU := L.W_sub_U hP a (hW hζ)
  have hζU' := L.W_sub_U hP a (hW hζ')
  rw [fderiv_schart_apply E L hP hs hζU, fderiv_schart_apply E L hP hs hζU']
  set zp := (L.nearId hP).inv (a * p)
  set z := (L.nearId hP).inv (a * ζ)
  set z' := (L.nearId hP).inv (a * ζ')
  have hz : z ∈ L.Vb := L.inv_mem_Vb hP hζU
  have hz' : z' ∈ L.Vb := L.inv_mem_Vb hP hζU'
  have hzp : zp ∈ L.Vb := L.Vo_sub_Vb hP (L.inv_mem_Vo hP (hW (P1.self_mem_hexAt A p)))
  set e := (L.nearId hP).dEquiv hz
  set e' := (L.nearId hP).dEquiv hz'
  set u := e.symm (a * v)
  set u' := e'.symm (a * v)
  have hav : ‖a * v‖ = ‖v‖ := by rw [norm_mul, ha, one_mul]
  have hwp := L.w_ge hP hzp
  have hwp0 := L.w_pos hP hzp
  have hρ := hP.ρ_pos
  have hC := hP.C₄_ge
  have hδ' := hP.δ'_nonneg
  have hD : 0 ≤ B := by have := L.D_nonneg; have := abs_nonneg s.re; linarith
  have hzz : ‖z - z'‖ ≤ 10 / 9 * ‖ζ - ζ'‖ := by
    have := (L.nearId hP).inv_lip hζU hζU'
    rwa [← mul_sub, norm_mul, ha, one_mul] at this
  have hzzp := L.cell_close hP hA hρA ha hW hζ
  have hzzp' := L.cell_close hP hA hρA ha hW hζ'
  have hu : ‖u‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz) (a * v); rwa [hav] at this
  have hu' : ‖u'‖ ≤ 10 / 9 * ‖v‖ := by
    have := nearEquiv_symm_le _ ((L.nearId hP).near _ hz') (a * v); rwa [hav] at this
  -- the second derivative of `T` near `zp`
  set M₂ := 100 / 49 * (C₄ * (ρ / L.w zp ^ 2 + δ')) with hM₂def
  have hK : ∀ x ∈ L.Vb ∩ ball zp ρ, ‖fderiv ℝ (fderiv ℝ L.T) x‖ ≤ M₂ := by
    intro x hx
    have hxz := hx.2
    rw [mem_ball, dist_eq_norm] at hxz
    have h1 := L.w_lip hx.1 hzp
    have h2 : 7 / 10 * L.w zp ≤ L.w x := by
      have := (abs_le.mp h1).1; linarith
    have h3 : ρ / L.w x ^ 2 ≤ 100 / 49 * (ρ / L.w zp ^ 2) := by
      have := div_le_div_of_nonneg_left hρ.le (by positivity)
        (pow_le_pow_left₀ (by positivity) h2 2)
      refine this.trans_eq ?_
      field_simp; norm_num
    refine (L.d2T x (L.sub hx.1)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ C₄)
    have h6 := mul_nonneg (by linarith : (0:ℝ) ≤ C₄) hδ'
    rw [hM₂def]
    nlinarith
  have hDT : ‖fderiv ℝ L.T z - fderiv ℝ L.T z'‖ ≤ M₂ * ‖z - z'‖ := by
    have hconv : Convex ℝ (L.Vb ∩ ball zp ρ) := L.convex_Vb.inter (convex_ball _ _)
    have hd : ∀ x ∈ L.Vb ∩ ball zp ρ, DifferentiableAt ℝ (fderiv ℝ L.T) x := by
      intro x hx
      have h1 : ContDiffAt ℝ 2 L.T x := L.cdT.contDiffAt (L.isOpen.mem_nhds (L.sub hx.1))
      exact (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hzb : z ∈ L.Vb ∩ ball zp ρ := ⟨hz, by rw [mem_ball, dist_eq_norm]; linarith⟩
    have hzb' : z' ∈ L.Vb ∩ ball zp ρ := ⟨hz', by rw [mem_ball, dist_eq_norm]; linarith⟩
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hd hK hzb' hzb
  -- `u − u'`
  have huu : ‖u - u'‖ ≤ 10 / 9 * (M₂ * ‖z - z'‖) * (10 / 9 * ‖v‖) := by
    have e1 : (e' : ℂ →L[ℝ] ℂ) u' = a * v := e'.apply_symm_apply (a * v)
    have e2 : u - u' = e.symm (((e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)) u') := by
      rw [sub_apply, map_sub, e1]
      have : e.symm ((e : ℂ →L[ℝ] ℂ) u') = u' := e.symm_apply_apply u'
      rw [this]
    rw [e2]
    refine (nearEquiv_symm_le _ ((L.nearId hP).near _ hz) _).trans ?_
    have h3 : ‖((e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)) u'‖ ≤
        ‖(e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)‖ * ‖u'‖ := ContinuousLinearMap.le_opNorm _ _
    have h4 : ‖(e' : ℂ →L[ℝ] ℂ) - (e : ℂ →L[ℝ] ℂ)‖ ≤ M₂ * ‖z - z'‖ := by
      rw [norm_sub_rev]; exact hDT
    have h5 : 0 ≤ M₂ * ‖z - z'‖ := (norm_nonneg _).trans h4
    have := mul_le_mul h4 hu' (norm_nonneg _) h5
    linarith
  -- the two terms
  have hsm := sre_sq L hP hs hz
  have hsm' := sre_sq L hP hs hz'
  have hT1 : |‖dWall E (z + s) u‖ ^ 2 - ‖dWall E (z' + s) u‖ ^ 2| ≤ 4 * B * ‖z - z'‖ * ‖u‖ ^ 2 := by
    have h1 := strain_lip_wall E (z := z + s) (z' := z' + s) (by linarith) (by linarith) u
    have h2 : |(z + s).re - (z' + s).re| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_re, add_sub_add_right_eq_sub]; exact Complex.abs_re_le_norm _
    have h3 : |(z + s).re + (z' + s).re| ≤ 2 * B := by
      have := sre_B L hB hz; have := sre_B L hB hz'
      exact (abs_add_le _ _).trans (by linarith)
    refine h1.trans ?_
    have := sq_nonneg ‖u‖
    have := abs_nonneg ((z + s).re - (z' + s).re); have := abs_nonneg ((z + s).re + (z' + s).re)
    calc 2 * |(z + s).re - (z' + s).re| * |(z + s).re + (z' + s).re| * ‖u‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (2 * B) * ‖u‖ ^ 2 := by gcongr
      _ = 4 * B * ‖z - z'‖ * ‖u‖ ^ 2 := by ring
  have hT2 : |‖dWall E (z' + s) u‖ ^ 2 - ‖dWall E (z' + s) u'‖ ^ 2| ≤
      101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * ‖u - u'‖) := by
    have h1 := norm_dWall_le E hsm' u
    have h2 := norm_dWall_le E hsm' u'
    have h3 := norm_dWall_le E hsm' (u - u')
    rw [map_sub] at h3
    rw [show ‖dWall E (z' + s) u‖ ^ 2 - ‖dWall E (z' + s) u'‖ ^ 2 =
      (‖dWall E (z' + s) u‖ + ‖dWall E (z' + s) u'‖) * (‖dWall E (z' + s) u‖ - ‖dWall E (z' + s) u'‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have h4 := abs_norm_sub_norm_le (dWall E (z' + s) u) (dWall E (z' + s) u')
    have h5 : ‖dWall E (z' + s) u‖ + ‖dWall E (z' + s) u'‖ ≤ 101 / 100 * (20 / 9 * ‖v‖) := by
      linarith
    exact mul_le_mul h5 (h4.trans h3) (abs_nonneg _) (by positivity)
  have htot := abs_add_le (‖dWall E (z + s) u‖ ^ 2 - ‖dWall E (z' + s) u‖ ^ 2)
    (‖dWall E (z' + s) u‖ ^ 2 - ‖dWall E (z' + s) u'‖ ^ 2)
  rw [show ‖dWall E (z + s) u‖ ^ 2 - ‖dWall E (z' + s) u‖ ^ 2 + (‖dWall E (z' + s) u‖ ^ 2 - ‖dWall E (z' + s) u'‖ ^ 2) =
    ‖dWall E (z + s) u‖ ^ 2 - ‖dWall E (z' + s) u'‖ ^ 2 by ring] at htot
  refine htot.trans ?_
  unfold oLs
  rw [abs_of_pos hwp0, hρA, mul_div_cancel_left₀ _ hρ.ne']
  have hu2 : ‖u‖ ^ 2 ≤ 100 / 81 * ‖v‖ ^ 2 := by have := norm_nonneg u; nlinarith
  have hM : 0 ≤ M₂ := by positivity
  have hv := norm_nonneg v
  have hz0 := norm_nonneg (z - z')
  have hζ0 := norm_nonneg (ζ - ζ')
  have hb1 : 4 * B * ‖z - z'‖ * ‖u‖ ^ 2 ≤ 4 * B * (10 / 9 * ‖ζ - ζ'‖) * (100 / 81 * ‖v‖ ^ 2) := by
    gcongr
  have hb2 : 101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * ‖u - u'‖) ≤
      101 / 100 * (20 / 9 * ‖v‖) * (101 / 100 * (10 / 9 * (M₂ * (10 / 9 * ‖ζ - ζ'‖)) *
        (10 / 9 * ‖v‖))) := by
    gcongr
    refine huu.trans ?_
    gcongr
  set X := C₄ * (ρ / L.w zp ^ 2 + δ') with hXdef
  have hX : 0 ≤ X := by positivity
  set d := ‖ζ - ζ'‖
  set V := ‖v‖
  have e1 : 4 * B * (10 / 9 * d) * (100 / 81 * V ^ 2) = 4000 / 729 * (B * (d * V ^ 2)) := by ring
  have e2 : 101 / 100 * (20 / 9 * V) * (101 / 100 * (10 / 9 * (M₂ * (10 / 9 * d)) *
      (10 / 9 * V))) = 2040200 / 321489 * (X * (d * V ^ 2)) := by rw [hM₂def]; ring
  have e3 : (6 * B + 7 * C₄ * (ρ / L.w zp ^ 2 + δ')) * d * V ^ 2 =
      6 * (B * (d * V ^ 2)) + 7 * (X * (d * V ^ 2)) := by
    rw [hXdef]; ring
  have m1 : 0 ≤ B * (d * V ^ 2) := by positivity
  have m2 : 0 ≤ X * (d * V ^ 2) := by positivity
  rw [e3]
  linarith

end Paper3.SqrtLimit.U.StripAux
