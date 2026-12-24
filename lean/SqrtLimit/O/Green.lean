import SqrtLimit.O.Alg

/-!
# Node O, part 2: integration over triangles

`Tri p q r` is the closed triangle. `integral_tri`: integrals over it in affine coordinates; `green_re`, `green_im`:
`∫_Tri ∂_x φ`, `∫_Tri ∂_y φ` as sums over the three edges (Green's formula for the triangle); `volume_edges`: the
boundary is a null set.
-/

noncomputable section

open Complex MeasureTheory Set Metric
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.O

/-- The closed triangle. -/
def Tri (p q r : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ z = p + s * (q - p) + t * (r - p)}

/-- The mean of `φ` over the edge `pq`. -/
def Eg (φ : ℂ → ℝ) (p q : ℂ) : ℝ := ∫ t in (0 : ℝ)..1, φ (p + t * (q - p))

theorem Eg_symm (φ : ℂ → ℝ) (p q : ℂ) : Eg φ p q = Eg φ q p := by
  unfold Eg
  have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => φ (p + t * (q - p))) (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  congr 1; push_cast; ring

theorem tri_subset_convex {p q r : ℂ} {C : Set ℂ} (hC : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) :
    Tri p q r ⊆ C := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  have h := hC.sum_mem (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![p, q, r])
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i <;> simpa)
  convert h using 1
  simp [Fin.sum_univ_three]; ring

theorem tri_diam {p q r : ℂ} {L : ℝ} (h1 : ‖q - p‖ ≤ L) (h2 : ‖r - p‖ ≤ L) (h3 : ‖r - q‖ ≤ L) {z w : ℂ}
    (hz : z ∈ Tri p q r) (hw : w ∈ Tri p q r) : ‖z - w‖ ≤ L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans h1
  have key : ∀ v, ‖p - v‖ ≤ L → ‖q - v‖ ≤ L → ‖r - v‖ ≤ L → ∀ z ∈ Tri p q r, ‖z - v‖ ≤ L := by
    intro v a b c z hz
    have := tri_subset_convex (convex_closedBall v L) (p := p) (q := q) (r := r)
      (by rwa [mem_closedBall, dist_eq_norm]) (by rwa [mem_closedBall, dist_eq_norm])
      (by rwa [mem_closedBall, dist_eq_norm]) hz
    rwa [mem_closedBall, dist_eq_norm] at this
  refine key w ?_ ?_ ?_ z hz
  · rw [norm_sub_rev]
    exact key p (by simpa using hL) h1 h2 w hw
  · rw [norm_sub_rev]
    exact key q (by rwa [norm_sub_rev]) (by simpa using hL) h3 w hw
  · rw [norm_sub_rev]
    exact key r (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) (by simpa using hL) w hw

/-! ## Affine coordinates -/

/-- The linear part of the parametrisation. -/
def Lpar (d₁ d₂ : ℂ) : ℂ →L[ℝ] ℂ := reCLM.smulRight d₁ + imCLM.smulRight d₂

theorem Lpar_apply (d₁ d₂ z : ℂ) : Lpar d₁ d₂ z = z.re * d₁ + z.im * d₂ := by
  simp [Lpar]

theorem Lpar_det (d₁ d₂ : ℂ) : (Lpar d₁ d₂).det = crs d₁ d₂ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, basisOneI, crs]
  simp [Lpar_apply]
  ring

theorem Lpar_inj {d₁ d₂ : ℂ} (h : crs d₁ d₂ ≠ 0) : Function.Injective (Lpar d₁ d₂) := by
  intro z w hzw
  simp only [Lpar_apply] at hzw
  have h1 := congrArg Complex.re hzw
  have h2 := congrArg Complex.im hzw
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul] at h1 h2
  unfold crs at h
  apply Complex.ext
  · apply mul_right_cancel₀ h; linear_combination d₂.im * h1 - d₂.re * h2
  · apply mul_right_cancel₀ h; linear_combination d₁.re * h2 - d₁.im * h1

/-- The standard simplex in `ℂ`. -/
def Simp : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

theorem tri_eq_image (p q r : ℂ) : Tri p q r = (fun z => p + Lpar (q - p) (r - p) z) '' Simp := by
  ext z
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, by simp [Lpar_apply]; ring⟩
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨w.re, w.im, h1, h2, h3, by simp [Lpar_apply]; ring⟩

theorem isClosed_simp : IsClosed Simp :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le (continuous_re.add continuous_im) continuous_const))

theorem isCompact_simp : IsCompact Simp := by
  refine isCompact_of_isClosed_isBounded isClosed_simp ((isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_)
  rintro z ⟨h1, h2, h3⟩
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith

theorem integral_simp (g : ℂ → ℝ) (hg : Continuous g) :
    (∫ z in Simp, g z = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), g ⟨s, t⟩) ∧
      (∫ z in Simp, g z = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g ⟨s, t⟩) := by
  have hm : MeasurableSet Simp := isClosed_simp.measurableSet
  have hint : Integrable (Simp.indicator g) :=
    (integrable_indicator_iff hm).mpr (hg.continuousOn.integrableOn_compact isCompact_simp)
  have e0 : ∫ z in Simp, g z = ∫ x : ℝ × ℝ, Simp.indicator g ⟨x.1, x.2⟩ := by
    rw [← integral_indicator hm]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding _).symm
  have hint2 : Integrable (fun x : ℝ × ℝ => Simp.indicator g ⟨x.1, x.2⟩) (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint
  have key : ∀ (h : ℝ → ℝ → ℝ), (∀ t s, h t s = if 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 then h t s else 0) →
      ∫ t, ∫ s, h t s = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), h t s := by
    intro h hh
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ht, intervalIntegral.integral_of_le (by linarith [ht.2]),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      congr 1; ext s
      by_cases hs : s ∈ Icc (0 : ℝ) (1 - t)
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, hh, if_neg]
        rintro ⟨a, b, c⟩; exact hs ⟨a, by linarith⟩
    · rw [indicator_of_notMem ht]
      have : (fun s => h t s) = 0 := by
        ext s
        rw [hh, if_neg]; rfl
        rintro ⟨a, b, c⟩; exact ht ⟨b, by linarith⟩
      rw [this]; simp
  have hin : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → Simp.indicator g ⟨s, t⟩ = g ⟨s, t⟩ :=
    fun s t h1 h2 h3 => indicator_of_mem (s := Simp) (a := (⟨s, t⟩ : ℂ)) ⟨h1, h2, h3⟩ g
  have hout : ∀ s t : ℝ, Simp.indicator g ⟨s, t⟩ =
      if 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 then Simp.indicator g ⟨s, t⟩ else 0 := by
    intro s t
    split_ifs with h
    · rfl
    · exact indicator_of_notMem (fun h' : (⟨s, t⟩ : ℂ) ∈ Simp => h h') g
  constructor
  · rw [e0, Measure.volume_eq_prod, integral_prod_symm _ hint2, key (fun t s => Simp.indicator g ⟨s, t⟩)
      (fun t s => hout s t)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith [ht.2])] at hs
    exact hin s t hs.1 ht.1 (by linarith [hs.2])
  · rw [e0, Measure.volume_eq_prod, integral_prod _ hint2, key (fun s t => Simp.indicator g ⟨s, t⟩)
      (fun s t => by
        rw [hout s t]; split_ifs <;> first | rfl | (exfalso; grind))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith [ht.2])] at hs
    exact hin t s ht.1 hs.1 (by linarith [hs.2])

/-- **Affine coordinates on the triangle.** -/
theorem integral_tri {p q r : ℂ} (h : crs (q - p) (r - p) ≠ 0) (f : ℂ → ℝ) :
    ∫ z in Tri p q r, f z = |crs (q - p) (r - p)| * ∫ z in Simp, f (p + Lpar (q - p) (r - p) z) := by
  rw [tri_eq_image, integral_image_eq_integral_abs_det_fderiv_smul volume isClosed_simp.measurableSet
    (f' := fun _ => Lpar (q - p) (r - p))
    (fun x _ => ((Lpar (q - p) (r - p)).hasFDerivAt.const_add p).hasFDerivWithinAt)
    (fun x _ y _ hxy => Lpar_inj h (add_left_cancel hxy)), Lpar_det, ← integral_const_mul]
  simp [smul_eq_mul]

theorem area_tri {p q r : ℂ} (h : crs (q - p) (r - p) ≠ 0) :
    volume.real (Tri p q r) = |crs (q - p) (r - p)| / 2 := by
  have h1 := integral_tri h (fun _ => 1)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1, (integral_simp (fun _ => 1) continuous_const).1]
  have : ∀ t : ℝ, (∫ s in (0 : ℝ)..(1 - t), (1 : ℝ)) = 1 - t := fun t => by simp
  simp only [this]
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp; ring

section Green

variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
include hφ

/-- The derivative of `φ` along the triangle's edges, integrated. -/
theorem green_edges {p q r : ℂ} :
    (∫ z in Simp, fderiv ℝ φ (p + Lpar (q - p) (r - p) z) (q - p) = Eg φ r q - Eg φ p r) ∧
      (∫ z in Simp, fderiv ℝ φ (p + Lpar (q - p) (r - p) z) (r - p) = Eg φ q r - Eg φ p q) := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hcφ := hφ.continuous
  constructor
  · rw [(integral_simp _ (by fun_prop)).1]
    have h1 : ∀ t : ℝ, ∫ s in (0 : ℝ)..(1 - t), fderiv ℝ φ (p + Lpar (q - p) (r - p) ⟨s, t⟩) (q - p) =
        φ (r + (1 - t : ℝ) * (q - r)) - φ (p + t * (r - p)) := by
      intro t
      have hh : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (p + Lpar (q - p) (r - p) ⟨s, t⟩))
          (fderiv ℝ φ (p + Lpar (q - p) (r - p) ⟨s, t⟩) (q - p)) s := by
        intro s
        have k : HasDerivAt (fun s : ℝ => p + Lpar (q - p) (r - p) ⟨s, t⟩) (q - p) s := by
          simp only [Lpar_apply]
          have := ((((hasDerivAt_id s).ofReal_comp).mul_const (q - p)).add_const ((t : ℂ) * (r - p))).const_add p
          simpa using this
        exact (hd _).hasFDerivAt.comp_hasDerivAt s k
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh s)
        (Continuous.intervalIntegrable (by simp only [Lpar_apply]; fun_prop) _ _)]
      simp only [Lpar_apply]
      congr 2 <;> (push_cast; ring)
    simp only [h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => φ (r + t * (q - r))) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at this
    rw [this]; rfl
  · rw [(integral_simp _ (by fun_prop)).2]
    have h1 : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), fderiv ℝ φ (p + Lpar (q - p) (r - p) ⟨s, t⟩) (r - p) =
        φ (q + (1 - s : ℝ) * (r - q)) - φ (p + s * (q - p)) := by
      intro s
      have hh : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (p + Lpar (q - p) (r - p) ⟨s, t⟩))
          (fderiv ℝ φ (p + Lpar (q - p) (r - p) ⟨s, t⟩) (r - p)) t := by
        intro t
        have k : HasDerivAt (fun t : ℝ => p + Lpar (q - p) (r - p) ⟨s, t⟩) (r - p) t := by
          simp only [Lpar_apply]
          have := ((((hasDerivAt_id t).ofReal_comp).mul_const (r - p)).const_add ((s : ℂ) * (q - p))).const_add p
          simpa using this
        exact (hd _).hasFDerivAt.comp_hasDerivAt t k
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
        (Continuous.intervalIntegrable (by simp only [Lpar_apply]; fun_prop) _ _)]
      simp only [Lpar_apply]
      congr 2 <;> (push_cast; ring)
    simp only [h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => φ (q + t * (r - q))) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at this
    rw [this]; rfl

omit hφ in
theorem fderiv_split (z d : ℂ) : fderiv ℝ φ z d = d.re * fderiv ℝ φ z 1 + d.im * fderiv ℝ φ z I := by
  have : d = d.re • (1 : ℂ) + d.im • I := by simp
  conv_lhs => rw [this, map_add, map_smul, map_smul]
  rfl

/-- **Green's formula on the triangle.** -/
theorem green {p q r : ℂ} (h : crs (q - p) (r - p) ≠ 0) :
    (∫ z in Tri p q r, fderiv ℝ φ z 1 = SignType.sign (crs (q - p) (r - p)) *
        (Eg φ p q * (q - p).im + Eg φ q r * (r - q).im - Eg φ p r * (r - p).im)) ∧
      (∫ z in Tri p q r, fderiv ℝ φ z I = -(SignType.sign (crs (q - p) (r - p)) *
        (Eg φ p q * (q - p).re + Eg φ q r * (r - q).re - Eg φ p r * (r - p).re))) := by
  obtain ⟨g1, g2⟩ := green_edges hφ (p := p) (q := q) (r := r)
  rw [Eg_symm φ r q] at g1
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  set d₁ := q - p with hd1
  set d₂ := r - p with hd2
  set J := crs d₁ d₂ with hJ
  set X := ∫ z in Simp, fderiv ℝ φ (p + Lpar d₁ d₂ z) 1 with hX
  set Y := ∫ z in Simp, fderiv ℝ φ (p + Lpar d₁ d₂ z) I with hY
  have hi : ∀ v : ℂ, IntegrableOn (fun z => fderiv ℝ φ (p + Lpar d₁ d₂ z) v) Simp := fun v =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_simp
  have s1 : ∀ d : ℂ, ∫ z in Simp, fderiv ℝ φ (p + Lpar d₁ d₂ z) d = d.re * X + d.im * Y := by
    intro d
    have k : ∀ z, fderiv ℝ φ (p + Lpar d₁ d₂ z) d = _ := fun z => fderiv_split _ d
    simp only [k]
    rw [integral_add ((hi 1).const_mul _) ((hi I).const_mul _), integral_const_mul, integral_const_mul]
  rw [s1] at g1 g2
  have hsJ : (SignType.sign J : ℝ) * J = |J| := by rw [mul_comm]; exact self_mul_sign J
  have hJ' : J = d₁.re * d₂.im - d₁.im * d₂.re := rfl
  have e3 : r - q = d₂ - d₁ := by rw [hd1, hd2]; ring
  have e4 : (r - q).im = d₂.im - d₁.im := by rw [e3, sub_im]
  have e5 : (r - q).re = d₂.re - d₁.re := by rw [e3, sub_re]
  constructor
  · rw [integral_tri h, ← hX, ← hJ, ← hsJ, mul_assoc]
    congr 1
    rw [e4, hJ']
    linear_combination d₂.im * g1 - d₁.im * g2
  · rw [integral_tri h, ← hY, ← hJ, ← hsJ, mul_assoc, ← mul_neg]
    congr 1
    rw [e5, hJ']
    linear_combination d₁.re * g2 - d₂.re * g1

end Green

/-! ## The boundary is null -/

/-- The part of the triangle on its edges. -/
def TriB (p q r : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ (s = 0 ∨ t = 0 ∨ s + t = 1) ∧ z = p + s * (q - p) + t * (r - p)}

theorem volume_line {p d : ℂ} : volume {z : ℂ | ∃ s : ℝ, z = p + s * d} = 0 := by
  have h1 : volume (((Submodule.span ℝ {d} : Submodule ℝ ℂ)) : Set ℂ) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h2 := finrank_span_le_card (R := ℝ) ({d} : Set ℂ)
    rw [htop, finrank_top, Complex.finrank_real_complex] at h2
    simp at h2
  have h2 : {z : ℂ | ∃ s : ℝ, z = p + s * d} ⊆ (fun z => p + z) '' ((Submodule.span ℝ {d} : Submodule ℝ ℂ) : Set ℂ) := by
    rintro z ⟨s, rfl⟩
    exact ⟨s * d, Submodule.mem_span_singleton.mpr ⟨s, by simp⟩, rfl⟩
  refine measure_mono_null h2 ?_
  rw [image_add_left, measure_preimage_add]
  exact h1

theorem volume_triB (p q r : ℂ) : volume (TriB p q r) = 0 := by
  have h : TriB p q r ⊆ {z : ℂ | ∃ s : ℝ, z = p + s * (r - p)} ∪ ({z : ℂ | ∃ s : ℝ, z = p + s * (q - p)} ∪
      {z : ℂ | ∃ s : ℝ, z = q + s * (r - q)}) := by
    rintro z ⟨s, t, hs, ht, hst, h, rfl⟩
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨t, by push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨s, by push_cast; ring⟩)
    · refine Or.inr (Or.inr ⟨t, ?_⟩)
      have : s = 1 - t := by linarith
      rw [this]; push_cast; ring
  exact measure_mono_null h (measure_union_null volume_line (measure_union_null volume_line volume_line))

end Paper3.SqrtLimit.O
