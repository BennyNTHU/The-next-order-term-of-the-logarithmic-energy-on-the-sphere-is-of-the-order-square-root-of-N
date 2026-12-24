import SqrtLimit.S.Defs

/-!
# Node S: the `L¹` Poincaré and trace inequality on a square

`sq p h` is the closed square `{|re z − re p| ≤ h, |im z − im p| ≤ h}`, `D = ∫_{sq p h} ‖fderiv ℝ u‖`, `c` the mean of `u`.

* `norm_sub_mean_le_re`, `norm_sub_mean_le_im`: pointwise, `‖u z − c‖ ≤ (∫ ‖∇u‖ over the horizontal, resp. vertical, line
  of the square through z) + D/(2h)`: go from `z` to a point `w` along two axis-parallel segments and average over `w`;
* `poincare`: `∮ ‖u − c‖ + (2h)⁻¹ ∫ ‖u − c‖ ≤ 10 D` (the side is `s = 2h`); the sides are written as in `bdI`, `sPt`;
* `poincare_sq`: the same for the square `q` of the grid, `p = centre q`, `h = 2^{−J}`.

`u` need only be `C¹` near the points of the square (`ContDiffAt` there); for `u` with `ContDiff ℝ 1 u` use
`fun z _ => hu.contDiffAt`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace Paper3.SqrtLimit.S.Poin

open Paper3.SqrtUpper.A (Sq centre sqBox)

/-- The closed square with centre `p` and side `2h`. -/
def sq (p : ℂ) (h : ℝ) : Set ℂ := {z | |z.re - p.re| ≤ h ∧ |z.im - p.im| ≤ h}

/-- The point `p + h w_k(t)`, `t ∈ [−1,1]`, of the side `k` of `sq p h`; the numbering is that of `sPt`. -/
def sidePt (p : ℂ) (h : ℝ) (k : Fin 4) (t : ℝ) : ℂ := p + (h : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k

theorem mem_sq {p z : ℂ} {h : ℝ} :
    z ∈ sq p h ↔ z.re ∈ Icc (p.re - h) (p.re + h) ∧ z.im ∈ Icc (p.im - h) (p.im + h) := by
  simp only [sq, mem_setOf_eq, abs_le, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem isCompact_sq (p : ℂ) (h : ℝ) : IsCompact (sq p h) := by
  have e : sq p h = Complex.equivRealProdCLM.symm '' (Icc (p.re - h) (p.re + h) ×ˢ Icc (p.im - h) (p.im + h)) := by
    ext z
    rw [mem_sq, ContinuousLinearEquiv.image_symm_eq_preimage]; rfl
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem integrableOn_c {E : Type*} [NormedAddCommGroup E] {p : ℂ} {h : ℝ} (c : E) :
    IntegrableOn (fun _ : ℂ => c) (sq p h) :=
  integrableOn_const ((isCompact_sq p h).measure_lt_top (μ := volume)).ne

theorem continuousAt_fderiv {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 1 u z) : ContinuousAt (fun z => ‖fderiv ℝ u z‖) z :=
  (hu.fderiv_right (m := 0) (by norm_num)).continuousAt.norm

/-- **Along a segment** `z + r d`, `a ≤ r ≤ b`. -/
theorem seg {u : ℂ → ℂ} {z d : ℂ} {a b : ℝ} (hu : ∀ r ∈ Icc a b, ContDiffAt ℝ 1 u (z + r * d)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u (z + t * d) - u (z + s * d)‖ ≤ ‖d‖ * ∫ r in Icc a b, ‖fderiv ℝ u (z + r * d)‖ := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hγ : Continuous fun r : ℝ => z + r * d := by fun_prop
  have hD : ∀ r ∈ uIcc s t, HasDerivAt (fun r : ℝ => u (z + r * d)) (fderiv ℝ u (z + r * d) d) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => z + r * d) d r := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const d).const_add z
      simpa using this
    exact ((hu r (hsub hr)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r h1
  have hc : ContinuousOn (fun r : ℝ => fderiv ℝ u (z + r * d)) (Icc a b) := fun r hr =>
    (((hu r hr).fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun r : ℝ => z + r * d)
      hγ.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun r : ℝ => fderiv ℝ u (z + r * d) d) volume s t :=
    ((hc.mono hsub).clm_apply continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi, ← integral_const_mul]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hi2 : IntegrableOn (fun r : ℝ => ‖d‖ * ‖fderiv ℝ u (z + r * d)‖) (Icc a b) :=
    (hc.norm.integrableOn_compact isCompact_Icc).const_mul _
  refine (setIntegral_mono_set (s := uIoc s t) (t := Icc a b) hi2 ?_ ?_).trans' ?_
  · exact Eventually.of_forall fun r => by positivity
  · exact (uIoc_subset_uIcc.trans hsub).eventuallyLE
  · refine setIntegral_mono_on hi.norm.def' (hi2.mono_set (uIoc_subset_uIcc.trans hsub)) measurableSet_uIoc fun r _ => ?_
    exact ((fderiv ℝ u (z + r * d)).le_opNorm d).trans_eq (mul_comm _ _)

/-! ## Fubini on a square -/

section Fubini

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℂ} {h : ℝ} {g : ℂ → E}

theorem sq_preimage (p : ℂ) (h : ℝ) :
    sq p h = Complex.measurableEquivRealProd ⁻¹' (Icc (p.re - h) (p.re + h) ×ˢ Icc (p.im - h) (p.im + h)) := by
  ext z; rw [mem_sq]; rfl

omit [NormedSpace ℝ E] in
theorem integrable_prod (hg : IntegrableOn g (sq p h)) : Integrable (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩)
    ((volume.restrict (Icc (p.re - h) (p.re + h))).prod (volume.restrict (Icc (p.im - h) (p.im + h)))) := by
  rw [Measure.prod_restrict]
  have := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding (f := fun x : ℝ × ℝ => g ⟨x.1, x.2⟩)
    (s := Icc (p.re - h) (p.re + h) ×ˢ Icc (p.im - h) (p.im + h))).1
  refine this ?_
  rw [← sq_preimage]
  exact hg

theorem integral_sq (hg : IntegrableOn g (sq p h)) :
    ∫ z in sq p h, g z = ∫ x in Icc (p.re - h) (p.re + h), ∫ y in Icc (p.im - h) (p.im + h), g ⟨x, y⟩ := by
  rw [← integral_prod _ (integrable_prod hg), Measure.prod_restrict, sq_preimage]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) _

theorem integral_sq' (hg : IntegrableOn g (sq p h)) :
    ∫ z in sq p h, g z = ∫ y in Icc (p.im - h) (p.im + h), ∫ x in Icc (p.re - h) (p.re + h), g ⟨x, y⟩ := by
  rw [← integral_prod_symm (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) (integrable_prod hg), Measure.prod_restrict, sq_preimage]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) _

end Fubini

variable {u : ℂ → ℂ} {p : ℂ} {h : ℝ}

theorem vol_Icc (a : ℝ) (hh : 0 ≤ h) : volume.real (Icc (a - h) (a + h)) = 2 * h := by
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

theorem vol_sq (hh : 0 ≤ h) : volume.real (sq p h) = (2 * h) ^ 2 := by
  have h1 := integral_sq (g := fun _ : ℂ => (1 : ℝ)) (p := p) (h := h)
    (integrableOn_c 1)
  simp only [setIntegral_const, vol_Icc _ hh, smul_eq_mul, mul_one] at h1
  rw [h1]; ring

theorem integrableOn_fderiv (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) : IntegrableOn (fun z => ‖fderiv ℝ u z‖) (sq p h) :=
  ContinuousOn.integrableOn_compact (isCompact_sq p h) fun z hz => (continuousAt_fderiv (hu z hz)).continuousWithinAt

theorem integrableOn_self (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) : IntegrableOn u (sq p h) :=
  ContinuousOn.integrableOn_compact (isCompact_sq p h) fun z hz => (hu z hz).continuousAt.continuousWithinAt

/-- A bound of `‖u z − u w‖` for all `w` in the square bounds the distance to the mean. -/
theorem norm_sub_mean {z : ℂ} (hh : 0 < h) (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) {A : ℝ} {B : ℂ → ℝ}
    (hB : IntegrableOn B (sq p h)) (hAB : ∀ w ∈ sq p h, ‖u z - u w‖ ≤ A + B w) :
    ‖u z - ⨍ w in sq p h, u w‖ ≤ A + ((2 * h) ^ 2)⁻¹ * ∫ w in sq p h, B w := by
  have hv := vol_sq (p := p) hh.le
  have hV : 0 < (2 * h) ^ 2 := by positivity
  have hm : MeasurableSet (sq p h) := (isCompact_sq p h).measurableSet
  have e : u z - ⨍ w in sq p h, u w = ((2 * h) ^ 2)⁻¹ • ∫ w in sq p h, (u z - u w) := by
    rw [setAverage_eq, hv, integral_sub (integrableOn_c _) (integrableOn_self hu), setIntegral_const, hv,
      smul_sub, smul_smul, inv_mul_cancel₀ hV.ne', one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hV.le]
  have h1 : ‖∫ w in sq p h, (u z - u w)‖ ≤ ∫ w in sq p h, (A + B w) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ((integrableOn_c _).add hB) hm hAB)
    exact ((integrableOn_c _).sub (integrableOn_self hu)).norm
  rw [integral_add (integrableOn_c _) hB, setIntegral_const, hv, smul_eq_mul] at h1
  calc _ ≤ ((2 * h) ^ 2)⁻¹ * ((2 * h) ^ 2 * A + ∫ w in sq p h, B w) := by gcongr
    _ = _ := by field_simp

theorem line_re {a b y : ℝ} (hu : ∀ r ∈ Icc a b, ContDiffAt ℝ 1 u ⟨r, y⟩) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u ⟨t, y⟩ - u ⟨s, y⟩‖ ≤ ∫ r in Icc a b, ‖fderiv ℝ u ⟨r, y⟩‖ := by
  have e : ∀ r : ℝ, (⟨0, y⟩ : ℂ) + r * (1 : ℂ) = ⟨r, y⟩ := fun r => by apply Complex.ext <;> simp
  have := seg (u := u) (z := ⟨0, y⟩) (d := 1) (a := a) (b := b) (by simpa only [e] using hu) hs ht
  simpa only [e, norm_one, one_mul] using this

theorem line_im {a b x : ℝ} (hu : ∀ r ∈ Icc a b, ContDiffAt ℝ 1 u ⟨x, r⟩) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u ⟨x, t⟩ - u ⟨x, s⟩‖ ≤ ∫ r in Icc a b, ‖fderiv ℝ u ⟨x, r⟩‖ := by
  have e : ∀ r : ℝ, (⟨x, 0⟩ : ℂ) + r * Complex.I = ⟨x, r⟩ := fun r => by apply Complex.ext <;> simp
  have := seg (u := u) (z := ⟨x, 0⟩) (d := Complex.I) (a := a) (b := b) (by simpa only [e] using hu) hs ht
  simpa only [e, Complex.norm_I, one_mul] using this

/-- **Distance to the mean, horizontal line through `z`.** -/
theorem norm_sub_mean_le_re (hh : 0 < h) (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) {z : ℂ} (hz : z ∈ sq p h) :
    ‖u z - ⨍ w in sq p h, u w‖ ≤ (∫ x in Icc (p.re - h) (p.re + h), ‖fderiv ℝ u ⟨x, z.im⟩‖) +
      (2 * h)⁻¹ * ∫ w in sq p h, ‖fderiv ℝ u w‖ := by
  have hf := integrableOn_fderiv hu
  have hB := (integrable_prod hf).integral_prod_left
  obtain ⟨z1, z2⟩ := mem_sq.1 hz
  -- the function `w ↦ ∫ ‖∇u‖` over the vertical line through `w`
  have hBi : IntegrableOn (fun w : ℂ => ∫ y in Icc (p.im - h) (p.im + h), ‖fderiv ℝ u ⟨w.re, y⟩‖) (sq p h) := by
    have h1 := hB.comp_fst (volume.restrict (Icc (p.im - h) (p.im + h)))
    rw [Measure.prod_restrict] at h1
    have := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).2 h1
    rwa [← sq_preimage] at this
  have h1 := norm_sub_mean (z := z) hh hu hBi (A := ∫ x in Icc (p.re - h) (p.re + h), ‖fderiv ℝ u ⟨x, z.im⟩‖) ?_
  · refine h1.trans (le_of_eq ?_)
    rw [integral_sq hBi, integral_sq hf]
    simp only [setIntegral_const, vol_Icc _ hh.le, smul_eq_mul]
    rw [integral_const_mul]; field_simp
  · intro w hw
    obtain ⟨w1, w2⟩ := mem_sq.1 hw
    have a1 := line_re (u := u) (y := z.im) (fun r hr => hu ⟨r, z.im⟩ (mem_sq.2 ⟨hr, z2⟩)) w1 z1
    have a2 := line_im (u := u) (x := w.re) (fun r hr => hu ⟨w.re, r⟩ (mem_sq.2 ⟨w1, hr⟩)) w2 z2
    have e : u z - u w = (u ⟨z.re, z.im⟩ - u ⟨w.re, z.im⟩) + (u ⟨w.re, z.im⟩ - u ⟨w.re, w.im⟩) := by simp
    rw [e]; exact (norm_add_le _ _).trans (add_le_add a1 a2)

/-- **Distance to the mean, vertical line through `z`.** -/
theorem norm_sub_mean_le_im (hh : 0 < h) (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) {z : ℂ} (hz : z ∈ sq p h) :
    ‖u z - ⨍ w in sq p h, u w‖ ≤ (∫ y in Icc (p.im - h) (p.im + h), ‖fderiv ℝ u ⟨z.re, y⟩‖) +
      (2 * h)⁻¹ * ∫ w in sq p h, ‖fderiv ℝ u w‖ := by
  have hf := integrableOn_fderiv hu
  have hB := (integrable_prod hf).integral_prod_right
  obtain ⟨z1, z2⟩ := mem_sq.1 hz
  have hBi : IntegrableOn (fun w : ℂ => ∫ x in Icc (p.re - h) (p.re + h), ‖fderiv ℝ u ⟨x, w.im⟩‖) (sq p h) := by
    have h1 := hB.comp_snd (volume.restrict (Icc (p.re - h) (p.re + h)))
    rw [Measure.prod_restrict] at h1
    have := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).2 h1
    rwa [← sq_preimage] at this
  have h1 := norm_sub_mean (z := z) hh hu hBi (A := ∫ y in Icc (p.im - h) (p.im + h), ‖fderiv ℝ u ⟨z.re, y⟩‖) ?_
  · refine h1.trans (le_of_eq ?_)
    rw [integral_sq' hBi, integral_sq' hf]
    simp only [setIntegral_const, vol_Icc _ hh.le, smul_eq_mul]
    rw [integral_const_mul]; field_simp
  · intro w hw
    obtain ⟨w1, w2⟩ := mem_sq.1 hw
    have a1 := line_im (u := u) (x := z.re) (fun r hr => hu ⟨z.re, r⟩ (mem_sq.2 ⟨z1, hr⟩)) w2 z2
    have a2 := line_re (u := u) (y := w.im) (fun r hr => hu ⟨r, w.im⟩ (mem_sq.2 ⟨hr, w2⟩)) w1 z1
    have e : u z - u w = (u ⟨z.re, z.im⟩ - u ⟨z.re, w.im⟩) + (u ⟨z.re, w.im⟩ - u ⟨w.re, w.im⟩) := by simp
    rw [e]; exact (norm_add_le _ _).trans (add_le_add a1 a2)

/-! ## The inequality -/

/-- `h ∫_{−1}^1 g(a + h t) dt = ∫_{a−h}^{a+h} g`. -/
theorem integral_side (g : ℝ → ℝ) (a : ℝ) (hh : 0 < h) :
    h * ∫ t in (-1 : ℝ)..1, g (a + h * t) = ∫ x in Icc (a - h) (a + h), g x := by
  rw [intervalIntegral.mul_integral_comp_add_mul, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc,
    show a + h * -1 = a - h by ring, mul_one]

/-- One pair of sides. -/
theorem side_aux {v f : ℝ → ℝ} {a D : ℝ} (hh : 0 < h) (hv : ContinuousOn v (Icc (a - h) (a + h)))
    (hf : IntegrableOn f (Icc (a - h) (a + h))) (hD : ∫ x in Icc (a - h) (a + h), f x = D)
    (hvf : ∀ x ∈ Icc (a - h) (a + h), v x ≤ f x + (2 * h)⁻¹ * D) : h * ∫ t in (-1 : ℝ)..1, v (a + h * t) ≤ 2 * D := by
  rw [integral_side v a hh]
  have hc : IntegrableOn (fun _ : ℝ => (2 * h)⁻¹ * D) (Icc (a - h) (a + h)) := integrableOn_const (by simp)
  refine (setIntegral_mono_on (hv.integrableOn_compact isCompact_Icc) (hf.add hc) measurableSet_Icc hvf).trans (le_of_eq ?_)
  have e := integral_add (μ := volume.restrict (Icc (a - h) (a + h))) hf hc
  simp only [Pi.add_apply]
  rw [e, hD, setIntegral_const, vol_Icc _ hh.le, smul_eq_mul]
  field_simp; ring

/-- **`L¹` Poincaré and trace inequality** on the closed square `sq p h` of side `2h`: with the mean value `c` of `u`,
`Σ_k h ∫_{−1}^1 ‖u(p + h w_k(t)) − c‖ dt + (2h)⁻¹ ∫_{sq p h} ‖u − c‖ ≤ 10 ∫_{sq p h} ‖fderiv ℝ u‖`. -/
theorem poincare (hh : 0 < h) (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) :
    (∑ k : Fin 4, h * ∫ t in (-1 : ℝ)..1, ‖u (sidePt p h k t) - ⨍ w in sq p h, u w‖) +
      (2 * h)⁻¹ * ∫ z in sq p h, ‖u z - ⨍ w in sq p h, u w‖ ≤ 10 * ∫ z in sq p h, ‖fderiv ℝ u z‖ := by
  set c := ⨍ w in sq p h, u w with hc
  set D := ∫ z in sq p h, ‖fderiv ℝ u z‖ with hD
  have hf := integrableOn_fderiv hu
  have hA := (integrable_prod hf).integral_prod_right
  have hB := (integrable_prod hf).integral_prod_left
  have eA := integral_sq' hf
  have eB := integral_sq hf
  have hcont : ∀ z ∈ sq p h, ContinuousAt (fun z => ‖u z - c‖) z := fun z hz =>
    ((hu z hz).continuousAt.sub continuousAt_const).norm
  have hve : ∀ x ∈ ({p.re + h, p.re - h} : Set ℝ),
      h * ∫ t in (-1 : ℝ)..1, ‖u ⟨x, p.im + h * t⟩ - c‖ ≤ 2 * D := by
    intro x hx
    have hx' : x ∈ Icc (p.re - h) (p.re + h) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith
    refine side_aux (v := fun y => ‖u ⟨x, y⟩ - c‖) (a := p.im) hh (fun y hy => ?_) hA eA.symm fun y hy =>
      norm_sub_mean_le_re hh hu (z := ⟨x, y⟩) (mem_sq.2 ⟨hx', hy⟩)
    have h1 : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((hcont ⟨x, y⟩ (mem_sq.2 ⟨hx', hy⟩)).comp (f := fun y : ℝ => (⟨x, y⟩ : ℂ)) h1.continuousAt).continuousWithinAt
  have hho : ∀ y ∈ ({p.im + h, p.im - h} : Set ℝ),
      h * ∫ t in (-1 : ℝ)..1, ‖u ⟨p.re + h * t, y⟩ - c‖ ≤ 2 * D := by
    intro y hy
    have hy' : y ∈ Icc (p.im - h) (p.im + h) := by
      rcases hy with rfl | rfl <;> constructor <;> linarith
    refine side_aux (v := fun x => ‖u ⟨x, y⟩ - c‖) (a := p.re) hh (fun x hx => ?_) hB eB.symm fun x hx =>
      norm_sub_mean_le_im hh hu (z := ⟨x, y⟩) (mem_sq.2 ⟨hx, hy'⟩)
    have h1 : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hcont ⟨x, y⟩ (mem_sq.2 ⟨hx, hy'⟩)).comp (f := fun x : ℝ => (⟨x, y⟩ : ℂ)) h1.continuousAt).continuousWithinAt
  -- the interior
  have hint : ∫ z in sq p h, ‖u z - c‖ ≤ 4 * h * D := by
    have hg : IntegrableOn (fun z => ‖u z - c‖) (sq p h) := ((integrableOn_self hu).sub (integrableOn_c _)).norm
    have hk : IntegrableOn (fun _ : ℝ => (2 * h)⁻¹ * D) (Icc (p.im - h) (p.im + h)) := integrableOn_const (by simp)
    rw [integral_sq' hg]
    have h1 : ∀ y ∈ Icc (p.im - h) (p.im + h), ∫ x in Icc (p.re - h) (p.re + h), ‖u ⟨x, y⟩ - c‖ ≤
        2 * h * ((∫ x in Icc (p.re - h) (p.re + h), ‖fderiv ℝ u ⟨x, y⟩‖) + (2 * h)⁻¹ * D) := by
      intro y hy
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (p.re - h) (p.re + h))
        (f := fun x => ‖u ⟨x, y⟩ - c‖) (C := (∫ x in Icc (p.re - h) (p.re + h), ‖fderiv ℝ u ⟨x, y⟩‖) + (2 * h)⁻¹ * D)
        (by simp) (fun x hx => by
          rw [norm_norm]; exact norm_sub_mean_le_re hh hu (z := ⟨x, y⟩) (mem_sq.2 ⟨hx, hy⟩))
      rw [vol_Icc _ hh.le, mul_comm] at this
      exact (le_abs_self _).trans this
    refine (setIntegral_mono_on (integrable_prod hg).integral_prod_right ((hA.add hk).const_mul (2 * h))
      measurableSet_Icc h1).trans (le_of_eq ?_)
    rw [integral_const_mul]
    have e := integral_add (μ := volume.restrict (Icc (p.im - h) (p.im + h))) hA hk
    dsimp only at e
    simp only [Pi.add_apply]
    rw [e, ← eA, setIntegral_const, vol_Icc _ hh.le, smul_eq_mul]
    field_simp; ring
  have h5 : (2 * h)⁻¹ * ∫ z in sq p h, ‖u z - c‖ ≤ 2 * D := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have e0 : ∀ t : ℝ, sidePt p h 0 t = ⟨p.re + h, p.im + h * t⟩ := fun t => by apply Complex.ext <;> simp [sidePt]
  have e1 : ∀ t : ℝ, sidePt p h 1 t = ⟨p.re - h, p.im + h * t⟩ := fun t => by
    apply Complex.ext <;> simp [sidePt, sub_eq_add_neg]
  have e2 : ∀ t : ℝ, sidePt p h 2 t = ⟨p.re + h * t, p.im + h⟩ := fun t => by apply Complex.ext <;> simp [sidePt]
  have e3 : ∀ t : ℝ, sidePt p h 3 t = ⟨p.re + h * t, p.im - h⟩ := fun t => by
    apply Complex.ext <;> simp [sidePt, sub_eq_add_neg]
  rw [Fin.sum_univ_four]
  simp only [e0, e1, e2, e3]
  linarith [hve _ (Or.inl rfl), hve _ (Or.inr rfl), hho _ (Or.inl rfl), hho _ (Or.inr rfl)]

variable {J : ℕ}

theorem sqBox_eq (q : Sq J) : sqBox q = sq (centre q) ((1 / 2) ^ J) := by
  unfold sqBox sq; rw [div_pow, one_pow]

/-- **`L¹` Poincaré and trace inequality on a square of the grid**, in face coordinates; the boundary term is
`bdI q f` if `f (gnom q.1 z) = ‖u z − c‖`, since
`sPt q k t = gnom q.1 (sidePt (centre q) 2^{−J} k t)` by definition. -/
theorem poincare_sq (q : Sq J) (hu : ∀ z ∈ sqBox q, ContDiffAt ℝ 1 u z) :
    (∑ k : Fin 4, (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, ‖u (sidePt (centre q) ((1 / 2) ^ J) k t) - ⨍ w in sqBox q, u w‖) +
      (2 * (1 / 2) ^ J)⁻¹ * ∫ z in sqBox q, ‖u z - ⨍ w in sqBox q, u w‖ ≤ 10 * ∫ z in sqBox q, ‖fderiv ℝ u z‖ := by
  rw [sqBox_eq] at *
  exact poincare (by positivity) hu

end Paper3.SqrtLimit.S.Poin
