import SqrtLimit.S.Poincare
import SqrtLimit.S.Chart

/-!
# Node S, sub-node (T), part 1: traces in the plane

A square `sq p h`, a side `k`, the rays `ray k τ t = p + τ h w_k(t)` from the centre to the points of the side.
`flat_side`: if `G` is constant on the part `1 − 2/ν ≤ τ ≤ 1 − 1/ν` of the ray `t` with value `v t`, except for a set `bad` of
`t`, then `h ∫ ‖v − u‖` over the side is bounded by `16 (ν/h) ∫ ‖G − u‖` over the square `(1 − 1/ν)`, `32 ∫ ‖∇u‖` over the
collar of width `2h/ν`, and the length of `bad`. No Jacobian: `integral_comp_le`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal NNReal

namespace Paper3.SqrtLimit.S.Tr

open Poin (sq sidePt mem_sq)

/-- The direction `w_k(t)` of the side. -/
def w (k : Fin 4) (t : ℝ) : ℂ := (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k

/-- The points of the ray from `p` to the point `t` of the side `k`. -/
def ray (p : ℂ) (h : ℝ) (k : Fin 4) (τ t : ℝ) : ℂ := p + τ * (h * w k t)

theorem ray_one (p : ℂ) (h : ℝ) (k : Fin 4) (t : ℝ) : ray p h k 1 t = sidePt p h k t := by
  simp [ray, w, sidePt]

theorem fin4 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp

theorem ray_re (p : ℂ) (h τ t : ℝ) : (ray p h 0 τ t).re = p.re + h * τ ∧ (ray p h 1 τ t).re = p.re - h * τ ∧
    (ray p h 2 τ t).re = p.re + h * (τ * t) ∧ (ray p h 3 τ t).re = p.re + h * (τ * t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ray, w] <;> ring

theorem ray_im (p : ℂ) (h τ t : ℝ) : (ray p h 0 τ t).im = p.im + h * (τ * t) ∧ (ray p h 1 τ t).im = p.im + h * (τ * t) ∧
    (ray p h 2 τ t).im = p.im + h * τ ∧ (ray p h 3 τ t).im = p.im - h * τ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ray, w] <;> ring

theorem norm_w_le (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ‖w k t‖ ≤ 2 := by
  have h1 : |t| ≤ 1 := abs_le.2 ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rcases fin4 k with rfl | rfl | rfl | rfl <;> simp [w] <;> linarith

theorem ray_mem {p : ℂ} {h l τ t : ℝ} (hh : 0 < h) (k : Fin 4) (ht : t ∈ Icc (-1 : ℝ) 1) (h0 : 0 ≤ τ) (hl : τ ≤ l) :
    ray p h k τ t ∈ sq p (l * h) := by
  have a1 : |h * τ| ≤ l * h := by rw [abs_of_nonneg (by positivity), mul_comm]; gcongr
  have a2 : |h * (τ * t)| ≤ l * h := by
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg h0, mul_comm]
    have := abs_le.2 ht
    have : τ * |t| ≤ l * 1 := mul_le_mul hl this (abs_nonneg _) (h0.trans hl)
    rw [mul_one] at this; gcongr
  have a3 : |-(h * τ)| ≤ l * h := by rwa [abs_neg]
  obtain ⟨r0, r1, r2, r3⟩ := ray_re p h τ t
  obtain ⟨i0, i1, i2, i3⟩ := ray_im p h τ t
  rcases fin4 k with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩
  · rwa [r0, add_sub_cancel_left]
  · rwa [i0, add_sub_cancel_left]
  · rwa [r1, sub_sub_cancel_left]
  · rwa [i1, add_sub_cancel_left]
  · rwa [r2, add_sub_cancel_left]
  · rwa [i2, add_sub_cancel_left]
  · rwa [r3, add_sub_cancel_left]
  · rwa [i3, sub_sub_cancel_left]

/-- The map `(τ, t) ↦ ray τ t` expands distances. -/
theorem ray_expand {p : ℂ} {h : ℝ} (hh : 0 < h) (k : Fin 4) {x x' : ℂ} (h1 : 3 / 4 ≤ x.re)
    (h2' : x'.im ∈ Icc (-1 : ℝ) 1) :
    ‖x - x'‖ ≤ 4 / h * ‖ray p h k x.re x.im - ray p h k x'.re x'.im‖ := by
  set d := ray p h k x.re x.im - ray p h k x'.re x'.im with hd
  have hx' := abs_le.2 h2'
  -- the two coordinates
  have key : |h * (x.re - x'.re)| ≤ ‖d‖ ∧ |h * (x.re * x.im - x'.re * x'.im)| ≤ ‖d‖ := by
    have hr := Complex.abs_re_le_norm d
    have hi := Complex.abs_im_le_norm d
    rw [hd, Complex.sub_re] at hr
    rw [hd, Complex.sub_im] at hi
    rw [← hd] at hr hi
    obtain ⟨r0, r1, r2, r3⟩ := ray_re p h x.re x.im
    obtain ⟨i0, i1, i2, i3⟩ := ray_im p h x.re x.im
    obtain ⟨r0', r1', r2', r3'⟩ := ray_re p h x'.re x'.im
    obtain ⟨i0', i1', i2', i3'⟩ := ray_im p h x'.re x'.im
    rcases fin4 k with rfl | rfl | rfl | rfl
    · rw [r0, r0'] at hr; rw [i0, i0'] at hi
      exact ⟨by convert hr using 2; ring, by convert hi using 2; ring⟩
    · rw [r1, r1'] at hr; rw [i1, i1'] at hi
      exact ⟨by rw [← abs_neg]; convert hr using 2; ring, by convert hi using 2; ring⟩
    · rw [r2, r2'] at hr; rw [i2, i2'] at hi
      exact ⟨by convert hi using 2; ring, by convert hr using 2; ring⟩
    · rw [r3, r3'] at hr; rw [i3, i3'] at hi
      exact ⟨by rw [← abs_neg]; convert hi using 2; ring, by convert hr using 2; ring⟩
  obtain ⟨k1, k2⟩ := key
  set A := ‖d‖ / h with hA
  have hA0 : 0 ≤ A := by positivity
  rw [abs_mul, abs_of_pos hh, mul_comm, ← le_div_iff₀ hh, ← hA] at k1 k2
  have k3 : |x.im - x'.im| ≤ 8 / 3 * A := by
    have e : x.re * (x.im - x'.im) = (x.re * x.im - x'.re * x'.im) - x'.im * (x.re - x'.re) := by ring
    have h3 : |x.re * (x.im - x'.im)| ≤ A + 1 * A := by
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]; gcongr
    rw [abs_mul, abs_of_pos (by linarith)] at h3
    nlinarith [abs_nonneg (x.im - x'.im)]
  have h4 := Complex.norm_le_abs_re_add_abs_im (x - x')
  rw [Complex.sub_re, Complex.sub_im] at h4
  rw [show 4 / h * ‖d‖ = 4 * A by rw [hA]; ring]
  linarith

theorem measurable_ray (p : ℂ) (h : ℝ) (k : Fin 4) : Measurable fun x : ℂ => ray p h k x.re x.im := by
  have hw : Measurable (w k) := by
    have e : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Measurable fun t => (⟨f t, g t⟩ : ℂ) :=
      fun f g hf hg => (Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)).measurable
    rcases fin4 k with rfl | rfl | rfl | rfl
    · exact e _ _ continuous_const continuous_id
    · exact e _ _ continuous_const continuous_id
    · exact e _ _ continuous_id continuous_const
    · exact e _ _ continuous_id continuous_const
  unfold ray
  exact measurable_const.add ((Complex.measurable_ofReal.comp Complex.measurable_re).mul
    (measurable_const.mul (hw.comp Complex.measurable_im)))

/-! ## Integrals over rectangles -/

theorem integrable_rect {g : ℂ → ℝ} {A B : Set ℝ} (hg : IntegrableOn g (A ×ℂ B)) :
    Integrable (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) ((volume.restrict A).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding (f := fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) (s := A ×ˢ B)).1 hg

theorem integral_rect {g : ℂ → ℝ} {A B : Set ℝ} (hg : IntegrableOn g (A ×ℂ B)) :
    ∫ z in A ×ℂ B, g z = ∫ t in B, ∫ τ in A, g ⟨τ, t⟩ := by
  rw [← integral_prod_symm (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) (integrable_rect hg), Measure.prod_restrict]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun x : ℝ × ℝ => g ⟨x.1, x.2⟩) (A ×ˢ B)

theorem measurableSet_rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (A ×ℂ B) :=
  (Complex.measurable_re hA).inter (Complex.measurable_im hB)

/-- `integral_comp_le` for a function that is bounded on `S'` only. -/
theorem integral_comp_le' {S S' : Set ℂ} (hS : MeasurableSet S) (hS' : MeasurableSet S') (hf : volume S' ≠ ⊤) {T : ℂ → ℂ}
    (hT : Measurable T) {K : ℝ≥0} (hK : ∀ p ∈ S, ∀ p' ∈ S, ‖p - p'‖ ≤ K * ‖T p - T p'‖) (hm : ∀ p ∈ S, T p ∈ S')
    {G : ℂ → ℝ} (hG : Measurable G) (h0 : ∀ z, 0 ≤ G z) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ S', G z ≤ M) :
    IntegrableOn (fun p => G (T p)) S ∧ ∫ p in S, G (T p) ≤ K ^ 2 * ∫ z in S', G z := by
  have hG' : Measurable fun z => min (G z) M := hG.min measurable_const
  have h := integral_comp_le hf hT hK hm hG' (fun z => le_min (h0 z) hM0) (fun z => min_le_right _ M)
  have e1 : ∫ p in S, min (G (T p)) M = ∫ p in S, G (T p) :=
    setIntegral_congr_fun hS fun p hp => min_eq_left (hM _ (hm p hp))
  have e2 : ∫ z in S', min (G z) M = ∫ z in S', G z := setIntegral_congr_fun hS' fun z hz => min_eq_left (hM z hz)
  rw [e1, e2] at h
  refine ⟨?_, h⟩
  -- the volume of `S` is finite
  have hfin : volume S ≠ ⊤ := by
    have hinj : InjOn T S := by
      intro p hp p' hp' e
      have := hK p hp p' hp'
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    let g := Function.invFunOn T S
    have hg : ∀ p ∈ S, g (T p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
    have hL : LipschitzOnWith K g (T '' S) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
      rw [hg p hp, hg p' hp', dist_eq_norm, dist_eq_norm]; exact hK p hp p' hp'
    have e : g '' (T '' S) = S := by
      rw [image_image]
      ext p; constructor
      · rintro ⟨p', hp', rfl⟩; dsimp only; rw [hg p' hp']; exact hp'
      · intro hp; exact ⟨p, hp, hg p hp⟩
    have h1 := volume_image_lip hL
    rw [e] at h1
    refine (h1.trans_lt (ENNReal.mul_lt_top (by simp) ((measure_mono ?_).trans_lt hf.lt_top))).ne
    rintro _ ⟨p, hp, rfl⟩; exact hm p hp
  refine Measure.integrableOn_of_bounded (M := M) hfin (hG.comp hT).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [Real.norm_of_nonneg (h0 _)]; exact hM _ (hm p hp)

/-! ## The trace on a side -/

/-- **Trace on a side.** -/
theorem flat_side {p : ℂ} {h ν M M' : ℝ} (hh : 0 < h) (hν : 8 ≤ ν) (k : Fin 4) {u G : ℂ → ℂ} {v : ℝ → ℂ} {bad : Set ℝ}
    {S₂ : Set ℂ} (hu : ∀ z ∈ sq p h, ContDiffAt ℝ 1 u z) (hum : Measurable u) (huM : ∀ z, ‖u z‖ ≤ M)
    (hGm : Measurable G) (hG1 : ∀ z, ‖G z‖ ≤ 1) (hvm : Measurable v) (hv1 : ∀ t, ‖v t‖ ≤ 1) (hbad : MeasurableSet bad)
    (hGv : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ bad → ∀ τ ∈ Icc (1 - 2 / ν) (1 - 1 / ν), G (ray p h k τ t) = v t)
    (hS₂ : MeasurableSet S₂) (hS₂' : volume S₂ ≠ ⊤) (hS₂m : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Icc (1 - 2 / ν) 1, ray p h k τ t ∈ S₂)
    (hM' : ∀ z ∈ S₂, ‖fderiv ℝ u z‖ ≤ M') :
    h * ∫ t in (-1 : ℝ)..1, ‖v t - u (sidePt p h k t)‖ ≤ (1 + M) * (h * ∫ t in (-1 : ℝ)..1, bad.indicator (1 : ℝ → ℝ) t) +
      16 * (ν / h) * (∫ z in sq p ((1 - 1 / ν) * h), ‖G z - u z‖) + 32 * ∫ z in S₂, ‖fderiv ℝ u z‖ := by
  have hν0 : 0 < ν := by linarith
  have hi : 1 / ν ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hν
  have hi0 : 0 < 1 / ν := by positivity
  have e2 : 2 / ν = 2 * (1 / ν) := by ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (huM 0)
  have hBm : MeasurableSet (Icc (-1 : ℝ) 1) := measurableSet_Icc
  set I := Icc (1 - 2 / ν) (1 - 1 / ν) with hI
  set I' := Icc (1 - 2 / ν) 1 with hI'
  set B := Icc (-1 : ℝ) 1 with hB
  have hII : I ⊆ I' := Icc_subset_Icc_right (by linarith)
  let K : ℝ≥0 := ⟨4 / h, by positivity⟩
  have hK2 : (K : ℝ) ^ 2 = 16 / h ^ 2 := by change (4 / h) ^ 2 = _; rw [div_pow]; norm_num
  have hTm := measurable_ray p h k
  have hexp : ∀ S : Set ℂ, S ⊆ I' ×ℂ B → ∀ x ∈ S, ∀ x' ∈ S,
      ‖x - x'‖ ≤ K * ‖ray p h k x.re x.im - ray p h k x'.re x'.im‖ := by
    intro S hS x hx x' hx'
    exact ray_expand hh k (by have := (hS hx).1.1; linarith) (hS hx').2
  have hsubI : I ×ℂ B ⊆ I' ×ℂ B := fun x hx => ⟨hII hx.1, hx.2⟩
  -- the two area integrals
  have hF1m : Measurable fun z => ‖G z - u z‖ := (hGm.sub hum).norm
  have hF1b : ∀ z, ‖G z - u z‖ ≤ 1 + M := fun z => (norm_sub_le _ _).trans (add_le_add (hG1 z) (huM z))
  obtain ⟨i1, b1⟩ := integral_comp_le' (S := I ×ℂ B) (S' := sq p ((1 - 1 / ν) * h))
    (measurableSet_rect measurableSet_Icc hBm) (Poin.isCompact_sq _ _).measurableSet
    ((Poin.isCompact_sq p _).measure_lt_top (μ := volume)).ne hTm (hexp _ hsubI)
    (fun x hx => ray_mem hh k hx.2 (by have := hx.1.1; linarith) hx.1.2) hF1m (fun _ => norm_nonneg _)
    (by linarith : (0 : ℝ) ≤ 1 + M) (fun z _ => hF1b z)
  have hF2m : Measurable fun z => ‖fderiv ℝ u z‖ := (measurable_fderiv ℝ u).norm
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' _ (hS₂m 0 (by constructor <;> norm_num) 1 ⟨by linarith, le_rfl⟩))
  obtain ⟨i2, b2⟩ := integral_comp_le' (S := I' ×ℂ B) (S' := S₂) (measurableSet_rect measurableSet_Icc hBm) hS₂ hS₂' hTm
    (hexp _ subset_rfl) (fun x hx => hS₂m _ hx.2 _ hx.1) hF2m (fun _ => norm_nonneg _) hM'0 hM'
  rw [integral_rect i1, hK2] at b1
  rw [integral_rect i2, hK2] at b2
  have j1 := (integrable_rect i1).integral_prod_right
  have j2 := (integrable_rect i2).integral_prod_right
  dsimp only at j1 j2 b1 b2
  set Φ : ℝ → ℝ := fun t => ∫ τ in I, ‖G (ray p h k τ t) - u (ray p h k τ t)‖ with hΦ
  set Γ : ℝ → ℝ := fun t => ∫ τ in I', ‖fderiv ℝ u (ray p h k τ t)‖ with hΓ
  have hsm : Measurable fun t => sidePt p h k t := by
    have : Measurable fun t : ℝ => ray p h k ((⟨1, t⟩ : ℂ).re) ((⟨1, t⟩ : ℂ).im) :=
      hTm.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    simpa only [ray_one] using this
  have hray : ∀ t ∈ B, ∀ τ ∈ I', ContDiffAt ℝ 1 u (ray p h k τ t) := fun t ht τ hτ => by
    have := ray_mem (p := p) (l := 1) hh k ht (by have := hτ.1; linarith) hτ.2
    rw [one_mul] at this; exact hu _ this
  -- the pointwise bound
  have hpt : ∀ t ∈ B, ‖v t - u (sidePt p h k t)‖ ≤ (1 + M) * bad.indicator (1 : ℝ → ℝ) t + ν * Φ t + 2 * h * Γ t := by
    intro t ht
    have hΦ0 : 0 ≤ Φ t := integral_nonneg fun _ => norm_nonneg _
    have hΓ0 : 0 ≤ Γ t := integral_nonneg fun _ => norm_nonneg _
    by_cases hb : t ∈ bad
    · rw [indicator_of_mem hb]
      have : ‖v t - u (sidePt p h k t)‖ ≤ 1 + M := (norm_sub_le _ _).trans (add_le_add (hv1 t) (huM _))
      have h3 : 0 ≤ ν * Φ t := by positivity
      have h4 : 0 ≤ 2 * h * Γ t := by positivity
      simp only [Pi.one_apply, mul_one]; linarith
    rw [indicator_of_notMem hb, mul_zero, zero_add]
    have hray' : ∀ τ ∈ I', ‖u (sidePt p h k t) - u (ray p h k τ t)‖ ≤ 2 * h * Γ t := by
      intro τ hτ
      have h1 := Poin.seg (u := u) (z := p) (d := h * w k t) (a := 1 - 2 / ν) (b := 1) (hray t ht) hτ
        (⟨by linarith, le_rfl⟩ : (1 : ℝ) ∈ Icc (1 - 2 / ν) 1)
      rw [← ray_one]
      refine h1.trans ?_
      change ‖(h : ℂ) * w k t‖ * Γ t ≤ _
      gcongr
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_comm]
      gcongr; exact norm_w_le k ht
    have hle : ∀ τ ∈ I, ‖v t - u (sidePt p h k t)‖ - 2 * h * Γ t ≤ ‖G (ray p h k τ t) - u (ray p h k τ t)‖ := by
      intro τ hτ
      rw [hGv t ht hb τ hτ]
      have h1 := hray' τ (hII hτ)
      rw [norm_sub_rev] at h1
      have h2 := norm_add_le (v t - u (ray p h k τ t)) (u (ray p h k τ t) - u (sidePt p h k t))
      rw [sub_add_sub_cancel] at h2
      linarith
    have hint : IntegrableOn (fun τ => ‖G (ray p h k τ t) - u (ray p h k τ t)‖) I := by
      have hT2 : Measurable fun τ : ℝ => ray p h k τ t :=
        hTm.comp (g := fun x : ℂ => ray p h k x.re x.im) (f := fun τ : ℝ => (⟨τ, t⟩ : ℂ))
          (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).measurable
      refine Measure.integrableOn_of_bounded (M := 1 + M) (by simp [hI]) (hF1m.comp hT2).aestronglyMeasurable
        (Eventually.of_forall fun τ => ?_)
      rw [norm_norm]; exact hF1b _
    have h5 := setIntegral_mono_on (integrableOn_const (by simp [hI])) hint measurableSet_Icc hle
    have hvI : volume.real I = 1 / ν := by
      rw [measureReal_def, hI, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [setIntegral_const, hvI, smul_eq_mul, one_div, inv_mul_le_iff₀ hν0] at h5
    linarith
  -- integrate in `t`
  have k1 : IntegrableOn (fun t => (1 + M) * bad.indicator (1 : ℝ → ℝ) t) B :=
    ((integrableOn_const (C := (1 : ℝ)) (by simp [hB])).indicator hbad).const_mul _
  have k2 : IntegrableOn (fun t => ν * Φ t) B := j1.const_mul ν
  have k3 : IntegrableOn (fun t => 2 * h * Γ t) B := j2.const_mul (2 * h)
  have k4 : IntegrableOn (fun t => ‖v t - u (sidePt p h k t)‖) B := by
    refine Measure.integrableOn_of_bounded (M := 1 + M) (by simp [hB]) (hvm.sub (hum.comp hsm)).norm.aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (hv1 _) (huM _))
  have k12 : IntegrableOn (fun t => (1 + M) * bad.indicator (1 : ℝ → ℝ) t + ν * Φ t) B := k1.add k2
  have h6 := setIntegral_mono_on k4 (k12.add k3) hBm hpt
  simp only [Pi.add_apply] at h6
  rw [integral_add k12 k3, integral_add k1 k2, integral_const_mul, integral_const_mul, integral_const_mul] at h6
  have eB : ∀ f : ℝ → ℝ, ∫ t in (-1 : ℝ)..1, f t = ∫ t in B, f t := fun f => by
    rw [intervalIntegral.integral_of_le (by norm_num), hB, integral_Icc_eq_integral_Ioc]
  rw [eB, eB]
  calc _ ≤ h * ((1 + M) * (∫ t in B, bad.indicator (1 : ℝ → ℝ) t) +
        ν * (16 / h ^ 2 * ∫ z in sq p ((1 - 1 / ν) * h), ‖G z - u z‖) + 2 * h * (16 / h ^ 2 * ∫ z in S₂, ‖fderiv ℝ u z‖)) := by
        refine mul_le_mul_of_nonneg_left (h6.trans ?_) hh.le
        gcongr
    _ = _ := by field_simp; ring

end Paper3.SqrtLimit.S.Tr
