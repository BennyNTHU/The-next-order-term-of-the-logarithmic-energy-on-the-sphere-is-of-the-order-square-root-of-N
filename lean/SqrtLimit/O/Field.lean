import SqrtLimit.O.Chart

/-!
# Node O, part 6: the fields `W`, `H` and the measure `e`

`faceFn X x f d` is `f t` for the good face `t` chosen by `latDir` at `x`, and `d` if there is none. With
`Af t, Bf t` the coefficients of the affine map of `t` onto the unit triangle:

* `Wf = conj (A⁶)` and `Hf = conj (H⁰(A, B))` on the disk of radius `R`, `1` and `0` where there is no good face;
* `dens = |ε_t|² + 1_{dist(·, bad faces) < 2} + (ρ(R + 10))⁴`, and `eM = dens dz` on the disk.

Pointwise bounds: `face_ab`, `Wf_sq`, `Hf_sq`, `Wf_dir`.
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)

variable {N : ℕ}

/-! ## The chosen face -/

/-- There is a good face over `x`. -/
def Qg (X : Configuration N) (x : Space) : Prop :=
  ∃ t ∈ T (Zc X), triSq (Zc X) t ≤ etaS ^ 2 ∧ x ∈ region (Zc X) t

/-- `f` at the face chosen by `latDir`. -/
def faceFn {β : Type*} (X : Configuration N) (x : Space) (f : Fin N × Fin N × Fin N → β) (d : β) : β :=
  if h : Qg X x then f h.choose else d

theorem latDir_eq (X : Configuration N) (x : Space) :
    latDir X x = faceFn X x (fun t => (rhoN N)⁻¹ • (Zc X t.2.1 - Zc X t.1)) 0 := by
  by_cases h : Qg X x
  · have h' := h
    unfold Qg at h'
    unfold latDir faceFn
    rw [dif_pos h, dif_pos h']
  · have h' := h
    unfold Qg at h'
    unfold latDir faceFn
    rw [dif_neg h, dif_neg h']

theorem faceFn_cases {β : Type*} (X : Configuration N) (x : Space) :
    (∃ t ∈ T (Zc X), triSq (Zc X) t ≤ etaS ^ 2 ∧ x ∈ region (Zc X) t ∧
      ∀ (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X x f d = f t) ∨
    (¬ Qg X x ∧ ∀ (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X x f d = d) := by
  by_cases h : Qg X x
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact Or.inl ⟨h.choose, h1, h2, h3, fun f d => dif_pos h⟩
  · exact Or.inr ⟨h, fun f d => dif_neg h⟩

/-- The same face for all functions at once. -/
theorem faceFn_cases' (X : Configuration N) (x : Space) :
    (∃ t ∈ T (Zc X), triSq (Zc X) t ≤ etaS ^ 2 ∧ x ∈ region (Zc X) t ∧
      ∀ {β : Type} (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X x f d = f t) ∨
    (¬ Qg X x ∧ ∀ {β : Type} (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X x f d = d) := by
  by_cases h : Qg X x
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact Or.inl ⟨h.choose, h1, h2, h3, fun f d => dif_pos h⟩
  · exact Or.inr ⟨h, fun f d => dif_neg h⟩

/-- The chart as a map to points. -/
def gP (N : ℕ) (F : Frame) (z : ℂ) : Point :=
  ⟨chartPt N F z, mem_sphere_zero_iff_norm.mpr (gnomF_norm F _)⟩

theorem gP_continuous (F : Frame) : Continuous (gP N F) := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous (gnomF F) := (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => by
    rw [dist_eq_norm, dist_eq_norm]; simpa using SqrtUpper.A3.Defect.gnomF_lip F p p').continuous
  exact this.comp (by fun_prop)

/-- The part of the plane over the face `t`. -/
def Kt (X : Configuration N) (F : Frame) (t : Fin N × Fin N × Fin N) : Set ℂ :=
  {z | chartPt N F z ∈ region (Zc X) t}

theorem isClosed_Kt {X : Configuration N} (hZ : HullConfig (Zc X)) (F : Frame) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T (Zc X)) : IsClosed (Kt X F t) :=
  (isClosed_regionP hZ ht).preimage (gP_continuous F)

theorem faceFn_measurable {β : Type*} [MeasurableSpace β] {X : Configuration N} (hZ : HullConfig (Zc X))
    (F : Frame) (f : Fin N × Fin N × Fin N → β) (d : β) :
    Measurable fun z : ℂ => faceFn X (chartPt N F z) f d := by
  let p : ℂ → (Fin N × Fin N × Fin N → Prop) := fun z t =>
    t ∈ T (Zc X) ∧ triSq (Zc X) t ≤ etaS ^ 2 ∧ chartPt N F z ∈ region (Zc X) t
  let g : (Fin N × Fin N × Fin N → Prop) → β := fun q => if h : ∃ t, q t then f h.choose else d
  have hp : Measurable p := by
    refine measurable_pi_iff.mpr fun t => ?_
    refine measurable_to_prop ?_
    by_cases h : t ∈ T (Zc X) ∧ triSq (Zc X) t ≤ etaS ^ 2
    · have : (fun z => p z t) ⁻¹' {True} = Kt X F t := by
        ext z; simp [p, h.1, h.2, Kt]
      rw [this]; exact (isClosed_Kt hZ F h.1).measurableSet
    · have : (fun z => p z t) ⁻¹' {True} = ∅ := by
        ext z; simp [p]; intro h1 h2; exact absurd ⟨h1, h2⟩ h
      rw [this]; exact MeasurableSet.empty
  have hg : Measurable g := measurable_of_countable g
  have he : (fun z : ℂ => faceFn X (chartPt N F z) f d) = g ∘ p := by
    funext z
    by_cases h : Qg X (chartPt N F z)
    · have h' : ∃ t, p z t := h
      rw [Function.comp_apply]; simp only [g]
      rw [dif_pos h']; exact dif_pos h
    · have h' : ¬ ∃ t, p z t := h
      rw [Function.comp_apply]; simp only [g]
      rw [dif_neg h']; exact dif_neg h
  rw [he]
  exact hg.comp hp

/-! ## The fields -/

def Af (X : Configuration N) (F : Frame) (t : Fin N × Fin N × Fin N) : ℂ :=
  aC (Pc X F t.2.1 - Pc X F t.1) (Pc X F t.2.2 - Pc X F t.1)
def Bf (X : Configuration N) (F : Frame) (t : Fin N × Fin N × Fin N) : ℂ :=
  bC (Pc X F t.2.1 - Pc X F t.1) (Pc X F t.2.2 - Pc X F t.1)

def Wf (X : Configuration N) (F : Frame) (R : ℝ) (z : ℂ) : ℂ :=
  if z ∈ ball (0 : ℂ) R then faceFn X (chartPt N F z) (fun t => conj (Af X F t ^ 6)) 1 else 1
def Hf (X : Configuration N) (F : Frame) (R : ℝ) (i j : Fin 2) (z : ℂ) : ℂ :=
  if z ∈ ball (0 : ℂ) R then faceFn X (chartPt N F z) (fun t => conj (H0 (Af X F t) (Bf X F t) i j)) 0 else 0

/-- The neighbourhood of the bad faces. -/
def nbS (X : Configuration N) (F : Frame) : Set ℂ := ⋃ t ∈ badTris (Zc X), thickening 2 (Kt X F t)

def dens (X : Configuration N) (F : Frame) (R : ℝ) (z : ℂ) : ℝ :=
  faceFn X (chartPt N F z) (fun t => triSq (Zc X) t) 0 + (nbS X F).indicator 1 z + th N R ^ 4

/-- The measure `e`. -/
def eM (X : Configuration N) (F : Frame) (R : ℝ) : Measure ℂ :=
  (volume.restrict (ball 0 R)).withDensity fun z => ENNReal.ofReal (dens X F R z)

theorem isOpen_nbS (X : Configuration N) (F : Frame) : IsOpen (nbS X F) :=
  isOpen_biUnion fun _ _ => isOpen_thickening

theorem Wf_measurable {X : Configuration N} (hZ : HullConfig (Zc X)) (F : Frame) (R : ℝ) :
    Measurable (Wf X F R) :=
  Measurable.ite measurableSet_ball (faceFn_measurable hZ F _ _) measurable_const
theorem Hf_measurable {X : Configuration N} (hZ : HullConfig (Zc X)) (F : Frame) (R : ℝ) (i j : Fin 2) :
    Measurable (Hf X F R i j) :=
  Measurable.ite measurableSet_ball (faceFn_measurable hZ F _ _) measurable_const
theorem dens_measurable {X : Configuration N} (hZ : HullConfig (Zc X)) (F : Frame) (R : ℝ) :
    Measurable (dens X F R) :=
  ((faceFn_measurable hZ F _ _).add (measurable_one.indicator (isOpen_nbS X F).measurableSet)).add
    measurable_const

theorem dens_bounds {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (z : ℂ) :
    0 ≤ dens X F R z ∧ dens X F R z ≤ 3 := by
  have h1 : 0 ≤ faceFn X (chartPt N F z) (fun t => triSq (Zc X) t) 0 ∧
      faceFn X (chartPt N F z) (fun t => triSq (Zc X) t) 0 ≤ 1 := by
    rcases faceFn_cases' X (chartPt N F z) with ⟨t, -, hg, -, he⟩ | ⟨-, he⟩
    · rw [he]
      exact ⟨triSq_nonneg _ _, hg.trans (by unfold etaS; norm_num)⟩
    · rw [he]; norm_num
  have h2 : 0 ≤ (nbS X F).indicator (1 : ℂ → ℝ) z ∧ (nbS X F).indicator (1 : ℂ → ℝ) z ≤ 1 := by
    by_cases h : z ∈ nbS X F
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]; norm_num
  have h3 : th N R ^ 4 ≤ 1 :=
    pow_le_one₀ c.th_nonneg (le_trans c.hRρ (by norm_num))
  have h4 : 0 ≤ th N R ^ 4 := pow_nonneg c.th_nonneg 4
  unfold dens
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem dens_integrableOn {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {S : Set ℂ}
    (hS : S ⊆ ball 0 R) : IntegrableOn (dens X F R) S := by
  refine Measure.integrableOn_of_bounded (M := 3) ?_ (dens_measurable c.hZ F R).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((measure_mono hS).trans_lt measure_ball_lt_top).ne
  · rw [Real.norm_of_nonneg (dens_bounds c F z).1]; exact (dens_bounds c F z).2

theorem eM_real {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {S : Set ℂ}
    (hS : S ⊆ ball 0 R) (hm : MeasurableSet S) : (eM X F R).real S = ∫ z in S, dens X F R z := by
  unfold eM
  rw [measureReal_def, withDensity_apply _ hm, Measure.restrict_restrict hm, Set.inter_eq_left.mpr hS,
    ← ofReal_integral_eq_lintegral_ofReal (dens_integrableOn c F hS)
      (Filter.Eventually.of_forall fun z => (dens_bounds c F z).1), ENNReal.toReal_ofReal]
  exact integral_nonneg fun z => (dens_bounds c F z).1

theorem eM_finite {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) : IsFiniteMeasure (eM X F R) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (dens_integrableOn c F subset_rfl).2

/-- Domination by the density gives a bound by `e`. -/
theorem le_eM {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {S : Set ℂ}
    (hS : S ⊆ ball 0 R) (hm : MeasurableSet S) {f : ℂ → ℝ} {C : ℝ} (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ z ∈ ball (0 : ℂ) R, f z ≤ C * dens X F R z) : ∫ z in S, f z ≤ C * (eM X F R).real S := by
  rw [eM_real c F hS hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall h0) ((dens_integrableOn c F hS).const_mul C) ?_
  exact (ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall fun z hz => h z (hS hz))

/-! ## Pointwise bounds -/

/-- `d₁, d₂` with nearly unit sides are independent. -/
theorem crs_ne {E : ℝ} (hE : E ≤ 1 / 8) {d₁ d₂ : ℂ} (h1 : |‖d₁‖ ^ 2 - 1| ≤ E) (h2 : |‖d₂‖ ^ 2 - 1| ≤ E)
    (h3 : |‖d₂ - d₁‖ ^ 2 - 1| ≤ E) : crs d₁ d₂ ≠ 0 := by
  intro h0
  simp only [← Complex.normSq_eq_norm_sq] at h1 h2 h3
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp h3
  set D := d₁.re * d₂.re + d₁.im * d₂.im with hD
  have e1 : Complex.normSq (d₂ - d₁) = Complex.normSq d₁ + Complex.normSq d₂ - 2 * D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hD]; ring
  have e2 : D ^ 2 = Complex.normSq d₁ * Complex.normSq d₂ := by
    have : D ^ 2 + crs d₁ d₂ ^ 2 = Complex.normSq d₁ * Complex.normSq d₂ := by
      simp only [Complex.normSq_apply, hD, crs]; ring
    rw [h0] at this; linarith
  have h4 : |D| ≤ 7 / 10 := by rw [abs_le]; constructor <;> linarith
  have h5 : D ^ 2 ≤ (7 / 10) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h6 : (7 / 8) * (7 / 8) ≤ Complex.normSq d₁ * Complex.normSq d₂ := by gcongr <;> linarith
  rw [e2] at h5; linarith

section Face

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
  (ht : t ∈ T (Zc X)) (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R + 5) (hK : z ∈ Kt X F t)
include c ht hg hz hK

theorem face_ab : crs (Pc X F t.2.1 - Pc X F t.1) (Pc X F t.2.2 - Pc X F t.1) ≠ 0 ∧
    7 / 10 ≤ |crs (Pc X F t.2.1 - Pc X F t.1) (Pc X F t.2.2 - Pc X F t.1)| ∧
    ‖Bf X F t‖ ≤ 3 * Et X R t ∧ |‖Af X F t‖ ^ 2 - 1| ≤ 3 * Et X R t ∧
    ∀ i j, MemT i t → MemT j t → i ≠ j →
      (Af X F t * (Pc X F j - Pc X F i) + Bf X F t * conj (Pc X F j - Pc X F i)) ^ 6 = 1 := by
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  obtain ⟨-, hE, -⟩ := Et_le c hg
  have h1 := (side c F hg hz hK (memT_fst t) (memT_snd t) l1.ne).1
  have h2 := (side c F hg hz hK (memT_fst t) (memT_thd t) (l1.trans l2).ne).1
  have h3 := (side c F hg hz hK (memT_snd t) (memT_thd t) l2.ne).1
  have e3 : (Pc X F t.2.2 - Pc X F t.1) - (Pc X F t.2.1 - Pc X F t.1) = Pc X F t.2.2 - Pc X F t.2.1 := by ring
  rw [← e3] at h3
  have hc := crs_ne hE h1 h2 h3
  obtain ⟨g1, g2, g3⟩ := ab_bounds hE h1 h2 h3 hc
  obtain ⟨e1, e2, e4⟩ := ab_edges hc
  rw [e3] at e4
  refine ⟨hc, g3, g1, g2, ?_⟩
  have flip : ∀ i j, (Af X F t * (Pc X F j - Pc X F i) + Bf X F t * conj (Pc X F j - Pc X F i)) ^ 6 = 1 →
      (Af X F t * (Pc X F i - Pc X F j) + Bf X F t * conj (Pc X F i - Pc X F j)) ^ 6 = 1 := by
    intro i j h
    rw [← h, ← neg_sub (Pc X F j) (Pc X F i), map_neg]; ring
  intro i j hi hj hij
  rcases memT_cases hi with rfl | rfl | rfl <;> rcases memT_cases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact e1
  · exact e2
  · exact flip _ _ e1
  · exact absurd rfl hij
  · exact e4
  · exact flip _ _ e2
  · exact flip _ _ e4
  · exact absurd rfl hij

theorem face_A_norm : ‖Af X F t‖ ≤ 6 / 5 := by
  obtain ⟨-, -, -, h, -⟩ := face_ab c F ht hg hz hK
  obtain ⟨-, hE, -⟩ := Et_le c hg
  have := (abs_le.mp h).2
  nlinarith [norm_nonneg (Af X F t)]

theorem face_W : |‖conj (Af X F t ^ 6)‖ - 1| ≤ 15 * Et X R t := by
  obtain ⟨-, -, -, h, -⟩ := face_ab c F ht hg hz hK
  obtain ⟨-, hE, -⟩ := Et_le c hg
  rw [RCLike.norm_conj, norm_pow]
  set x := ‖Af X F t‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 11 / 8 := by linarith [(abs_le.mp h).2]
  have e : ‖Af X F t‖ ^ 6 - 1 = (x - 1) * (x ^ 2 + x + 1) := by rw [hx]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + x + 1)]
  calc |x - 1| * (x ^ 2 + x + 1) ≤ (3 * Et X R t) * 5 := by
        have := (Et_le c hg).1
        gcongr
        nlinarith
    _ = _ := by ring

theorem face_H (i j : Fin 2) : ‖conj (H0 (Af X F t) (Bf X F t) i j)‖ ≤ 3000 * Et X R t := by
  obtain ⟨-, -, hb, h, -⟩ := face_ab c F ht hg hz hK
  rw [RCLike.norm_conj]
  exact (H0_norm ((face_A_norm c F ht hg hz hK).trans (by norm_num)) hb h i j).trans (le_of_eq (by ring))

/-- `W` against the direction of the chord `x_{t₂} − x_{t₁}`. -/
theorem face_dir : ‖conj (Af X F t ^ 6) - (pln F (Zc X t.2.1 - Zc X t.1) / (rhoN N : ℂ)) ^ 6‖ ≤
    3000 * Et X R t := by
  obtain ⟨-, -, hb, -, he⟩ := face_ab c F ht hg hz hK
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  obtain ⟨hE0, hE, -⟩ := Et_le c hg
  obtain ⟨h1, h2⟩ := side c F hg hz hK (memT_fst t) (memT_snd t) l1.ne
  change _ ≤ Et X R t at h1
  have h3 := he _ _ (memT_fst t) (memT_snd t) l1.ne
  have hA := face_A_norm c F ht hg hz hK
  set a := Af X F t
  set b := Bf X F t
  set d := Pc X F t.2.1 - Pc X F t.1
  set d' := pln F (Zc X t.2.1 - Zc X t.1) / (rhoN N : ℂ)
  set E := Et X R t with hEdef
  have hθE : 6 * th N R ^ 2 ≤ E := by
    rw [hEdef]; unfold Et; have := Real.sqrt_nonneg (triSq (Zc X) t); linarith
  set y := ‖d‖ ^ 2 with hy
  have hy1 : y ≤ 9 / 8 := by linarith [(abs_le.mp h1).2]
  have hy0 : 0 ≤ y := by positivity
  have hd : ‖d‖ ≤ 11 / 10 := by nlinarith [norm_nonneg d]
  have k1 := a_pow_edge h3 (by
    calc ‖b‖ * ‖d‖ ≤ (3 * E) * (11 / 10) := by gcongr
      _ ≤ 1 := by linarith)
  have k2 : ‖a ^ 6 * d ^ 6 - 1‖ ≤ 210 * E := by
    refine k1.trans ?_
    calc 63 * (‖b‖ * ‖d‖) ≤ 63 * ((3 * E) * (11 / 10)) := by gcongr
      _ ≤ _ := by linarith
  have e1 : conj (a ^ 6) - d ^ 6 = conj (a ^ 6) * ((1 - y ^ 6 : ℝ) : ℂ) + d ^ 6 * conj (a ^ 6 * d ^ 6 - 1) := by
    have : ((y : ℝ) : ℂ) = d * conj d := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rw [this]
    simp only [map_sub, map_mul, map_pow, map_one]; ring
  have k3 : ‖conj (a ^ 6)‖ ≤ 3 := by
    rw [RCLike.norm_conj, norm_pow]
    calc ‖a‖ ^ 6 ≤ (6 / 5) ^ 6 := by gcongr
      _ ≤ 3 := by norm_num
  have k4 : ‖d ^ 6‖ ≤ 2 := by
    rw [norm_pow]
    calc ‖d‖ ^ 6 ≤ (11 / 10) ^ 6 := by gcongr
      _ ≤ 2 := by norm_num
  have k5 : |1 - y ^ 6| ≤ 20 * E := by
    have e : 1 - y ^ 6 = -((y - 1) * (y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1), mul_comm]
    gcongr
    calc y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 ≤
          (9 / 8) ^ 5 + (9 / 8) ^ 4 + (9 / 8) ^ 3 + (9 / 8) ^ 2 + 9 / 8 + 1 := by gcongr
      _ ≤ 20 := by norm_num
  have k6 : ‖conj (a ^ 6) - d ^ 6‖ ≤ 480 * E := by
    rw [e1]
    calc _ ≤ ‖conj (a ^ 6)‖ * |1 - y ^ 6| + ‖d ^ 6‖ * ‖a ^ 6 * d ^ 6 - 1‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj (a ^ 6 * d ^ 6 - 1)]
      _ ≤ 3 * (20 * E) + 2 * (210 * E) := by gcongr
      _ = _ := by ring
  have k7 : ‖d' - d‖ ≤ E := h2.trans (by nlinarith [sq_nonneg (th N R)])
  have hd' : ‖d'‖ ≤ 2 := by
    calc ‖d'‖ = ‖(d' - d) + d‖ := by ring_nf
      _ ≤ ‖d' - d‖ + ‖d‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have k8 : ‖d ^ 6 - d' ^ 6‖ ≤ 192 * E := by
    have e : d ^ 6 - d' ^ 6 = -(d' - d) * (d ^ 5 + d ^ 4 * d' + d ^ 3 * d' ^ 2 + d ^ 2 * d' ^ 3 + d * d' ^ 4 + d' ^ 5) := by
      ring
    have hd2 : ‖d‖ ≤ 2 := hd.trans (by norm_num)
    have k : ∀ m n : ℕ, m + n = 5 → ‖d ^ m * d' ^ n‖ ≤ 32 := by
      intro m n h
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖d‖ ^ m * ‖d'‖ ^ n ≤ 2 ^ m * 2 ^ n := by gcongr
        _ = 32 := by rw [← pow_add, h]; norm_num
    rw [e, norm_mul, norm_neg, mul_comm]
    gcongr
    have q1 := k 5 0 rfl
    have q2 := k 4 1 rfl
    have q3 := k 3 2 rfl
    have q4 := k 2 3 rfl
    have q5 := k 1 4 rfl
    have q6 := k 0 5 rfl
    simp only [pow_zero, pow_one, one_mul, mul_one] at q1 q2 q3 q4 q5 q6
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le q1 q2) q3) q4) q5) q6).trans (by norm_num)
  calc _ = ‖(conj (a ^ 6) - d ^ 6) + (d ^ 6 - d' ^ 6)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end Face

/-- Off the good regions the density is `≥ 1`. -/
theorem dens_bad {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {z y : ℂ} (hzy : ‖z - y‖ < 2)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) (hb : ¬ triSq (Zc X) t ≤ etaS ^ 2) (hy : y ∈ Kt X F t) :
    1 ≤ dens X F R z := by
  have h : z ∈ nbS X F := by
    refine Set.mem_iUnion₂.mpr ⟨t, mem_filter.mpr ⟨ht, not_le.mp hb⟩, ?_⟩
    exact mem_thickening_iff.mpr ⟨y, hy, by rwa [dist_eq_norm]⟩
  have h1 : 0 ≤ faceFn X (chartPt N F z) (fun t => triSq (Zc X) t) 0 := by
    rcases faceFn_cases' X (chartPt N F z) with ⟨t, -, hg, -, he⟩ | ⟨-, he⟩ <;> rw [he]
    exact triSq_nonneg _ _
  have h4 : 0 ≤ th N R ^ 4 := pow_nonneg c.th_nonneg 4
  unfold dens
  rw [Set.indicator_of_mem h, Pi.one_apply]; linarith

theorem exists_face {X : Configuration N} (hZ : HullConfig (Zc X)) (F : Frame) (z : ℂ) :
    ∃ t ∈ T (Zc X), z ∈ Kt X F t :=
  surf_cover hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 (gnomF_norm F _)

/-- The chosen face at a point of the disk, or density `≥ 1`. -/
theorem point_cases {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (z : ℂ) :
    (∃ t ∈ T (Zc X), triSq (Zc X) t ≤ etaS ^ 2 ∧ z ∈ Kt X F t ∧
      (∀ {β : Type} (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X (chartPt N F z) f d = f t) ∧
      Et X R t ^ 2 ≤ 80 * dens X F R z) ∨
    (1 ≤ dens X F R z ∧
      ∀ {β : Type} (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X (chartPt N F z) f d = d) := by
  rcases faceFn_cases' X (chartPt N F z) with ⟨t, ht, hg, hK, he⟩ | ⟨hn, he⟩
  · refine Or.inl ⟨t, ht, hg, hK, he, ?_⟩
    refine (Et_le c hg).2.2.trans ?_
    unfold dens; rw [he]
    have : 0 ≤ (nbS X F).indicator (1 : ℂ → ℝ) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith
  · refine Or.inr ⟨?_, he⟩
    obtain ⟨t, ht, hK⟩ := exists_face c.hZ F z
    exact dens_bad c F (by simp) ht (fun hg => hn ⟨t, ht, hg, hK⟩) hK

/-! ## The first axioms -/

theorem Wf_norm {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (z : ℂ) : ‖Wf X F R z‖ ≤ 3 := by
  unfold Wf
  split_ifs with hz
  · rw [mem_ball_zero_iff] at hz
    rcases point_cases c F z with ⟨t, ht, hg, hK, he, -⟩ | ⟨-, he⟩
    · rw [he]
      have h1 := face_W c F ht hg (by linarith) hK
      have h2 := (Et_le c hg).2.1
      linarith [(abs_le.mp h1).2]
    · rw [he]; norm_num
  · norm_num

theorem Hf_norm {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (i j : Fin 2) (z : ℂ) :
    ‖Hf X F R i j z‖ ≤ 375 := by
  unfold Hf
  split_ifs with hz
  · rw [mem_ball_zero_iff] at hz
    rcases point_cases c F z with ⟨t, ht, hg, hK, he, -⟩ | ⟨-, he⟩
    · rw [he]
      have h1 := face_H c F ht hg (by linarith) hK i j
      have h2 := (Et_le c hg).2.1
      linarith
    · rw [he]; norm_num
  · norm_num

theorem Hf_sq {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (i j : Fin 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : ‖Hf X F R i j z‖ ^ 2 ≤ 720000000 * dens X F R z := by
  unfold Hf
  rw [if_pos hz]
  rw [mem_ball_zero_iff] at hz
  have hd := (dens_bounds c F z).1
  rcases point_cases c F z with ⟨t, ht, hg, hK, he, hE⟩ | ⟨-, he⟩
  · rw [he]
    have h1 := face_H c F ht hg (by linarith) hK i j
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h2
    linarith
  · rw [he]; simp; linarith

theorem Wf_sq {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : (‖Wf X F R z‖ - 1) ^ 2 ≤ 18000 * dens X F R z := by
  unfold Wf
  rw [if_pos hz]
  rw [mem_ball_zero_iff] at hz
  have hd := (dens_bounds c F z).1
  rcases point_cases c F z with ⟨t, ht, hg, hK, he, hE⟩ | ⟨-, he⟩
  · rw [he]
    have h1 := face_W c F ht hg (by linarith) hK
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, sq_abs] at h2
    linarith
  · rw [he]; simp; linarith

theorem Wf_dir {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : ‖Wf X F R z - dir6 X F (chartPt N F z)‖ ^ 2 ≤ 720000000 * dens X F R z := by
  unfold Wf dir6
  rw [if_pos hz, latDir_eq]
  rw [mem_ball_zero_iff] at hz
  have hd := (dens_bounds c F z).1
  rcases point_cases c F z with ⟨t, ht, hg, hK, he, hE⟩ | ⟨h1, he⟩
  · rw [he, he]
    have h1 := face_dir c F ht hg (by linarith) hK
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e : ((⟪(rhoN N)⁻¹ • (Zc X t.2.1 - Zc X t.1), F.v⟫ : ℂ) +
        (⟪(rhoN N)⁻¹ • (Zc X t.2.1 - Zc X t.1), F.w⟫ : ℂ) * Complex.I) =
        pln F (Zc X t.2.1 - Zc X t.1) / (rhoN N : ℂ) := by
      rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← pln_smul]
      unfold pln; apply Complex.ext <;> simp
    rw [e, mul_pow] at *
    linarith
  · rw [he, he]; simp; linarith

end Paper3.SqrtLimit.O
