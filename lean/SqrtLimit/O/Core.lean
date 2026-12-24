import SqrtLimit.O.Curl

/-!
# Node O, part 11: the field equation where `W` is nearly constant

`core`: if all faces that meet `ball x τ` are good, `∫ |W − c₁|² ≤ Q` and `e ≤ Q` on `ball x (τ + 11/10)` and `Q` is
small, then the defect of the equation tested with `φ`, supported in `ball x τ`, is `≤ C Lip(φ) Q`. The branch: `r⁶` is the
direction of `conj c₁`, every `A_t` is turned by the sixth root of unity that brings it near `r` (`exists_root`), and then
neighbouring maps agree on the common edge (`sixth_eq`). `curl_sum` gives the weak curl equation, `discrete_defect` the
rest.
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)

variable {N : ℕ}

theorem dirV_norm (i : Fin 2) : ‖dirV i‖ = 1 := by unfold dirV; split_ifs <;> simp

theorem pd_le {φ : ℂ → ℝ} {l : ℝ} (hl : ∀ z, ‖fderiv ℝ φ z‖ ≤ l) (i : Fin 2) (z : ℂ) : |pd i φ z| ≤ l := by
  have := (fderiv ℝ φ z).le_opNorm (dirV i)
  rw [dirV_norm, mul_one, Real.norm_eq_abs] at this
  exact this.trans (hl z)

theorem pd_zero {φ : ℂ → ℝ} (i : Fin 2) {z : ℂ} (hz : z ∉ tsupport φ) : pd i φ z = 0 := by
  unfold pd
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]; simp

theorem pd_cont {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin 2) : Continuous (pd i φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

section Core

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame)
include c

/-- The fields on a good face, almost everywhere. -/
theorem ae_fields {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T (Zc X)) (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R + 5) (hK : z ∈ Kt X F t) :
    ∀ᵐ y ∂(volume.restrict (Kt X F t)), y ∈ ball (0 : ℂ) R →
      Wf X F R y = conj (Af X F t ^ 6) ∧ (∀ i j, Hf X F R i j y = conj (H0 (Af X F t) (Bf X F t) i j)) ∧
      Et X R t ^ 2 ≤ 80 * dens X F R y := by
  filter_upwards [ae_faceFn c F ht hg hz hK] with y hy hyR
  refine ⟨?_, fun i j => ?_, ?_⟩
  · unfold Wf; rw [if_pos hyR, hy]
  · unfold Hf; rw [if_pos hyR, hy]
  · refine (Et_le c hg).2.2.trans ?_
    unfold dens; rw [hy]
    have : 0 ≤ (nbS X F).indicator (1 : ℂ → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith

theorem Wf_int (S : Set ℂ) (hS : volume S ≠ ⊤) (c₁ : ℂ) : IntegrableOn (fun z => ‖Wf X F R z - c₁‖ ^ 2) S := by
  refine Measure.integrableOn_of_bounded (M := (3 + ‖c₁‖) ^ 2) hS
    (((Wf_measurable c.hZ F R).sub_const c₁).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr; exact Wf_norm c F z)

/-- **The field equation where `W` is nearly constant.** -/
theorem core {x : ℂ} {τ : ℝ} (hτ : 0 < τ) (hsub : ball x (τ + 11 / 10) ⊆ ball (0 : ℂ) R)
    (hG : Gd X F x τ) {c₁ : ℂ} {Q : ℝ} (hQ : Q ≤ 1 / 10 ^ 7)
    (h1 : ∫ z in ball x (τ + 11 / 10), ‖Wf X F R z - c₁‖ ^ 2 ≤ Q)
    (h2 : (eM X F R).real (ball x (τ + 11 / 10)) ≤ Q) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball x τ) {l : ℝ} (hl : ∀ z, ‖fderiv ℝ φ z‖ ≤ l) (i : Fin 2) :
    ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤ 10 ^ 8 * l * Q := by
  have hs' : ball x τ ⊆ ball (0 : ℂ) R := (ball_subset_ball (by linarith)).trans hsub
  have hl0 : 0 ≤ l := (norm_nonneg _).trans (hl 0)
  set S := Sf X F x τ with hSdef
  set c₀ := conj c₁ with hc0
  haveI := eM_finite c F
  -- smallness on every face
  have hE : ∀ t ∈ S, Et X R t ≤ 1 / 200 := by
    intro t ht
    have h3 := (Et_mass c F hsub hG ht hτ.le).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    refine h3.trans ?_
    norm_num at hQ ⊢; linarith
  have hU : ∀ t ∈ S, ‖Af X F t ^ 6 - c₀‖ ≤ 1 / 1000 := by
    intro t ht
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have hKs := Sf_subset c F hs' hG ht
    have hm := (isClosed_Kt c.hZ F htT).measurableSet
    have h3 : ∫ z in Kt X F t, ‖Wf X F R z - c₁‖ ^ 2 ≤ Q :=
      (setIntegral_mono_set (Wf_int c F _ measure_ball_lt_top.ne c₁)
        (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hKs)).trans h1
    have h4 : ∫ z in Kt X F t, ‖Wf X F R z - c₁‖ ^ 2 = ∫ _z in Kt X F t, ‖Af X F t ^ 6 - c₀‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_fields c F htT hg hz hK, ae_restrict_mem hm] with y hy hyK
      rw [(hy (hsub (hKs hyK))).1, hc0, ← RCLike.norm_conj (Af X F t ^ 6 - conj c₁), map_sub, Complex.conj_conj]
    rw [h4, setIntegral_const, smul_eq_mul] at h3
    have h5 := face_area c F htT hg hz hK
    have h6 : 7 / 20 * ‖Af X F t ^ 6 - c₀‖ ^ 2 ≤ Q :=
      (mul_le_mul_of_nonneg_right h5 (by positivity)).trans h3
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    norm_num at hQ ⊢; linarith
  have hW : ∀ t ∈ S, |‖Af X F t ^ 6‖ - 1| ≤ 15 * Et X R t := by
    intro t ht
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have := face_W c F htT hg hz hK
    rwa [RCLike.norm_conj] at this
  -- the reference direction
  have hc1 : ∀ t ∈ S, |‖c₀‖ - 1| ≤ ‖Af X F t ^ 6 - c₀‖ + 15 * Et X R t := by
    intro t ht
    have a1 := abs_norm_sub_norm_le (Af X F t ^ 6) c₀
    have a2 := hW t ht
    have : ‖c₀‖ - 1 = -(‖Af X F t ^ 6‖ - ‖c₀‖) + (‖Af X F t ^ 6‖ - 1) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; exact add_le_add a1 a2
  set r := Complex.exp (((Complex.arg c₀ / 6 : ℝ) : ℂ) * Complex.I) with hr
  have hrn : ‖r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr0 : r ≠ 0 := by rintro h; rw [h] at hrn; norm_num at hrn
  have hr6 : (‖c₀‖ : ℂ) * r ^ 6 = c₀ := by
    rw [hr, ← Complex.exp_nat_mul]
    have : ((6 : ℕ) : ℂ) * (((Complex.arg c₀ / 6 : ℝ) : ℂ) * Complex.I) = Complex.arg c₀ * Complex.I := by
      push_cast; ring
    rw [this]; exact Complex.norm_mul_exp_arg_mul_I c₀
  have hr61 : ‖r ^ 6‖ = 1 := by rw [norm_pow, hrn, one_pow]
  have hAr : ∀ t ∈ S, ‖Af X F t ^ 6 - r ^ 6‖ ≤ 2 * ‖Af X F t ^ 6 - c₀‖ + 15 * Et X R t := by
    intro t ht
    have e : Af X F t ^ 6 - r ^ 6 = (Af X F t ^ 6 - c₀) + ((‖c₀‖ - 1 : ℝ) : ℂ) * r ^ 6 := by
      push_cast; linear_combination -hr6
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hr61, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [hc1 t ht]
  -- the branch
  have hζ : ∀ t ∈ S, ∃ ζ : ℂ, ζ ^ 6 = 1 ∧ ‖ζ * Af X F t - r‖ ≤ 2 * ‖Af X F t ^ 6 - c₀‖ + 15 * Et X R t := by
    intro t ht
    have e : ‖(Af X F t / r) ^ 6 - 1‖ = ‖Af X F t ^ 6 - r ^ 6‖ := by
      have : (Af X F t / r) ^ 6 - 1 = (Af X F t ^ 6 - r ^ 6) / r ^ 6 := by field_simp
      rw [this, norm_div, hr61, div_one]
    have a1 := hAr t ht
    obtain ⟨ζ, z1, z2⟩ := exists_root (w := Af X F t / r) (by
      rw [e]; have := hU t ht; have := hE t ht; linarith)
    refine ⟨ζ, z1, ?_⟩
    rw [e] at z2
    have e2 : ζ * Af X F t - r = (ζ * (Af X F t / r) - 1) * r := by field_simp
    rw [e2, norm_mul, hrn, mul_one]; exact z2.trans a1
  choose! ζ hζ1 hζ2 using hζ
  have hζn : ∀ t ∈ S, ‖ζ t‖ = 1 := fun t ht => by
    have : ‖ζ t‖ ^ 6 = 1 := by rw [← norm_pow, hζ1 t ht, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  set a : Fin N × Fin N × Fin N → ℂ := fun t => ζ t * Af X F t with ha
  set b : Fin N × Fin N × Fin N → ℂ := fun t => ζ t * Bf X F t with hb
  have hbn : ∀ t ∈ S, ‖b t‖ ≤ 3 * Et X R t := by
    intro t ht
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    rw [hb]; simp only
    rw [norm_mul, hζn t ht, one_mul]
    exact (face_ab c F htT hg hz hK).2.2.1
  -- neighbouring maps agree on the common edge
  have hmatch : ∀ t ∈ S, ∀ t' ∈ S, ∀ i j, i ≠ j → MemT i t → MemT j t → MemT i t' → MemT j t' →
      a t * (Pc X F j - Pc X F i) + b t * conj (Pc X F j - Pc X F i) =
        a t' * (Pc X F j - Pc X F i) + b t' * conj (Pc X F j - Pc X F i) := by
    intro t ht t' ht' i j hij h1 h2 h3 h4
    have six : ∀ t ∈ S, MemT i t → MemT j t →
        (a t * (Pc X F j - Pc X F i) + b t * conj (Pc X F j - Pc X F i)) ^ 6 = 1 := by
      intro t ht h1 h2
      obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
      have := (face_ab c F htT hg hz hK).2.2.2.2 i j h1 h2 hij
      have e : a t * (Pc X F j - Pc X F i) + b t * conj (Pc X F j - Pc X F i) =
          ζ t * (Af X F t * (Pc X F j - Pc X F i) + Bf X F t * conj (Pc X F j - Pc X F i)) := by
        simp only [ha, hb]; ring
      rw [e, mul_pow, hζ1 t ht, this, one_mul]
    refine sixth_eq (six t ht h1 h2) (six t' ht' h3 h4) ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have hd := (side_le c F htT hg hz hK h1 h2 hij).1
    set d := Pc X F j - Pc X F i
    have e : a t * d + b t * conj d - (a t' * d + b t' * conj d) =
        ((a t - r) - (a t' - r)) * d + (b t - b t') * conj d := by ring
    rw [e]
    have k1 : ‖(a t - r) - (a t' - r)‖ ≤ 1 / 5 := by
      refine (norm_sub_le _ _).trans ?_
      have q1 := hζ2 t ht
      have q2 := hζ2 t' ht'
      have := hU t ht; have := hE t ht; have := hU t' ht'; have := hE t' ht'
      simp only [ha]; linarith
    have k2 : ‖b t - b t'‖ ≤ 1 / 5 := by
      refine (norm_sub_le _ _).trans ?_
      have q1 := hbn t ht
      have q2 := hbn t' ht'
      have := hE t ht; have := hE t' ht'
      linarith
    calc _ ≤ ‖((a t - r) - (a t' - r)) * d‖ + ‖(b t - b t') * conj d‖ := norm_add_le _ _
      _ ≤ 1 / 5 * (11 / 10) + 1 / 5 * (11 / 10) := by
          rw [norm_mul, norm_mul, RCLike.norm_conj]; gcongr
      _ < 1 := by norm_num
  -- the weights
  set m : Fin N × Fin N × Fin N → ℝ := fun t => volume.real (Kt X F t ∩ ball x τ) with hm
  have hfin : ∀ t, volume (Kt X F t ∩ ball x τ) ≠ ⊤ := fun t =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hDt : ∀ i, ∀ t ∈ S, Dt X F φ i t = ∫ z in Kt X F t ∩ ball x τ, pd i φ z := by
    intro i t ht
    have htT := (mem_Sf.mp ht).1
    have hKm := (isClosed_Kt c.hZ F htT).measurableSet
    unfold Dt
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hKm.nullMeasurableSet Set.inter_subset_left ?_
    refine Filter.Eventually.of_forall fun z hz => ?_
    exact pd_zero i fun h => hz.2 ⟨hz.1, hsupp h⟩
  have hD : ∀ i, ∀ t ∈ S, |Dt X F φ i t| ≤ l * m t := by
    intro i t ht
    rw [hDt i t ht, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (hfin t).lt_top fun z _ => ?_
    rw [Real.norm_eq_abs]; exact pd_le hl i z
  have hcurl := curl_sum c F hs' hG hφ hsupp a b hmatch
  have h0 : ∀ i, ∑ t ∈ S, Dt X F φ i t = 0 := by
    have k1 := curl_sum c F hs' hG hφ hsupp (fun _ => -Complex.I / 2) (fun _ => Complex.I / 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    have k2 := curl_sum c F hs' hG hφ hsupp (fun _ => 1 / 2) (fun _ => 1 / 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    have e1 : ∀ t, (Dt X F φ 0 t : ℂ) * (Complex.I * (-Complex.I / 2 - Complex.I / 2)) -
        (Dt X F φ 1 t : ℂ) * (-Complex.I / 2 + Complex.I / 2) = (Dt X F φ 0 t : ℂ) := fun t => by
      linear_combination (-(Dt X F φ 0 t : ℂ)) * Complex.I_sq
    have e2 : ∀ t, (Dt X F φ 0 t : ℂ) * (Complex.I * (1 / 2 - 1 / 2)) -
        (Dt X F φ 1 t : ℂ) * (1 / 2 + 1 / 2) = -(Dt X F φ 1 t : ℂ) := fun t => by ring
    simp only [e1] at k1
    simp only [e2, Finset.sum_neg_distrib, neg_eq_zero] at k2
    intro i
    fin_cases i
    · exact_mod_cast k1
    · exact_mod_cast k2
  have hdd := discrete_defect S (Dt X F φ) m a b hrn hD (fun t ht => by
    have q1 := hζ2 t ht
    have := hU t ht; have := hE t ht
    simp only [ha]; linarith) h0 hcurl i
  -- the defect is the discrete one
  have hWm := Wf_measurable c.hZ F R
  have hHm := Hf_measurable c.hZ F R
  have hdef : defect (Wf X F R) (Hf X F R) i φ =
      conj (∑ t ∈ S, ((Dt X F φ i t : ℂ) * a t ^ 6 - ∑ j, (Dt X F φ j t : ℂ) * H0 (a t) (b t) i j)) := by
    unfold defect
    set f : ℂ → ℂ := fun z => ((pd i φ z : ℝ) : ℂ) * Wf X F R z - ∑ j, ((pd j φ z : ℝ) : ℂ) * Hf X F R i j z with hf
    have hfi : IntegrableOn f (ball x τ) := by
      refine Measure.integrableOn_of_bounded (M := l * 3 + ∑ _j : Fin 2, l * 375) measure_ball_lt_top.ne ?_
        (Filter.Eventually.of_forall fun z => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        refine ((Complex.measurable_ofReal.comp (pd_cont hφ i).measurable).mul hWm).sub ?_
        exact Finset.measurable_sum _ fun j _ =>
          (Complex.measurable_ofReal.comp (pd_cont hφ j).measurable).mul (hHm i j)
      · refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (pd_le hl i z) (Wf_norm c F z) (norm_nonneg _) hl0
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (pd_le hl j z) (Hf_norm c F i j z) (norm_nonneg _) hl0
    have e1 : ∫ z, f z = ∫ z in ball x τ, f z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      have hz' : z ∉ tsupport φ := fun h => hz (hsupp h)
      simp only [hf, pd_zero _ hz', Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [e1, sum_faces c F hs' hG hfi, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have hKm := (isClosed_Kt c.hZ F htT).measurableSet
    have ae := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := ball x τ))
      (ae_fields c F htT hg hz hK)
    have e2 : ∫ z in Kt X F t ∩ ball x τ, f z = ∫ z in Kt X F t ∩ ball x τ,
        (((pd i φ z : ℝ) : ℂ) * conj (Af X F t ^ 6) -
          ∑ j, ((pd j φ z : ℝ) : ℂ) * conj (H0 (Af X F t) (Bf X F t) i j)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae, ae_restrict_mem (hKm.inter measurableSet_ball)] with y hy hyK
      obtain ⟨q1, q2, -⟩ := hy (hs' hyK.2)
      simp only [hf, q1, q2]
    have hpi : ∀ j, IntegrableOn (fun z => ((pd j φ z : ℝ) : ℂ)) (Kt X F t ∩ ball x τ) := fun j =>
      Measure.integrableOn_of_bounded (M := l) (hfin t)
        (Complex.continuous_ofReal.comp (pd_cont hφ j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact pd_le hl j z)
    rw [e2, integral_sub ((hpi i).mul_const _) (integrable_finsetSum _ fun j _ => (hpi j).mul_const _),
      integral_mul_const, integral_finsetSum _ fun j _ => (hpi j).mul_const _]
    simp only [integral_mul_const, integral_complex_ofReal]
    have ea : a t ^ 6 = Af X F t ^ 6 := by simp only [ha]; rw [mul_pow, hζ1 t ht, one_mul]
    have eH : ∀ j, H0 (a t) (b t) i j = H0 (Af X F t) (Bf X F t) i j := fun j => H0_rot (hζ1 t ht) _ _ i j
    rw [ea]
    simp only [eH, map_sub, map_mul, map_sum, Complex.conj_ofReal]
    rw [hDt i t ht]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hDt j t ht]
  rw [hdef, RCLike.norm_conj]
  refine hdd.trans ?_
  -- the weighted sums are integrals
  have hsumU : ∑ t ∈ S, m t * ‖Af X F t ^ 6 - c₀‖ ^ 2 ≤ Q := by
    have h3 : ∫ z in ball x τ, ‖Wf X F R z - c₁‖ ^ 2 ≤ Q :=
      (setIntegral_mono_set (Wf_int c F _ measure_ball_lt_top.ne c₁)
        (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))).trans h1
    refine le_trans (le_of_eq ?_) h3
    rw [sum_faces c F hs' hG (Wf_int c F _ measure_ball_lt_top.ne c₁)]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have hKm := (isClosed_Kt c.hZ F htT).measurableSet
    have ae := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := ball x τ))
      (ae_fields c F htT hg hz hK)
    have h4 : ∫ z in Kt X F t ∩ ball x τ, ‖Wf X F R z - c₁‖ ^ 2 =
        ∫ _z in Kt X F t ∩ ball x τ, ‖Af X F t ^ 6 - c₀‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae, ae_restrict_mem (hKm.inter measurableSet_ball)] with y hy hyK
      rw [(hy (hs' hyK.2)).1, hc0, ← RCLike.norm_conj (Af X F t ^ 6 - conj c₁), map_sub, Complex.conj_conj]
    rw [h4, setIntegral_const, smul_eq_mul]
  have hsumE : ∑ t ∈ S, m t * Et X R t ^ 2 ≤ 80 * Q := by
    have hdi := dens_integrableOn c F hs'
    have h3 : ∫ z in ball x τ, 80 * dens X F R z ≤ 80 * Q := by
      rw [integral_const_mul, ← eM_real c F hs' measurableSet_ball]
      gcongr
      exact (measureReal_mono (ball_subset_ball (by linarith))).trans h2
    refine le_trans ?_ h3
    rw [sum_faces c F hs' hG (hdi.const_mul 80)]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    have hKm := (isClosed_Kt c.hZ F htT).measurableSet
    have ae := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := ball x τ))
      (ae_fields c F htT hg hz hK)
    have h4 : ∫ _z in Kt X F t ∩ ball x τ, Et X R t ^ 2 ≤ ∫ z in Kt X F t ∩ ball x τ, 80 * dens X F R z := by
      refine integral_mono_ae (integrableOn_const (hfin t)) (IntegrableOn.mono_set (hdi.const_mul 80) Set.inter_subset_right) ?_
      filter_upwards [ae, ae_restrict_mem (hKm.inter measurableSet_ball)] with y hy hyK
      exact (hy (hs' hyK.2)).2.2
    rwa [setIntegral_const, smul_eq_mul] at h4
  have hm0 : ∀ t, 0 ≤ m t := fun t => measureReal_nonneg
  have hfinal : ∑ t ∈ S, m t * (‖a t - r‖ ^ 2 + ‖b t‖ ^ 2) ≤ 8 * Q + 459 * (80 * Q) := by
    calc _ ≤ ∑ t ∈ S, (8 * (m t * ‖Af X F t ^ 6 - c₀‖ ^ 2) + 459 * (m t * Et X R t ^ 2)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have q1 := pow_le_pow_left₀ (norm_nonneg _) (hζ2 t ht) 2
          have q2 := pow_le_pow_left₀ (norm_nonneg _) (hbn t ht) 2
          have q3 : ‖a t - r‖ ^ 2 + ‖b t‖ ^ 2 ≤ 8 * ‖Af X F t ^ 6 - c₀‖ ^ 2 + 459 * Et X R t ^ 2 := by
            have := sq_nonneg (2 * ‖Af X F t ^ 6 - c₀‖ - 15 * Et X R t)
            simp only [ha]
            nlinarith
          have := mul_le_mul_of_nonneg_left q3 (hm0 t)
          linarith
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
  have hQ0 : 0 ≤ Q := measureReal_nonneg.trans h2
  calc _ ≤ 2500 * l * (8 * Q + 459 * (80 * Q)) := by gcongr
    _ ≤ _ := by have := mul_nonneg hl0 hQ0; nlinarith

end Core

end Paper3.SqrtLimit.O
