import SqrtLimit.O.Core
import SqrtLimit.O.Cover
import SqrtLimit.O.Osc
import SqrtLimit.O.UpperE

/-!
# Node O, part 13: the axioms `osc`, `weak1`, `weakτ`

* `osc_ball`: `∫_{B_s} |W − c|² ≤ C e(B_{s + 11/10})` for `s ≤ 8`, if all faces near the disk are good.
* `weak_small`: the field equation at scales `1 ≤ τ ≤ 5` without smallness of `e` (this contains `weak1`).
* `field0`: the `OField` with `κ₀ ≡ −1`, for which `weakτ` is empty; Node P is applied to it.
* `weak_large`: scales `τ ≥ 5`, from Node P on disks of radius `τ/5` and `cover`.
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)

variable {N : ℕ} {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame)
include c

theorem osc_ball {x : ℂ} {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 8) (hsub : ball x (s + 11 / 10) ⊆ ball (0 : ℂ) R)
    (hG : Gd X F x (s + 11 / 10)) :
    ∃ c₁ : ℂ, ∫ z in ball x s, ‖Wf X F R z - c₁‖ ^ 2 ≤ 10 ^ 18 * (eM X F R).real (ball x (s + 11 / 10)) := by
  obtain ⟨t₀, -, h⟩ := osc_disk c F hs hs8 hsub hG
  have hs' : ball x s ⊆ ball (0 : ℂ) R := (ball_subset_ball (by linarith)).trans hsub
  have hG' : Gd X F x s := hG.mono (by linarith)
  set m := (eM X F R).real (ball x (s + 11 / 10)) with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  refine ⟨conj (Af X F t₀ ^ 6), ?_⟩
  have hi := Wf_int c F (ball x s) measure_ball_lt_top.ne (conj (Af X F t₀ ^ 6))
  have h1 : ∫ z in ball x s, ‖Wf X F R z - conj (Af X F t₀ ^ 6)‖ ^ 2 ≤ ∫ _z in ball x s, 1000 ^ 5 * m := by
    rw [sum_faces c F hs' hG' hi, sum_faces c F hs' hG' (integrableOn_const measure_ball_lt_top.ne)]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG' ht
    have hKm := (isClosed_Kt c.hZ F htT).measurableSet
    refine integral_mono_ae (hi.mono_set Set.inter_subset_right)
      (integrableOn_const ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := ball x s))
      (ae_fields c F htT hg hz hK), ae_restrict_mem (hKm.inter measurableSet_ball)] with y hy hyK
    rw [(hy (hs' hyK.2)).1, ← map_sub, RCLike.norm_conj]
    exact h t ht
  refine h1.trans ?_
  rw [setIntegral_const, smul_eq_mul, vol_ball x hs.le]
  have h2 : π * s ^ 2 ≤ 4 * 8 ^ 2 := by gcongr; exact pi_le_four
  calc π * s ^ 2 * (1000 ^ 5 * m) ≤ 4 * 8 ^ 2 * (1000 ^ 5 * m) := by gcongr
    _ ≤ _ := by linarith

/-- The trivial bound of the defect. -/
theorem defect_trivial {x : ℂ} {τ : ℝ} (hτ : 0 ≤ τ) {φ : ℂ → ℝ} (hsupp : tsupport φ ⊆ ball x τ) {l : ℝ}
    (hl : ∀ z, ‖fderiv ℝ φ z‖ ≤ l) (i : Fin 2) :
    ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤ 753 * l * (4 * τ ^ 2) := by
  have hl0 : 0 ≤ l := (norm_nonneg _).trans (hl 0)
  unfold defect
  have e1 : (∫ z, (((pd i φ z : ℝ) : ℂ) * Wf X F R z - ∑ j, ((pd j φ z : ℝ) : ℂ) * Hf X F R i j z)) =
      ∫ z in ball x τ, (((pd i φ z : ℝ) : ℂ) * Wf X F R z - ∑ j, ((pd j φ z : ℝ) : ℂ) * Hf X F R i j z) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have hz' : z ∉ tsupport φ := fun h => hz (hsupp h)
    simp only [pd_zero _ hz', Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [e1]
  refine (norm_setIntegral_le_of_norm_le_const (C := 753 * l) measure_ball_lt_top fun z _ => ?_).trans ?_
  · have h1 : ‖((pd i φ z : ℝ) : ℂ) * Wf X F R z‖ ≤ l * 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (pd_le hl i z) (Wf_norm c F z) (norm_nonneg _) hl0
    have h2 : ∀ j, ‖((pd j φ z : ℝ) : ℂ) * Hf X F R i j z‖ ≤ l * 375 := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (pd_le hl j z) (Hf_norm c F i j z) (norm_nonneg _) hl0
    rw [Fin.sum_univ_two]
    calc _ ≤ l * 3 + (l * 375 + l * 375) :=
          (norm_sub_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add (h2 0) (h2 1))))
      _ = _ := by ring
  · rw [vol_ball x hτ]; gcongr; exact pi_le_four

/-- **The equation at bounded scales.** -/
theorem weak_small {x : ℂ} {τ : ℝ} (h1 : 1 ≤ τ) (h5 : τ ≤ 5) (hsub : ball x (4 * τ) ⊆ ball (0 : ℂ) R) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball x τ) {l : ℝ} (hl : ∀ z, ‖fderiv ℝ φ z‖ ≤ l) (i : Fin 2) :
    ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤ 10 ^ 30 * l * (eM X F R).real (ball x (4 * τ)) := by
  have hl0 : 0 ≤ l := (norm_nonneg _).trans (hl 0)
  haveI := eM_finite c F
  set e := (eM X F R).real (ball x (4 * τ)) with he
  have he0 : 0 ≤ e := measureReal_nonneg
  have triv : 1 / 10 ^ 25 ≤ e → ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤ 10 ^ 30 * l * e := by
    intro h
    refine (defect_trivial c F (by linarith) hsupp hl i).trans ?_
    have h2 : 753 * l * (4 * τ ^ 2) ≤ 753 * l * (4 * 5 ^ 2) := by gcongr
    have h3 : 10 ^ 30 * l * (1 / 10 ^ 25) ≤ 10 ^ 30 * l * e := by gcongr
    refine h2.trans (le_trans ?_ h3)
    have : 10 ^ 30 * l * (1 / 10 ^ 25) = 10 ^ 5 * l := by ring
    rw [this]; linarith
  by_cases hG : Gd X F x (τ + 11 / 5)
  · by_cases hsmall : 1 / 10 ^ 25 ≤ e
    · exact triv hsmall
    push Not at hsmall
    have s1 : ball x (τ + 11 / 10 + 11 / 10) ⊆ ball x (4 * τ) := ball_subset_ball (by linarith)
    obtain ⟨c₁, hc⟩ := osc_ball c F (s := τ + 11 / 10) (by linarith) (by linarith) (s1.trans hsub)
      (by convert hG using 1; ring)
    have hc' : ∫ z in ball x (τ + 11 / 10), ‖Wf X F R z - c₁‖ ^ 2 ≤ 10 ^ 18 * e :=
      hc.trans (by gcongr; exact measureReal_mono s1)
    have s2 : ball x (τ + 11 / 10) ⊆ ball x (4 * τ) := ball_subset_ball (by linarith)
    have he2 : (eM X F R).real (ball x (τ + 11 / 10)) ≤ 10 ^ 18 * e :=
      (measureReal_mono s2).trans (by linarith)
    have := core c F (by linarith) (s2.trans hsub) (hG.mono (by linarith)) (Q := 10 ^ 18 * e) (by
      norm_num at hsmall ⊢; linarith) hc' he2 hφ hsupp hl i
    refine this.trans ?_
    have h6 := mul_nonneg hl0 he0
    calc 10 ^ 8 * l * (10 ^ 18 * e) = 10 ^ 26 * (l * e) := by ring
      _ ≤ 10 ^ 30 * (l * e) := by gcongr <;> norm_num
      _ = _ := by ring
  · refine triv ?_
    have := bad_disk c F (s' := 4 * τ) (by linarith) hsub hG
    refine le_trans ?_ this
    norm_num

/-- **(osc).** -/
theorem osc_axiom (x : ℂ) (hsub : ball x 4 ⊆ ball (0 : ℂ) R) :
    ∃ c₁ : ℂ, ∫ z in ball x 1, ‖Wf X F R z - c₁‖ ^ 2 ≤ 10 ^ 30 * (eM X F R).real (ball x 4) := by
  haveI := eM_finite c F
  by_cases hG : Gd X F x (1 + 11 / 10)
  · obtain ⟨c₁, h⟩ := osc_ball c F one_pos (by norm_num)
      ((ball_subset_ball (by norm_num)).trans hsub) hG
    refine ⟨c₁, h.trans ?_⟩
    have h1 : (eM X F R).real (ball x (1 + 11 / 10)) ≤ (eM X F R).real (ball x 4) :=
      measureReal_mono (ball_subset_ball (by norm_num))
    calc _ ≤ 10 ^ 18 * (eM X F R).real (ball x 4) := by gcongr
      _ ≤ _ := by gcongr <;> norm_num
  · have h1 := bad_disk c F (s' := 4) (by norm_num) hsub hG
    refine ⟨0, ?_⟩
    have h2 : ∫ z in ball x 1, ‖Wf X F R z - 0‖ ^ 2 ≤ ∫ _z in ball x 1, (9 : ℝ) := by
      refine integral_mono (Wf_int c F _ measure_ball_lt_top.ne 0) (integrableOn_const measure_ball_lt_top.ne)
        fun z => ?_
      simp only [sub_zero]
      have := pow_le_pow_left₀ (norm_nonneg _) (Wf_norm c F z) 2
      linarith
    rw [setIntegral_const, smul_eq_mul, vol_ball x zero_le_one] at h2
    have h3 := pi_le_four
    have h4 : (10 : ℝ) ^ 30 * 1 ≤ 10 ^ 30 * (eM X F R).real (ball x 4) := by gcongr
    refine h2.trans (le_trans ?_ h4)
    norm_num; linarith

theorem sqH_axiom (S : Set ℂ) (hS : S ⊆ ball (0 : ℂ) R) (hm : MeasurableSet S) :
    ∫ z in S, ∑ i, ∑ j, ‖Hf X F R i j z‖ ^ 2 ≤ 10 ^ 30 * (eM X F R).real S := by
  refine le_eM c F hS hm (fun z => by positivity) fun z hz => ?_
  have hd := (dens_bounds c F z).1
  simp only [Fin.sum_univ_two]
  have a := Hf_sq c F 0 0 hz
  have b := Hf_sq c F 0 1 hz
  have d := Hf_sq c F 1 0 hz
  have e := Hf_sq c F 1 1 hz
  linarith

theorem sqW_axiom (S : Set ℂ) (hS : S ⊆ ball (0 : ℂ) R) (hm : MeasurableSet S) :
    ∫ z in S, (‖Wf X F R z‖ - 1) ^ 2 ≤ 10 ^ 30 * (eM X F R).real S := by
  refine le_eM c F hS hm (fun z => by positivity) fun z hz => ?_
  have hd := (dens_bounds c F z).1
  have := Wf_sq c F hz
  linarith

theorem dir_axiom (S : Set ℂ) (hS : S ⊆ ball (0 : ℂ) R) (hm : MeasurableSet S) :
    ∫ z in S, ‖Wf X F R z - dir6 X F (chartPt N F z)‖ ^ 2 ≤ 10 ^ 30 * (eM X F R).real S := by
  refine le_eM c F hS hm (fun z => by positivity) fun z hz => ?_
  have hd := (dens_bounds c F z).1
  have := Wf_dir c F hz
  linarith

/-- The field with `κ₀ ≡ −1`, or any `κ₀` for which `weakτ` is known. -/
def mkField {Λ : ℝ} (hΛ : 10 ^ 30 ≤ Λ) (κ₀ : ℝ → ℝ)
    (hw : ∀ τ : ℝ, 1 ≤ τ → ∀ x, ball x (4 * τ) ⊆ ball (0 : ℂ) R → (eM X F R).real (ball x (4 * τ)) ≤ κ₀ τ →
      ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball x τ → ∀ ℓ : ℝ, (∀ z, ‖fderiv ℝ φ z‖ ≤ ℓ) →
      ∀ i, ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤ Λ * (1 + log τ) ^ 2 * ℓ * (eM X F R).real (ball x (4 * τ))) :
    OField Λ κ₀ R where
  W := Wf X F R
  H := Hf X F R
  e := eM X F R
  finite_e := eM_finite c F
  measurable_W := Wf_measurable c.hZ F R
  measurable_H := Hf_measurable c.hZ F R
  norm_W z := (Wf_norm c F z).trans (le_trans (by norm_num) hΛ)
  norm_H i j z := (Hf_norm c F i j z).trans (le_trans (by norm_num) hΛ)
  sq_H S hS hm := (sqH_axiom c F S hS hm).trans (by gcongr)
  sq_W S hS hm := (sqW_axiom c F S hS hm).trans (by gcongr)
  osc x hx := by
    obtain ⟨c₁, h⟩ := osc_axiom c F x hx
    exact ⟨c₁, h.trans (by gcongr)⟩
  weak1 x hx φ hφ hs ℓ hl i := by
    have hl0 : 0 ≤ ℓ := (norm_nonneg _).trans (hl 0)
    have h := weak_small c F (x := x) le_rfl (by norm_num) (by simpa using hx) hφ hs hl i
    rw [mul_one] at h
    exact h.trans (by gcongr)
  weakτ := hw

/-- **The equation at large scales**, from Node P. -/
theorem weak_large {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ (κ₀ : ℝ → ℝ) (R : ℝ) (O : OField (10 ^ 30) κ₀ R) (z : ℂ) (L : ℝ), 1 ≤ L →
      ball z (8 * L) ⊆ ball (0 : ℂ) R → ∃ c : ℂ, ‖c‖ ≤ 10 ^ 30 ∧
        ∫ w in ball z L, ‖O.W w - c‖ ≤ CP * L * (O.e.real (ball z (8 * L)) + (1 + log L) ^ 2) ∧
        ∫ w in ball z L, ‖O.W w - c‖ ^ 2 ≤
          CP * (1 + log L) ^ 2 * (O.e.real (ball z (8 * L)) + O.e.real (ball z (8 * L)) ^ 2))
    {x : ℂ} {τ : ℝ} (h5 : 5 ≤ τ) (hsub : ball x (4 * τ) ⊆ ball (0 : ℂ) R)
    (he : (2 * 10 ^ 7 * CP + 1) * (1 + log τ) ^ 2 * (eM X F R).real (ball x (4 * τ)) ≤ 1 / 10 ^ 7)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball x τ) {l : ℝ} (hl : ∀ z, ‖fderiv ℝ φ z‖ ≤ l)
    (i : Fin 2) : ‖defect (Wf X F R) (Hf X F R) i φ‖ ≤
      10 ^ 8 * (2 * 10 ^ 7 * CP + 1) * (1 + log τ) ^ 2 * l * (eM X F R).real (ball x (4 * τ)) := by
  haveI := eM_finite c F
  set e := (eM X F R).real (ball x (4 * τ)) with hedef
  have he0 : 0 ≤ e := measureReal_nonneg
  have hlog : 0 ≤ log τ := Real.log_nonneg (by linarith)
  set K := (1 + log τ) ^ 2 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith)
  set C := 2 * 10 ^ 7 * CP + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7) hCP]
  have heQ : e ≤ C * K * e := by
    have : 1 ≤ C * K := one_le_mul_of_one_le_of_one_le hC1 hK1
    exact le_mul_of_one_le_left he0 this
  have he1 : e ≤ 1 / 10 ^ 7 := heQ.trans he
  -- Node P for the field without `weakτ`
  let O := mkField (X := X) (R := R) c F (Λ := 10 ^ 30) le_rfl (fun _ => -1) (fun τ _ x _ h => by
    have : 0 ≤ (eM X F R).real (ball x (4 * τ)) := measureReal_nonneg
    linarith)
  set L := τ / 5 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hcov := cover (Wf_measurable c.hZ F R) (Wf_norm c F) (x := x) (L := L) (D := 2 * CP * K * e) (by linarith)
    (by positivity) (fun y hy => by
      have s1 : ball y (8 * L) ⊆ ball x (4 * τ) := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
      obtain ⟨c₁, -, -, h⟩ := hP _ R O y L hL1 (s1.trans hsub)
      refine ⟨c₁, h.trans ?_⟩
      change CP * (1 + log L) ^ 2 * ((eM X F R).real (ball y (8 * L)) + (eM X F R).real (ball y (8 * L)) ^ 2) ≤ _
      have a1 : (eM X F R).real (ball y (8 * L)) ≤ e := measureReal_mono s1
      have a0 : 0 ≤ (eM X F R).real (ball y (8 * L)) := measureReal_nonneg
      have a2 : (eM X F R).real (ball y (8 * L)) + (eM X F R).real (ball y (8 * L)) ^ 2 ≤ 2 * e := by nlinarith
      have a3 : (1 + log L) ^ 2 ≤ K := by
        have b1 : 0 ≤ log L := Real.log_nonneg hL1
        have b2 : log L ≤ log τ := Real.log_le_log (by linarith) (by rw [hL]; linarith)
        rw [hK]; gcongr
      calc _ ≤ CP * K * (2 * e) := by gcongr
        _ = _ := by ring)
  obtain ⟨c₁, hc⟩ := hcov
  have s2 : ball x (τ + 11 / 10) ⊆ ball x (61 / 10 * L) := ball_subset_ball (by rw [hL]; linarith)
  have s3 : ball x (τ + 11 / 10) ⊆ ball x (4 * τ) := ball_subset_ball (by linarith)
  have hKe : 0 ≤ K * e := by positivity
  have hG : Gd X F x τ := by
    by_contra h
    have := bad_disk c F (s' := 4 * τ) (by linarith) hsub h
    norm_num at he1; linarith
  have h1 : ∫ z in ball x (τ + 11 / 10), ‖Wf X F R z - c₁‖ ^ 2 ≤ C * K * e := by
    refine (setIntegral_mono_set (Wf_int c F _ measure_ball_lt_top.ne c₁)
      (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall s2)).trans (hc.trans ?_)
    calc 10 ^ 7 * (2 * CP * K * e) = (2 * 10 ^ 7 * CP) * (K * e) := by ring
      _ ≤ C * (K * e) := by gcongr; rw [hC]; linarith
      _ = _ := by ring
  have := core c F (by linarith) (s3.trans hsub) hG he h1 ((measureReal_mono s3).trans heQ) hφ hsupp hl i
  refine this.trans (le_of_eq (by ring))

end Paper3.SqrtLimit.O
