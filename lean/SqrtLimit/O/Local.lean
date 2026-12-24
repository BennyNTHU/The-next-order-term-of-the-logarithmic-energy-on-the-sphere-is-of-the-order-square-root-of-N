import SqrtLimit.O.Field

/-!
# Node O, part 8: a disk covered by good faces

`Gd X F x s`: every face that meets `ball x s` is good; `Sf X F x s`: the faces that meet it. The parts `Kt` of the good
faces are triangles of diameter `≤ 11/10` and area `≥ 7/20` (`face_tri`, `face_area`), overlapping in null sets
(`ae_unique`); integrals over the disk split into integrals over the faces (`sum_faces`).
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

/-- All faces that meet the disk are good. -/
def Gd (X : Configuration N) (F : Frame) (x : ℂ) (s : ℝ) : Prop :=
  ∀ z ∈ ball x s, ∀ t ∈ T (Zc X), z ∈ Kt X F t → triSq (Zc X) t ≤ etaS ^ 2

/-- The faces that meet the disk. -/
def Sf (X : Configuration N) (F : Frame) (x : ℂ) (s : ℝ) : Finset (Fin N × Fin N × Fin N) :=
  (T (Zc X)).filter fun t => ∃ z ∈ ball x s, z ∈ Kt X F t

theorem mem_Sf {X : Configuration N} {F : Frame} {x : ℂ} {s : ℝ} {t : Fin N × Fin N × Fin N} :
    t ∈ Sf X F x s ↔ t ∈ T (Zc X) ∧ ∃ z ∈ ball x s, z ∈ Kt X F t := by
  unfold Sf; rw [mem_filter]

theorem Gd.mono {X : Configuration N} {F : Frame} {x : ℂ} {s s' : ℝ} (h : Gd X F x s) (hs : s' ≤ s) :
    Gd X F x s' := fun z hz => h z (ball_subset_ball hs hz)

section Face

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
  (ht : t ∈ T (Zc X)) (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R + 5) (hK : z ∈ Kt X F t)
include c ht hg hz hK

omit ht in
theorem face_tri : Kt X F t = Tri (Pc X F t.1) (Pc X F t.2.1) (Pc X F t.2.2) :=
  Set.ext fun y => reg_iff c F (fun _ hi => (c.vert F hg hz hK hi).1) y

theorem side_le {i j : Fin N} (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) :
    ‖Pc X F j - Pc X F i‖ ≤ 11 / 10 ∧ 9 / 10 ≤ ‖Pc X F j - Pc X F i‖ := by
  have h1 := (side c F hg hz hK hi hj hij).1
  change _ ≤ Et X R t at h1
  obtain ⟨-, hE, -⟩ := Et_le c hg
  obtain ⟨a, b⟩ := abs_le.mp h1
  constructor <;> nlinarith [norm_nonneg (Pc X F j - Pc X F i)]

theorem face_diam {y w : ℂ} (hy : y ∈ Kt X F t) (hw : w ∈ Kt X F t) : ‖y - w‖ ≤ 11 / 10 := by
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  rw [face_tri c F hg hz hK] at hy hw
  exact tri_diam (side_le c F ht hg hz hK (memT_fst t) (memT_snd t) l1.ne).1
    (side_le c F ht hg hz hK (memT_fst t) (memT_thd t) (l1.trans l2).ne).1
    (side_le c F ht hg hz hK (memT_snd t) (memT_thd t) l2.ne).1 hy hw

theorem face_area : 7 / 20 ≤ volume.real (Kt X F t) := by
  obtain ⟨hc, hc2, -⟩ := face_ab c F ht hg hz hK
  rw [face_tri c F hg hz hK, area_tri hc]; linarith

/-- Almost every point of a good face lies in no other face. -/
theorem ae_unique : ∀ᵐ y ∂(volume.restrict (Kt X F t)), ∀ t' ∈ T (Zc X), y ∈ Kt X F t' → t' = t := by
  have h0 := volume_triB (Pc X F t.1) (Pc X F t.2.1) (Pc X F t.2.2)
  have hm := (isClosed_Kt c.hZ F ht).measurableSet
  rw [ae_restrict_iff' hm]
  have h1 : ∀ᵐ y : ℂ, y ∉ TriB (Pc X F t.1) (Pc X F t.2.1) (Pc X F t.2.2) := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [h1] with y hy hyK t' ht' hyt'
  -- interior barycentric coordinates
  have hyK0 : chartPt N F y ∈ region (Zc X) t := hyK
  obtain ⟨a, b, ha, hb, hab, he⟩ := hyK0
  have key : 0 < a ∧ 0 < b ∧ a + b < 1 := by
    by_contra hcon
    apply hy
    -- redo the coordinates of `reg_iff`
    have hv := fun i hi => (c.vert F hg hz hK (i := i) hi).1
    have hρ := c.ρpos
    have hρc : (rhoN N : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have p1 := hv _ (memT_fst t)
    have p2 := hv _ (memT_snd t)
    have p3 := hv _ (memT_thd t)
    set n₁ := ⟪Zc X t.1, F.u⟫
    set n₂ := ⟪Zc X t.2.1, F.u⟫
    set n₃ := ⟪Zc X t.2.2, F.u⟫
    have q : ∀ i, 0 < ⟪Zc X i, F.u⟫ → pln F (Zc X i) = ((⟪Zc X i, F.u⟫ : ℝ) : ℂ) * ((rhoN N : ℂ) * Pc X F i) :=
      fun i hi => by rw [rho_Pc c]; exact pln_eq_inv F hi
    have q1 := q _ p1
    have q2 := q _ p2
    have q3 := q _ p3
    set n := ⟪chartPt N F y, F.u⟫ with hn
    have hn0 : 0 < n := by
      rw [hn, chartPt, SqrtUpper.A.inner_gnomF_u]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have qz : pln F (chartPt N F y) = (n : ℂ) * ((rhoN N : ℂ) * y) := pln_gnomF F _
    set k := ‖Bary (Zc X) t a b‖⁻¹ with hk
    have hk0 : 0 ≤ k := inv_nonneg.mpr (norm_nonneg _)
    rw [bary_comb] at he
    have e1 : n = k * ((1 - a - b) * n₁ + a * n₂ + b * n₃) := by
      rw [hn, he, real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
    have e2 : (n : ℂ) * y = (k : ℂ) * (((1 - a - b) * n₁ : ℝ) * Pc X F t.1 + ((a * n₂ : ℝ) : ℂ) * Pc X F t.2.1 +
        ((b * n₃ : ℝ) : ℂ) * Pc X F t.2.2) := by
      apply mul_left_cancel₀ hρc
      have : (rhoN N : ℂ) * ((n : ℂ) * y) = pln F (chartPt N F y) := by rw [qz]; ring
      rw [this, he, pln_smul, pln_add, pln_add, pln_smul, pln_smul, pln_smul, q1, q2, q3]
      push_cast; ring
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hs0 : 0 ≤ k * ((1 - a - b) * n₁) := mul_nonneg hk0 (mul_nonneg (by linarith) p1.le)
    refine ⟨k * (a * n₂) / n, k * (b * n₃) / n, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [← add_div, div_le_one hn0]; linarith
    · by_cases ha0 : 0 < a
      · by_cases hb0 : 0 < b
        · right; right
          have h1 : 1 - a - b = 0 := by
            have : ¬ a + b < 1 := fun h => hcon ⟨ha0, hb0, h⟩
            linarith
          rw [h1] at e1
          rw [← add_div, div_eq_one_iff_eq hn0.ne', e1]; ring
        · right; left
          rw [le_antisymm (not_lt.mp hb0) hb]; simp
      · left
        rw [le_antisymm (not_lt.mp ha0) ha]; simp
    · apply mul_left_cancel₀ hnc
      rw [e2]
      have e3 : (n : ℂ) = k * ((1 - a - b) * n₁ + a * n₂ + b * n₃) := by exact_mod_cast e1
      push_cast
      field_simp
      rw [e3]; ring
  obtain ⟨a', b', h'⟩ := hyt'
  exact surfTri_int c.hZ.2.1 c.hZ.2.2.1 c.hZ.2.2.2 c.hZ.1 ht t' ht' ⟨ha, hb, hab, he⟩ key.1 key.2.1 key.2.2 h'

/-- The chosen face is `t` almost everywhere on `t`. -/
theorem ae_faceFn : ∀ᵐ y ∂(volume.restrict (Kt X F t)),
    ∀ {β : Type} (f : Fin N × Fin N × Fin N → β) (d : β), faceFn X (chartPt N F y) f d = f t := by
  have hm := (isClosed_Kt c.hZ F ht).measurableSet
  filter_upwards [ae_unique c F ht hg hz hK, ae_restrict_mem hm] with y hy hyK β f d
  rcases faceFn_cases' X (chartPt N F y) with ⟨t', ht', -, hK', he⟩ | ⟨hn, -⟩
  · rw [he, hy t' ht' hK']
  · exact absurd ⟨t, ht, hg, hyK⟩ hn

end Face

section Disk

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s : ℝ}
  (hsub : ball x s ⊆ ball (0 : ℂ) R) (hG : Gd X F x s)
include c hsub hG

/-- The data of a face in `Sf`. -/
theorem Sf_data {t : Fin N × Fin N × Fin N} (ht : t ∈ Sf X F x s) :
    t ∈ T (Zc X) ∧ triSq (Zc X) t ≤ etaS ^ 2 ∧ ∃ z ∈ ball x s, ‖z‖ ≤ R + 5 ∧ z ∈ Kt X F t := by
  obtain ⟨htT, z, hz, hK⟩ := mem_Sf.mp ht
  exact ⟨htT, hG z hz t htT hK, z, hz, by have := mem_ball_zero_iff.mp (hsub hz); linarith, hK⟩

theorem Sf_subset {t : Fin N × Fin N × Fin N} (ht : t ∈ Sf X F x s) : Kt X F t ⊆ ball x (s + 11 / 10) := by
  obtain ⟨htT, hg, z, hzb, hz, hK⟩ := Sf_data c F hsub hG ht
  intro y hy
  have h1 := face_diam c F htT hg hz hK hy hK
  rw [mem_ball, dist_eq_norm] at hzb ⊢
  calc ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < _ := by linarith

/-- **Splitting an integral over the faces.** -/
theorem sum_faces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : IntegrableOn f (ball x s)) :
    ∫ z in ball x s, f z = ∑ t ∈ Sf X F x s, ∫ z in Kt X F t ∩ ball x s, f z := by
  have hU : ball x s = ⋃ t : Sf X F x s, Kt X F t.1 ∩ ball x s := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hz
      obtain ⟨t, ht, hK⟩ := exists_face c.hZ F z
      exact ⟨⟨t, mem_Sf.mpr ⟨ht, z, hz, hK⟩⟩, hK, hz⟩
    · rintro ⟨t, -, hz⟩; exact hz
  have hm : ∀ t : Sf X F x s, MeasurableSet (Kt X F t.1 ∩ ball x s) := fun t =>
    ((isClosed_Kt c.hZ F (mem_Sf.mp t.2).1).measurableSet).inter measurableSet_ball
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun t : Sf X F x s => Kt X F t.1 ∩ ball x s) := by
    intro t t' hne
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hsub hG t.2
    have h := ae_unique c F htT hg hz hK
    rw [ae_restrict_iff' (isClosed_Kt c.hZ F htT).measurableSet] at h
    refine measure_mono_null ?_ (ae_iff.mp h)
    rintro y ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
    simp only [Set.mem_setOf_eq, not_forall]
    exact ⟨h1, t'.1, (mem_Sf.mp t'.2).1, h2, fun e => hne (Subtype.ext e.symm)⟩
  conv_lhs => rw [hU]
  rw [integral_iUnion_ae (fun t => (hm t).nullMeasurableSet) hd (by rw [← hU]; exact hf), tsum_fintype,
    Finset.sum_coe_sort (Sf X F x s) fun t => ∫ z in Kt X F t ∩ ball x s, f z]

end Disk

section Mass

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s : ℝ}
  (hsub : ball x (s + 11 / 10) ⊆ ball (0 : ℂ) R) (hG : Gd X F x s)
include c hsub hG

/-- The number of faces that meet a disk. -/
theorem card_Sf (hs : 0 ≤ s) (hG' : Gd X F x (s + 11 / 10)) :
    ((Sf X F x s).card : ℝ) ≤ 3 * π * (s + 11 / 10) ^ 2 := by
  have hs' : ball x s ⊆ ball (0 : ℂ) R := (ball_subset_ball (by linarith)).trans hsub
  have h1 := sum_faces c F hsub hG' (f := fun _ => (1 : ℝ)) (integrableOn_const measure_ball_lt_top.ne)
  have hsf : Sf X F x s ⊆ Sf X F x (s + 11 / 10) := fun t ht => by
    obtain ⟨h1, z, hz, h2⟩ := mem_Sf.mp ht
    exact mem_Sf.mpr ⟨h1, z, ball_subset_ball (by linarith) hz, h2⟩
  have h2 : ∑ t ∈ Sf X F x s, (7 / 20 : ℝ) ≤
      ∑ t ∈ Sf X F x (s + 11 / 10), ∫ z in Kt X F t ∩ ball x (s + 11 / 10), (1 : ℝ) := by
    refine (Finset.sum_le_sum fun t ht => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsf fun _ _ _ => integral_nonneg fun _ => zero_le_one)
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
    rw [Set.inter_eq_left.mpr (Sf_subset c F hs' hG ht), setIntegral_const, smul_eq_mul, mul_one]
    exact face_area c F htT hg hz hK
  rw [← h1, setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul, measureReal_def,
    Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow (by linarith),
    ENNReal.toReal_ofReal (by positivity)] at h2
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi] at h2
  nlinarith [pi_pos, sq_nonneg (s + 11 / 10)]

/-- The strain of a face is bounded by the mass of `e`. -/
theorem Et_mass {t : Fin N × Fin N × Fin N} (ht : t ∈ Sf X F x s) (_hs : 0 ≤ s) :
    Et X R t ^ 2 ≤ 240 * (eM X F R).real (ball x (s + 11 / 10)) := by
  have hs' : ball x s ⊆ ball (0 : ℂ) R := (ball_subset_ball (by linarith)).trans hsub
  obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hs' hG ht
  have hKs := Sf_subset c F hs' hG ht
  have hm := (isClosed_Kt c.hZ F htT).measurableSet
  haveI := eM_finite c F
  have h1 : (eM X F R).real (Kt X F t) ≤ (eM X F R).real (ball x (s + 11 / 10)) := measureReal_mono hKs
  rw [eM_real c F (hKs.trans hsub) hm] at h1
  have hfin : volume (Kt X F t) ≠ ⊤ := ((measure_mono hKs).trans_lt measure_ball_lt_top).ne
  have h2 : ∫ _z in Kt X F t, (Et X R t ^ 2 / 80) ≤ ∫ z in Kt X F t, dens X F R z := by
    refine integral_mono_ae (integrableOn_const hfin) (dens_integrableOn c F (hKs.trans hsub)) ?_
    filter_upwards [ae_faceFn c F htT hg hz hK] with y hy
    have h3 := (Et_le c hg).2.2
    have h4 : 0 ≤ (nbS X F).indicator (1 : ℂ → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    unfold dens; rw [hy]
    linarith
  rw [setIntegral_const, smul_eq_mul] at h2
  have h5 := face_area c F htT hg hz hK
  have h6 : 0 ≤ Et X R t ^ 2 := sq_nonneg _
  nlinarith

end Mass

/-- If the disk meets a bad face, `e` is large nearby. -/
theorem bad_disk {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s s' : ℝ}
    (hss : s + 7 / 10 ≤ s') (hsub : ball x s' ⊆ ball (0 : ℂ) R) (hG : ¬ Gd X F x s) :
    1 ≤ (eM X F R).real (ball x s') := by
  unfold Gd at hG
  push Not at hG
  obtain ⟨y, hy, t, ht, hK, hb⟩ := hG
  have h1 : ball y (7 / 10) ⊆ ball x s' := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hy; linarith
  haveI := eM_finite c F
  refine le_trans ?_ (measureReal_mono h1)
  rw [eM_real c F (h1.trans hsub) measurableSet_ball]
  have h2 : ∫ _z in ball y (7 / 10), (1 : ℝ) ≤ ∫ z in ball y (7 / 10), dens X F R z := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (dens_integrableOn c F (h1.trans hsub))
      measurableSet_ball fun z hz => ?_
    rw [mem_ball, dist_eq_norm] at hz
    exact dens_bad c F (by linarith) ht (not_le.mpr hb) hK
  refine le_trans ?_ h2
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  nlinarith [pi_gt_three]

end Paper3.SqrtLimit.O
