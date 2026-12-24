import SqrtLimit.X.Glue.Cases
import LowerBound.KeptMargin

/-!
# Node X7, part 11: packing, and the crude pointwise bound

`card_le`: points of the piece in a rectangle. `crude`: on the whole block `Th` and `ff²` are at most
`C(C₀) (1 + |E − ∇z|² + |∇z|² 1_Off)`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

theorem alp_nonneg : 0 ≤ alp := by
  have := SphericalLogEnergy.KeptMargin.coefficient_bounds.2.1; unfold alp; linarith

theorem gam_nonneg : 0 ≤ gam := by
  have := SphericalLogEnergy.KeptMargin.coefficient_bounds.2.2; unfold gam; linarith

/-! ## Packing -/

theorem volume_recC {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) : volume.real (recC x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  have e : recC x₀ x₁ y₀ y₁ = Complex.measurableEquivRealProd ⁻¹' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := by
    ext z
    simp only [recC, mem_setOf_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
    tauto
  rw [measureReal_def, e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

/-- The number of points of the piece in a rectangle. -/
theorem card_le (D : Piece C₀ δ A L) {T : Finset ℂ} (hT : T ⊆ D.P) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (h : ∀ p ∈ T, p ∈ recC x₀ x₁ y₀ y₁) : (T.card : ℝ) ≤ 6 * ((x₁ - x₀ + 1) * (y₁ - y₀ + 1)) := by
  have hd : Set.PairwiseDisjoint (T : Set ℂ) fun p => ball p (1 / 4) := by
    intro p hp p' hp' hne
    refine disjoint_left.2 fun w h1 h2 => hne ?_
    rw [mem_ball, dist_eq_norm] at h1 h2
    exact P_far (hT hp) (hT hp') (w := w) (by linarith)
  have hsub : (⋃ p ∈ T, ball p (1 / 4)) ⊆ recC (x₀ - 1 / 4) (x₁ + 1 / 4) (y₀ - 1 / 4) (y₁ + 1 / 4) := by
    refine iUnion₂_subset fun p hp w hw => ?_
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨h1, h2, h3, h4⟩ := h p hp
    have a1 := abs_le.1 (Complex.abs_re_le_norm (w - p))
    have a2 := abs_le.1 (Complex.abs_im_le_norm (w - p))
    rw [Complex.sub_re] at a1
    rw [Complex.sub_im] at a2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h1 := measureReal_mono (μ := volume) hsub (isBounded_recC _ _ _ _).measure_lt_top.ne
  rw [volume_recC (by linarith) (by linarith), measureReal_biUnion_finset hd fun _ _ => measurableSet_ball] at h1
  have h2 (p : ℂ) : volume.real (ball p (1 / 4)) = π / 16 := by
    simp [measureReal_def, Complex.volume_ball]; ring
  simp only [h2, Finset.sum_const, nsmul_eq_mul] at h1
  have hπ := pi_gt_three
  have h3 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have a1 : 0 ≤ x₁ - x₀ := by linarith
  have a2 : 0 ≤ y₁ - y₀ := by linarith
  have h5 : (T.card : ℝ) * 3 / 16 ≤ T.card * (π / 16) := by nlinarith
  nlinarith [mul_nonneg a1 a2]

theorem card_near (D : Piece C₀ δ A L) {T : Finset ℂ} (hT : T ⊆ D.P) {w : ℂ} (h : ∀ p ∈ T, ‖w - p‖ ≤ 0.87) :
    (T.card : ℝ) ≤ 46 := by
  have := card_le D hT (x₀ := w.re - 0.87) (x₁ := w.re + 0.87) (y₀ := w.im - 0.87) (y₁ := w.im + 0.87)
    (by linarith) (by linarith) ?_
  · norm_num at this; linarith
  · intro p hp
    have a1 := abs_le.1 ((Complex.abs_re_le_norm (w - p)).trans (h p hp))
    have a2 := abs_le.1 ((Complex.abs_im_le_norm (w - p)).trans (h p hp))
    rw [Complex.sub_re] at a1
    rw [Complex.sub_im] at a2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

open Classical in
/-- A sum of indicators over the zone counts at most `46` hexagons. -/
theorem sum_hx_le (hF : Fine c) (w : ℂ) {g : Bool × ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ t ∈ ZZ c, w ∈ hx c t → g t ≤ M) :
    ∑ t ∈ ZZ c, (hx c t).indicator (fun _ => g t) w ≤ 46 * M := by
  set T := (ZZ c).filter fun t => w ∈ hx c t with hT
  have e : ∑ t ∈ ZZ c, (hx c t).indicator (fun _ => g t) w = ∑ t ∈ T, g t := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : w ∈ hx c t <;> simp [h]
  have hinj : Set.InjOn Prod.snd (T : Set (Bool × ℂ)) := fun t ht t' ht' h =>
    ZZ_ext hF (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1 h
  have h1 : (T.card : ℝ) ≤ 46 := by
    rw [← Finset.card_image_of_injOn hinj]
    refine card_near D (fun p hp => ?_) (w := w) fun p hp => ?_
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
      exact (mem_ZZ.1 (Finset.mem_filter.1 ht).1).1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
      exact (hx_norm hF (Finset.mem_filter.1 ht).2).trans (by norm_num)
  rw [e]
  calc ∑ t ∈ T, g t ≤ ∑ t ∈ T, M := Finset.sum_le_sum fun t ht => hg t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
    _ = T.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 46 * M := mul_le_mul_of_nonneg_right h1 hM

theorem NN_mem (hF : Fine c) (w : ℂ) : 0 ≤ NN c w ∧ NN c w ≤ 46 := by
  refine ⟨Finset.sum_nonneg fun t _ => indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  have := sum_hx_le hF w (g := fun _ => 1) zero_le_one fun _ _ _ => le_rfl
  simpa [NN] using this

/-- The number of cells of the piece over `w` is at most `1` almost everywhere. -/
theorem sum_K_le {Q J : Finset ℂ} {w : ℂ} (hG : Gen c Q w) (hT : J ⊆ D.P) :
    0 ≤ ∑ p ∈ J, (D.K p).indicator (fun _ => (1 : ℝ)) w ∧ ∑ p ∈ J, (D.K p).indicator (fun _ => (1 : ℝ)) w ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun p _ => indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  by_cases h : ∃ p ∈ J, w ∈ D.K p
  · obtain ⟨p, hp, hw⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp fun p' hp' hne => indicator_of_notMem (fun hw' =>
      hG.one_K p' (hT hp') p (hT hp) hne ⟨hw', hw⟩) _, indicator_of_mem hw]
  · push Not at h
    rw [Finset.sum_eq_zero fun p hp => indicator_of_notMem (h p hp) _]; exact zero_le_one

theorem sum_US_le (hF : Fine c) (w : ℂ) : 0 ≤ ∑ t ∈ US c, (hx c t).indicator (fun _ => (1 : ℝ)) w ∧
    ∑ t ∈ US c, (hx c t).indicator (fun _ => (1 : ℝ)) w ≤ 46 := by
  refine ⟨Finset.sum_nonneg fun t _ => indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg US_sub fun t _ _ => indicator_nonneg (fun _ _ => zero_le_one) _).trans
    (NN_mem hF w).2

theorem mm_abs (hF : Fine c) {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) : |mm c w| ≤ 47 := by
  have h1 := sum_K_le (J := P1 c) hG fun p hp => (mem_P1.1 hp).1
  have h2 := sum_US_le hF w
  unfold mm
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Off the balls -/

/-- The bound of the lattice fields off the lattice points. -/
def CH : ℝ := exists_latE_bound.choose

theorem CH_nonneg : 0 ≤ CH := exists_latE_bound.choose_spec.1

/-- The constant of the pointwise bounds. -/
def BB (C₀ : ℝ) : ℝ := |C₀| + CL + CH + 1

theorem BB_ge (C₀ : ℝ) : 1 ≤ BB C₀ ∧ C₀ ≤ BB C₀ ∧ (CL : ℝ) ≤ BB C₀ ∧ CH ≤ BB C₀ ∧ |C₀| + CL ≤ BB C₀ := by
  have h1 := CL.coe_nonneg
  have h2 := CH_nonneg
  have h3 := abs_nonneg C₀
  have h4 := le_abs_self C₀
  unfold BB
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The lattice field of `t` is bounded next to `t`, off the balls. -/
theorem Et_bound (hF : Fine c) {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - t.2‖ ≤ 1) (ho : Off D w) :
    ‖Et c t w‖ ≤ CH := by
  refine exists_latE_bound.choose_spec.2 _ _ _ fun l hl => ?_
  by_contra h'
  push Not at h'
  have hη := hF.hη
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  have h5 : ‖l - t.2‖ ≤ 1.1 := by
    rw [show l - t.2 = (w - t.2) - (w - l) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 l t.2)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false l t.2)
  obtain ⟨p, hp, h6, -⟩ := exists_partner hF (s := t.1) (i := iw c t.2) hl (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith)
  have h7 := ho p hp
  have h8 : ‖w - p‖ ≤ ‖w - l‖ + ‖p - l‖ := by
    rw [show w - p = (w - l) - (p - l) by ring]; exact norm_sub_le _ _
  linarith

theorem FF_bound (hF : Fine c) {w : ℂ} (ho : Off D w) : ‖FF c w‖ ≤ 46 * CH := by
  have h1 : ‖FF c w‖ ≤ ∑ t ∈ ZZ c, (hx c t).indicator (fun _ => ‖Et c t w‖) w := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    by_cases h : w ∈ hx c t
    · rw [indicator_of_mem h, Fx_eq hF ht h fun h' => ?_]
      have h2 := ho t.2 (mem_ZZ.1 ht).1
      have h3 := ZZ_ct hF t
      have h4 := hF.hη
      rw [h', norm_sub_rev] at h2; linarith
    · rw [indicator_of_notMem h, Fx, hexE, indicator_of_notMem (show w ∉ hexCell (an c t) (ct c t) from h), norm_zero]
  exact h1.trans (sum_hx_le hF w CH_nonneg fun t ht hw => Et_bound hF ht ((hx_norm hF hw).trans (by norm_num)) ho)

theorem zp_bound {w : ℂ} (hw : w ∈ inner A L) (ho : Off D w) : |zp D w| ≤ C₀ :=
  D.z_bound w hw fun p hp => by have := ho p hp; linarith

/-- The inner part off the balls. -/
theorem AI_bound (hF : Fine c) {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) (hw : w ∈ inner A L) (ho : Off D w) :
    |AI c w| ≤ BB C₀ ∧ ‖gradient (AI c) w‖ ≤ ‖gp D w‖ + 18 * BB C₀ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := BB_ge C₀
  have hfar : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖ := fun p hp => by have := ho p hp; linarith
  have z1 : Zh D w = zp D w := Zh_far hfar
  have z2 : gradient (Zh D) w = gp D w := gZh_far hG hfar
  have hz : |zp D w| ≤ |C₀| := (zp_bound hw ho).trans (le_abs_self _)
  have hCL := CL.coe_nonneg
  have hg0 := norm_nonneg (gp D w)
  by_cases h : ∀ p ∈ P0 c, 0.18 < ‖w - p‖
  · obtain ⟨a1, a2⟩ := AI_off hG h
    rw [a1, a2, z1, z2]
    exact ⟨by linarith, by linarith⟩
  · push Not at h
    obtain ⟨p, hp, hwp⟩ := h
    have hψ := psi_mem p w
    have hgψ := norm_grad_psi p w
    by_cases hu : ∃ t ∈ US c, t.2 = p
    · obtain ⟨t, ht, rfl⟩ := hu
      obtain ⟨a1, a2⟩ := AI_used hF hG ht (by linarith)
      have hB := Bt_bound (c := c) t w
      have hgB := X.norm_gradient_le (Bt_lip (c := c) t) w
      rw [a1, a2, z1, z2]
      constructor
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hψ.1, abs_of_nonneg (by linarith [hψ.2] : 0 ≤ 1 - psi t.2 w)]
        have c1 : (1 - psi t.2 w) * |zp D w| ≤ 1 * |C₀| := mul_le_mul (by linarith [hψ.1]) hz (abs_nonneg _) zero_le_one
        have c2 : psi t.2 w * |Bt c t w| ≤ 1 * CL := mul_le_mul hψ.2 hB (abs_nonneg _) zero_le_one
        linarith
      · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ.1,
          abs_of_nonneg (by linarith [hψ.2] : 0 ≤ 1 - psi t.2 w)]
        have c1 : (1 - psi t.2 w) * ‖gp D w‖ ≤ 1 * ‖gp D w‖ := mul_le_mul_of_nonneg_right (by linarith [hψ.1]) hg0
        have c2 : psi t.2 w * ‖gradient (Bt c t) w‖ ≤ 1 * CL := mul_le_mul hψ.2 hgB (norm_nonneg _) zero_le_one
        have c3 : |Bt c t w - zp D w| ≤ BB C₀ := (abs_sub _ _).trans (by linarith)
        have c4 : |Bt c t w - zp D w| * ‖gradient (psi t.2) w‖ ≤ BB C₀ * 17 :=
          mul_le_mul c3 hgψ (norm_nonneg _) (by linarith)
        linarith
    · push Not at hu
      obtain ⟨a1, a2⟩ := AI_unused hG hp hu (by linarith)
      rw [a1, a2, z1, z2]
      constructor
      · rw [abs_mul, abs_of_nonneg (by linarith [hψ.2] : 0 ≤ 1 - psi p w)]
        have c1 : (1 - psi p w) * |zp D w| ≤ 1 * |C₀| := mul_le_mul (by linarith [hψ.1]) hz (abs_nonneg _) zero_le_one
        linarith
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hψ.2] : 0 ≤ 1 - psi p w)]
        have c1 : (1 - psi p w) * ‖gp D w‖ ≤ 1 * ‖gp D w‖ := mul_le_mul_of_nonneg_right (by linarith [hψ.1]) hg0
        have c4 : |zp D w| * ‖gradient (psi p) w‖ ≤ BB C₀ * 17 := mul_le_mul (by linarith) hgψ (norm_nonneg _) (by linarith)
        linarith

theorem norm_grad_th (w : ℂ) : ‖gradient (th c) w‖ ≤ 1 := by simpa using X.norm_gradient_le (lip_th (c := c)) w

theorem AA_bound (hF : Fine c) {Q : Finset ℂ} {w : ℂ} (hG : Gen c Q w) (hw : w ∈ inner A L) (ho : Off D w) :
    |AA c w| ≤ BB C₀ ∧ ‖gradient (AA c) w‖ ≤ ‖gp D w‖ + 19 * BB C₀ := by
  obtain ⟨h1, h2⟩ := AI_bound hF hG hw ho
  have ht := th_mem (c := c) w
  have hg := norm_grad_th (c := c) w
  have hB : 1 ≤ BB C₀ := (BB_ge C₀).1
  constructor
  · rw [AA, abs_mul, abs_of_nonneg ht.1]
    calc _ ≤ 1 * BB C₀ := mul_le_mul ht.2 h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [grad_AA hG]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have c1 : th c w * ‖gradient (AI c) w‖ ≤ 1 * ‖gradient (AI c) w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have c2 : |AI c w| * ‖gradient (th c) w‖ ≤ BB C₀ * 1 := mul_le_mul h1 hg (norm_nonneg _) (by linarith)
    linarith

/-! ## The crude bound -/

open Classical in
/-- `|∇z|²` off the balls. -/
def Gg (D : Piece C₀ δ A L) (w : ℂ) : ℝ := if Off D w then ‖gp D w‖ ^ 2 else 0

theorem Gg_nonneg (w : ℂ) : 0 ≤ Gg D w := by unfold Gg; split_ifs <;> positivity
theorem e2_nonneg (w : ℂ) : 0 ≤ e2 D w := by unfold e2; positivity

/-- The constant of `crude`. -/
def KC (C₀ : ℝ) : ℝ := 10 ^ 7 * BB C₀ ^ 2 * (1 + alp)

theorem KC_ge (C₀ : ℝ) : 1 ≤ KC C₀ := by
  have h1 := (BB_ge C₀).1
  have h2 := alp_nonneg
  have h3 : 1 ≤ BB C₀ ^ 2 := one_le_pow₀ h1
  unfold KC; nlinarith

theorem crude (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {w : ℂ} (hG : Gen c Q w) (hwQ : w ∉ Q)
    (hw : w ∈ inner A L) : Th c Q w ≤ KC C₀ * (1 + e2 D w + Gg D w) ∧ ff c Q w ^ 2 ≤ KC C₀ * (1 + e2 D w + Gg D w) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := BB_ge C₀
  set B := BB C₀ with hB
  have hα := alp_nonneg
  have he := e2_nonneg (D := D) w
  have hg := Gg_nonneg (D := D) w
  have hπ := pi_gt_three
  have hπ4 := pi_lt_four
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ b1
  have hK : KC C₀ = 10 ^ 7 * B ^ 2 * (1 + alp) := rfl
  have hK1 : 10 ^ 7 * (1 + alp) ≤ KC C₀ := by rw [hK]; nlinarith
  have hK2 : 10 ^ 7 * B ^ 2 ≤ KC C₀ := by rw [hK]; nlinarith
  have hS : 1 ≤ 1 + e2 D w + Gg D w := by linarith
  have base : ∀ x : ℝ, x ≤ KC C₀ → x ≤ KC C₀ * (1 + e2 D w + Gg D w) := fun x hx =>
    hx.trans (le_mul_of_one_le_right (by linarith [KC_ge C₀]) hS)
  have hπi : π⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
  by_cases hf : Free c w
  · obtain ⟨a1, a2, a3, a4, a5⟩ := case_free hF hQ hf hG hwQ
    have h400 : 400 / π ≤ 400 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨base _ ?_, base _ ?_⟩
    · rw [Th, a1, a3, zero_div]; nlinarith
    · have : ff c Q w ^ 2 ≤ 800 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
      nlinarith
  rcases cases_point D c w with ⟨p, hp, h⟩ | ⟨t, ht, h⟩ | ⟨p, hp, hu, h⟩ | ho
  · obtain ⟨a1, a2, a3⟩ := case_kept hF hQ hp hG h
    refine ⟨?_, ?_⟩
    · rw [Th, a1, a2, zero_mul, mul_zero, zero_add, zero_add]
      have : e2 D w / π ≤ e2 D w := div_le_self he (by linarith)
      nlinarith [KC_ge C₀]
    · rw [a3]; have := KC_ge C₀; norm_num; positivity
  · obtain ⟨a1, a2, a3⟩ := case_used hF hQ ht hG h
    refine ⟨base _ ?_, ?_⟩
    · have hms : ms c Q w ≤ (2 * B) ^ 2 := by
        rw [ms, a3]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        have ht' := th_mem (c := c) w
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht'.2])]
        have c1 : (1 - th c w) * ‖gradient (Bt c t) w‖ ≤ 1 * CL :=
          mul_le_mul (by linarith [ht'.1]) (X.norm_gradient_le (Bt_lip t) w) (norm_nonneg _) zero_le_one
        have c2 : |Bt c t w| * ‖gradient (th c) w‖ ≤ CL * 1 :=
          mul_le_mul (Bt_bound t w) (norm_grad_th w) (norm_nonneg _) CL.coe_nonneg
        linarith
      have hms0 : 0 ≤ ms c Q w := by unfold ms; positivity
      rw [Th, a1, zero_mul, mul_zero, zero_add, zero_add]
      have : ms c Q w / π ≤ ms c Q w := div_le_self hms0 (by linarith)
      nlinarith
    · rw [a2]; have := KC_ge C₀; norm_num; positivity
  · obtain ⟨a1, a2, a3, a4⟩ := case_none hF hQ hp hu hf hG h
    refine ⟨base _ ?_, base _ ?_⟩
    · rw [Th, a1, a2, a3, zero_div]; nlinarith
    · rw [a4]; nlinarith
  · obtain ⟨z1, z2, z3⟩ := case_off hF hQ hf ho
    obtain ⟨h1, h2⟩ := AA_bound hF hG hw ho
    have hmm := mm_abs hF hG
    have hFF := FF_bound hF ho
    have hN := NN_mem hF w
    have hχ := chi_mem (c := c) w
    set g := ‖gp D w‖ with hgdef
    set e := ‖D.E w - gp D w‖ with hedef
    have hg0 : 0 ≤ g := norm_nonneg _
    have he0 : 0 ≤ e := norm_nonneg _
    have hG2 : Gg D w = g ^ 2 := by unfold Gg; rw [if_pos ho]
    have hE2 : e2 D w = e ^ 2 := rfl
    have hE : ‖D.E w‖ ≤ g + e := by
      rw [show D.E w = gp D w + (D.E w - gp D w) by ring]; exact norm_add_le _ _
    have hE1 : ‖E1 c Q w‖ ≤ g + e + 46 * B := by
      rw [E1_not_free hQ hf]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hχ.1,
        abs_of_nonneg (by linarith [hχ.2] : 0 ≤ 1 - chi c w)]
      have c1 : chi c w * ‖D.E w‖ ≤ 1 * (g + e) := mul_le_mul hχ.2 hE (norm_nonneg _) zero_le_one
      have c2 : (1 - chi c w) * ‖FF c w‖ ≤ 1 * (46 * CH) := mul_le_mul (by linarith [hχ.1]) hFF (norm_nonneg _) zero_le_one
      linarith
    have hms : ms c Q w ≤ (2 * g + e + 65 * B) ^ 2 := by
      rw [ms, z2]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith
    have hms0 : 0 ≤ ms c Q w := by unfold ms; positivity
    have hO : |OM c Q w| ≤ 2 * B + (g + 19 * B) ^ 2 := by
      rw [z3]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; norm_num; exact h1
      · rw [abs_of_nonneg (by positivity)]
        refine (div_le_self (by positivity) (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    rw [hG2, hE2]
    have q1 : (2 * g + e + 65 * B) ^ 2 ≤ 3 * (4 * g ^ 2 + e ^ 2 + 65 ^ 2 * B ^ 2) := by
      nlinarith only [sq_nonneg (2 * g - e), sq_nonneg (2 * g - 65 * B), sq_nonneg (e - 65 * B)]
    have q2 : (g + 19 * B) ^ 2 ≤ 2 * (g ^ 2 + 19 ^ 2 * B ^ 2) := by nlinarith only [sq_nonneg (g - 19 * B)]
    have q3 : B ≤ B ^ 2 := by nlinarith only [b1]
    set P := B ^ 2 * (1 + e ^ 2 + g ^ 2) with hP
    have hg2 := sq_nonneg g
    have he2 := sq_nonneg e
    have p1 : B ^ 2 ≤ P := le_mul_of_one_le_right (by positivity) (by linarith)
    have p2 : 1 + e ^ 2 + g ^ 2 ≤ P := le_mul_of_one_le_left (by positivity) hB2
    have p3 : 0 ≤ alp * P := by positivity
    have p4 : alp ≤ alp * P := le_mul_of_one_le_right hα (by linarith)
    have hKe : KC C₀ * (1 + e ^ 2 + g ^ 2) = 10 ^ 7 * P + 10 ^ 7 * (alp * P) := by rw [hK, hP]; ring
    constructor
    · have r1 : mm c w * OM c Q w ≤ 47 * (2 * B + (g + 19 * B) ^ 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hmm hO (abs_nonneg _) (by norm_num)
      have r2 : alp * mm c w ≤ alp * 47 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmm) hα
      have r3 : ms c Q w / π ≤ (2 * g + e + 65 * B) ^ 2 := (div_le_self hms0 (by linarith)).trans hms
      rw [Th, hKe]
      linarith only [r1, r2, r3, q1, q2, q3, p1, p2, p3, p4, hg2, he2]
    · have hf1 : |ff c Q w| ≤ 400 + 10 * (g + e + 46 * B) := by
        have s1 : |⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ| ≤ (g + e + 46 * B) * 10 := by
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (norm_grad_chi w) (norm_nonneg _) (by positivity))
          exact (norm_sub_le _ _).trans (by linarith)
        have s2 : 0 ≤ chi c w + (1 - chi c w) * NN c w ∧ chi c w + (1 - chi c w) * NN c w ≤ 47 := by
          constructor
          · have := mul_nonneg (by linarith [hχ.2] : 0 ≤ 1 - chi c w) hN.1; linarith [hχ.1]
          · have : (1 - chi c w) * NN c w ≤ 1 * 46 := mul_le_mul (by linarith [hχ.1]) hN.2 hN.1 zero_le_one
            linarith [hχ.2]
        have s3 : 2 * π * (chi c w + (1 - chi c w) * NN c w) ≤ 8 * 47 :=
          mul_le_mul (by linarith) s2.2 s2.1 (by norm_num)
        have s4 : 0 ≤ 2 * π * (chi c w + (1 - chi c w) * NN c w) := mul_nonneg (by linarith) s2.1
        rw [ff, rho_not_free hQ hf]
        rw [abs_le] at s1 ⊢
        constructor <;> linarith only [s1.1, s1.2, s3, s4, hπ, hπ4]
      have hf2 : ff c Q w ^ 2 ≤ (400 + 10 * (g + e + 46 * B)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
      have hf3 : (400 + 10 * (g + e + 46 * B)) ^ 2 ≤ (10 * g + 10 * e + 860 * B) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hf4 : (10 * g + 10 * e + 860 * B) ^ 2 ≤ 3 * (100 * g ^ 2 + 100 * e ^ 2 + 860 ^ 2 * B ^ 2) := by
        nlinarith only [sq_nonneg (10 * g - 10 * e), sq_nonneg (10 * g - 860 * B), sq_nonneg (10 * e - 860 * B)]
      rw [hKe]
      linarith only [hf2, hf3, hf4, q3, p1, p2, p3, hg2, he2]

end Paper3.SqrtLimit.X.GlueAux
