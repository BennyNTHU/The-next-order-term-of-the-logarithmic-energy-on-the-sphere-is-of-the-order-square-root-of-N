import SqrtLimit.X.Glue.Fill

/-!
# Node X7, part 18: the new points and the free sides

`gap_low`, `col_low`: the base rectangles need a nonnegative, not too large number of new points. `exists_choice`: new
points and free sides such that all rectangles are neutral.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

theorem freeQ_empty : FreeQ c ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

/-! ## The main rectangles -/

theorem Mb_fin (s : Bool) (j : ℕ) : volume (Mb c s j) ≠ ⊤ := sbox_fin _ _ _ _ _

theorem Mb_meas (s : Bool) (j : ℕ) : MeasurableSet (Mb c s j) := (isOpen_sbox _ _ _ _ _).measurableSet

/-- `∫ (Ph1 + Ph2)` over a main rectangle. -/
theorem Ph_main (hF : Fine c) (hδ : δ ≤ 1) (s : Bool) {j : ℕ} (hj : j < c.win - 1) :
    IntegrableOn (fun w => Ph1 c w + Ph2 c w) (Mb c s j) ∧ ∫ w in Mb c s j, (Ph1 c w + Ph2 c w) ≤ 2 * bW R η δ := by
  obtain ⟨a1, a2⟩ := Ph_window hF hδ s ⟨j, by omega⟩
  obtain ⟨b1, b2⟩ := Ph_window hF hδ s ⟨j + 1, by omega⟩
  have hu := a1.union b1
  have hsub := Mb_window hF (s := s) hj
  refine ⟨hu.mono_set hsub, ?_⟩
  have hnn : ∀ w, 0 ≤ Ph1 c w + Ph2 c w := fun w => add_nonneg (Ph1_nonneg w) (Ph2_nonneg w)
  refine (setIntegral_mono_set hu (Eventually.of_forall hnn) (Eventually.of_forall hsub)).trans ?_
  refine (setIntegral_union_le hnn a1 b1 (measurableSet_Xw s _)).trans ?_
  linarith
where
  setIntegral_union_le {f : ℂ → ℝ} (hf : ∀ w, 0 ≤ f w) {X Z : Set ℂ} (h1 : IntegrableOn f X) (h2 : IntegrableOn f Z)
      (hZ : MeasurableSet Z) : ∫ w in X ∪ Z, f w ≤ (∫ w in X, f w) + ∫ w in Z, f w := by
    have e : X ∪ Z = X \ Z ∪ Z := by rw [sdiff_union_self]
    rw [e, setIntegral_union disjoint_sdiff_left hZ (h1.mono_set sdiff_subset) h2]
    exact add_le_add (setIntegral_mono_set h1 (Eventually.of_forall hf) (Eventually.of_forall sdiff_subset)) le_rfl

theorem ff_main_sq (hF : Fine c) (hδ : δ ≤ 1) {Q : Finset ℂ} (hQ : FreeQ c Q) (s : Bool) {j : ℕ} (hj : j < c.win - 1) :
    ∫ w in Mb c s j, ff c Q w ^ 2 ≤ KF C₀ * (2 * bW R η δ) := by
  obtain ⟨a1, a2⟩ := Ph_main hF hδ s hj
  have hK : 0 ≤ KF C₀ := by
    have := alp_nonneg; have := (BB_ge C₀).1; unfold KF; positivity
  have h1 : ∫ w in Mb c s j, ff c Q w ^ 2 ≤ ∫ w in Mb c s j, KF C₀ * (Ph1 c w + Ph2 c w) := by
    refine integral_mono_ae (ff_int hF Q (Mb_fin s j)).2 (a1.const_mul _) ?_
    filter_upwards [ae_restrict_mem (Mb_meas s j), ae_restrict_of_ae (ae_gen hF Q)] with w hw hG
    exact (fine_bound hF hQ (Mb_InM hF hj hw) hG).2
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left a2 hK)

/-- The flux of a main rectangle is small. -/
theorem flux_main (hF : Fine c) (hδ : δ ≤ 1) {Q : Finset ℂ} (hQ : FreeQ c Q) (s : Bool) {j : ℕ} (hj : j < c.win - 1)
    (hs : 16 * R * (KF C₀ * (2 * bW R η δ)) ≤ 1 / 2) : |∫ w in Mb c s j, ff c Q w| ≤ 1 / 2 := by
  have hR := R_pos hF
  obtain ⟨i1, i2⟩ := ff_int hF Q (Mb_fin (c := c) s j)
  have h1 := abs_int_le (Mb_fin (c := c) s j) i1 i2 (l := 16 * R) (by linarith)
  have h2 := ff_main_sq hF hδ hQ s hj
  obtain ⟨m1, m2, m3, m4⟩ := m_len hF hj
  have h3 : volume.real (Mb c s j) ≤ 8 * R := by
    unfold Mb
    rw [volume_sbox s (by norm_num) (by linarith)]
    linarith
  have h4 : volume.real (Mb c s j) / (16 * R) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h5 : 16 * R * ∫ w in Mb c s j, ff c Q w ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans hs
  linarith

/-! ## Splitting boxes -/

theorem split_int {X X₁ X₂ : Set ℂ} {f : ℂ → ℝ} (h1 : MeasurableSet X₁) (h2 : MeasurableSet X₂) (hd : Disjoint X₁ X₂)
    (he : ∀ᵐ w : ℂ, w ∈ X ↔ w ∈ X₁ ∨ w ∈ X₂) (hf1 : IntegrableOn f X₁) (hf2 : IntegrableOn f X₂) :
    ∫ w in X, f w = (∫ w in X₁, f w) + ∫ w in X₂, f w := by
  have : X =ᵐ[volume] (X₁ ∪ X₂ : Set ℂ) := by
    filter_upwards [he] with w hw
    exact propext hw
  rw [setIntegral_congr_set this, setIntegral_union hd h2 hf1 hf2]

theorem split_sbox (s : Bool) {a b d h₀ h₁ : ℝ} (hab : a ≤ b) (hbd : b ≤ d) {f : ℂ → ℝ}
    (hf : ∀ a b, IntegrableOn f (sbox c s a b h₀ h₁)) :
    ∫ w in sbox c s a d h₀ h₁, f w = (∫ w in sbox c s a b h₀ h₁, f w) + ∫ w in sbox c s b d h₀ h₁, f w := by
  refine split_int (isOpen_sbox _ _ _ _ _).measurableSet (isOpen_sbox _ _ _ _ _).measurableSet
    (disjoint_left.2 fun w h1 h2 => by linarith [h1.2.1, h2.1]) ?_ (hf _ _) (hf _ _)
  filter_upwards [ae_uu (c := c) s b] with w hw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_gt_of_ne hw with h | h
    · exact Or.inl ⟨h1, h, h3, h4⟩
    · exact Or.inr ⟨h, h2, h3, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, by linarith, h3, h4⟩
    · exact ⟨by linarith, h2, h3, h4⟩

/-- The box of column `k` between the heights `a` and `b` above end `e`. -/
def ebox (c : Cut D κ T m Y R η βl βr) (e : Bool) (k : ℕ) (a b : ℝ) : Set ℂ :=
  {w | c.xl - 6 + k * wc c < w.re ∧ w.re < c.xl - 6 + (k + 1) * wc c ∧ a < vv c e w ∧ vv c e w < b}

theorem Bb_ebox (e : Bool) (k : ℕ) (t : ℝ) : Bb c e k t = ebox c e k (4 - t) (Y + 3) := rfl

theorem ebox_eq (e : Bool) (k : ℕ) (a b : ℝ) : ebox c e k a b =
    boxC (c.xl - 6 + k * wc c) (c.xl - 6 + (k + 1) * wc c) (cond e (bb c + hh c - b) (bb c + a)) (cond e (bb c + hh c - a) (bb c + b)) := by
  ext w
  cases e <;> simp only [ebox, boxC, vv, cond_true, cond_false, mem_setOf_eq] <;>
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem isOpen_ebox (e : Bool) (k : ℕ) (a b : ℝ) : IsOpen (ebox c e k a b) := by rw [ebox_eq]; exact isOpen_boxC _ _ _ _

theorem ebox_fin (e : Bool) (k : ℕ) (a b : ℝ) : volume (ebox c e k a b) ≠ ⊤ := by rw [ebox_eq]; exact boxC_fin _ _ _ _

theorem volume_ebox (hF : Fine c) (e : Bool) (k : ℕ) {a b : ℝ} (h : a ≤ b) : volume.real (ebox c e k a b) = wc c * (b - a) := by
  obtain ⟨-, h1, -, -⟩ := nc_facts hF
  have hR := R_pos hF
  rw [ebox_eq, volume_boxC (by linarith) (by cases e <;> simp <;> linarith)]
  cases e <;> simp only [cond_true, cond_false] <;> ring

theorem split_ebox (e : Bool) (k : ℕ) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) {f : ℂ → ℝ}
    (hf : ∀ a b, IntegrableOn f (ebox c e k a b)) :
    ∫ w in ebox c e k a d, f w = (∫ w in ebox c e k a b, f w) + ∫ w in ebox c e k b d, f w := by
  refine split_int (isOpen_ebox _ _ _ _).measurableSet (isOpen_ebox _ _ _ _).measurableSet
    (disjoint_left.2 fun w h1 h2 => by linarith [h1.2.2.2, h2.2.2.1]) ?_ (hf _ _) (hf _ _)
  filter_upwards [ae_vv (c := c) e b] with w hw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_gt_of_ne hw with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h2, h, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, by linarith⟩
    · exact ⟨h1, h2, by linarith, h4⟩

/-! ## The gaps -/

/-- Heights of the gap `j`. -/
def g0 (R : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * R - 3.9
def g1 (R : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * R + 3.9

theorem TT_eq (s : Bool) (j : ℕ) (t : ℝ) : TT c s j t = sbox c s 2 (6 + t) (g0 R j) (g1 R j) := rfl

/-- The number of new points wanted in a gap. -/
def vT (c : Cut D κ T m Y R η βl βr) (s : Bool) (j : ℕ) : ℝ := ((∫ w in TT c s j 0, ff c ∅ w) + ∫ w in Mb c s j, ff c ∅ w) / (2 * π)

theorem vT_bounds (hF : Fine c) (hδ : δ ≤ 1) (s : Bool) {j : ℕ} (hj : j < c.win - 1)
    (hs : 16 * R * (KF C₀ * (2 * bW R η δ)) ≤ 1 / 2) : 0 ≤ vT c s j ∧ vT c s j ≤ 33 := by
  classical
  have hη := hF.hη
  have hπ := pi_gt_three
  have hq := abs_le.1 (flux_main hF hδ freeQ_empty s hj hs)
  have hXm : MeasurableSet (TT c s j 0) := (isOpen_sbox _ _ _ _ _).measurableSet
  have hXf : volume (TT c s j 0) ≠ ⊤ := sbox_fin _ _ _ _ _
  have hvol : volume.real (TT c s j 0) = 31.2 := by
    rw [TT_eq, volume_sbox s (by norm_num) (by unfold g0 g1; linarith)]; unfold g0 g1; ring
  -- upper bound
  have hup : ∫ w in TT c s j 0, ff c ∅ w ≤ 2 * π * 31.2 := by
    have h1 : ∫ w in TT c s j 0, ff c ∅ w ≤ ∫ w in TT c s j 0, 2 * π := by
      refine setIntegral_mono_on (ff_int hF ∅ hXf).1 (integrableOn_const hXf) hXm fun w hw => ?_
      rw [ff_out ∅ (s := s) (by linarith [hw.1])]
      have := (NN_mem hF w).1
      have : 0 ≤ 2 * π * NN c w := by positivity
      simp [nw]; linarith
    rw [setIntegral_const, hvol, smul_eq_mul] at h1
    linarith
  -- lower bound
  set J := (ZZ c).filter fun t => t.1 = s ∧ g0 R j - 1 ≤ vv c false t.2 ∧ vv c false t.2 ≤ g1 R j + 1 with hJ
  have hJZ : ∀ t ∈ J, t ∈ ZZ c := fun t ht => (Finset.mem_filter.1 ht).1
  have hinj : Set.InjOn Prod.snd (J : Set (Bool × ℂ)) := fun t ht t' ht' h => ZZ_ext hF (hJZ t ht) (hJZ t' ht') h
  have hcard : (J.card : ℝ) ≤ 600 := by
    rw [← Finset.card_image_of_injOn hinj]
    obtain ⟨x₀, x₁, y₀, y₁, h1, h2, h3, h4⟩ := box_recC (c := c) s (X := ((J.image Prod.snd : Finset ℂ) : Set ℂ)) (a := -3) (b := 5.001)
      (h₀ := g0 R j - 1) (h₁ := g1 R j + 1) (by norm_num) fun p hp => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
        obtain ⟨a0, rfl, a2, a3⟩ := Finset.mem_filter.1 ht
        exact ⟨ZZ_uu hF a0, a2, a3⟩
    have h5 := card_le D (T := J.image Prod.snd) (fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp; exact (mem_ZZ.1 (hJZ t ht)).1) h3 (by unfold g0 g1 at h2; linarith) h4
    have e : g1 R j + 1 - (g0 R j - 1) = 9.8 := by unfold g0 g1; ring
    rw [h1, h2, e] at h5
    norm_num at h5; linarith
  have hsy : ∀ t ∈ J, Integrable ((symmDiff (D.K t.2) (hx c t)).indicator fun _ => (1 : ℝ)) ∧
      ∫ w in TT c s j 0, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w ≤ η := fun t ht => by
    obtain ⟨a1, a2⟩ := ind_int (X := TT c s j 0) (symm_meas (c := c) (mem_ZZ.1 (hJZ t ht)).1) (vol_K_ne (mem_ZZ.1 (hJZ t ht)).1)
    exact ⟨a1, a2.trans (ZZ_cell hF (hJZ t ht))⟩
  set U := sbox c s 5.86 6 (g0 R j) (g1 R j) with hU
  have hUm : MeasurableSet U := (isOpen_sbox _ _ _ _ _).measurableSet
  have hUs : U ⊆ TT c s j 0 := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2.1], hw.2.2⟩
  have hUi : IntegrableOn (U.indicator fun _ => (1 : ℝ)) (TT c s j 0) := (integrableOn_const hXf).indicator hUm
  have hlow : 2 * π * (1.092 - 600 * η) ≤ ∫ w in TT c s j 0, ff c ∅ w := by
    have i1 : IntegrableOn (fun w => ∑ t ∈ J, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w) (TT c s j 0) :=
      integrable_finsetSum _ fun t ht => (hsy t ht).1.integrableOn
    have h1 : ∫ w in TT c s j 0, 2 * π * (U.indicator (fun _ => (1 : ℝ)) w -
        ∑ t ∈ J, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w) ≤ ∫ w in TT c s j 0, ff c ∅ w := by
      refine integral_mono_ae ((hUi.sub i1).const_mul _) (ff_int hF ∅ hXf).1 ?_
      filter_upwards [ae_restrict_mem hXm, ae_restrict_of_ae (ae_gen hF ∅)] with w hw hG
      have hsum : 0 ≤ ∑ t ∈ J, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w :=
        Finset.sum_nonneg fun t _ => symm_nonneg t w
      by_cases hwU : w ∈ U
      · rw [indicator_of_mem hwU, ff_free hF (Or.inl ⟨s, hwU.1⟩)]
        nlinarith
      · rw [indicator_of_notMem hwU, ff_out ∅ (s := s) (by linarith [hw.1])]
        have h2 : NN c w ≤ 1 + ∑ t ∈ J, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w := by
          have e1 : NN c w = ∑ t ∈ J, (hx c t).indicator (fun _ => (1 : ℝ)) w := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht ht' => indicator_of_notMem (fun hwt => ht' ?_) _).symm
            have hw' : w ∈ sbox c s 2 (6 + 0) (g0 R j) (g1 R j) := hw
            have b1 := hx_norm hF hwt
            have b2 := abs_le.1 (abs_vv_sub (c := c) false w t.2)
            have b3 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
            refine Finset.mem_filter.2 ⟨ht, ?_, by linarith [hw'.2.2.1], by linarith [hw'.2.2.2]⟩
            by_contra hne
            have := uu_other hF hne w
            have := (ZZ_uu hF ht).1
            have := hF.hY
            linarith [hw.1]
          have e2 : ∑ t ∈ J, (hx c t).indicator (fun _ => (1 : ℝ)) w ≤ ∑ t ∈ J, ((D.K t.2).indicator (fun _ => (1 : ℝ)) w +
              (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w) := by
            refine Finset.sum_le_sum fun t _ => ?_
            by_cases a : w ∈ D.K t.2 <;> by_cases b : w ∈ hx c t <;> simp [a, b, Set.mem_symmDiff]
          have e3 : ∑ t ∈ J, (D.K t.2).indicator (fun _ => (1 : ℝ)) w ≤ 1 := by
            have := (sum_K_le hG (J := J.image Prod.snd) fun p hp => by
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp; exact (mem_ZZ.1 (hJZ t ht)).1).2
            rwa [Finset.sum_image hinj] at this
          rw [Finset.sum_add_distrib] at e2
          rw [e1]; linarith
        have h3 : 2 * π * NN c w ≤ 2 * π * (1 + ∑ t ∈ J, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        simp [nw]; linarith
    rw [integral_const_mul, integral_sub hUi i1, integral_finsetSum _ fun t ht => (hsy t ht).1.integrableOn] at h1
    have h2 : ∫ w in TT c s j 0, U.indicator (fun _ => (1 : ℝ)) w = 1.092 := by
      rw [setIntegral_indicator hUm, inter_eq_self_of_subset_right hUs, setIntegral_const, smul_eq_mul, mul_one, hU,
        volume_sbox s (by norm_num) (by unfold g0 g1; linarith)]
      unfold g0 g1; ring
    have h3 : ∑ t ∈ J, ∫ w in TT c s j 0, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w ≤ 600 * η := by
      refine (Finset.sum_le_card_nsmul _ _ η fun t ht => (hsy t ht).2).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hF.hη0.le
    rw [h2] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold vT
  constructor
  · refine div_nonneg ?_ (by positivity)
    have : 2 * π * 0.4 ≤ 2 * π * (1.092 - 600 * η) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [hq.1]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [hq.2]

/-! ## The columns -/

/-- The row of end `e`. -/
def Rw (c : Cut D κ T m Y R η βl βr) (e : Bool) : Set ℂ := {w | (∀ s, uu c s w ≤ 6) ∧ 3 ≤ vv c e w ∧ vv c e w ≤ Y + 3}

theorem Rw_meas (e : Bool) : MeasurableSet (Rw c e) := by
  have : Rw c e = (⋂ s, {w | uu c s w ≤ 6}) ∩ ({w | 3 ≤ vv c e w} ∩ {w | vv c e w ≤ Y + 3}) := by ext w; simp [Rw]
  rw [this]
  exact (MeasurableSet.iInter fun s => measurableSet_le (continuous_uu s).measurable measurable_const).inter
    ((measurableSet_le measurable_const (continuous_vv e).measurable).inter
      (measurableSet_le (continuous_vv e).measurable measurable_const))

theorem Rw_inner (hF : Fine c) (e : Bool) : Rw c e ⊆ inner A L := fun w ⟨h1, h2, h3⟩ => by
  have hh := hh_ge hF
  have hR := R_pos hF
  have := hF.hR
  have hv := vv_add (c := c) w
  refine mem_inner hF (fun s => by linarith [h1 s]) fun e' => ?_
  by_cases h : e' = e
  · subst h; linarith
  · cases e <;> cases e' <;> first | exact absurd rfl h | linarith

/-- The bound of the mismatch in a row. -/
def ρw (κ T Y δ : ℝ) : ℝ := 26000 * (T * Y / κ) + 1000 * (Y * δ)

theorem A_ge (hF : Fine c) : c.xr - c.xl + 12 ≤ 2 * A ∧ 120 ≤ A := by
  have h1 := c.left_room
  have h2 := c.right_room
  have h3 := c.wide
  have := R_pos hF
  exact ⟨by linarith, by linarith⟩

theorem row_e2 (hF : Fine c) (hδ : δ ≤ 1) (e : Bool) : IntegrableOn (e2 D) (Rw c e) ∧ ∫ w in Rw c e, e2 D w ≤ ρw κ T Y δ := by
  haveI := D.finite_e
  have hin := Rw_inner hF e
  have hm := Rw_meas (c := c) e
  refine ⟨e2_integrableOn (hin.trans inner_sub) hm, (e2_excess D hδ hin hm).trans ?_⟩
  have hY := hF.hY
  obtain ⟨hA1, hA2⟩ := A_ge hF
  have hrow : D.e.real (Rw c e) ≤ 1000 * T * Y / κ := by
    have h := c.row
    have h1 : 0 ≤ D.e.real (recC (-A) A (c.y₀ - 2 * Y) (c.y₀ + 2 * Y)) := measureReal_nonneg
    have h2 : 0 ≤ D.e.real (recC (-A) A (c.y₀ + c.win * R - 4 * Y) (c.y₀ + c.win * R)) := measureReal_nonneg
    cases e
    · have : Rw c false ⊆ recC (-A) A (c.y₀ - 2 * Y) (c.y₀ + 2 * Y) := fun w hw => by
        obtain ⟨a1, a2, -, -⟩ := inner_sub (hin hw)
        obtain ⟨-, a3, a4⟩ := hw
        simp only [vv, bb, cond_false] at a3 a4
        exact ⟨a1, a2, by linarith, by linarith⟩
      exact (measureReal_mono this).trans (by linarith)
    · have : Rw c true ⊆ recC (-A) A (c.y₀ + c.win * R - 4 * Y) (c.y₀ + c.win * R) := fun w hw => by
        obtain ⟨a1, a2, -, -⟩ := inner_sub (hin hw)
        obtain ⟨-, a3, a4⟩ := hw
        simp only [vv, bb, hh, cond_true] at a3 a4
        exact ⟨a1, a2, by linarith, by linarith⟩
      exact (measureReal_mono this).trans (by linarith)
  have hbox : ∃ y₀ y₁, y₁ - y₀ = Y ∧ Rw c e ⊆ recC (c.xl - 6) (c.xr + 6) y₀ y₁ := by
    cases e
    · refine ⟨bb c + 3, bb c + Y + 3, by ring, fun w hw => ?_⟩
      obtain ⟨a1, a3, a4⟩ := hw
      have a5 := a1 true
      have a6 := a1 false
      simp only [vv, uu, sg, xs, cond_false, cond_true] at a3 a4 a5 a6
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨bb c + hh c - Y - 3, bb c + hh c - 3, by ring, fun w hw => ?_⟩
      obtain ⟨a1, a3, a4⟩ := hw
      have a5 := a1 true
      have a6 := a1 false
      simp only [vv, uu, sg, xs, cond_false, cond_true] at a3 a4 a5 a6
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨y₀, y₁, hy, hsub⟩ := hbox
  have hw0 : c.xl - 6 ≤ c.xr + 6 := by have := c.wide; have := R_pos hF; linarith
  have h1 := nP_le D hw0 (by linarith) hsub
  have h2 := vol_le hw0 (by linarith) hsub
  have h3 : volume.real (Rw c e) + nP D (Rw c e) ≤ 38 * (A * Y) := by
    rw [hy] at h1 h2
    have a1 : (c.xr + 6 - (c.xl - 6)) * Y ≤ 2 * A * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a2 : (c.xr + 6 - (c.xl - 6) + 1) * (Y + 1) ≤ (3 * A) * (2 * Y) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have h4 : D.s * (volume.real (Rw c e) + nP D (Rw c e)) ≤ 38 * (Y * δ) := by
    have a1 : D.s * (volume.real (Rw c e) + nP D (Rw c e)) ≤ D.s * (38 * (A * Y)) := mul_le_mul_of_nonneg_left h3 D.s_nonneg
    have a2 : (D.s * A) * Y ≤ δ * Y := mul_le_mul_of_nonneg_right D.s_mul_le (by linarith)
    linarith
  have h5 : 0 ≤ Y * δ := mul_nonneg (by linarith) (D.s_nonneg.trans D.s_le)
  have e1 : 1000 * T * Y / κ = 1000 * (T * Y / κ) := by ring
  rw [e1] at hrow
  unfold ρw; linarith

/-- The constant of the columns. -/
def KB (C₀ : ℝ) : ℝ := KC C₀ * (6 + 50 * |C₀|)

theorem KB_ge (C₀ : ℝ) : 6 ≤ KB C₀ := by
  have h1 := KC_ge C₀
  have h2 := abs_nonneg C₀
  unfold KB; nlinarith

/-- The crude bounds on the upper part `Y − 2 < vv < Y + 3` of a column. -/
theorem col_crude (hF : Fine c) (hδ : δ ≤ 1) (hρ : ρw κ T Y δ ≤ R) (e : Bool) {k : ℕ} (hk : k < nc c) :
    IntegrableOn (fun w => 1 + e2 D w + Gg D w) (ebox c e k (Y - 2) (Y + 3)) ∧
      KC C₀ * ∫ w in ebox c e k (Y - 2) (Y + 3), (1 + e2 D w + Gg D w) ≤ KB C₀ * wc c := by
  classical
  obtain ⟨-, hw1, hw2, -⟩ := nc_facts hF
  have hR := R_pos hF
  have hY := hF.hY
  set X := ebox c e k (Y - 2) (Y + 3) with hX
  have hXm : MeasurableSet X := (isOpen_ebox _ _ _ _).measurableSet
  have hXR : X ⊆ Rw c e := fun w hw => ⟨fun s => (Bb_x (t := 0) hF hk (e := e) (w := w) ⟨hw.1, hw.2.1, by linarith [hw.2.2.1], hw.2.2.2⟩ s).le,
    by linarith [hw.2.2.1], hw.2.2.2.le⟩
  have hXi : X ⊆ inner A L := hXR.trans (Rw_inner hF e)
  obtain ⟨r1, r2⟩ := row_e2 hF hδ e
  -- the points near the box
  set J := D.P.filter fun p => ∃ w ∈ X, ‖w - p‖ ≤ 3 / 4 with hJ
  have hJin : ∀ p ∈ J, ∀ w, ‖w - p‖ ≤ 1 → w ∈ inner A L := fun p hp w hw => by
    obtain ⟨-, w', hw', h1⟩ := Finset.mem_filter.1 hp
    have h2 : ‖w - w'‖ ≤ 2 := by
      rw [show w - w' = (w - p) - (w' - p) by ring]; exact (norm_sub_le _ _).trans (by linarith)
    obtain ⟨a1, a2, a3⟩ := hXR hw'
    have hhg := hh_ge hF
    have := hF.hR
    refine mem_inner hF (fun s => ?_) fun e' => ?_
    · have := abs_le.1 (abs_uu_sub (c := c) s w w'); linarith [a1 s]
    · have b1 := abs_le.1 (abs_vv_sub (c := c) e' w w')
      have hv := vv_add (c := c) w'
      by_cases h : e' = e
      · subst h; linarith
      · cases e <;> cases e' <;> first | exact absurd rfl h | linarith
  have hcard : (J.card : ℝ) ≤ 50 * wc c := by
    have hbox : ∃ y₀ y₁, y₁ - y₀ = 7 ∧ ∀ p ∈ J, p ∈ recC (c.xl - 6 + k * wc c - 1) (c.xl - 6 + (k + 1) * wc c + 1) y₀ y₁ := by
      have key : ∀ p ∈ J, (c.xl - 6 + k * wc c - 1 ≤ p.re ∧ p.re ≤ c.xl - 6 + (k + 1) * wc c + 1) ∧ Y - 3 ≤ vv c e p ∧
          vv c e p ≤ Y + 4 := fun p hp => by
        obtain ⟨-, w', hw', h1⟩ := Finset.mem_filter.1 hp
        have a1 := abs_le.1 ((Complex.abs_re_le_norm (w' - p)).trans h1)
        rw [Complex.sub_re] at a1
        have a2 := abs_le.1 (abs_vv_sub (c := c) e w' p)
        obtain ⟨b1, b2, b3, b4⟩ := hw'
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      cases e
      · refine ⟨bb c + Y - 3, bb c + Y + 4, by ring, fun p hp => ?_⟩
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key p hp
        simp only [vv, cond_false] at a3 a4
        exact ⟨a1, a2, by linarith, by linarith⟩
      · refine ⟨bb c + hh c - Y - 4, bb c + hh c - Y + 3, by ring, fun p hp => ?_⟩
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key p hp
        simp only [vv, cond_true] at a3 a4
        exact ⟨a1, a2, by linarith, by linarith⟩
    obtain ⟨y₀, y₁, hy, h⟩ := hbox
    have h1 := card_le D (Finset.filter_subset _ _ : J ⊆ D.P) (by linarith) (by linarith) h
    have e1 : c.xl - 6 + (k + 1) * wc c + 1 - (c.xl - 6 + k * wc c - 1) + 1 = wc c + 3 := by ring
    rw [e1, hy] at h1
    linarith
  obtain ⟨g1, g2⟩ := Gg_int hF hXm hXi (Finset.filter_subset _ _ : J ⊆ D.P) hJin fun w hw p hp hwK =>
    Finset.mem_filter.2 ⟨hp, w, hw, K_near hp hwK⟩
  have i1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) X := integrableOn_const (ebox_fin _ _ _ _)
  have i2 : IntegrableOn (e2 D) X := r1.mono_set hXR
  refine ⟨(i1.add i2).add g1, ?_⟩
  have h1 : ∫ w in X, (1 + e2 D w + Gg D w) = volume.real X + (∫ w in X, e2 D w) + ∫ w in X, Gg D w := by
    have i3 : IntegrableOn (fun w => 1 + e2 D w) X := i1.add i2
    rw [integral_add i3 g1, integral_add i1 i2, setIntegral_const, smul_eq_mul, mul_one]
  have h2 : ∫ w in X, e2 D w ≤ ρw κ T Y δ :=
    (setIntegral_mono_set r1 (Eventually.of_forall fun w => e2_nonneg w) (Eventually.of_forall hXR)).trans r2
  have h3 : volume.real X = 5 * wc c := by rw [hX, volume_ebox hF e k (by linarith)]; ring
  have h4 : (J.card : ℝ) * C₀ ≤ 50 * wc c * |C₀| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  have hK := KC_ge C₀
  rw [h1, h3]
  have h5 : 5 * wc c + (∫ w in X, e2 D w) + ∫ w in X, Gg D w ≤ (6 + 50 * |C₀|) * wc c := by linarith
  calc _ ≤ KC C₀ * ((6 + 50 * |C₀|) * wc c) := mul_le_mul_of_nonneg_left h5 (by linarith)
    _ = _ := by unfold KB; ring

/-- The number of new points wanted in a column. -/
def vB (c : Cut D κ T m Y R η βl βr) (e : Bool) (k : ℕ) : ℝ := (∫ w in Bb c e k 0, ff c ∅ w) / (2 * π)

theorem vB_bounds (hF : Fine c) (hδ : δ ≤ 1) (hρ : ρw κ T Y δ ≤ R) (hYK : 6 + KB C₀ ≤ Y) (e : Bool) {k : ℕ} (hk : k < nc c) :
    0 ≤ vB c e k ∧ vB c e k ≤ 2 * (wc c * Y) := by
  obtain ⟨-, hw1, hw2, -⟩ := nc_facts hF
  have hR := R_pos hF
  have hY := hF.hY
  have hπ := pi_gt_three
  have hint (a b) : IntegrableOn (ff c ∅) (ebox c e k a b) := (ff_int hF ∅ (ebox_fin _ _ _ _)).1
  obtain ⟨c1, c2⟩ := col_crude hF hδ hρ e hk
  set X := ebox c e k (Y - 2) (Y + 3) with hX
  have hXm : MeasurableSet X := (isOpen_ebox _ _ _ _).measurableSet
  have h1 : ∫ w in Bb c e k 0, ff c ∅ w = (∫ w in ebox c e k 4 (Y - 2), ff c ∅ w) + ∫ w in X, ff c ∅ w := by
    rw [Bb_ebox, sub_zero]
    exact split_ebox e k (by linarith) (by linarith) hint
  have h2 : ∫ w in ebox c e k 4 (Y - 2), ff c ∅ w = 2 * π * (wc c * (Y - 6)) := by
    rw [setIntegral_congr_fun (isOpen_ebox _ _ _ _).measurableSet fun w hw => ff_free hF (Or.inr ⟨e, hw.2.2.2⟩),
      setIntegral_const, smul_eq_mul, volume_ebox hF e k (by linarith)]
    ring
  have h3 : |∫ w in X, ff c ∅ w| ≤ KB C₀ * wc c := by
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ c2)
    rw [← integral_const_mul]
    refine integral_mono_ae (hint _ _).abs (c1.const_mul _) ?_
    filter_upwards [ae_restrict_mem hXm, ae_restrict_of_ae (ae_gen hF ∅)] with w hw hG
    have hin : w ∈ inner A L := Rw_inner hF e ⟨fun s => (Bb_x (t := 0) hF hk (e := e) (w := w)
      ⟨hw.1, hw.2.1, by linarith [hw.2.2.1], hw.2.2.2⟩ s).le, by linarith [hw.2.2.1], hw.2.2.2.le⟩
    have k1 := (crude hF freeQ_empty hG (Finset.notMem_empty w) hin).2
    have k2 : 1 ≤ KC C₀ * (1 + e2 D w + Gg D w) := by
      have := KC_ge C₀; have := e2_nonneg (D := D) w; have := Gg_nonneg (D := D) w
      nlinarith
    have k3 : |ff c ∅ w| ≤ (1 + ff c ∅ w ^ 2) / 2 := by
      rw [← sq_abs (ff c ∅ w)]; nlinarith [sq_nonneg (|ff c ∅ w| - 1)]
    linarith
  have h4 := abs_le.1 h3
  have hKB := KB_ge C₀
  have hwp : 0 < wc c := by linarith
  unfold vB
  rw [h1, h2]
  have e1 : KB C₀ * wc c ≤ (Y - 6) * wc c := mul_le_mul_of_nonneg_right (by linarith) hwp.le
  have hpos : 0 ≤ (Y - 6) * wc c := mul_nonneg (by linarith) hwp.le
  constructor
  · refine div_nonneg ?_ (by positivity)
    nlinarith [h4.1]
  · rw [div_le_iff₀ (by positivity)]
    have e2 : (Y - 6) * wc c ≤ wc c * Y := by nlinarith
    nlinarith [h4.2, mul_nonneg (by linarith : 0 ≤ 2 * π - 6) (mul_nonneg hwp.le (by linarith : 0 ≤ Y))]

end Paper3.SqrtLimit.X.GlueAux
