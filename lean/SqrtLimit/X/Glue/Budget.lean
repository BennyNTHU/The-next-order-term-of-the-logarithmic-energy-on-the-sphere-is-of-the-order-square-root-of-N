import SqrtLimit.X.Glue.Reg

/-!
# Node X7, part 24: the budget

`main_box`, `gap_box`, `col_box`: the contributions of the rectangles. `density_split`: the sum of all densities is the
bulk (paid by the excess) plus the rectangles.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open Paper3.SqrtUpper (eHex)

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

theorem Th_int (hF : Fine c) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) : IntegrableOn (Th c ch.Q) (Sc ch) := by
  have hok := Sc_ok hF ch
  have i1 := (mm_split hF hok (tau_S hF hQ hok).1).1
  have i2 := (cells_area hF hQ hn).1
  have i3 := ms_int hF hQ hok.bdd.measure_lt_top.ne
  exact (i1.add (i2.const_mul alp)).add (i3.div_const π)

/-- `∫ (1 + e2 + Gg)` over a box. -/
theorem crude_box (hF : Fine c) {X : Set ℂ} (hX : MeasurableSet X) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hsub : X ⊆ recC x₀ x₁ y₀ y₁) (hin : ∀ w ∈ X, ∀ w', ‖w' - w‖ ≤ 2 → w' ∈ inner A L) :
    IntegrableOn (fun w => 1 + e2 D w + Gg D w) X ∧ ∫ w in X, (1 + e2 D w + Gg D w) ≤
      (x₁ - x₀) * (y₁ - y₀) + (∫ w in X, e2 D w) + 6 * |C₀| * ((x₁ - x₀ + 3) * (y₁ - y₀ + 3)) := by
  classical
  have hXi : X ⊆ inner A L := fun w hw => hin w hw w (by simp)
  set J := D.P.filter fun p => ∃ w ∈ X, ‖w - p‖ ≤ 3 / 4 with hJ
  have hJin : ∀ p ∈ J, ∀ w, ‖w - p‖ ≤ 1 → w ∈ inner A L := fun p hp w hw => by
    obtain ⟨-, w', hw', h1⟩ := Finset.mem_filter.1 hp
    refine hin w' hw' w ?_
    rw [show w - w' = (w - p) - (w' - p) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  have hcard : (J.card : ℝ) ≤ 6 * ((x₁ - x₀ + 3) * (y₁ - y₀ + 3)) := by
    have h1 := card_le D (Finset.filter_subset _ _ : J ⊆ D.P) (x₀ := x₀ - 1) (x₁ := x₁ + 1) (y₀ := y₀ - 1) (y₁ := y₁ + 1)
      (by linarith) (by linarith) fun p hp => by
        obtain ⟨-, w', hw', h1⟩ := Finset.mem_filter.1 hp
        have a1 := abs_le.1 ((Complex.abs_re_le_norm (w' - p)).trans h1)
        have a2 := abs_le.1 ((Complex.abs_im_le_norm (w' - p)).trans h1)
        rw [Complex.sub_re] at a1
        rw [Complex.sub_im] at a2
        obtain ⟨b1, b2, b3, b4⟩ := hsub hw'
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine h1.trans (le_of_eq ?_); ring
  obtain ⟨g1, g2⟩ := Gg_int hF hX hXi (Finset.filter_subset _ _ : J ⊆ D.P) hJin fun w hw p hp hwK =>
    Finset.mem_filter.2 ⟨hp, w, hw, K_near hp hwK⟩
  have i1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) X := integrableOn_const (inner_fin hXi)
  have i2 : IntegrableOn (e2 D) X := e2_integrableOn (hXi.trans inner_sub) hX
  have i3 : IntegrableOn (fun w => 1 + e2 D w) X := i1.add i2
  refine ⟨i3.add g1, ?_⟩
  rw [integral_add i3 g1, integral_add i1 i2, setIntegral_const, smul_eq_mul, mul_one]
  have h3 := vol_le hx hy hsub
  have h4 : (J.card : ℝ) * C₀ ≤ 6 * ((x₁ - x₀ + 3) * (y₁ - y₀ + 3)) * |C₀| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  linarith

/-- `Th` and `ff²` over a box in the block. -/
theorem crude_int (hF : Fine c) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) {X : Set ℂ} (hX : MeasurableSet X)
    (hXS : X ⊆ Sc ch) (hi : IntegrableOn (fun w => 1 + e2 D w + Gg D w) X) :
    ∫ w in X, Th c ch.Q w ≤ KC C₀ * (∫ w in X, (1 + e2 D w + Gg D w)) ∧
      ∫ w in X, ff c ch.Q w ^ 2 ≤ KC C₀ * ∫ w in X, (1 + e2 D w + Gg D w) := by
  have hXf : volume X ≠ ⊤ := inner_fin (hXS.trans (Sc_inner hF ch))
  have hpt : ∀ᵐ w ∂(volume.restrict X), Th c ch.Q w ≤ KC C₀ * (1 + e2 D w + Gg D w) ∧
      ff c ch.Q w ^ 2 ≤ KC C₀ * (1 + e2 D w + Gg D w) := by
    filter_upwards [ae_restrict_mem hX, ae_restrict_of_ae (ae_gen hF ch.Q), ae_restrict_of_ae (ae_notMem_finset ch.Q)]
      with w hw hG hwQ using crude hF hQ hG hwQ (Sc_inner hF ch (hXS hw))
  rw [← integral_const_mul]
  exact ⟨integral_mono_ae ((Th_int hF hQ hn).mono_set hXS) (hi.const_mul _) (hpt.mono fun w h => h.1),
    integral_mono_ae (ff_int hF ch.Q hXf).2 (hi.const_mul _) (hpt.mono fun w h => h.2)⟩

/-! ## The main rectangles -/

theorem Mb_e2 (hF : Fine c) (hδ : δ ≤ 1) (s : Bool) {j : ℕ} (hj : j < c.win - 1) :
    ∫ w in Mb c s j, e2 D w ≤ 26 * η + 1000 * (R * δ) := by
  haveI := D.finite_e
  have hR := R_pos hF
  have hin : Mb c s j ⊆ inner A L := fun w hw => (Mb_InM hF hj hw).inner hF
  have h1 := e2_excess D hδ hin (Mb_meas s j)
  have h2 : D.e.real (Mb c s j) ≤ η := (measureReal_mono fun w hw =>
    mem_colS hF (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2.1]⟩) (hin hw)).trans (col_excess s)
  obtain ⟨m1, m2, m3, -⟩ := m_len hF hj
  obtain ⟨x₀, x₁, y₀, y₁, a1, a2, a3, a4⟩ := box_recC (c := c) s (X := Mb c s j) (a := -2) (b := 2)
    (h₀ := mlo (Y := Y) (R := R) j) (h₁ := mhi c j) (by norm_num) fun w hw => ⟨⟨hw.1.le, hw.2.1.le⟩, hw.2.2.1.le, hw.2.2.2.le⟩
  have h3 := nP_le D a3 (by linarith) a4
  have h4 := vol_le a3 (by linarith) a4
  rw [a1] at h3 h4
  have h5 : volume.real (Mb c s j) + nP D (Mb c s j) ≤ 70 * R := by nlinarith
  have h6 : D.s * (volume.real (Mb c s j) + nP D (Mb c s j)) ≤ δ * (70 * R) :=
    mul_le_mul D.s_le h5 (add_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (D.s_nonneg.trans D.s_le)
  have h7 : 0 ≤ R * δ := mul_nonneg (by linarith) (D.s_nonneg.trans D.s_le)
  linarith

theorem Mb_Th (hF : Fine c) (hδ : δ ≤ 1) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) (s : Bool) {j : ℕ} (hj : j < c.win - 1) :
    ∫ w in Mb c s j, Th c ch.Q w ≤ KF C₀ * (26 * η + 1000 * (R * δ) + 2 * bW R η δ) := by
  have hsub : Mb c s j ⊆ Sc ch := (Mb_core hF hj).trans (Sc_ok hF ch).core_sub
  have hin : Mb c s j ⊆ inner A L := fun w hw => (Mb_InM hF hj hw).inner hF
  obtain ⟨a1, a2⟩ := Ph_main hF hδ s hj
  have i2 : IntegrableOn (e2 D) (Mb c s j) := e2_integrableOn (hin.trans inner_sub) (Mb_meas s j)
  have hK : 0 ≤ KF C₀ := by have := alp_nonneg; have := (BB_ge C₀).1; unfold KF; positivity
  have h1 : ∫ w in Mb c s j, Th c ch.Q w ≤ ∫ w in Mb c s j, KF C₀ * (e2 D w + (Ph1 c w + Ph2 c w)) := by
    refine integral_mono_ae ((Th_int hF hQ hn).mono_set hsub) ((i2.add a1).const_mul _) ?_
    filter_upwards [ae_restrict_mem (Mb_meas s j), ae_restrict_of_ae (ae_gen hF ch.Q)] with w hw hG
    have := (fine_bound hF hQ (Mb_InM hF hj hw) hG).1
    rwa [add_assoc] at this
  rw [integral_const_mul, integral_add i2 a1] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  linarith [Mb_e2 hF hδ s hj]

theorem qq_sq (hF : Fine c) (hδ : δ ≤ 1) {ch : Choice c} (hQ : FreeQ c ch.Q) (s : Bool) {j : ℕ} (hj : j < c.win - 1) :
    qq ch s j ^ 2 ≤ 8 * R * (KF C₀ * (2 * bW R η δ)) := by
  have hR := R_pos hF
  have h2 := ff_main_sq hF hδ hQ s hj
  obtain ⟨i1, i2⟩ := ff_int hF ch.Q (Mb_fin (c := c) s j)
  obtain ⟨m1, m2, m3, -⟩ := m_len hF hj
  have h3 : volume.real (Mb c s j) ≤ 8 * R := by
    unfold Mb; rw [volume_sbox s (by norm_num) (by linarith)]; linarith
  set I := ∫ w in Mb c s j, ff c ch.Q w ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => sq_nonneg _
  -- Cauchy–Schwarz from the family of bounds
  have key : ∀ l : ℝ, 0 < l → |qq ch s j| ≤ (l * I + 8 * R / l) / 2 := fun l hl => by
    refine (abs_int_le (Mb_fin (c := c) s j) i1 i2 hl).trans ?_
    have : volume.real (Mb c s j) / l ≤ 8 * R / l := by gcongr
    linarith
  have h4 : qq ch s j ^ 2 ≤ 8 * R * I := by
    by_contra hc
    push Not at hc
    have hq : 0 < |qq ch s j| := by
      rw [abs_pos]; intro h; rw [h] at hc; nlinarith
    have h5 := key (8 * R / |qq ch s j|) (by positivity)
    have h6 : 8 * R / (8 * R / |qq ch s j|) = |qq ch s j| := by field_simp
    rw [h6] at h5
    have h7 : |qq ch s j| ≤ 8 * R / |qq ch s j| * I := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hq] at h7
    rw [← sq_abs] at hc
    nlinarith
  exact h4.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

theorem sq_add_le' (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem dd_sq (s : Bool) (j : ℕ) (w : ℂ) : dd c s j w ^ 2 = dd c s j w := by
  unfold dd; by_cases h : w ∈ Db c s j <;> simp [h]

theorem indsq (X : Set ℂ) (g : ℂ → ℝ) (w : ℂ) : (X.indicator g w) ^ 2 = X.indicator (fun w => g w ^ 2) w := by
  by_cases h : w ∈ X <;> simp [h]

/-- `∫ (1_X f + a 1_D)² ≤ 2 ∫_X f² + 8 a²`. -/
theorem sq_two (hF : Fine c) (Q : Finset ℂ) {X : Set ℂ} (hX : MeasurableSet X) (hXf : volume X ≠ ⊤) (s : Bool) (j : ℕ) (a : ℝ) :
    ∫ w, (X.indicator (ff c Q) w + a * dd c s j w) ^ 2 ≤ 2 * (∫ w in X, ff c Q w ^ 2) + 8 * a ^ 2 := by
  have i1 : Integrable (X.indicator fun w => ff c Q w ^ 2) := (integrable_indicator_iff hX).2 (ff_int hF Q hXf).2
  obtain ⟨d1, d2⟩ := dd_int (c := c) s j
  have i3 : Integrable fun w => 2 * X.indicator (fun w => ff c Q w ^ 2) w + 2 * a ^ 2 * dd c s j w :=
    (i1.const_mul 2).add (d1.const_mul _)
  have hpt : ∀ w, (X.indicator (ff c Q) w + a * dd c s j w) ^ 2 ≤
      2 * X.indicator (fun w => ff c Q w ^ 2) w + 2 * a ^ 2 * dd c s j w := fun w => by
    refine (sq_add_le' _ _).trans (le_of_eq ?_)
    rw [indsq, mul_pow, dd_sq]; ring
  have h1 : ∫ w, (X.indicator (ff c Q) w + a * dd c s j w) ^ 2 ≤
      ∫ w, (2 * X.indicator (fun w => ff c Q w ^ 2) w + 2 * a ^ 2 * dd c s j w) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _) i3 (Eventually.of_forall hpt)
  rw [integral_add (i1.const_mul 2) (d1.const_mul _), integral_const_mul, integral_const_mul, d2, integral_indicator hX] at h1
  nlinarith [sq_nonneg a]

/-- The correction term of a main rectangle. -/
theorem Mb_corr (hF : Fine c) (hδ : δ ≤ 1) {ch : Choice c} (hQ : FreeQ c ch.Q) (s : Bool) (j : Fin (c.win - 1)) :
    ((rx1 ch (Sum.inl (s, j)) - rx0 ch (Sum.inl (s, j))) ^ 2 + (ry1 ch (Sum.inl (s, j)) - ry0 ch (Sum.inl (s, j))) ^ 2) *
      ∫ w, fd ch (Sum.inl (s, j)) w ^ 2 ≤ 5 * R ^ 2 * (8 * R * (KF C₀ * (2 * bW R η δ))) := by
  have hR := R_pos hF
  have h2 := ff_main_sq hF hδ hQ s j.2
  have h3 := qq_sq hF hδ hQ s j.2
  obtain ⟨m1, m2, m3, -⟩ := m_len hF j.2
  set V := KF C₀ * (2 * bW R η δ)
  have hV : 0 ≤ V := (integral_nonneg fun w => sq_nonneg _).trans h2
  have e1 : rx1 ch (Sum.inl (s, j)) - rx0 ch (Sum.inl (s, j)) = 4 := by
    change xhi c s (-2) 2 - xlo c s (-2) 2 = 4; rw [xhi_sub]; norm_num
  have e2 : ry1 ch (Sum.inl (s, j)) - ry0 ch (Sum.inl (s, j)) = mhi c j - mlo (Y := Y) (R := R) (j : ℕ) := by
    change bb c + mhi c j - (bb c + mlo (Y := Y) (R := R) (j : ℕ)) = _; ring
  have h4 : ∫ w, fd ch (Sum.inl (s, j)) w ^ 2 ≤ 2 * V + 8 * (-(qq ch s j / 3.9)) ^ 2 := by
    have h5 := sq_two hF ch.Q (Mb_meas (c := c) s j) (Mb_fin s j) s j (-(qq ch s j / 3.9))
    have e3 : ∀ w, fd ch (Sum.inl (s, j)) w = (Mb c s j).indicator (ff c ch.Q) w + -(qq ch s j / 3.9) * dd c s j w := fun w => by
      change (Mb c s j).indicator (ff c ch.Q) w - qq ch s j / 3.9 * dd c s j w = _; ring
    simp only [e3]; linarith
  have h5 : (-(qq ch s j / 3.9)) ^ 2 ≤ qq ch s j ^ 2 / 15 := by
    rw [neg_sq, div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith [sq_nonneg (qq ch s j)]
  have h6 : ∫ w, fd ch (Sum.inl (s, j)) w ^ 2 ≤ 8 * R * V := by
    have : 2 * V ≤ 2 * R * V := by nlinarith
    linarith
  have h7 : 0 ≤ ∫ w, fd ch (Sum.inl (s, j)) w ^ 2 := integral_nonneg fun w => sq_nonneg _
  rw [e1, e2]
  have h8 : (4 : ℝ) ^ 2 + (mhi c j - mlo (Y := Y) (R := R) (j : ℕ)) ^ 2 ≤ 5 * R ^ 2 := by
    have : (mhi c j - mlo (Y := Y) (R := R) (j : ℕ)) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith) m3 2
    nlinarith
  exact mul_le_mul h8 h6 h7 (by positivity)

/-! ## The gaps -/

theorem TT_open (s : Bool) (j : ℕ) (t : ℝ) : MeasurableSet (TT c s j t) := (isOpen_sbox _ _ _ _ _).measurableSet

/-- The constant of a gap. -/
def KG (C₀ : ℝ) : ℝ := KC C₀ * (45 + 800 * |C₀|)

theorem KG_ge (C₀ : ℝ) : 45 ≤ KG C₀ := by
  have h1 := KC_ge C₀
  have h2 := abs_nonneg C₀
  unfold KG; nlinarith

theorem gap_box (hF : Fine c) (hδ : 20000 * δ ≤ 1) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) (s : Bool)
    {j : ℕ} (hj : j < c.win - 1) :
    ∫ w in TT c s j (ch.tT s j), Th c ch.Q w ≤ KG C₀ ∧ ∫ w in TT c s j (ch.tT s j), ff c ch.Q w ^ 2 ≤ KG C₀ := by
  haveI := D.finite_e
  have hδ0 : 0 ≤ δ := D.s_nonneg.trans D.s_le
  have hR := R_pos hF
  have hY := hF.hY
  obtain ⟨t0, t1⟩ := ch.tT_mem s j
  set X := TT c s j (ch.tT s j) with hX
  have hXm : MeasurableSet X := TT_open _ _ _
  have hXS : X ⊆ Sc ch := fun w hw => mem_Sc.2 (Or.inr (Or.inl ⟨s, j, hj, by linarith [hw.1], hw.2⟩))
  have hin : ∀ w ∈ X, ∀ w', ‖w' - w‖ ≤ 2 → w' ∈ inner A L := fun w hw w' hw' => by
    refine mem_inner hF (fun s' => ?_) fun e => ?_
    · have a1 := abs_le.1 (abs_uu_sub (c := c) s' w' w)
      by_cases hs : s' = s
      · subst hs; linarith [hw.2.1]
      · have := uu_other hF hs w; linarith [hw.1]
    · have a1 := abs_le.1 (abs_vv_sub (c := c) e w' w); linarith [TT_mem hF hj hw e]
  obtain ⟨x₀, x₁, y₀, y₁, a1, a2, a3, a4⟩ := box_recC (c := c) s (X := X) (a := 2) (b := 7)
    (h₀ := g0 R j) (h₁ := g1 R j) (by norm_num) fun w hw => ⟨⟨hw.1.le, by linarith [hw.2.1]⟩, hw.2.2.1.le, hw.2.2.2.le⟩
  have hg : g1 R j - g0 R j = 7.8 := by unfold g0 g1; ring
  rw [hg] at a2
  have hXi : X ⊆ inner A L := hXS.trans (Sc_inner hF ch)
  have h1 := e2_excess D (by linarith) hXi hXm
  have h2 : D.e.real X ≤ η := (measureReal_mono fun w hw =>
    mem_colS hF (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2.1]⟩) (hXi hw)).trans (col_excess s)
  have h3 := nP_le D a3 (by linarith) a4
  have h4 := vol_le a3 (by linarith) a4
  rw [a1, a2] at h3 h4
  have h6 : D.s * (volume.real X + nP D X) ≤ δ * 400 :=
    mul_le_mul D.s_le (by linarith) (add_nonneg measureReal_nonneg (Nat.cast_nonneg _)) hδ0
  obtain ⟨b1, b2⟩ := crude_box hF hXm a3 (by linarith) a4 hin
  rw [a1, a2] at b2
  have hη := hF.hη
  have h7 : ∫ w in X, (1 + e2 D w + Gg D w) ≤ 45 + 800 * |C₀| := by
    have := abs_nonneg C₀; linarith
  obtain ⟨c1, c2⟩ := crude_int hF hQ hn hXm hXS b1
  have h8 := mul_le_mul_of_nonneg_left h7 (by linarith [KC_ge C₀] : 0 ≤ KC C₀)
  exact ⟨c1.trans h8, c2.trans h8⟩

theorem gap_corr (hF : Fine c) (hδ : 20000 * δ ≤ 1) (hs : 16 * R * (KF C₀ * (2 * bW R η δ)) ≤ 1 / 2) {ch : Choice c} (hQ : FreeQ c ch.Q)
    (hn : Neutral ch) (s : Bool) (j : Fin (c.win - 1)) :
    ((rx1 ch (Sum.inr (Sum.inl (s, j))) - rx0 ch (Sum.inr (Sum.inl (s, j)))) ^ 2 +
      (ry1 ch (Sum.inr (Sum.inl (s, j))) - ry0 ch (Sum.inr (Sum.inl (s, j)))) ^ 2) *
      ∫ w, fd ch (Sum.inr (Sum.inl (s, j))) w ^ 2 ≤ 300 * KG C₀ := by
  have h1 := (gap_box hF hδ hQ hn s j.2).2
  have hK := KG_ge C₀
  have hδ0 : 0 ≤ δ := D.s_nonneg.trans D.s_le
  have hq : |qq ch s j| ≤ 1 / 2 := flux_main hF (by linarith) hQ s j.2 hs
  obtain ⟨t0, t1⟩ := ch.tT_mem s j
  have e1 : rx1 ch (Sum.inr (Sum.inl (s, j))) - rx0 ch (Sum.inr (Sum.inl (s, j))) = 5 + ch.tT s j := by
    change xhi c s 1 (6 + ch.tT s j) - xlo c s 1 (6 + ch.tT s j) = _; rw [xhi_sub]; ring
  have e2 : ry1 ch (Sum.inr (Sum.inl (s, j))) - ry0 ch (Sum.inr (Sum.inl (s, j))) = 7.8 := by
    change bb c + (((j : ℕ) + 1 : ℝ) * R + 3.9) - (bb c + (((j : ℕ) + 1 : ℝ) * R - 3.9)) = _; ring
  have h4 : ∫ w, fd ch (Sum.inr (Sum.inl (s, j))) w ^ 2 ≤ 2 * KG C₀ + 8 * (qq ch s j / 3.9) ^ 2 :=
    (sq_two hF ch.Q (TT_open (c := c) s j _) (sbox_fin _ _ _ _ _) s j (qq ch s j / 3.9)).trans (by linarith)
  have h5 : (qq ch s j / 3.9) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by norm_num), ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) hq 2
    linarith
  have h7 : 0 ≤ ∫ w, fd ch (Sum.inr (Sum.inl (s, j))) w ^ 2 := integral_nonneg fun w => sq_nonneg _
  rw [e1, e2]
  have h8 : (5 + ch.tT s j) ^ 2 + (7.8 : ℝ) ^ 2 ≤ 100 := by nlinarith
  calc _ ≤ 100 * (3 * KG C₀) := mul_le_mul h8 (by linarith) h7 (by norm_num)
    _ = _ := by ring

/-! ## The end columns -/

/-- The constant of an end column, per unit width. -/
def KE (C₀ : ℝ) : ℝ := KC C₀ * (3 + 24 * |C₀|)

theorem col_box (hF : Fine c) (hδ : δ ≤ 1) (hρ : ρw κ T Y δ ≤ R) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) (e : Bool)
    {k : ℕ} (hk : k < nc c) :
    ∫ w in Bb c e k (ch.tB e k), Th c ch.Q w ≤ KE C₀ * (wc c * Y) ∧
      ∫ w in Bb c e k (ch.tB e k), ff c ch.Q w ^ 2 ≤ KE C₀ * (wc c * Y) := by
  have hR := R_pos hF
  have hY := hF.hY
  obtain ⟨-, hw1, hw2, -⟩ := nc_facts hF
  obtain ⟨t0, t1⟩ := ch.tB_mem e k
  set X := Bb c e k (ch.tB e k) with hX
  have hXm : MeasurableSet X := (isOpen_Bb _ _ _).measurableSet
  have hXS : X ⊆ Sc ch := fun w hw => mem_Sc.2 (Or.inr (Or.inr ⟨e, k, hk, hw⟩))
  have hXR : X ⊆ Rw c e := fun w hw => ⟨fun s => (Bb_x hF hk hw s).le, by linarith [hw.2.2.1], hw.2.2.2.le⟩
  have hin : ∀ w ∈ X, ∀ w', ‖w' - w‖ ≤ 2 → w' ∈ inner A L := fun w hw w' hw' => by
    obtain ⟨a1, a2, a3⟩ := hXR hw
    have hhg := hh_ge hF
    have := hF.hR
    refine mem_inner hF (fun s' => ?_) fun e' => ?_
    · have := abs_le.1 (abs_uu_sub (c := c) s' w' w); linarith [a1 s']
    · have b1 := abs_le.1 (abs_vv_sub (c := c) e' w' w)
      have hv := vv_add (c := c) w
      by_cases h : e' = e
      · subst h; linarith
      · cases e <;> cases e' <;> first | exact absurd rfl h | linarith
  obtain ⟨r1, r2⟩ := row_e2 hF hδ e
  have h2 : ∫ w in X, e2 D w ≤ R :=
    ((setIntegral_mono_set r1 (Eventually.of_forall fun w => e2_nonneg w) (Eventually.of_forall hXR)).trans r2).trans hρ
  have hbox : X ⊆ recC (c.xl - 6 + k * wc c) (c.xl - 6 + (k + 1) * wc c) (blo c e (ch.tB e k)) (bhi c e (ch.tB e k)) := by
    rw [hX, Bb_eq]; exact boxC_subset_recC _ _ _ _
  have hbh := bhi_sub (c := c) e (ch.tB e k)
  obtain ⟨b1, b2⟩ := crude_box hF hXm (by linarith) (by linarith) hbox hin
  have e1 : c.xl - 6 + (k + 1) * wc c - (c.xl - 6 + k * wc c) = wc c := by ring
  rw [e1, hbh] at b2
  have hC := abs_nonneg C₀
  have hwY : 0 ≤ wc c * Y := mul_nonneg (by linarith) (by linarith)
  have h7 : ∫ w in X, (1 + e2 D w + Gg D w) ≤ (3 + 24 * |C₀|) * (wc c * Y) := by
    have a1 : wc c * (Y - 1 + ch.tB e k) ≤ wc c * Y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : R ≤ wc c * Y := by nlinarith
    have a3 : (wc c + 3) * (Y - 1 + ch.tB e k + 3) ≤ 4 * (wc c * Y) := by
      have : (wc c + 3) * (Y - 1 + ch.tB e k + 3) ≤ (2 * wc c) * (2 * Y) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    have a4 : 6 * |C₀| * ((wc c + 3) * (Y - 1 + ch.tB e k + 3)) ≤ 6 * |C₀| * (4 * (wc c * Y)) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    linarith
  obtain ⟨c1, c2⟩ := crude_int hF hQ hn hXm hXS b1
  have h8 := mul_le_mul_of_nonneg_left h7 (by linarith [KC_ge C₀] : 0 ≤ KC C₀)
  have e3 : KC C₀ * ((3 + 24 * |C₀|) * (wc c * Y)) = KE C₀ * (wc c * Y) := by unfold KE; ring
  rw [e3] at h8
  exact ⟨c1.trans h8, c2.trans h8⟩

theorem col_corr (hF : Fine c) (hδ : δ ≤ 1) (hρ : ρw κ T Y δ ≤ R) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) (e : Bool)
    (k : Fin (nc c)) :
    ((rx1 ch (Sum.inr (Sum.inr (e, k))) - rx0 ch (Sum.inr (Sum.inr (e, k)))) ^ 2 +
      (ry1 ch (Sum.inr (Sum.inr (e, k))) - ry0 ch (Sum.inr (Sum.inr (e, k)))) ^ 2) *
      ∫ w, fd ch (Sum.inr (Sum.inr (e, k))) w ^ 2 ≤ 5 * R ^ 2 * (KE C₀ * (wc c * Y)) := by
  have hR := R_pos hF
  have hY := hF.hY
  have hR' := hF.hR
  obtain ⟨-, hw1, hw2, -⟩ := nc_facts hF
  obtain ⟨t0, t1⟩ := ch.tB_mem e k
  have h1 := (col_box hF hδ hρ hQ hn e k.2).2
  have e1 : rx1 ch (Sum.inr (Sum.inr (e, k))) - rx0 ch (Sum.inr (Sum.inr (e, k))) = wc c := by
    change c.xl - 6 + ((k : ℕ) + 1) * wc c - (c.xl - 6 + (k : ℕ) * wc c) = _; ring
  have e2 : ry1 ch (Sum.inr (Sum.inr (e, k))) - ry0 ch (Sum.inr (Sum.inr (e, k))) = Y - 1 + ch.tB e k := bhi_sub e _
  have hBm : MeasurableSet (Bb c e k (ch.tB e k)) := (isOpen_Bb _ _ _).measurableSet
  have h4 : ∫ w, fd ch (Sum.inr (Sum.inr (e, k))) w ^ 2 = ∫ w in Bb c e k (ch.tB e k), ff c ch.Q w ^ 2 := by
    rw [← integral_indicator hBm]
    exact integral_congr_ae (Eventually.of_forall fun w => indsq _ _ w)
  have h7 : 0 ≤ ∫ w in Bb c e k (ch.tB e k), ff c ch.Q w ^ 2 := integral_nonneg fun w => sq_nonneg _
  rw [e1, e2, h4]
  have h8 : wc c ^ 2 + (Y - 1 + ch.tB e k) ^ 2 ≤ 5 * R ^ 2 := by
    have a1 : wc c ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith) hw2 2
    have a2 : (Y - 1 + ch.tB e k) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  exact mul_le_mul h8 h1 h7 (by positivity)

end Paper3.SqrtLimit.X.GlueAux
