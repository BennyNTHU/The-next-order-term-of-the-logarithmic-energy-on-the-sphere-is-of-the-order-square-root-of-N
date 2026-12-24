import SqrtLimit.X.Glue.Cacc

/-!
# Node X7, part 15: the integrals of the bounds

`e2_excess`: the mismatch of the piece is paid by the excess. `Ph_window`: `∫ (Ph1 + Ph2)` over a strip in one window
is `O(R (η + δ))`. `Gg_int`: the Dirichlet integral off the balls.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## The excess -/

open Classical in
/-- The number of points of the piece in `Ω`. -/
def nP (D : Piece C₀ δ A L) (Ω : Set ℂ) : ℝ := (D.P.filter fun p => p ∈ Ω).card

theorem inner_fin {Ω : Set ℂ} (h : Ω ⊆ inner A L) : volume Ω ≠ ⊤ :=
  ((isBounded_recC _ _ _ _).subset h).measure_lt_top.ne

theorem sum_ind (Ω : Set ℂ) : ∑ p ∈ D.P, Ω.indicator (fun _ => (1 : ℝ)) p = nP D Ω := by
  classical
  unfold nP
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ Ω <;> simp [h]

theorem excess' (D : Piece C₀ δ A L) {Ω : Set ℂ} (hΩ : Ω ⊆ inner A L) (hm : MeasurableSet Ω) :
    (∫ w in Ω, e2 D w) / (4 * π) + (∑ p ∈ D.P, Ω.indicator D.a p) / 2 + alp / 2 * volume.real (Ω \ ⋃ p ∈ D.P, D.K p) ≤
      (1 + δ) * D.e.real Ω + D.s * (volume.real Ω + nP D Ω) := by
  have := D.excess Ω hΩ hm
  rw [sum_ind] at this
  exact this

theorem e2_excess (D : Piece C₀ δ A L) (hδ : δ ≤ 1) {Ω : Set ℂ} (hΩ : Ω ⊆ inner A L) (hm : MeasurableSet Ω) :
    ∫ w in Ω, e2 D w ≤ 26 * D.e.real Ω + 13 * (D.s * (volume.real Ω + nP D Ω)) := by
  have h1 := excess' D hΩ hm
  have h2 : 0 ≤ ∑ p ∈ D.P, Ω.indicator D.a p := Finset.sum_nonneg fun p hp => indicator_nonneg' (D.a_nonneg p hp)
  have h3 := mul_nonneg alp_nonneg (measureReal_nonneg (μ := volume) (s := Ω \ ⋃ p ∈ D.P, D.K p))
  have h4 : 0 ≤ D.e.real Ω := measureReal_nonneg
  have h5 : 0 ≤ D.s * (volume.real Ω + nP D Ω) :=
    mul_nonneg D.s_nonneg (add_nonneg measureReal_nonneg (Nat.cast_nonneg _))
  have hπ := pi_pos
  have hπ2 : π < 3.15 := pi_lt_d2
  have h6 : (∫ w in Ω, e2 D w) / (4 * π) ≤ 2 * D.e.real Ω + D.s * (volume.real Ω + nP D Ω) := by nlinarith
  rw [div_le_iff₀ (by positivity)] at h6
  nlinarith
where
  indicator_nonneg' {Ω : Set ℂ} {p : ℂ} (h : 0 ≤ D.a p) : 0 ≤ Ω.indicator D.a p := by
    by_cases h' : p ∈ Ω <;> simp [h', h]

theorem nP_le (D : Piece C₀ δ A L) {Ω : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h : Ω ⊆ recC x₀ x₁ y₀ y₁) :
    nP D Ω ≤ 6 * ((x₁ - x₀ + 1) * (y₁ - y₀ + 1)) := by
  classical
  exact card_le D (Finset.filter_subset _ _) hx hy fun p hp => h (Finset.mem_filter.1 hp).2

theorem vol_le {Ω : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h : Ω ⊆ recC x₀ x₁ y₀ y₁) :
    volume.real Ω ≤ (x₁ - x₀) * (y₁ - y₀) := by
  rw [← volume_recC hx hy]; exact measureReal_mono h (isBounded_recC _ _ _ _).measure_lt_top.ne

/-- The column of side `s`. -/
def colS (c : Cut D κ T m Y R η βl βr) (s : Bool) : Set ℂ := recC (xs c s - R) (xs c s + R) 0 L

theorem col_excess (s : Bool) : D.e.real (colS c s) ≤ η := by
  haveI := D.finite_e
  have h := c.col
  have h1 : 0 ≤ D.e.real (recC (c.xl - R) (c.xl + R) 0 L) := measureReal_nonneg
  have h2 : 0 ≤ D.e.real (recC (c.xr - R) (c.xr + R) 0 L) := measureReal_nonneg
  cases s
  · change D.e.real (recC (c.xl - R) (c.xl + R) 0 L) ≤ η; linarith
  · change D.e.real (recC (c.xr - R) (c.xr + R) 0 L) ≤ η; linarith

theorem mem_colS (hF : Fine c) {s : Bool} {w : ℂ} (h1 : |uu c s w| ≤ R) (h2 : w ∈ inner A L) : w ∈ colS c s := by
  obtain ⟨-, -, h3, h4⟩ := h2
  have h5 : |w.re - xs c s| ≤ R := by rwa [uu, abs_mul, abs_sg, one_mul] at h1
  have := abs_le.1 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The mismatch of the piece in a disk of the zone. -/
theorem e2_disk (hF : Fine c) (hδ : δ ≤ 1) {t : Bool × ℂ} (ht : t ∈ ZZ c) :
    ∫ w in closedBall t.2 2, e2 D w ≤ 26 * η + 2500 * δ := by
  haveI := D.finite_e
  have h1 : closedBall t.2 2 ⊆ inner A L := fun w hw => zone_inner hF ht (by
    rw [mem_closedBall, dist_eq_norm] at hw; linarith)
  have h2 := e2_excess D hδ h1 measurableSet_closedBall
  have h3 : closedBall t.2 2 ⊆ colS c t.1 := fun w hw => by
    refine mem_colS hF ?_ (h1 hw)
    rw [mem_closedBall, dist_eq_norm] at hw
    have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
    obtain ⟨a2, a3⟩ := ZZ_uu hF ht
    have := R_pos hF
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : D.e.real (closedBall t.2 2) ≤ η := (measureReal_mono h3).trans (col_excess _)
  have h5 : closedBall t.2 2 ⊆ recC (t.2.re - 2) (t.2.re + 2) (t.2.im - 2) (t.2.im + 2) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have a1 := abs_le.1 ((Complex.abs_re_le_norm (w - t.2)).trans hw)
    have a2 := abs_le.1 ((Complex.abs_im_le_norm (w - t.2)).trans hw)
    rw [Complex.sub_re] at a1
    rw [Complex.sub_im] at a2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h6 := nP_le D (by linarith) (by linarith) h5
  have h7 := vol_le (by linarith) (by linarith) h5
  have h8 : volume.real (closedBall t.2 2) + nP D (closedBall t.2 2) ≤ 166 := by
    refine (add_le_add h7 h6).trans (le_of_eq ?_); ring
  have h9 : D.s * (volume.real (closedBall t.2 2) + nP D (closedBall t.2 2)) ≤ δ * 166 := by
    refine mul_le_mul D.s_le h8 (add_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (D.s_nonneg.trans D.s_le)
  linarith [D.s_nonneg.trans D.s_le]

/-! ## The strips -/

/-- The part of the strip in window `i`. -/
def Xw (c : Cut D κ T m Y R η βl βr) (s : Bool) (i : Fin c.win) : Set ℂ :=
  {w | InM c s w ∧ (i : ℝ) * R ≤ vv c false w ∧ vv c false w ≤ ((i : ℝ) + 1) * R}

theorem measurableSet_InM (s : Bool) : MeasurableSet {w | InM c s w} := by
  have : {w | InM c s w} = {w | -2 < uu c s w} ∩ ({w | uu c s w < 2} ∩ ⋂ e, {w | Y + 3 ≤ vv c e w}) := by
    ext w; simp [InM]
  rw [this]
  exact (measurableSet_lt measurable_const (continuous_uu s).measurable).inter
    ((measurableSet_lt (continuous_uu s).measurable measurable_const).inter
      (MeasurableSet.iInter fun e => measurableSet_le measurable_const (continuous_vv e).measurable))

theorem measurableSet_Xw (s : Bool) (i : Fin c.win) : MeasurableSet (Xw c s i) :=
  (measurableSet_InM s).inter ((measurableSet_le measurable_const (continuous_vv false).measurable).inter
    (measurableSet_le (continuous_vv false).measurable measurable_const))

/-- `uu`, `vv` as a rectangle. -/
theorem box_recC (s : Bool) {a b h₀ h₁ : ℝ} {X : Set ℂ} (hab : a ≤ b)
    (h : ∀ w ∈ X, (a ≤ uu c s w ∧ uu c s w ≤ b) ∧ h₀ ≤ vv c false w ∧ vv c false w ≤ h₁) :
    ∃ x₀ x₁ y₀ y₁, x₁ - x₀ = b - a ∧ y₁ - y₀ = h₁ - h₀ ∧ x₀ ≤ x₁ ∧ X ⊆ recC x₀ x₁ y₀ y₁ := by
  cases s
  · refine ⟨c.xl - b, c.xl - a, bb c + h₀, bb c + h₁, by ring, by ring, by linarith, fun w hw => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h w hw
    simp only [uu, sg, xs, vv, cond_false] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨c.xr + a, c.xr + b, bb c + h₀, bb c + h₁, by ring, by ring, by linarith, fun w hw => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h w hw
    simp only [uu, sg, xs, vv, cond_true, cond_false] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

open Classical in
/-- The points of the zone next to window `i`. -/
def Tw (c : Cut D κ T m Y R η βl βr) (s : Bool) (i : Fin c.win) : Finset (Bool × ℂ) :=
  (ZZ c).filter fun t => t.1 = s ∧ (i : ℝ) * R - 1 ≤ vv c false t.2 ∧ vv c false t.2 ≤ ((i : ℝ) + 1) * R + 1

open Classical in
def Pw (c : Cut D κ T m Y R η βl βr) (s : Bool) (i : Fin c.win) : Finset ℂ :=
  D.P.filter fun p => |uu c s p| ≤ 5.1 ∧ (i : ℝ) * R - 1 ≤ vv c false p ∧ vv c false p ≤ ((i : ℝ) + 1) * R + 1

theorem card_Pw (hF : Fine c) (s : Bool) (i : Fin c.win) : ((Pw c s i).card : ℝ) ≤ 80 * R := by
  classical
  have hR := R_pos hF
  obtain ⟨x₀, x₁, y₀, y₁, h1, h2, h3, h4⟩ := box_recC (c := c) s (X := (Pw c s i : Set ℂ)) (a := -5.1) (b := 5.1)
    (h₀ := (i : ℝ) * R - 1) (h₁ := ((i : ℝ) + 1) * R + 1) (by norm_num) fun p hp => by
      obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact ⟨abs_le.1 a1, a2, a3⟩
  have h5 : ((Pw c s i).card : ℝ) ≤ _ := card_le D (Finset.filter_subset _ _ : Pw c s i ⊆ D.P) h3 (by linarith) h4
  have e : ((i : ℝ) + 1) * R + 1 - ((i : ℝ) * R - 1) = R + 2 := by ring
  rw [h1, h2, e] at h5
  linarith

theorem card_Tw (hF : Fine c) (s : Bool) (i : Fin c.win) : ((Tw c s i).card : ℝ) ≤ 80 * R := by
  classical
  refine le_trans ?_ (card_Pw hF s i)
  have hinj : Set.InjOn Prod.snd (Tw c s i : Set (Bool × ℂ)) := fun t ht t' ht' h =>
    ZZ_ext hF (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1 h
  rw [← Finset.card_image_of_injOn hinj]
  refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨h1, rfl, h2, h3⟩ := Finset.mem_filter.1 ht
  obtain ⟨a1, a2⟩ := ZZ_uu hF h1
  exact Finset.mem_filter.2 ⟨(mem_ZZ.1 h1).1, abs_le.2 ⟨by linarith, by linarith⟩, h2, h3⟩

theorem symm_sub {t : Bool × ℂ} (hF : Fine c) (hp : t.2 ∈ D.P) {w : ℂ} (hw : w ∈ symmDiff (D.K t.2) (hx c t)) : ‖w - t.2‖ ≤ 1 := by
  rcases hw with h | h
  · exact (K_near hp h.1).trans (by norm_num)
  · exact (hx_norm hF h.1).trans (by norm_num)

theorem Xw_near {s : Bool} {i : Fin c.win} {w : ℂ} (hF : Fine c) (hw : w ∈ Xw c s i) {t : Bool × ℂ} (ht : t ∈ ZZ c)
    (h : ‖w - t.2‖ ≤ 1) : t ∈ Tw c s i := by
  classical
  obtain ⟨h1, h2, h3⟩ := hw
  have a2 := abs_le.1 (abs_vv_sub (c := c) false w t.2)
  refine Finset.mem_filter.2 ⟨ht, ?_, by linarith, by linarith⟩
  have h4 := (h1.zone hF (mem_ZZ.1 ht).1 h).1
  exact ZZ_side hF ht h4 (by simp)

theorem measurableSet_near (t : Bool × ℂ) : MeasurableSet {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} := by
  have : {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} = {w | ‖w - t.2‖ ≤ 1} ∩ ⋂ p ∈ D.P, {w | 0.12 < ‖w - p‖} := by
    ext w; simp [Off]
  rw [this]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter _ fun p _ => measurableSet_lt measurable_const (by fun_prop))

/-- `∫ Ph1`. -/
theorem Ph1_window (hF : Fine c) (hδ : δ ≤ 1) (s : Bool) (i : Fin c.win) :
    IntegrableOn (Ph1 c) (Xw c s i) ∧ ∫ w in Xw c s i, Ph1 c w ≤ 80 * R * (40100 * η + 5000 * δ) := by
  classical
  set g : Bool × ℂ → ℂ → ℝ := fun t => {w | ‖w - t.2‖ ≤ 1 ∧ Off D w}.indicator fun w =>
    ‖D.E w - Et c t w‖ ^ 2 + (zp D w - Zt c t w) ^ 2 with hg
  have hgi : ∀ t ∈ ZZ c, Integrable (g t) ∧ ∫ w, g t w ≤ 40100 * η + 5000 * δ := by
    intro t ht
    obtain ⟨a1, a2⟩ := cacc hF ht
    obtain ⟨b1, b2⟩ := pot_small hF ht (measurableSet_near (D := D) t) fun w hw =>
      ⟨hw.1.trans (by norm_num), fun p hp => by have := hw.2 p hp; linarith⟩
    refine ⟨(integrable_indicator_iff (measurableSet_near t)).2 (a1.add b1), ?_⟩
    rw [hg]
    simp only
    rw [integral_indicator (measurableSet_near t), integral_add a1 b1]
    have := e2_disk hF hδ ht
    have := hF.hη0
    linarith
  have e : ∀ w ∈ Xw c s i, Ph1 c w = ∑ t ∈ Tw c s i, g t w := by
    intro w hw
    rw [Ph1, ← Finset.sum_subset (Finset.filter_subset _ _ : Tw c s i ⊆ ZZ c) fun t ht ht' => ?_]
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : ‖w - t.2‖ ≤ 1 ∧ Off D w
      · rw [if_pos h, hg]; simp only; rw [indicator_of_mem (show w ∈ {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} from h)]
      · rw [if_neg h, hg]; simp only; rw [indicator_of_notMem (show w ∉ {w | ‖w - t.2‖ ≤ 1 ∧ Off D w} from h)]
    · rw [if_neg]
      exact fun h => ht' (Xw_near hF hw ht h.1)
  have hT : ∀ t ∈ Tw c s i, t ∈ ZZ c := fun t ht => (Finset.mem_filter.1 ht).1
  have i1 : Integrable fun w => ∑ t ∈ Tw c s i, g t w := integrable_finsetSum _ fun t ht => (hgi t (hT t ht)).1
  refine ⟨i1.integrableOn.congr_fun (fun w hw => (e w hw).symm) (measurableSet_Xw s i), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_Xw s i) e]
  refine (setIntegral_le_integral i1 (Eventually.of_forall fun w => Finset.sum_nonneg fun t _ => ?_)).trans ?_
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · rw [integral_finsetSum _ fun t ht => (hgi t (hT t ht)).1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun t ht => (hgi t (hT t ht)).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (card_Tw hF s i) ?_
    have := hF.hη0
    have := D.s_nonneg.trans D.s_le
    positivity

theorem symm_meas {t : Bool × ℂ} (hp : t.2 ∈ D.P) : MeasurableSet (symmDiff (D.K t.2) (hx c t)) :=
  (D.measurable_K _ hp).symmDiff (measurableSet_hx t)

theorem ind_int {X S : Set ℂ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (S.indicator fun _ => (1 : ℝ)) ∧ ∫ w in X, S.indicator (fun _ => (1 : ℝ)) w ≤ volume.real S := by
  have h1 : Integrable (S.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hS).2 (integrableOn_const hf)
  refine ⟨h1, (setIntegral_le_integral h1 (Eventually.of_forall fun w => indicator_nonneg (fun _ _ => zero_le_one) _)).trans ?_⟩
  rw [integral_indicator hS]; simp

/-- The cells of the piece cover the strip up to `η` per point. -/
theorem cover_window (hF : Fine c) (s : Bool) (i : Fin c.win) :
    ∀ᵐ w : ℂ, w ∈ Xw c s i → |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w| ≤
      ∑ p ∈ Pw c s i, (symmDiff (D.K p) (hexCell (al c s i) (lamW c s i p))).indicator (fun _ => (1 : ℝ)) w := by
  classical
  have hη := hF.hη
  have hlat : ∀ p ∈ Pw c s i, lamW c s i p ∈ Lat (al c s i) (oo c s i) := fun p hp => by
    obtain ⟨a0, a1, a2, a3⟩ := Finset.mem_filter.1 hp
    exact lamW_mem hF a0 (a1.trans (by norm_num)) (by linarith) (by linarith)
  have hP : ∀ p ∈ Pw c s i, p ∈ D.P := fun p hp => (Finset.mem_filter.1 hp).1
  have hinj : ∀ p ∈ Pw c s i, ∀ p' ∈ Pw c s i, lamW c s i p = lamW c s i p' → p = p' := fun p hp p' hp' h => by
    refine P_far (hP p hp) (hP p' hp') (w := lamW c s i p) ?_
    have h1 := norm_lamW hF s i p
    have h2 := norm_lamW hF s i p'
    rw [← h] at h2
    rw [norm_sub_rev, norm_sub_rev _ p']; linarith
  have h2 : ∀ᵐ w : ℂ, ∀ p ∈ Pw c s i, ∀ p' ∈ Pw c s i, p ≠ p' →
      w ∉ hexCell (al c s i) (lamW c s i p) ∩ hexCell (al c s i) (lamW c s i p') :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' => by
      by_cases h : p = p'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (measure_eq_zero_iff_ae_notMem.1 (hexCell_null (hlat p hp) (hlat p' hp') fun h' =>
          h (hinj p hp p' hp' h'))).mono fun w hw _ => hw
  filter_upwards [h2] with w h2 hw
  obtain ⟨h1, h3, h4⟩ := hw
  have near : ∀ p ∈ D.P, ‖w - p‖ ≤ 1 → p ∈ Pw c s i := fun p hp h => by
    have a1 := abs_le.1 (abs_uu_sub (c := c) s w p)
    have a2 := abs_le.1 (abs_vv_sub (c := c) false w p)
    exact Finset.mem_filter.2 ⟨hp, abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2.1]⟩, by linarith, by linarith⟩
  -- the lattice covers simply
  obtain ⟨l, hl, hwl⟩ := exists_hexCell (al c s i) (oo c s i) w
  have k1 := hexCell_norm hwl
  have a1 := abs_le.1 (abs_uu_sub (c := c) s w l)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false w l)
  obtain ⟨p, hp, h6, h7⟩ := exists_partner hF hl (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2.1]⟩) (by linarith) (by linarith)
  have hpw : p ∈ Pw c s i := near p hp (by
    rw [show w - p = (w - l) - (p - l) by ring]; exact (norm_sub_le _ _).trans (by linarith))
  have e1 : ∑ p ∈ Pw c s i, (hexCell (al c s i) (lamW c s i p)).indicator (fun _ => (1 : ℝ)) w = 1 := by
    rw [Finset.sum_eq_single_of_mem p hpw fun p' hp' hne => indicator_of_notMem (fun hw' =>
      h2 p' hp' p hpw hne ⟨hw', by rwa [h7]⟩) _, indicator_of_mem (by rwa [h7])]
  have e2 : ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w = ∑ p ∈ Pw c s i, (D.K p).indicator (fun _ => (1 : ℝ)) w := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp' => ?_).symm
    exact indicator_of_notMem (fun hw' => hp' (near p hp ((K_near hp hw').trans (by norm_num)))) _
  have e3 : 1 - ∑ p ∈ Pw c s i, (D.K p).indicator (fun _ => (1 : ℝ)) w =
      ∑ p ∈ Pw c s i, ((hexCell (al c s i) (lamW c s i p)).indicator (fun _ => (1 : ℝ)) w -
        (D.K p).indicator (fun _ => (1 : ℝ)) w) := by rw [Finset.sum_sub_distrib, e1]
  rw [e2, e3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
  rw [abs_sub_comm]; exact symm_ind _ _ w

theorem vol_K_ne {p : ℂ} (hp : p ∈ D.P) {α : ℝ} {l : ℂ} : volume (symmDiff (D.K p) (hexCell α l)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨K_vol_ne_top hp, (isCompact_hexCell α l).measure_lt_top.ne⟩)
    ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))

theorem Ph2_window (hF : Fine c) (s : Bool) (i : Fin c.win) :
    IntegrableOn (Ph2 c) (Xw c s i) ∧ ∫ w in Xw c s i, Ph2 c w ≤ 160 * R * η := by
  classical
  have hXf : volume (Xw c s i) ≠ ⊤ := inner_fin fun w hw => hw.1.inner hF
  have hXm := measurableSet_Xw (c := c) s i
  have i0 : ∀ p ∈ D.P, Integrable ((D.K p).indicator fun _ => (1 : ℝ)) := fun p hp =>
    (ind_int (X := univ) (D.measurable_K p hp) (K_vol_ne_top hp)).1
  have i1 : IntegrableOn (fun w => |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w|) (Xw c s i) :=
    ((integrableOn_const hXf).sub (integrable_finsetSum _ i0).integrableOn).abs
  have i2 : ∀ t ∈ ZZ c, Integrable ((symmDiff (D.K t.2) (hx c t)).indicator fun _ => (1 : ℝ)) := fun t ht =>
    (ind_int (X := univ) (symm_meas (mem_ZZ.1 ht).1) (vol_K_ne (mem_ZZ.1 ht).1)).1
  have i3 : IntegrableOn (fun w => ∑ t ∈ ZZ c, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w) (Xw c s i) :=
    (integrable_finsetSum _ i2).integrableOn
  refine ⟨i1.add i3, ?_⟩
  have hη0 := hF.hη0.le
  have j1 : ∫ w in Xw c s i, |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w| ≤ 80 * R * η := by
    have hP : ∀ p ∈ Pw c s i, p ∈ D.P := fun p hp => (Finset.mem_filter.1 hp).1
    have hm : ∀ p ∈ Pw c s i, MeasurableSet (symmDiff (D.K p) (hexCell (al c s i) (lamW c s i p))) := fun p hp =>
      (D.measurable_K _ (hP p hp)).symmDiff (measurableSet_hexCell _ _)
    have k1 : ∀ p ∈ Pw c s i, Integrable ((symmDiff (D.K p) (hexCell (al c s i) (lamW c s i p))).indicator fun _ => (1 : ℝ)) :=
      fun p hp => (ind_int (X := univ) (hm p hp) (vol_K_ne (hP p hp))).1
    have h1 : ∫ w in Xw c s i, |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w| ≤ ∫ w in Xw c s i,
        ∑ p ∈ Pw c s i, (symmDiff (D.K p) (hexCell (al c s i) (lamW c s i p))).indicator (fun _ => (1 : ℝ)) w := by
      refine integral_mono_ae i1 (integrable_finsetSum _ k1).integrableOn ?_
      filter_upwards [ae_restrict_mem hXm, ae_restrict_of_ae (cover_window hF s i)] with w hw h using h hw
    refine h1.trans ?_
    rw [integral_finsetSum _ fun p hp => (k1 p hp).integrableOn]
    refine (Finset.sum_le_card_nsmul _ _ η fun p hp => (ind_int (hm p hp) (vol_K_ne (hP p hp))).2.trans ?_).trans ?_
    · obtain ⟨a0, a1, a2, a3⟩ := Finset.mem_filter.1 hp
      refine (closeW s i).cells p a0 (mem_window hF (a1.trans (by norm_num)) (by linarith) (by linarith)) _
        (lamW_mem hF a0 (a1.trans (by norm_num)) (by linarith) (by linarith)) ((norm_lamW hF s i p).trans ?_)
      linarith [hF.hη]
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_Pw hF s i) hη0
  have j2 : ∫ w in Xw c s i, ∑ t ∈ ZZ c, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w ≤ 80 * R * η := by
    have hT : ∀ t ∈ Tw c s i, t ∈ ZZ c := fun t ht => (Finset.mem_filter.1 ht).1
    have e : ∀ w ∈ Xw c s i, ∑ t ∈ ZZ c, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w =
        ∑ t ∈ Tw c s i, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w := fun w hw => by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht ht' => ?_).symm
      exact indicator_of_notMem (fun hw' => ht' (Xw_near hF hw ht (symm_sub hF (mem_ZZ.1 ht).1 hw'))) _
    rw [setIntegral_congr_fun hXm e, integral_finsetSum _ fun t ht => (i2 t (hT t ht)).integrableOn]
    refine (Finset.sum_le_card_nsmul _ _ η fun t ht => (ind_int (symm_meas (mem_ZZ.1 (hT t ht)).1)
      (vol_K_ne (mem_ZZ.1 (hT t ht)).1)).2.trans (ZZ_cell hF (hT t ht))).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_Tw hF s i) hη0
  unfold Ph2
  rw [integral_add i1 i3]
  linarith

/-- The bound of one window. -/
def bW (R η δ : ℝ) : ℝ := 4 * 10 ^ 6 * (R * (η + δ))

theorem Ph_window (hF : Fine c) (hδ : δ ≤ 1) (s : Bool) (i : Fin c.win) :
    IntegrableOn (fun w => Ph1 c w + Ph2 c w) (Xw c s i) ∧ ∫ w in Xw c s i, (Ph1 c w + Ph2 c w) ≤ bW R η δ := by
  obtain ⟨a1, a2⟩ := Ph1_window hF hδ s i
  obtain ⟨b1, b2⟩ := Ph2_window hF s i
  refine ⟨a1.add b1, ?_⟩
  rw [integral_add a1 b1]
  have hR := R_pos hF
  have h1 : 0 ≤ R * η := mul_nonneg (by linarith) hF.hη0.le
  have h2 : 0 ≤ R * δ := mul_nonneg (by linarith) (D.s_nonneg.trans D.s_le)
  unfold bW; nlinarith

/-! ## The Dirichlet integral off the balls -/

theorem measurableSet_Off : MeasurableSet {w | Off D w} := by
  have : {w | Off D w} = ⋂ p ∈ D.P, {w | 0.12 < ‖w - p‖} := by ext w; simp [Off]
  rw [this]
  exact Finset.measurableSet_biInter _ fun p _ => measurableSet_lt measurable_const (by fun_prop)

theorem Gg_eq (w : ℂ) : Gg D w = {w | Off D w}.indicator (fun w => ‖gp D w‖ ^ 2) w := by
  classical
  unfold Gg
  by_cases h : Off D w
  · rw [if_pos h, indicator_of_mem (show w ∈ {w | Off D w} from h)]
  · rw [if_neg h, indicator_of_notMem (show w ∉ {w | Off D w} from h)]

theorem Gg_int (hF : Fine c) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hin : Ω ⊆ inner A L) {J : Finset ℂ} (hJ : J ⊆ D.P)
    (hJi : ∀ p ∈ J, ∀ w, ‖w - p‖ ≤ 1 → w ∈ inner A L)
    (h : ∀ w ∈ Ω, ∀ p ∈ D.P, w ∈ D.K p → p ∈ J) :
    IntegrableOn (Gg D) Ω ∧ ∫ w in Ω, Gg D w ≤ J.card * C₀ := by
  classical
  obtain ⟨K, hK⟩ := Zh_lipschitz D
  have hm (p) (hp : p ∈ J) : MeasurableSet (D.K p \ ball p (1 / 10)) := (D.measurable_K p (hJ hp)).diff measurableSet_ball
  have i1 : ∀ p ∈ J, IntegrableOn (fun w => ‖gp D w‖ ^ 2) (D.K p \ ball p (1 / 10)) := fun p hp => by
    refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2)
      (ne_top_of_le_ne_top (K_vol_ne_top (hJ hp)) (measure_mono sdiff_subset)) (measurable_gp.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hm p hp), ae_restrict_of_ae (ae_gen hF ∅)] with w hw hG
    have h2 := K_others (hJi p hp) (hJ hp) hG hw.1
    have h3 : gradient (Zh D) w = gp D w := gZh_far hG fun p' hp' => by
      by_cases h : p' = p
      · have := hw.2; rw [mem_ball, dist_eq_norm, not_lt] at this; rwa [h]
      · linarith [h2 p' hp' h]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← h3]
    exact pow_le_pow_left₀ (norm_nonneg _) (X.norm_gradient_le hK w) 2
  have i2 : ∀ p ∈ J, Integrable ((D.K p \ ball p (1 / 10)).indicator fun w => ‖gp D w‖ ^ 2) := fun p hp =>
    (integrable_indicator_iff (hm p hp)).2 (i1 p hp)
  have hpt : ∀ w ∈ Ω, Gg D w ≤ ∑ p ∈ J, (D.K p \ ball p (1 / 10)).indicator (fun w => ‖gp D w‖ ^ 2) w := by
    intro w hw
    have hnn : ∀ p ∈ J, 0 ≤ (D.K p \ ball p (1 / 10)).indicator (fun w => ‖gp D w‖ ^ 2) w := fun p _ =>
      indicator_nonneg (fun _ _ => by positivity) _
    rw [Gg_eq]
    by_cases ho : Off D w
    · rw [indicator_of_mem (show w ∈ {w | Off D w} from ho)]
      by_cases hK : ∃ p ∈ D.P, w ∈ D.K p
      · obtain ⟨p, hp, hwK⟩ := hK
        have hpJ := h w hw p hp hwK
        have hmem : w ∈ D.K p \ ball p (1 / 10) := ⟨hwK, by
          rw [mem_ball, dist_eq_norm, not_lt]; have := ho p hp; linarith⟩
        have := Finset.single_le_sum hnn hpJ
        rwa [indicator_of_mem hmem] at this
      · push Not at hK
        have : gp D w = 0 := (D.z_off w (hin hw) hK).2
        rw [this]; simpa using Finset.sum_nonneg hnn
    · rw [indicator_of_notMem (show w ∉ {w | Off D w} from ho)]; exact Finset.sum_nonneg hnn
  have i3 : Integrable fun w => ∑ p ∈ J, (D.K p \ ball p (1 / 10)).indicator (fun w => ‖gp D w‖ ^ 2) w := integrable_finsetSum _ i2
  have hGm : Measurable (Gg D) := by
    rw [funext Gg_eq]; exact (measurable_gp.norm.pow_const 2).indicator measurableSet_Off
  have i4 : IntegrableOn (Gg D) Ω := by
    refine i3.integrableOn.mono' hGm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Gg_nonneg w)]; exact hpt w hw
  refine ⟨i4, (setIntegral_mono_on i4 i3.integrableOn hΩ hpt).trans ?_⟩
  refine (setIntegral_le_integral i3 (Eventually.of_forall fun w => Finset.sum_nonneg fun p _ =>
    indicator_nonneg (fun _ _ => by positivity) _)).trans ?_
  rw [integral_finsetSum _ i2]
  refine (Finset.sum_le_card_nsmul _ _ C₀ fun p hp => ?_).trans (by rw [nsmul_eq_mul])
  rw [integral_indicator (hm p hp)]
  exact D.dir_bound p (hJ hp) (hJi p hp p (by simp))

end Paper3.SqrtLimit.X.GlueAux
