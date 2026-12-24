import SqrtLimit.X.Glue.Crude

/-!
# Node X7, part 12: the fine pointwise bound on the main rectangles

`Ph1`: closeness of field and potential to the window lattices off the balls; `Ph2`: defect of the covering by the cells
and hexagons. On the strips `|uu| ≤ 2` away from the ends `Th ≤ KF (e2 + Ph1 + Ph2)` and `ff² ≤ KF (Ph1 + Ph2)`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The strip of side `s`, away from the ends. -/
def InM (c : Cut D κ T m Y R η βl βr) (s : Bool) (w : ℂ) : Prop :=
  -2 < uu c s w ∧ uu c s w < 2 ∧ ∀ e, Y + 3 ≤ vv c e w

open Classical in
def Ph1 (c : Cut D κ T m Y R η βl βr) (w : ℂ) : ℝ :=
  ∑ t ∈ ZZ c, if ‖w - t.2‖ ≤ 1 ∧ Off D w then ‖D.E w - Et c t w‖ ^ 2 + (zp D w - Zt c t w) ^ 2 else 0

def Ph2 (c : Cut D κ T m Y R η βl βr) (w : ℂ) : ℝ :=
  |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w| +
    ∑ t ∈ ZZ c, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w

theorem Ph1_nonneg (w : ℂ) : 0 ≤ Ph1 c w :=
  Finset.sum_nonneg fun t _ => by split_ifs <;> positivity

theorem symm_nonneg (t : Bool × ℂ) (w : ℂ) : 0 ≤ (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem Ph2_nonneg (w : ℂ) : 0 ≤ Ph2 c w :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun t _ => symm_nonneg t w)

theorem symm_ind (s s' : Set ℂ) (w : ℂ) : |s.indicator (fun _ => (1 : ℝ)) w - s'.indicator (fun _ => (1 : ℝ)) w| =
    (symmDiff s s').indicator (fun _ => (1 : ℝ)) w := by
  by_cases h : w ∈ s <;> by_cases h' : w ∈ s' <;> simp [h, h', Set.mem_symmDiff]

/-- Points next to the strip are in the zone, dropped ones are used. -/
theorem InM.zone (hF : Fine c) {s : Bool} {w p : ℂ} (h : InM c s w) (hp : p ∈ D.P) (hw : ‖w - p‖ ≤ 1) :
    (s, p) ∈ ZZ c ∧ (p ∈ P0 c → (s, p) ∈ US c) := by
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := abs_le.1 (abs_uu_sub (c := c) s w p)
  have a2 (e) := abs_le.1 (abs_vv_sub (c := c) e w p)
  have hv (e) : Y ≤ vv c e p := by linarith [(a2 e).2, h3 e]
  have h4 := abs_le.1 (abs_uu_sub (c := c) s p (ct c (s, p)))
  have h5 : ‖p - ct c (s, p)‖ ≤ η := ZZ_ct hF (s, p)
  have h6 := hF.hη
  have hZ : (s, p) ∈ ZZ c := mem_ZZ.2 ⟨hp, hv, by simp only; linarith, by simp only; linarith⟩
  refine ⟨hZ, fun hP0 => ?_⟩
  by_contra hU
  exact P1_P0 (ZZ_P1 hZ hU hF) hP0 rfl

theorem InM.other (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) (s' : Bool) : uu c s' w < 2 := by
  by_cases hs : s' = s
  · subst hs; exact h.2.1
  · have := uu_other hF hs w
    have := hF.hY
    linarith [h.1]

theorem InM.not_free (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : ¬ Free c w :=
  X.GlueAux.not_free (fun s' => by linarith [h.other hF s']) fun e => by linarith [h.2.2 e]

theorem InM.inner (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : w ∈ inner A L := by
  have := hF.hY
  exact mem_inner hF (fun s' => by linarith [h.other hF s']) fun e => by linarith [h.2.2 e]

theorem InM.th (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : th c w = 1 ∧ gradient (th c) w = 0 :=
  th_one (fun s' => h.other hF s') fun e => by linarith [h.2.2 e]

/-- Every point of the strip lies next to a point of the zone. -/
theorem InM.near (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : ∃ t ∈ ZZ c, ‖w - t.2‖ ≤ 1 := by
  have hη := hF.hη
  have hY := hF.hY
  obtain ⟨h4, h5⟩ := iw_spec hF (w := w) (by linarith [h.2.2 false]) (by linarith [h.2.2 true])
  obtain ⟨l, hl, hwl⟩ := exists_hexCell (al c s (iw c w)) (oo c s (iw c w)) w
  have h1 := hexCell_norm hwl
  have a1 := abs_le.1 (abs_uu_sub (c := c) s w l)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false w l)
  obtain ⟨p, hp, h6, -⟩ := exists_partner hF hl (abs_le.2 ⟨by linarith [h.1, h.2.1], by linarith [h.1, h.2.1]⟩)
    (by linarith) (by linarith)
  have h7 : ‖w - p‖ ≤ 1 := by
    rw [show w - p = (w - l) - (p - l) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  exact ⟨(s, p), (h.zone hF hp h7).1, h7⟩

/-- A sum over points, all of whose nonzero terms are next to `w`, is a sum over the zone. -/
theorem sum_zone (hF : Fine c) {J : Finset ℂ} {U : Finset (Bool × ℂ)} (hU : U ⊆ ZZ c) (hUJ : ∀ t ∈ U, t.2 ∈ J) (s : Bool)
    {g : ℂ → ℝ} (h : ∀ p ∈ J, g p ≠ 0 → (s, p) ∈ U) : ∑ p ∈ J, g p = ∑ t ∈ U, g t.2 := by
  classical
  have hinj : Set.InjOn Prod.snd (U : Set (Bool × ℂ)) := fun t ht t' ht' h => ZZ_ext hF (hU ht) (hU ht') h
  rw [← Finset.sum_image (f := g) hinj]
  refine (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp; exact hUJ t ht
  · by_contra h'
    exact hp' (Finset.mem_image.2 ⟨(s, p), h p hp h', rfl⟩)

theorem ind_ne {p w : ℂ} (h : (D.K p).indicator (fun _ => (1 : ℝ)) w ≠ 0) : w ∈ D.K p := by
  by_contra h'; exact h (indicator_of_notMem h' _)

theorem InM.NN_le (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : |1 - NN c w| ≤ Ph2 c w := by
  have e : ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w = ∑ t ∈ ZZ c, (D.K t.2).indicator (fun _ => (1 : ℝ)) w :=
    sum_zone hF subset_rfl (fun t ht => (mem_ZZ.1 ht).1) s fun p hp hne =>
      (h.zone hF hp ((K_near hp (ind_ne hne)).trans (by norm_num))).1
  have e2 : 1 - NN c w = (1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w) +
      ∑ t ∈ ZZ c, ((D.K t.2).indicator (fun _ => (1 : ℝ)) w - (hx c t).indicator (fun _ => (1 : ℝ)) w) := by
    rw [Finset.sum_sub_distrib, e, NN]; ring
  rw [e2, Ph2]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)))
  exact Finset.sum_congr rfl fun t _ => symm_ind _ _ w

theorem InM.mm_le (hF : Fine c) {s : Bool} {w : ℂ} (h : InM c s w) : |mm c w| ≤ Ph2 c w := by
  have e : ∑ p ∈ P0 c, (D.K p).indicator (fun _ => (1 : ℝ)) w = ∑ t ∈ US c, (D.K t.2).indicator (fun _ => (1 : ℝ)) w :=
    sum_zone hF US_sub (fun t ht => US_P0 ht) s fun p hp hne =>
      (h.zone hF (mem_P0.1 hp).1 ((K_near (mem_P0.1 hp).1 (ind_ne hne)).trans (by norm_num))).2 hp
  have e1 : ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w = ∑ p ∈ P1 c, (D.K p).indicator (fun _ => (1 : ℝ)) w +
      ∑ p ∈ P0 c, (D.K p).indicator (fun _ => (1 : ℝ)) w :=
    (Finset.sum_filter_add_sum_filter_not D.P (fun p => 0 ≤ dep c p) _).symm
  have e2 : mm c w = (1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w) +
      ∑ t ∈ US c, ((D.K t.2).indicator (fun _ => (1 : ℝ)) w - (hx c t).indicator (fun _ => (1 : ℝ)) w) := by
    rw [Finset.sum_sub_distrib, e1, e, mm]; ring
  rw [e2, Ph2]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  rw [Finset.sum_congr rfl fun t _ => symm_ind _ _ w]
  exact Finset.sum_le_sum_of_subset_of_nonneg US_sub fun t _ _ => symm_nonneg t w

theorem InM.Ph2_le (hF : Fine c) {Q : Finset ℂ} {s : Bool} {w : ℂ} (h : InM c s w) (hG : Gen c Q w) : Ph2 c w ≤ 48 := by
  have h1 := sum_K_le hG (J := D.P) subset_rfl
  have h2 := NN_mem hF w
  have e : ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w = ∑ t ∈ ZZ c, (D.K t.2).indicator (fun _ => (1 : ℝ)) w :=
    sum_zone hF subset_rfl (fun t ht => (mem_ZZ.1 ht).1) s fun p hp hne =>
      (h.zone hF hp ((K_near hp (ind_ne hne)).trans (by norm_num))).1
  have h3 : ∑ t ∈ ZZ c, (symmDiff (D.K t.2) (hx c t)).indicator (fun _ => (1 : ℝ)) w ≤
      ∑ t ∈ ZZ c, ((D.K t.2).indicator (fun _ => (1 : ℝ)) w + (hx c t).indicator (fun _ => (1 : ℝ)) w) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases a : w ∈ D.K t.2 <;> by_cases b : w ∈ hx c t <;> simp [a, b, Set.mem_symmDiff]
  rw [Finset.sum_add_distrib, ← e] at h3
  have h4 : |1 - ∑ p ∈ D.P, (D.K p).indicator (fun _ => (1 : ℝ)) w| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold Ph2
  unfold NN at h2
  linarith

theorem Ph1_le {t : Bool × ℂ} (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - t.2‖ ≤ 1) (ho : Off D w) :
    ‖D.E w - Et c t w‖ ≤ √(Ph1 c w) ∧ |zp D w - Zt c t w| ≤ √(Ph1 c w) := by
  classical
  have h : ‖D.E w - Et c t w‖ ^ 2 + (zp D w - Zt c t w) ^ 2 ≤ Ph1 c w := by
    have := Finset.single_le_sum (s := ZZ c) (f := fun t => if ‖w - t.2‖ ≤ 1 ∧ Off D w then
      ‖D.E w - Et c t w‖ ^ 2 + (zp D w - Zt c t w) ^ 2 else 0) (fun t _ => by split_ifs <;> positivity) ht
    rwa [if_pos ⟨hw, ho⟩] at this
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (zp D w - Zt c t w)])
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]; nlinarith [sq_nonneg ‖D.E w - Et c t w‖]

/-- The constant of `fine_bound`. -/
def KF (C₀ : ℝ) : ℝ := 10 ^ 8 * BB C₀ ^ 2 * (1 + alp)

/-- **The fine bound.** -/
theorem fine_bound (hF : Fine c) {Q : Finset ℂ} (hQ : FreeQ c Q) {s : Bool} {w : ℂ} (h : InM c s w) (hG : Gen c Q w) :
    Th c Q w ≤ KF C₀ * (e2 D w + Ph1 c w + Ph2 c w) ∧ ff c Q w ^ 2 ≤ KF C₀ * (Ph1 c w + Ph2 c w) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := BB_ge C₀
  set B := BB C₀ with hB
  have hα := alp_nonneg
  have he := e2_nonneg (D := D) w
  have h1 := Ph1_nonneg (c := c) w
  have h2 := Ph2_nonneg (c := c) w
  have hπ := pi_gt_three
  have hπ4 := pi_lt_four
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ b1
  have hK : KF C₀ = 10 ^ 8 * B ^ 2 * (1 + alp) := rfl
  have hK1 : 1 ≤ KF C₀ := by
    have : 1 * 1 ≤ B ^ 2 * (1 + alp) := mul_le_mul hB2 (by linarith) zero_le_one (by positivity)
    rw [hK]; linarith
  have hf := h.not_free hF
  obtain ⟨t1, t2⟩ := h.th hF
  have hnn : 0 ≤ KF C₀ * (Ph1 c w + Ph2 c w) := mul_nonneg (by linarith) (by linarith)
  have hnn' : 0 ≤ KF C₀ * (e2 D w + Ph1 c w + Ph2 c w) := mul_nonneg (by linarith) (by linarith)
  rcases cases_point D c w with ⟨p, hp, hwp⟩ | ⟨t, ht, hwt⟩ | ⟨p, hp, hu, hwp⟩ | ho
  · obtain ⟨a1, a2, a3⟩ := case_kept hF hQ hp hG hwp
    refine ⟨?_, by rw [a3]; simpa using hnn⟩
    rw [Th, a1, a2, zero_mul, mul_zero, zero_add, zero_add]
    have : e2 D w / π ≤ e2 D w := div_le_self he (by linarith)
    nlinarith
  · obtain ⟨a1, a2, a3⟩ := case_used hF hQ ht hG hwt
    refine ⟨?_, by rw [a2]; simpa using hnn⟩
    have : ms c Q w = 0 := by rw [ms, a3, t1, t2]; simp
    rw [Th, a1, this]
    simpa using hnn'
  · exact absurd rfl (hu _ ((h.zone hF (mem_P0.1 hp).1 (hwp.trans (by norm_num))).2 hp))
  · obtain ⟨z1, z2, z3⟩ := case_off hF hQ hf ho
    obtain ⟨k1, k2⟩ := AA_bound hF hG (h.inner hF) ho
    have hmm := h.mm_le hF
    have hNN := h.NN_le hF
    have hP2 := h.Ph2_le hF hG
    have hχ := chi_mem (c := c) w
    set x := √(Ph1 c w)
    set y := Ph2 c w with hy
    set e := ‖D.E w - gp D w‖ with hedef
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : Ph1 c w = x ^ 2 := (Real.sq_sqrt h1).symm
    have he0 : 0 ≤ e := norm_nonneg _
    have hE2 : e2 D w = e ^ 2 := rfl
    have hfar : ∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖ := fun p hp => by have := ho p hp; linarith
    -- the field of the piece
    have hE : ‖D.E w‖ ≤ x + B := by
      obtain ⟨t, ht, hwt⟩ := h.near hF
      have c1 := (Ph1_le ht hwt ho).1
      have c2 := Et_bound hF ht hwt ho
      rw [show D.E w = (D.E w - Et c t w) + Et c t w by ring]
      exact (norm_add_le _ _).trans (by linarith)
    -- `E − F`
    have hEF : ‖D.E w - FF c w‖ ≤ 94 * x + y * B := by
      have e1 : D.E w - FF c w = ∑ t ∈ ZZ c, (hx c t).indicator (fun w => D.E w - Et c t w) w + (1 - NN c w) • D.E w := by
        have : ∑ t ∈ ZZ c, (hx c t).indicator (fun w => D.E w - Et c t w) w = NN c w • D.E w - FF c w := by
          rw [NN, FF, Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          by_cases hw : w ∈ hx c t
          · rw [indicator_of_mem hw, indicator_of_mem hw, one_smul, Fx_eq hF ht hw fun h' => ?_]
            have h2 := ho t.2 (mem_ZZ.1 ht).1
            have h3 := ZZ_ct hF t
            have h4 := hF.hη
            rw [h', norm_sub_rev] at h2; linarith
          · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_smul, Fx, hexE,
              indicator_of_notMem (show w ∉ hexCell (an c t) (ct c t) from hw), sub_zero]
        rw [this]; module
      have e2 : ‖∑ t ∈ ZZ c, (hx c t).indicator (fun w => D.E w - Et c t w) w‖ ≤ 46 * x := by
        refine (norm_sum_le _ _).trans ?_
        have := sum_hx_le hF w (g := fun t => ‖D.E w - Et c t w‖) hx0 fun t ht hw =>
          (Ph1_le ht ((hx_norm hF hw).trans (by norm_num)) ho).1
        refine le_trans (Finset.sum_le_sum fun t _ => ?_) this
        by_cases hw : w ∈ hx c t <;> simp [hw]
      have e3 : ‖(1 - NN c w) • D.E w‖ ≤ y * (x + B) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hNN hE (norm_nonneg _) h2
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have : y * x ≤ 48 * x := mul_le_mul_of_nonneg_right hP2 hx0
      linarith
    -- the trial function
    have hAI : ‖gp D w - gradient (AI c) w‖ ≤ e + 18 * x := by
      by_cases hc : ∀ p ∈ P0 c, 0.18 < ‖w - p‖
      · rw [(AI_off hG hc).2, gZh_far hG hfar, sub_self, norm_zero]; positivity
      · push Not at hc
        obtain ⟨p, hp, hwp⟩ := hc
        have ht := (h.zone hF (mem_P0.1 hp).1 (hwp.trans (by norm_num))).2 hp
        have hZ := US_sub ht
        have d1 := abs_le.1 (dist_ct hF (s, p) w)
        have d2 := ho p (mem_P0.1 hp).1
        simp only at d1
        have g1 : gradient (Bt c (s, p)) w = Et c (s, p) w := by
          rw [hG.gB _ hZ (by linarith), epol_of_le (by linarith), sub_zero]
        have g2 : Bt c (s, p) w = Zt c (s, p) w := by
          rw [Bt_eq hF hZ (hG.ne_ct _ hZ) (by linarith), pol_of_le (by linarith), add_zero]
        obtain ⟨q1, q2⟩ := Ph1_le hZ (w := w) (by simp only; linarith) ho
        have hψ := psi_mem p w
        rw [(AI_used hF hG ht (by simp only; linarith)).2, gZh_far hG hfar, Zh_far hfar, g1, g2]
        have e1 : gp D w - ((1 - psi p w) • gp D w + psi p w • Et c (s, p) w + (Zt c (s, p) w - zp D w) • gradient (psi p) w) =
            psi p w • ((D.E w - Et c (s, p) w) - (D.E w - gp D w)) + (zp D w - Zt c (s, p) w) • gradient (psi p) w := by
          module
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ.1]
        have r1 : psi p w * ‖(D.E w - Et c (s, p) w) - (D.E w - gp D w)‖ ≤ 1 * (x + e) :=
          mul_le_mul hψ.2 ((norm_sub_le _ _).trans (add_le_add q1 le_rfl)) (norm_nonneg _) zero_le_one
        have r2 : |zp D w - Zt c (s, p) w| * ‖gradient (psi p) w‖ ≤ x * 17 :=
          mul_le_mul q2 (norm_grad_psi p w) (norm_nonneg _) hx0
        linarith
    have hg : gradient (AA c) w = gradient (AI c) w := by rw [grad_AA hG, t1, t2, smul_zero, add_zero, one_smul]
    have hE1 : E1 c Q w = D.E w - (1 - chi c w) • (D.E w - FF c w) := by rw [E1_not_free hQ hf]; module
    have hχ2 : ‖(1 - chi c w) • (D.E w - FF c w)‖ ≤ 94 * x + y * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hχ.2])]
      calc _ ≤ 1 * (94 * x + y * B) := mul_le_mul (by linarith [hχ.1]) hEF (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hmsr : ‖E1 c Q w - gT c Q w‖ ≤ 2 * e + 112 * x + y * B := by
      rw [z2, hg, hE1, show D.E w - (1 - chi c w) • (D.E w - FF c w) - gradient (AI c) w =
        (D.E w - gp D w) - (1 - chi c w) • (D.E w - FF c w) + (gp D w - gradient (AI c) w) by ring]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      linarith
    have hgT : ‖gradient (AA c) w‖ ≤ 2 * e + 207 * x + 97 * B := by
      rw [← z2, show gT c Q w = E1 c Q w - (E1 c Q w - gT c Q w) by ring]
      refine (norm_sub_le _ _).trans ((add_le_add ?_ hmsr).trans (b := (x + B + (94 * x + y * B)) + _) ?_)
      · rw [hE1]; exact (norm_sub_le _ _).trans (add_le_add hE hχ2)
      · have : y * B ≤ 48 * B := mul_le_mul_of_nonneg_right hP2 (by linarith)
        linarith
    -- squares
    have hyB : (y * B) ^ 2 ≤ 48 * (B ^ 2 * y) := by
      have : y * y ≤ 48 * y := mul_le_mul_of_nonneg_right hP2 h2
      calc (y * B) ^ 2 = B ^ 2 * (y * y) := by ring
        _ ≤ B ^ 2 * (48 * y) := by gcongr
        _ = _ := by ring
    have hBy : y ≤ B ^ 2 * y := le_mul_of_one_le_left h2 hB2
    have hBB : B ≤ B ^ 2 := by nlinarith only [b1]
    set P := B ^ 2 * (e ^ 2 + x ^ 2 + y) with hP
    have p1 : B ^ 2 * y ≤ P := by rw [hP]; gcongr; nlinarith only [sq_nonneg e, sq_nonneg x]
    have p2 : e ^ 2 + x ^ 2 + y ≤ P := le_mul_of_one_le_left (by positivity) hB2
    have p3 : 0 ≤ alp * P := by positivity
    have hx2' := sq_nonneg x
    have he2' := sq_nonneg e
    have hKe : KF C₀ * (e ^ 2 + x ^ 2 + y) = 10 ^ 8 * P + 10 ^ 8 * (alp * P) := by rw [hK, hP]; ring
    constructor
    · rw [hE2, hx2, hKe]
      have r1 : mm c w * OM c Q w ≤ 2 * (B ^ 2 * y) + 48 * (3 * (4 * e ^ 2 + 207 ^ 2 * x ^ 2)) + 3 * 97 ^ 2 * (B ^ 2 * y) := by
        have s1 : |OM c Q w| ≤ 2 * B + 3 * (4 * e ^ 2 + 207 ^ 2 * x ^ 2 + 97 ^ 2 * B ^ 2) := by
          rw [z3]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; norm_num; exact k1
          · rw [abs_of_nonneg (by positivity)]
            refine (div_le_self (by positivity) (by linarith)).trans ((pow_le_pow_left₀ (norm_nonneg _) hgT 2).trans ?_)
            nlinarith only [sq_nonneg (2 * e - 207 * x), sq_nonneg (2 * e - 97 * B), sq_nonneg (207 * x - 97 * B)]
        have s2 : mm c w * OM c Q w ≤ y * (2 * B + 3 * (4 * e ^ 2 + 207 ^ 2 * x ^ 2 + 97 ^ 2 * B ^ 2)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul hmm s1 (abs_nonneg _) h2
        have s3 : y * (3 * (4 * e ^ 2 + 207 ^ 2 * x ^ 2)) ≤ 48 * (3 * (4 * e ^ 2 + 207 ^ 2 * x ^ 2)) :=
          mul_le_mul_of_nonneg_right hP2 (by positivity)
        have s4 : y * B ≤ B ^ 2 * y := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hBB h2
        linarith only [s2, s3, s4]
      have r2 : alp * mm c w ≤ alp * P := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hmm.trans ?_)) hα
        linarith only [hBy, p1]
      have r3 : ms c Q w / π ≤ 3 * (4 * e ^ 2 + 112 ^ 2 * x ^ 2 + 48 * (B ^ 2 * y)) := by
        refine (div_le_self (by unfold ms; positivity) (by linarith)).trans ((pow_le_pow_left₀ (norm_nonneg _) hmsr 2).trans ?_)
        nlinarith only [sq_nonneg (2 * e - 112 * x), sq_nonneg (2 * e - y * B), sq_nonneg (112 * x - y * B), hyB]
      rw [Th]
      linarith only [r1, r2, r3, p1, p2, p3, hx2', he2', h2, hBy]
    · have hf1 : |ff c Q w| ≤ 940 * x + 18 * (y * B) := by
        have s1 : |⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ| ≤ (94 * x + y * B) * 10 :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hEF (norm_grad_chi w) (norm_nonneg _) (by positivity))
        have s2 : |(1 - chi c w) * (1 - NN c w)| ≤ y := by
          rw [abs_mul, abs_of_nonneg (by linarith [hχ.2] : 0 ≤ 1 - chi c w)]
          calc _ ≤ 1 * y := mul_le_mul (by linarith [hχ.1]) hNN (abs_nonneg _) zero_le_one
            _ = y := one_mul _
        have s3 : y ≤ y * B := le_mul_of_one_le_right h2 b1
        have s4 : ff c Q w = 2 * π * ((1 - chi c w) * (1 - NN c w)) - ⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ := by
          rw [ff, rho_not_free hQ hf]; ring
        rw [s4]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        have s5 : 2 * π * |(1 - chi c w) * (1 - NN c w)| ≤ 8 * y := mul_le_mul (by linarith) s2 (abs_nonneg _) (by norm_num)
        linarith only [s1, s5, s3]
      have hf2 : ff c Q w ^ 2 ≤ (940 * x + 18 * (y * B)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
      have hf3 : (940 * x + 18 * (y * B)) ^ 2 ≤ 2 * (940 ^ 2 * x ^ 2 + 18 ^ 2 * (48 * (B ^ 2 * y))) := by
        nlinarith only [sq_nonneg (940 * x - 18 * (y * B)), hyB]
      have p4 : x ^ 2 + B ^ 2 * y ≤ B ^ 2 * (x ^ 2 + y) := by nlinarith only [hB2, hx2']
      rw [hx2, hK]
      have p5 : 0 ≤ alp * (B ^ 2 * (x ^ 2 + y)) := by positivity
      have p6 : 0 ≤ B ^ 2 * y := by positivity
      have e9 : 10 ^ 8 * B ^ 2 * (1 + alp) * (x ^ 2 + y) = 10 ^ 8 * (B ^ 2 * (x ^ 2 + y)) + 10 ^ 8 * (alp * (B ^ 2 * (x ^ 2 + y))) := by
        ring
      rw [e9]
      linarith only [hf2, hf3, p4, p5, p6, hx2']

end Paper3.SqrtLimit.X.GlueAux
