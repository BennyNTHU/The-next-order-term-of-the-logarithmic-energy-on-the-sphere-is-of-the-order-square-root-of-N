import SqrtLimit.X.CutsPigeon

/-!
# Node X4: choice of the cuts

`nodeCuts : NodeCuts`. Order of the constants: X2 with `κ/4` gives `ε₂, R₁, C`; X3 with the radius `2R` and `min η m`
gives `ε₃, δ₀`; then the half-width `W = 6R + 10 + R₁` of the columns, then `a`, then `ε₄` (so that *every* disk on the
chosen columns is excellent), then `L₀`, `N₀`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_pos rhoOf)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)

namespace CutsAux

/-- From an excess in units of the sphere to one in units of the piece. -/
theorem le_of_scaled {ρ t l L c μ : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) (hl : l = t * (L + 1)) (hμ : 0 ≤ μ)
    (h : ρ * μ ≤ c * l) : μ ≤ c * (L + 1) := by
  have h1 : t * μ ≤ ρ * μ := by gcongr
  rw [hl] at h
  exact le_of_mul_le_mul_left (h1.trans (h.trans_eq (by ring))) ht

/-- **The column on one side**, in terms of the hypotheses of `CutsStatement` on this side; `s = 1` right, `s = -1` left.
In the proof `[x₀,x₁]` is the range of the orientation defect in units of the piece, `[p₀,p₁]` its part in the piece. -/
theorem side_column {N : ℕ} {C₀ δ a l L ε W β s : ℝ} (hN : 3 ≤ N) {X : Configuration N} (hX : IsMinimizer X)
    (F : Frame) (D : Piece C₀ δ (3 / 2 * a * L) L) (hD : Fits X F D) (hL : L = l / tN N - 1)
    (hl1 : l ≤ 1 / 2) (hl3 : 4 * l ^ 3 ≤ tN N) (ha : 0 < a) (ha1 : a ≤ 1 / 128) (hε : 0 < ε) (hW : 1 ≤ W)
    (hWL : 12 * W ≤ a * L) (hs : s = 1 ∨ s = -1)
    (hexc : rhoN N * (Excess.excessMeasure X).real (boxS F (a * l / 4) (2 * a * l) l) ≤ ε * l)
    (hdir : ∀ x₀ x₁, (s = 1 ∧ x₀ = a * l / 4 ∧ x₁ = 2 * a * l) ∨ (s = -1 ∧ x₀ = -(2 * a * l) ∧ x₁ = -(a * l / 4)) →
      ∫ z in rectC x₀ x₁ l, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * β : ℝ) * Complex.I)‖ ≤ ε * l ^ 2) :
    ∃ x, a * L / 2 ≤ x ∧ x ≤ a * L ∧ D.e.real (col (s * x) W L) ≤ 48 * W * ε / a ∧
      ∫ w in col (s * x) W L, dirDefect X F β w ≤ 96 * W * ε / a * L := by
  haveI := D.finite_e
  have hN0 : 0 < N := by omega
  have ht := tN_pos (by omega : 2 ≤ N)
  haveI := Excess.excessMeasure_isFinite hN0 (KeptMargin.separated_of_minimizer hN hX)
  have hltL : l = tN N * (L + 1) := by rw [hL]; field_simp; ring
  have haL : 12 ≤ a * L := by linarith
  have hL1 : 12 ≤ L := by
    have : a * L ≤ 1 * L ∨ L < 0 := by
      rcases le_or_gt 0 L with h | h
      · exact Or.inl (by gcongr; linarith)
      · exact Or.inr h
    rcases this with h | h
    · linarith
    · have : a * L < 0 := mul_neg_of_pos_of_neg ha h
      linarith
  have hl0 : 0 < l := by rw [hltL]; exact mul_pos ht (by linarith)
  have htρ : tN N ≤ rhoN N := by
    rw [rhoN_eq_tN]; exact le_mul_of_one_le_left ht.le rhoOf_one_bounds.1
  -- the part of the piece and the rectangle on the side `s`
  obtain ⟨x₀, x₁, hside, p₀, p₁, hpq, hq, hcols⟩ : ∃ x₀ x₁ : ℝ,
      ((s = 1 ∧ tN N * x₀ = a * l / 4 ∧ tN N * x₁ = 2 * a * l) ∨
        (s = -1 ∧ tN N * x₀ = -(2 * a * l) ∧ tN N * x₁ = -(a * l / 4))) ∧
      ∃ p₀ p₁ : ℝ, (x₀ ≤ p₀ ∧ p₁ ≤ x₁ ∧ -(3 / 2 * a * L) ≤ p₀ ∧ p₁ ≤ 3 / 2 * a * L) ∧
        (∀ w ∈ recC p₀ p₁ 0 L, a * (L + 1) / 4 ≤ |w.re|) ∧
        ∀ x, a * L / 2 ≤ x → x ≤ a * L → col (s * x) W L ⊆ recC p₀ p₁ 0 L := by
    have h1 : a ≤ a * L / 12 := by nlinarith
    rcases hs with rfl | rfl
    · refine ⟨a * (L + 1) / 4, 2 * a * (L + 1), Or.inl ⟨rfl, by rw [hltL]; ring, by rw [hltL]; ring⟩,
        a * (L + 1) / 4, 3 / 2 * a * L, ⟨le_rfl, by nlinarith, by nlinarith, le_rfl⟩, ?_, ?_⟩
      · exact fun w hw => hw.1.trans (le_abs_self _)
      · rintro x h2 h3 w ⟨h4, h5, h6, h7⟩
        exact ⟨by linarith, by linarith, h6, h7⟩
    · refine ⟨-(2 * a * (L + 1)), -(a * (L + 1) / 4), Or.inr ⟨rfl, by rw [hltL]; ring, by rw [hltL]; ring⟩,
        -(3 / 2 * a * L), -(a * (L + 1) / 4), ⟨by nlinarith, le_rfl, le_rfl, by nlinarith⟩, ?_, ?_⟩
      · exact fun w hw => (by linarith [hw.2.1] : _ ≤ -w.re).trans (neg_le_abs _)
      · rintro x h2 h3 w ⟨h4, h5, h6, h7⟩
        exact ⟨by linarith, by linarith, h6, h7⟩
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hpq
  have hsub1 : recC p₀ p₁ 0 L ⊆ recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L :=
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2.1], hw.2.2.1, hw.2.2.2⟩
  have hsub2 : recC p₀ p₁ 0 L ⊆ recC x₀ x₁ 0 (L + 1) :=
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2.1], hw.2.2.1, by linarith [hw.2.2.2]⟩
  have hint := integrableOn_dirDefect X F β (isBounded_recC x₀ x₁ 0 (L + 1)).measure_lt_top.ne
  have hμ : D.e.real (recC p₀ p₁ 0 L) ≤ ε * (L + 1) := by
    rw [hD.excess_eq _ hsub1 (measurableSet_recC _ _ _ _)]
    exact (measureReal_mono (side_sub_box F ht hL hl0 hl1 hl3 ha (by linarith) hsub1 hq)).trans
      (le_of_scaled ht htρ hltL measureReal_nonneg hexc)
  have hG : ∫ w in recC p₀ p₁ 0 L, dirDefect X F β w ≤ ε * (L + 1) ^ 2 := by
    refine (setIntegral_mono_set hint (Eventually.of_forall (dirDefect_nonneg X F β)) hsub2.eventuallyLE).trans ?_
    have h1 := integral_dirDefect X F β ht x₀ x₁ (L + 1)
    rw [← hltL] at h1
    have h2 := hdir _ _ hside
    rw [← h1] at h2
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) (by positivity : 0 < tN N ^ 2)
    rw [hltL]; ring
  obtain ⟨x, h1, h2, h3, h4⟩ := exists_column D.e (dirDefect_nonneg X F β) (hint.mono_set hsub2) hs (by linarith) hWL
    (by positivity) (by positivity) hμ hG hcols
  have haL0 : 0 < a * L := by linarith
  refine ⟨x, h1, h2, h3.trans ?_, h4.trans ?_⟩
  · rw [div_le_div_iff₀ haL0 ha]
    have : L + 1 ≤ 2 * L := by linarith
    calc 24 * W * (ε * (L + 1)) * a ≤ 24 * W * (ε * (2 * L)) * a := by gcongr
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ haL0 ha]
    have : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    calc 24 * W * (ε * (L + 1) ^ 2) * a ≤ 24 * W * (ε * (4 * L ^ 2)) * a := by gcongr
      _ = _ := by ring

end CutsAux

open CutsAux

/-- **X4 (choice of the cuts).** -/
theorem nodeCuts : NodeCuts := by
  intro hX2 hX3 C₀ κ T m Y R η a₀ hC₀ hκ hκ1 hT hm hm1 hY hYR hR16 hη ha₀
  obtain ⟨ε₂, R₁, C, N₂, hε₂, hR₁, hC, hX2⟩ := hX2 C₀ hC₀ (κ / 4) (by positivity)
  obtain ⟨ε₃, δ₀, N₃, hε₃, hδ₀, hX3⟩ := hX3 C₀ hC₀ (2 * R) (min η m) (by linarith) (by positivity)
  obtain ⟨N₄, hN₄, hflat⟩ := flat_box
  have hR0 : 0 < R := by linarith
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hR₁0 : 0 < R₁ := by linarith
  -- the constants
  set W : ℝ := 6 * R + 10 + R₁ with hW
  have hW0 : 0 < W := by positivity
  set a : ℝ := min a₀ (min (κ / 128) (κ ^ 2 / (1280 * (C + 1) * Y))) with hadef
  have ha : 0 < a := by positivity
  have ha1 : a ≤ κ / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have ha2 : a * (1280 * (C + 1) * Y) ≤ κ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := min (min ε₂ ε₃) (min (η / 2) (κ * m ^ 2 / 8)) with hεdef
  have hε : 0 < ε := by positivity
  have hεa : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ κ * m ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set ε₄ : ℝ := ε * a / (48 * W) with hε₄def
  have hε₄ : 0 < ε₄ := by positivity
  have hε₄e : 48 * W * ε₄ / a = ε := by rw [hε₄def]; field_simp
  set L₀ : ℝ := 12 + 12 * W / a + 32 * R₁ / κ + 40 * R / κ + 640 * (C + 1) * Y * (2 * T + 1) / κ ^ 2 + 4 * C / κ +
    4 * R / (κ * m) with hL₀
  refine ⟨a, ε₄, min δ₀ 1, L₀, max N₂ (max N₃ N₄), ha, min_le_left _ _, hε₄, by positivity, ?_⟩
  intro N hN X hX F l L δ βl βr hL hLL₀ hl2 hT1 hT2 hdr hdl hδ D hD
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans hN
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN33 : 3 ≤ N := hN₄.trans hN4
  have ht := tN_pos (by omega : 2 ≤ N)
  haveI := D.finite_e
  haveI := Excess.excessMeasure_isFinite (by omega : 0 < N) (KeptMargin.separated_of_minimizer hN33 hX)
  have htρ : tN N ≤ rhoN N := by
    rw [rhoN_eq_tN]; exact le_mul_of_one_le_left ht.le rhoOf_one_bounds.1
  have hltL : l = tN N * (L + 1) := by rw [hL]; field_simp; ring
  -- the size of `L`
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ : 12 ≤ L ∧ 12 * W / a ≤ L ∧ 32 * R₁ / κ ≤ L ∧ 40 * R / κ ≤ L ∧
      640 * (C + 1) * Y * (2 * T + 1) / κ ^ 2 ≤ L ∧ 4 * C / κ ≤ L ∧ 4 * R / (κ * m) ≤ L := by
    have p1 : 0 ≤ 12 * W / a := by positivity
    have p2 : 0 ≤ 32 * R₁ / κ := by positivity
    have p3 : 0 ≤ 40 * R / κ := by positivity
    have p4 : 0 ≤ 640 * (C + 1) * Y * (2 * T + 1) / κ ^ 2 := by positivity
    have p5 : 0 ≤ 4 * C / κ := by positivity
    have p6 : 0 ≤ 4 * R / (κ * m) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hLL₀, hL₀, p1, p2, p3, p4, p5, p6]
  rw [div_le_iff₀ (by positivity)] at g1 g2 g3 g4 g5 g6
  have hL0 : 0 < L := by linarith only [g0]
  have hl0 : 0 < l := by rw [hltL]; positivity
  obtain ⟨hl1, hl3⟩ := hflat N hN4 l hl0.le hl2
  have hWaL : 12 * W ≤ a * L := by linarith only [g1]
  have ha128 : a ≤ 1 / 128 := by linarith only [ha1, hκ1]
  have haL : a * L ≤ κ * L / 128 := by
    calc a * L ≤ κ / 128 * L := by gcongr
      _ = _ := by ring
  have hκL : κ * L ≤ L := by nlinarith only [hκ1, hL0]
  have htL : tN N * L ≤ l := by rw [hltL]; exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have hadm : Admissible N (3 / 2 * a * L) L :=
    ⟨by positivity, by linarith only [haL, hκL, hL0], by linarith only [g0], htL.trans hl2⟩
  -- the total excess of the piece
  have htot : D.e.real (recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L) ≤ 2 * T * L := by
    rw [hD.excess_eq _ subset_rfl (measurableSet_recC _ _ _ _)]
    refine (measureReal_mono (rect_sub_box F ht hL hl0 hl1 hl3 ha (by linarith only [ha128]))).trans ?_
    refine (le_of_scaled ht htρ hltL measureReal_nonneg hT1).trans ?_
    nlinarith only [hT0, g0]
  -- the two columns
  obtain ⟨xr, r1, r2, r3, r4⟩ := side_column (β := βr) (s := 1) hN33 hX F D hD hL hl1 hl3 ha ha128 hε₄
    (by linarith only [hW, hR0, hR₁]) hWaL (Or.inl rfl) hT2
    (by rintro _ _ (⟨-, rfl, rfl⟩ | ⟨h, -⟩)
        · exact hdr
        · norm_num at h)
  obtain ⟨xl', l1, l2, l3, l4⟩ := side_column (β := βl) (s := -1) hN33 hX F D hD hL hl1 hl3 ha ha128 hε₄
    (by linarith only [hW, hR0, hR₁]) hWaL (Or.inr rfl) hT2
    (by rintro _ _ (⟨h, -⟩ | ⟨-, rfl, rfl⟩)
        · norm_num at h
        · exact hdl)
  rw [one_mul, hε₄e] at r3
  rw [neg_one_mul, hε₄e] at l3
  have e96 : 96 * W * ε₄ / a = 2 * ε := by rw [← hε₄e]; ring
  rw [one_mul, e96] at r4
  rw [neg_one_mul, e96] at l4
  set xl : ℝ := -xl' with hxl
  -- the number of windows
  set win : ℕ := ⌈(1 - κ) * L / R⌉₊ with hwin
  have hwin0 : 0 < (1 - κ) * L / R := by have := sub_pos.2 hκ1; positivity
  have w1 : (1 - κ) * L ≤ win * R := by rw [← div_le_iff₀ hR0]; exact Nat.le_ceil _
  have w2 : win * R ≤ (1 - κ) * L + R := by
    have h1 := (Nat.ceil_lt_add_one hwin0.le).le
    rw [← hwin] at h1
    calc win * R ≤ ((1 - κ) * L / R + 1) * R := by gcongr
      _ = _ := by field_simp
  have w3 : R ≤ win * R := le_mul_of_one_le_left hR0.le (by exact_mod_cast Nat.ceil_pos.2 hwin0)
  -- the function of X2 and the two rows
  have hball (x y : ℝ) (h1 : R₁ ≤ y) (h2 : y ≤ L - R₁) : ball (⟨x, y⟩ : ℂ) R₁ ⊆ col x W L := fun w hw => by
    obtain ⟨h3, h4⟩ := abs_of_mem_ball hw
    rw [abs_lt] at h3 h4
    dsimp only at h3 h4
    exact ⟨by linarith only [h3.1, hW, hR0], by linarith only [h3.2, hW, hR0], by linarith only [h4.1, h1],
      by linarith only [h4.2, h2]⟩
  obtain ⟨r, hr0, hr1, hr2⟩ := hX2 N hN2 X hX F δ _ L hadm (hδ.trans (min_le_right _ _)) D hD xl xr
    (by linarith only [hxl, l2, hWaL, hW, hR0, hR₁0]) (by linarith only [hxl, l1, r1, hWaL, hW0])
    (by linarith only [r2, hWaL, hW, hR0, hR₁0])
    (fun y h1 h2 => ⟨(measureReal_mono (hball xl y h1 h2)).trans (l3.trans hεa),
      (measureReal_mono (hball xr y h1 h2)).trans (r3.trans hεa)⟩)
  have hwid : xr - xl ≤ 2 * (a * L) := by linarith only [hxl, l2, r2]
  have hwid' : 12 * W ≤ xr - xl := by linarith only [hxl, l1, r1, hWaL]
  have hb : 4 * (xr - xl) + 2 * R₁ ≤ κ * L / 8 := by linarith only [hwid, haL, g2]
  set Q : ℝ := (C + 1) * (2 * (a * L) * L + 2 * T * L + 1) with hQ
  have hQ0 : 0 < Q := by positivity
  obtain ⟨y₀, y1, y2, y3, y4⟩ := exists_row D.e hr0 (A := 3 / 2 * a * L) (H := win * R - 2 * Y) (E := 2 * T * L)
    (b := 4 * (xr - xl) + 2 * R₁) (Q := Q)
    (by linarith only [g3, hYR, hR0]) hY (by positivity) hQ0 htot
    (fun I h1 h2 => (hr1 I h1 fun y hy => ⟨(h2 y hy).1, by linarith only [(h2 y hy).2]⟩).trans (by
      rw [hQ]
      have p1 : (xr - xl) * L ≤ 2 * (a * L) * L := by gcongr
      have p2 : 0 ≤ (xr - xl) * L := mul_nonneg (by linarith only [hwid', hW0]) hL0.le
      have p3 : 0 ≤ D.e.real (recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L) := measureReal_nonneg
      apply mul_le_mul (by linarith only) (by linarith only [p1, htot]) (by linarith only [p2, p3])
        (by linarith only [hC])))
    hb (by linarith only [w3, hYR, hY0]) (by linarith only [hwid', hW, hR0, hR₁0, hYR])
    (by linarith only [w2, hb, g3, hY0, hκ, hL0, hR0])
  -- the windows
  have hy8 : 8 * R ≤ y₀ := by nlinarith only [y1, hb, hwid', hW, hR0, hR₁0]
  have hy9 : y₀ + win * R ≤ L - 8 * R := by linarith only [y2, w2, g3, hR0]
  have hX3' := hX3 N hN3 X hX F δ _ L hadm (hδ.trans (min_le_left _ _)) D hD
  have hW' : 6 * R + 10 ≤ W := by linarith only [hW, hR₁0]
  obtain ⟨αl, ol, bl, cl1, cl2, cl3⟩ := exists_windows (β := βl) (win := win) D X F ht hl3 htL hadm.2.1 hR16 hY0.le hYR
    hm (min_le_right _ _) hW'
    (by rw [hxl, abs_neg, abs_of_nonneg (by linarith only [l1, hWaL, hW0])]
        linarith only [l2, hWaL, hW, hR16, hR₁0]) hy8 hy9 hX3' (l3.trans hεb)
  obtain ⟨αr, or, br, cr1, cr2, cr3⟩ := exists_windows (β := βr) (win := win) D X F ht hl3 htL hadm.2.1 hR16 hY0.le hYR
    hm (min_le_right _ _) hW'
    (by rw [abs_of_nonneg (by linarith only [r1, hWaL, hW0])]
        linarith only [r2, hWaL, hW, hR16, hR₁0]) hy8 hy9 hX3' (r3.trans hεb)
  -- few bad windows
  have hfew {n : ℕ} {I : ℝ} (h1 : n * (m * R ^ 2) ≤ I) (h2 : I ≤ 2 * ε * L) : (n : ℝ) * R ≤ κ * m * L / 4 := by
    have h3 : n * (m * R ^ 2) ≤ κ * m ^ 2 / 4 * L := by
      refine (h1.trans h2).trans ?_
      gcongr; linarith only [hεd]
    have h4 : (n : ℝ) * R * m ≤ n * (m * R ^ 2) := by
      have : (n : ℝ) * R * m * 1 ≤ n * R * m * R := by gcongr; linarith only [hR16]
      linarith only [this]
    refine le_of_mul_le_mul_right ?_ hm
    calc (n : ℝ) * R * m ≤ κ * m ^ 2 / 4 * L := h4.trans h3
      _ = _ := by ring
  have hsubcol (x : ℝ) : recC (x - R) (x + R) 0 L ⊆ col x W L := fun w hw =>
    ⟨by linarith only [hw.1, hW, hR0, hR₁0], by linarith only [hw.2.1, hW, hR0, hR₁0], hw.2.2.1, hw.2.2.2⟩
  have hκL0 : 0 < κ * L := by positivity
  refine ⟨{
    win := win
    xl := xl
    xr := xr
    y₀ := y₀
    αl := αl
    αr := αr
    ol := ol
    or := or
    bad := bl ∪ br
    win_pos := Nat.ceil_pos.2 hwin0
    long := w1
    left_room := by linarith only [hxl, l2, hWaL, hW, hR0, hR₁0]
    right_room := by linarith only [r2, hWaL, hW, hR0, hR₁0]
    wide := by linarith only [hwid', hW, hR0, hR₁0]
    low_room := hy8
    high_room := hy9
    closeL := fun i => close_mono (cl1 i) (min_le_left _ _)
    closeR := fun i => close_mono (cr1 i) (min_le_left _ _)
    aligned := fun i hi => ?_
    bad_small := ?_
    row := ?_
    col := ?_
    charge := ?_ }⟩
  · rw [Finset.mem_union, not_or] at hi
    exact ⟨cl2 i hi.1, cr2 i hi.2⟩
  · have h1 : ((bl ∪ br).card : ℝ) ≤ bl.card + br.card := by exact_mod_cast Finset.card_union_le _ _
    have h2 := hfew cl3 l4
    have h3 := hfew cr3 r4
    have h4 : ((bl ∪ br).card + 2) * R ≤ (bl.card + br.card + 2) * R := by gcongr
    linarith only [h2, h3, h4, g6]
  · have e1 : y₀ + (win * R - 2 * Y) - 2 * Y = y₀ + win * R - 4 * Y := by ring
    have e2 : y₀ + (win * R - 2 * Y) + 2 * Y = y₀ + win * R := by ring
    rw [e1, e2] at y3
    refine y3.trans ?_
    rw [div_le_div_iff₀ hκL0 hκ]
    have : 0 ≤ T * Y * κ * L := by positivity
    linarith only [this]
  · have h1 := (measureReal_mono (μ := D.e) (hsubcol xl)).trans (l3.trans hεc)
    have h2 := (measureReal_mono (μ := D.e) (hsubcol xr)).trans (r3.trans hεc)
    linarith only [h1, h2]
  · have h1 := hr2 y₀ (y₀ + win * R - 2 * Y) (hb.trans y1) (by linarith only [w3, hYR, hY0])
      (by linarith only [y2, w2, hb, g3, hY0, hκL0, hR0])
    refine h1.trans ?_
    rw [← add_sub_assoc] at y4
    have h2 : 160 * Y * Q / (κ * L) ≤ κ / 2 * L := by
      rw [div_le_iff₀ hκL0]
      -- `Q ≤ (C+1)(2aL + 2T + 1)L`
      have q1 : Q ≤ (C + 1) * (2 * (a * L) * L + (2 * T + 1) * L) := by
        rw [hQ]; exact mul_le_mul_of_nonneg_left (by linarith only [g0]) (by linarith only [hC])
      have q2 : 160 * Y * Q ≤ 160 * Y * ((C + 1) * (2 * (a * L) * L + (2 * T + 1) * L)) := by gcongr
      have q3 : a * (1280 * (C + 1) * Y) * L ^ 2 ≤ κ ^ 2 * L ^ 2 := by gcongr
      have q4 : 640 * (C + 1) * Y * (2 * T + 1) * L ≤ L * κ ^ 2 * L := by gcongr
      nlinarith only [q2, q3, q4]
    linarith only [y4, h2, g5]

end Paper3.SqrtLimit.X
