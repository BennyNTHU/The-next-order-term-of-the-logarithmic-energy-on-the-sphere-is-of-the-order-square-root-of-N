import SqrtLimit.X.Glue.Choose

/-!
# Node X7, part 19: the choice

`exists_choice`: new points `Q` and free sides `tT`, `tB` such that every rectangle is neutral.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## The places -/

def ptT (c : Cut D κ T m Y R η βl βr) (s : Bool) (j a : ℕ) : ℂ := ⟨xs c s + sg s * 5.93, bb c + (((j : ℝ) + 1) * R - 3.8 + a / 5)⟩

def CT (c : Cut D κ T m Y R η βl βr) (s : Bool) (j : ℕ) : Finset ℂ := by
  classical exact (Finset.range 39).image (ptT c s j)

theorem ptT_uv (s : Bool) (j a : ℕ) : uu c s (ptT c s j a) = 5.93 ∧ vv c false (ptT c s j a) = ((j : ℝ) + 1) * R - 3.8 + a / 5 := by
  constructor
  · simp only [uu, ptT]
    rw [add_sub_cancel_left, ← mul_assoc, sg_sq, one_mul]
  · simp [vv, ptT]

theorem CT_facts (s : Bool) (j : ℕ) : (∀ q ∈ CT c s j, ∀ w ∈ closedBall q (1 / 20), w ∈ TT c s j 0 ∧ 5.86 < uu c s w) ∧
    (∀ q ∈ CT c s j, ∀ q' ∈ CT c s j, q ≠ q' → 1 / 10 ≤ ‖q - q'‖) ∧ (CT c s j).card = 39 := by
  classical
  have hv (a b : ℕ) (h : a ≠ b) : 1 / 5 ≤ ‖ptT c s j a - ptT c s j b‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have e : (ptT c s j a - ptT c s j b).im = ((a : ℝ) - b) / 5 := by simp [ptT]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
      exact_mod_cast this
    linarith
  refine ⟨fun q hq w hw => ?_, fun q hq q' hq' hne => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_closedBall, dist_eq_norm] at hw
    obtain ⟨h1, h2⟩ := ptT_uv (c := c) s j a
    have a1 := abs_le.1 (abs_uu_sub (c := c) s w (ptT c s j a))
    have a2 := abs_le.1 (abs_vv_sub (c := c) false w (ptT c s j a))
    rw [h1] at a1
    rw [h2] at a2
    have h3 : (a : ℝ) ≤ 38 := by have := Finset.mem_range.1 ha; exact_mod_cast (by omega : a ≤ 38)
    have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq'
    have := hv a b fun h => hne (by rw [h]); linarith
  · unfold CT
    rw [Finset.card_image_of_injective _ fun a b h => ?_, Finset.card_range]
    by_contra hab
    have := hv a b hab
    rw [h, sub_self, norm_zero] at this; norm_num at this

def ptB (c : Cut D κ T m Y R η βl βr) (e : Bool) (k : ℕ) (a : ℕ × ℕ) : ℂ :=
  ⟨c.xl - 6 + k * wc c + 0.1 + a.1 / 4, cond e (bb c + hh c - (5 + a.2 / 4)) (bb c + (5 + a.2 / 4))⟩

def nx (c : Cut D κ T m Y R η βl βr) : ℕ := ⌊4 * wc c - 0.8⌋₊
def ny (Y : ℝ) : ℕ := ⌊4 * Y - 32⌋₊

def CB (c : Cut D κ T m Y R η βl βr) (e : Bool) (k : ℕ) : Finset ℂ := by
  classical exact (Finset.range (nx c) ×ˢ Finset.range (ny Y)).image (ptB c e k)

theorem CB_facts (hF : Fine c) (e : Bool) (k : ℕ) :
    (∀ q ∈ CB c e k, ∀ w ∈ closedBall q (1 / 20), w ∈ Bb c e k 0 ∧ vv c e w < Y - 2) ∧
    (∀ q ∈ CB c e k, ∀ q' ∈ CB c e k, q ≠ q' → 1 / 10 ≤ ‖q - q'‖) ∧ 2 * (wc c * Y) + 1 ≤ (CB c e k).card := by
  classical
  obtain ⟨-, hw1, hw2, -⟩ := nc_facts hF
  have hR := R_pos hF
  have hY := hF.hY
  have hvv (a : ℕ × ℕ) : vv c e (ptB c e k a) = 5 + a.2 / 4 := by cases e <;> simp [vv, ptB]
  have hint (a b : ℕ) (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
    exact_mod_cast this
  have hv (a b : ℕ × ℕ) (h : a ≠ b) : 1 / 4 ≤ ‖ptB c e k a - ptB c e k b‖ := by
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => h (Prod.ext h1 h2)
      refine le_trans ?_ (abs_vv_sub (c := c) e _ _)
      rw [hvv, hvv, show 5 + (a.2 : ℝ) / 4 - (5 + b.2 / 4) = ((a.2 : ℝ) - b.2) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hint _ _ h2]
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have e1 : (ptB c e k a - ptB c e k b).re = ((a.1 : ℝ) - b.1) / 4 := by simp [ptB]; ring
      rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hint _ _ h1]
  have hnx := Nat.floor_le (show 0 ≤ 4 * wc c - 0.8 by linarith)
  have hny := Nat.floor_le (show 0 ≤ 4 * Y - 32 by linarith)
  have hnx' := Nat.lt_floor_add_one (4 * wc c - 0.8)
  have hny' := Nat.lt_floor_add_one (4 * Y - 32)
  refine ⟨fun q hq w hw => ?_, fun q hq q' hq' hne => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
    have h1 : (a.1 : ℝ) + 1 ≤ nx c := by exact_mod_cast Finset.mem_range.1 ha1
    have h2 : (a.2 : ℝ) + 1 ≤ ny Y := by exact_mod_cast Finset.mem_range.1 ha2
    rw [mem_closedBall, dist_eq_norm] at hw
    have a2 := abs_le.1 ((abs_vv_sub (c := c) e w (ptB c e k a)).trans hw)
    rw [hvv] at a2
    have a1 := abs_le.1 ((Complex.abs_re_le_norm (w - ptB c e k a)).trans hw)
    have e1 : (w - ptB c e k a).re = w.re - (c.xl - 6 + k * wc c + 0.1 + a.1 / 4) := by simp [ptB]
    rw [e1] at a1
    have h3 : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ a.2 := Nat.cast_nonneg _
    have h5 : (nx c : ℝ) ≤ 4 * wc c - 0.8 := hnx
    have h6 : (ny Y : ℝ) ≤ 4 * Y - 32 := hny
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq'
    have := hv a b fun h => hne (by rw [h]); linarith
  · unfold CB
    rw [Finset.card_image_of_injective _ fun a b h => ?_, Finset.card_product, Finset.card_range, Finset.card_range]
    · push_cast
      have h5 : 4 * wc c - 1.8 ≤ nx c := by unfold nx; linarith
      have h6 : 4 * Y - 33 ≤ ny Y := by unfold ny; linarith
      have h7 : (4 * wc c - 1.8) * (4 * Y - 33) ≤ (nx c : ℝ) * ny Y :=
        mul_le_mul h5 h6 (by linarith) (Nat.cast_nonneg _)
      refine le_trans ?_ h7
      nlinarith [mul_nonneg (by linarith : 0 ≤ wc c - 120) (by linarith : 0 ≤ Y - 20)]
    · by_contra hab
      have := hv a b hab
      rw [h, sub_self, norm_zero] at this; norm_num at this

/-! ## The choice -/

theorem TT_sub (s : Bool) (j : ℕ) {t t' : ℝ} (h : t ≤ t') : TT c s j t ⊆ TT c s j t' := fun _ hw =>
  ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩

theorem Bb_sub (e : Bool) (k : ℕ) {t t' : ℝ} (h : t ≤ t') : Bb c e k t ⊆ Bb c e k t' := fun _ hw =>
  ⟨hw.1, hw.2.1, by linarith [hw.2.2.1], hw.2.2.2⟩

theorem TT_disj (hF : Fine c) {s s' : Bool} {j j' : ℕ} (h : (s, j) ≠ (s', j')) (t t' : ℝ) :
    Disjoint (TT c s j t) (TT c s' j' t') := by
  refine disjoint_left.2 fun w h1 h2 => ?_
  by_cases hs : s = s'
  · subst hs
    exact h (by rw [gap_dist hF h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2])
  · have := uu_other hF hs w
    have := hF.hY
    linarith [h1.1, h2.1]

theorem Bb_disj (hF : Fine c) {e e' : Bool} {k k' : ℕ} (h : (e, k) ≠ (e', k')) (t t' : ℝ) :
    Disjoint (Bb c e k t) (Bb c e' k' t') := by
  obtain ⟨-, hw1, -, -⟩ := nc_facts hF
  have hR := R_pos hF
  refine disjoint_left.2 fun w h1 h2 => ?_
  by_cases hs : e = e'
  · subst hs
    have hk : k ≠ k' := fun hk => h (by rw [hk])
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      have : ((k : ℝ) + 1) * wc c ≤ k' * wc c := mul_le_mul_of_nonneg_right this (by linarith)
      linarith [h1.2.1, h2.1]
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have : ((k' : ℝ) + 1) * wc c ≤ k * wc c := mul_le_mul_of_nonneg_right this (by linarith)
      linarith [h2.2.1, h1.1]
  · have hv := vv_add (c := c) w
    have hhg := hh_ge hF
    have := hF.hR
    have a1 := h1.2.2.2
    have a2 := h2.2.2.2
    cases e <;> cases e' <;> first | exact absurd rfl hs | linarith

theorem TT_Bb_disj (hF : Fine c) (s : Bool) {j : ℕ} (hj : j < c.win - 1) (e : Bool) (k : ℕ) (t t' : ℝ) :
    Disjoint (TT c s j t) (Bb c e k t') :=
  disjoint_left.2 fun _ h1 h2 => by linarith [TT_mem hF hj h1 e, h2.2.2.2]

theorem exists_choice (hF : Fine c) (hδ : δ ≤ 1) (hs : 16 * R * (KF C₀ * (2 * bW R η δ)) ≤ 1 / 2)
    (hρ : ρw κ T Y δ ≤ R) (hYK : 6 + KB C₀ ≤ Y) : ∃ ch : Choice c, FreeQ c ch.Q ∧
      (∀ s, ∀ j < c.win - 1, (∫ w in TT c s j (ch.tT s j), ff c ch.Q w) + ∫ w in Mb c s j, ff c ch.Q w = 0) ∧
      (∀ e, ∀ k < nc c, ∫ w in Bb c e k (ch.tB e k), ff c ch.Q w = 0) ∧ (ch.Q.card : ℝ) ≤ 68 * c.win + 10 * (A * Y) := by
  classical
  have hπ := pi_pos
  obtain ⟨hn0, hw1, hw2, hw3⟩ := nc_facts hF
  have hR := R_pos hF
  have hY := hF.hY
  obtain ⟨hA1, hA2⟩ := A_ge hF
  -- the family of boxes
  let B : Finset ((Bool × ℕ) ⊕ (Bool × ℕ)) :=
    (Finset.univ ×ˢ Finset.range (c.win - 1)).disjSum (Finset.univ ×ˢ Finset.range (nc c))
  let X : ℝ → (Bool × ℕ) ⊕ (Bool × ℕ) → Set ℂ := fun t => Sum.elim (fun b => TT c b.1 b.2 t) fun b => Bb c b.1 b.2 t
  let v : (Bool × ℕ) ⊕ (Bool × ℕ) → ℝ := Sum.elim (fun b => vT c b.1 b.2) fun b => vB c b.1 b.2
  let Cd : (Bool × ℕ) ⊕ (Bool × ℕ) → Finset ℂ := Sum.elim (fun b => CT c b.1 b.2) fun b => CB c b.1 b.2
  have hBl : ∀ s j, Sum.inl (s, j) ∈ B ↔ j < c.win - 1 := fun s j => by simp [B]
  have hBr : ∀ e k, Sum.inr (e, k) ∈ B ↔ k < nc c := fun e k => by simp [B]
  obtain ⟨Q, q1, q2, q3, q4⟩ := fill B (X 0) (X 1)
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) -
      · exact TT_sub s j zero_le_one
      · exact Bb_sub e k zero_le_one)
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) h (⟨s', j'⟩ | ⟨e', k'⟩) h' hne
      · exact TT_disj hF (fun h => hne (by rw [h])) _ _
      · exact TT_Bb_disj hF s ((hBl _ _).1 h) e' k' _ _
      · exact (TT_Bb_disj hF s' ((hBl _ _).1 h') e k _ _).symm
      · exact Bb_disj hF (fun h => hne (by rw [h])) _ _)
    v Cd
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) - q hq w hw
      · exact ((CT_facts s j).1 q hq w hw).1
      · exact ((CB_facts hF e k).1 q hq w hw).1)
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) -
      · exact (CT_facts s j).2.1
      · exact (CB_facts hF e k).2.1)
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) h
      · exact (vT_bounds hF hδ s ((hBl _ _).1 h) hs).1
      · exact (vB_bounds hF hδ hρ hYK e ((hBr _ _).1 h)).1)
    (by
      rintro (⟨s, j⟩ | ⟨e, k⟩) h
      · have := (vT_bounds hF hδ s ((hBl _ _).1 h) hs).2
        have h2 : ((CT c s j).card : ℝ) = 39 := by exact_mod_cast (CT_facts s j).2.2
        change vT c s j + 1 ≤ ((CT c s j).card : ℝ)
        rw [h2]; linarith
      · have := (vB_bounds hF hδ hρ hYK e ((hBr _ _).1 h)).2
        have h2 := (CB_facts hF e k).2.2
        change vB c e k + 1 ≤ ((CB c e k).card : ℝ)
        linarith)
  have hceil : ∀ x : ℝ, 0 ≤ x → 0 ≤ (⌈x⌉₊ : ℝ) - x ∧ (⌈x⌉₊ : ℝ) - x < 1 := fun x hx =>
    ⟨by linarith [Nat.le_ceil x], by linarith [Nat.ceil_lt_add_one hx]⟩
  let tT : Bool → ℕ → ℝ := fun s j => if j < c.win - 1 then ((⌈vT c s j⌉₊ : ℝ) - vT c s j) / 7.8 else 0
  let tB : Bool → ℕ → ℝ := fun e k => if k < nc c then ((⌈vB c e k⌉₊ : ℝ) - vB c e k) / wc c else 0
  have htT : ∀ s j, 0 ≤ tT s j ∧ tT s j < 1 := fun s j => by
    simp only [tT]
    split_ifs with h
    · obtain ⟨a1, a2⟩ := hceil _ (vT_bounds hF hδ s h hs).1
      exact ⟨by positivity, by rw [div_lt_one (by norm_num)]; linarith⟩
    · exact ⟨le_rfl, one_pos⟩
  have htB : ∀ e k, 0 ≤ tB e k ∧ tB e k < 1 := fun e k => by
    simp only [tB]
    split_ifs with h
    · obtain ⟨a1, a2⟩ := hceil _ (vB_bounds hF hδ hρ hYK e h).1
      exact ⟨div_nonneg a1 (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
    · exact ⟨le_rfl, one_pos⟩
  have hfree : ∀ q ∈ Q, ∀ w ∈ closedBall q (1 / 20), Free c w := fun q hq w hw => by
    obtain ⟨b, hb, h⟩ := q1 q hq
    rcases b with ⟨s, j⟩ | ⟨e, k⟩
    · exact Or.inl ⟨s, ((CT_facts s j).1 q h w hw).2⟩
    · exact Or.inr ⟨e, ((CB_facts hF e k).1 q h w hw).2⟩
  have hFQ : FreeQ c Q := ⟨hfree, q2⟩
  refine ⟨⟨Q, tT, tB, htT, htB, hfree, q2, fun q hq => ?_⟩, hFQ, fun s j hj => ?_, fun e k hk => ?_, ?_⟩
  · obtain ⟨b, hb, h⟩ := q1 q hq
    rcases b with ⟨s, j⟩ | ⟨e, k⟩
    · refine Or.inl ⟨s, j, (hBl _ _).1 hb, fun w hw => ?_⟩
      have := ((CT_facts s j).1 q h w (ball_subset_closedBall hw)).1
      exact ⟨by linarith [this.1], this.2⟩
    · exact Or.inr ⟨e, k, (hBr _ _).1 hb, fun w hw => ((CB_facts hF e k).1 q h w (ball_subset_closedBall hw)).1⟩
  · -- a gap
    change (∫ w in TT c s j (tT s j), ff c Q w) + ∫ w in Mb c s j, ff c Q w = 0
    have hin (X : Set ℂ) (hX : volume X ≠ ⊤) := (ff_int hF ∅ hX).1
    have e1 : ∫ w in Mb c s j, ff c Q w = ∫ w in Mb c s j, ff c ∅ w := by
      refine setIntegral_congr_fun (Mb_meas s j) fun w hw => ?_
      have hnf := (Mb_InM hF hj hw).not_free hF
      rw [ff_new]
      have : nw Q w = 0 := Finset.sum_eq_zero fun q hq => indicator_of_notMem (by
        rw [mem_ball, dist_eq_norm, not_lt]; exact new_zero hFQ hnf q hq) _
      rw [this, sub_zero]
    have e2 : ∫ w in TT c s j (tT s j), nw Q w = 2 * π * ⌈vT c s j⌉₊ :=
      q4 (Sum.inl (s, j)) ((hBl _ _).2 hj) (TT c s j (tT s j)) (isOpen_sbox _ _ _ _ _).measurableSet
        (TT_sub s j (htT s j).1) (TT_sub s j (htT s j).2.le)
    have e3 : ∫ w in TT c s j (tT s j), ff c ∅ w = (∫ w in TT c s j 0, ff c ∅ w) + 2 * π * (tT s j * 7.8) := by
      have h1 : ∫ w in TT c s j (tT s j), ff c ∅ w = _ := split_sbox s (a := 2) (b := 6) (d := 6 + tT s j) (h₀ := g0 R j)
        (h₁ := g1 R j) (by norm_num) (by linarith [(htT s j).1]) fun a b => hin _ (sbox_fin _ _ _ _ _)
      have h2 : ∫ w in sbox c s 6 (6 + tT s j) (g0 R j) (g1 R j), ff c ∅ w = 2 * π * (tT s j * 7.8) := by
        rw [setIntegral_congr_fun (isOpen_sbox _ _ _ _ _).measurableSet fun w hw =>
          ff_free hF (Or.inl ⟨s, by linarith [hw.1]⟩), setIntegral_const, smul_eq_mul,
          volume_sbox s (by linarith [(htT s j).1]) (by unfold g0 g1; linarith)]
        unfold g0 g1; ring
      rw [h1, h2, TT_eq, add_zero]
    have e4 : tT s j * 7.8 = (⌈vT c s j⌉₊ : ℝ) - vT c s j := by simp only [tT, if_pos hj]; field_simp
    have e5 : (∫ w in TT c s j 0, ff c ∅ w) + ∫ w in Mb c s j, ff c ∅ w = 2 * π * vT c s j := by
      unfold vT; field_simp
    have e6 : ∫ w in TT c s j (tT s j), ff c Q w = (∫ w in TT c s j (tT s j), ff c ∅ w) - ∫ w in TT c s j (tT s j), nw Q w := by
      rw [← integral_sub (hin (TT c s j (tT s j)) (sbox_fin _ _ _ _ _)) (nw_int Q).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun w => ff_new Q w)
    rw [e6, e1, e2, e3, e4]
    linear_combination e5
  · -- a column
    change ∫ w in Bb c e k (tB e k), ff c Q w = 0
    have hin (X : Set ℂ) (hX : volume X ≠ ⊤) := (ff_int hF ∅ hX).1
    have e2 : ∫ w in Bb c e k (tB e k), nw Q w = 2 * π * ⌈vB c e k⌉₊ :=
      q4 (Sum.inr (e, k)) ((hBr _ _).2 hk) (Bb c e k (tB e k)) (isOpen_Bb _ _ _).measurableSet
        (Bb_sub e k (htB e k).1) (Bb_sub e k (htB e k).2.le)
    have e3 : ∫ w in Bb c e k (tB e k), ff c ∅ w = 2 * π * (tB e k * wc c) + ∫ w in Bb c e k 0, ff c ∅ w := by
      have h1 : ∫ w in Bb c e k (tB e k), ff c ∅ w = _ := split_ebox e k (a := 4 - tB e k) (b := 4) (d := Y + 3)
        (by linarith [(htB e k).1]) (by linarith) fun a b => hin _ (ebox_fin _ _ _ _)
      have h2 : ∫ w in ebox c e k (4 - tB e k) 4, ff c ∅ w = 2 * π * (tB e k * wc c) := by
        rw [setIntegral_congr_fun (isOpen_ebox _ _ _ _).measurableSet fun w hw =>
          ff_free hF (Or.inr ⟨e, by linarith [hw.2.2.2]⟩), setIntegral_const, smul_eq_mul,
          volume_ebox hF e k (by linarith [(htB e k).1])]
        ring
      rw [h1, h2, Bb_ebox, sub_zero]
    have e4 : tB e k * wc c = (⌈vB c e k⌉₊ : ℝ) - vB c e k := by
      simp only [tB, if_pos hk]; exact div_mul_cancel₀ _ (by linarith)
    have e5 : ∫ w in Bb c e k 0, ff c ∅ w = 2 * π * vB c e k := by unfold vB; field_simp
    have e6 : ∫ w in Bb c e k (tB e k), ff c Q w = (∫ w in Bb c e k (tB e k), ff c ∅ w) - ∫ w in Bb c e k (tB e k), nw Q w := by
      rw [← integral_sub (hin _ (Bb_fin _ _ _)) (nw_int Q).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun w => ff_new Q w)
    rw [e6, e2, e3, e4, e5]; ring
  · -- the number of points
    refine q3.trans ?_
    rw [Finset.sum_disjSum]
    have h1 : ∑ b ∈ Finset.univ ×ˢ Finset.range (c.win - 1), (v (Sum.inl b) + 1) ≤ (2 * (c.win - 1 : ℕ) : ℝ) * 34 := by
      refine (Finset.sum_le_card_nsmul _ _ 34 fun b hb => ?_).trans ?_
      · have hj := Finset.mem_range.1 (Finset.mem_product.1 hb).2
        have := (vT_bounds hF hδ b.1 hj hs).2
        change vT c b.1 b.2 + 1 ≤ 34; linarith
      · rw [nsmul_eq_mul, Finset.card_product, Finset.card_range]; simp
    have h2 : ∑ b ∈ Finset.univ ×ˢ Finset.range (nc c), (v (Sum.inr b) + 1) ≤ (2 * nc c : ℝ) * (2 * (wc c * Y) + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * (wc c * Y) + 1) fun b hb => ?_).trans ?_
      · have hk := Finset.mem_range.1 (Finset.mem_product.1 hb).2
        have := (vB_bounds hF hδ hρ hYK b.1 hk).2
        change vB c b.1 b.2 + 1 ≤ _; linarith
      · rw [nsmul_eq_mul, Finset.card_product, Finset.card_range]; simp
    have h3 : ((c.win - 1 : ℕ) : ℝ) ≤ c.win := by exact_mod_cast Nat.sub_le _ _
    have h4 : (2 * nc c : ℝ) * (2 * (wc c * Y) + 1) ≤ 5 * (2 * A * Y) := by
      have e1 : (2 * nc c : ℝ) * (2 * (wc c * Y) + 1) = 4 * ((nc c * wc c) * Y) + 2 * nc c := by ring
      have k1 : (nc c : ℝ) * wc c * Y ≤ 2 * A * Y := by rw [hw3]; exact mul_le_mul_of_nonneg_right hA1 (by linarith)
      have k2 : (2 * nc c : ℝ) ≤ nc c * wc c * Y := by
        have : (2 : ℝ) ≤ wc c * Y := by nlinarith
        have h0 : (0 : ℝ) ≤ nc c := Nat.cast_nonneg _
        nlinarith
      rw [e1]; linarith
    linarith

end Paper3.SqrtLimit.X.GlueAux
