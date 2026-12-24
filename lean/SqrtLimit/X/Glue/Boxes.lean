import SqrtLimit.X.Glue.Integ

/-!
# Node X7, part 16: the rectangles

The rectangles as boxes with sides parallel to the axes, their areas and positions; at almost every point `w` of the
block (`classify`): `w` is in an end column, a main rectangle, a gap rectangle beyond `uu = 2`, the bulk, or the exact
lattice.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## Boxes -/

theorem volume_boxC {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) : volume.real (boxC x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  have e : boxC x₀ x₁ y₀ y₁ = Complex.measurableEquivRealProd ⁻¹' (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) := by
    ext z
    simp only [boxC, mem_setOf_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ioo]
    tauto
  rw [measureReal_def, e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

theorem boxC_fin (x₀ x₁ y₀ y₁ : ℝ) : volume (boxC x₀ x₁ y₀ y₁) ≠ ⊤ :=
  ((isBounded_recC x₀ x₁ y₀ y₁).subset (boxC_subset_recC _ _ _ _)).measure_lt_top.ne

theorem sbox_eq (s : Bool) (a b h₀ h₁ : ℝ) : sbox c s a b h₀ h₁ = boxC (xlo c s a b) (xhi c s a b) (bb c + h₀) (bb c + h₁) := by
  ext w
  cases s <;> simp only [sbox, boxC, uu, vv, sg, xs, xlo, xhi, cond_true, cond_false, mem_setOf_eq] <;>
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem xhi_sub (s : Bool) (a b : ℝ) : xhi c s a b - xlo c s a b = b - a := by cases s <;> simp [xlo, xhi]

/-- The heights of the end columns. -/
def blo (c : Cut D κ T m Y R η βl βr) (e : Bool) (t : ℝ) : ℝ := cond e (bb c + hh c - Y - 3) (bb c + 4 - t)
def bhi (c : Cut D κ T m Y R η βl βr) (e : Bool) (t : ℝ) : ℝ := cond e (bb c + hh c - 4 + t) (bb c + Y + 3)

theorem Bb_eq (e : Bool) (k : ℕ) (t : ℝ) : Bb c e k t =
    boxC (c.xl - 6 + k * wc c) (c.xl - 6 + (k + 1) * wc c) (blo c e t) (bhi c e t) := by
  ext w
  cases e <;> simp only [Bb, boxC, vv, blo, bhi, cond_true, cond_false, mem_setOf_eq] <;>
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bhi_sub (e : Bool) (t : ℝ) : bhi c e t - blo c e t = Y - 1 + t := by cases e <;> simp [blo, bhi] <;> ring

/-- The gap rectangle beyond `uu = 2`. -/
def TT (c : Cut D κ T m Y R η βl βr) (s : Bool) (j : ℕ) (t : ℝ) : Set ℂ :=
  sbox c s 2 (6 + t) (((j : ℝ) + 1) * R - 3.9) (((j : ℝ) + 1) * R + 3.9)

theorem isOpen_sbox (s : Bool) (a b h₀ h₁ : ℝ) : IsOpen (sbox c s a b h₀ h₁) := by rw [sbox_eq]; exact isOpen_boxC _ _ _ _

theorem isOpen_Bb (e : Bool) (k : ℕ) (t : ℝ) : IsOpen (Bb c e k t) := by rw [Bb_eq]; exact isOpen_boxC _ _ _ _

theorem volume_sbox (s : Bool) {a b h₀ h₁ : ℝ} (h : a ≤ b) (h' : h₀ ≤ h₁) : volume.real (sbox c s a b h₀ h₁) = (b - a) * (h₁ - h₀) := by
  rw [sbox_eq, volume_boxC (by linarith [xhi_sub (c := c) s a b]) (by linarith), xhi_sub]; ring

theorem sbox_fin (s : Bool) (a b h₀ h₁ : ℝ) : volume (sbox c s a b h₀ h₁) ≠ ⊤ := by rw [sbox_eq]; exact boxC_fin _ _ _ _

theorem Bb_fin (e : Bool) (k : ℕ) (t : ℝ) : volume (Bb c e k t) ≠ ⊤ := by rw [Bb_eq]; exact boxC_fin _ _ _ _

/-! ## The columns -/

theorem nc_facts (hF : Fine c) : 0 < nc c ∧ R ≤ wc c ∧ wc c ≤ 2 * R ∧ (nc c : ℝ) * wc c = c.xr - c.xl + 12 := by
  have hR := R_pos hF
  have hR0 : 0 < R := by linarith
  have h1 := c.wide
  have hW : 2 * R ≤ c.xr - c.xl + 12 := by linarith
  set W := c.xr - c.xl + 12 with hWd
  have h2 : 2 ≤ W / R := by rw [le_div_iff₀ hR0]; exact hW
  have h3 : 2 ≤ nc c := Nat.le_floor (by exact_mod_cast h2)
  have h4 : (nc c : ℝ) ≤ W / R := Nat.floor_le (by linarith)
  have h5 : W / R < nc c + 1 := Nat.lt_floor_add_one _
  have h6 : (2 : ℝ) ≤ nc c := by exact_mod_cast h3
  have h7 : (0 : ℝ) < nc c := by linarith
  rw [le_div_iff₀ hR0] at h4
  rw [div_lt_iff₀ hR0] at h5
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [wc, le_div_iff₀ h7]; linarith
  · rw [wc, div_le_iff₀ h7]; nlinarith
  · rw [wc]; field_simp; rfl

theorem Bb_x (hF : Fine c) {e : Bool} {k : ℕ} (hk : k < nc c) {t : ℝ} {w : ℂ} (hw : w ∈ Bb c e k t) (s : Bool) : uu c s w < 6 := by
  obtain ⟨-, h1, -, h2⟩ := nc_facts hF
  obtain ⟨h3, h4, -, -⟩ := hw
  have hR := R_pos hF
  have hk' : ((k : ℝ) + 1) ≤ nc c := by exact_mod_cast hk
  have h5 : ((k : ℝ) + 1) * wc c ≤ nc c * wc c := mul_le_mul_of_nonneg_right hk' (by linarith)
  have h6 : 0 ≤ (k : ℝ) * wc c := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  cases s <;> simp only [uu, sg, xs, cond_true, cond_false] <;> linarith

/-- Every generic abscissa between the outer lines lies in a column. -/
theorem exists_col (hF : Fine c) {w : ℂ} (h : ∀ s, uu c s w < 6) (hg : ∀ k : ℕ, k ≤ nc c → w.re ≠ c.xl - 6 + k * wc c) :
    ∃ k < nc c, c.xl - 6 + k * wc c < w.re ∧ w.re < c.xl - 6 + (k + 1) * wc c := by
  obtain ⟨h0, h1, -, h2⟩ := nc_facts hF
  have hR := R_pos hF
  have hw0 : 0 < wc c := by linarith
  have a1 := h true
  have a2 := h false
  simp only [uu, sg, xs, cond_true, cond_false] at a1 a2
  set x := (w.re - (c.xl - 6)) / wc c with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hw0.le
  have h3 := Nat.floor_le hx0
  have h4 := Nat.lt_floor_add_one x
  rw [le_div_iff₀ hw0] at h3
  rw [div_lt_iff₀ hw0] at h4
  have h5 : ⌊x⌋₊ < nc c := by
    rw [Nat.floor_lt hx0, div_lt_iff₀ hw0, h2]; linarith
  exact ⟨⌊x⌋₊, h5, lt_of_le_of_ne (by linarith) (hg _ h5.le).symm, by linarith⟩

/-! ## Heights -/

theorem mlo_ge (hF : Fine c) (j : ℕ) : Y + 3 ≤ mlo (Y := Y) (R := R) j := by
  unfold mlo
  split_ifs with h
  · exact le_rfl
  · have h1 := hF.hR
    have h2 := R_pos hF
    have h3 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    nlinarith

theorem mhi_le (hF : Fine c) {j : ℕ} (hj : j < c.win - 1) : mhi c j ≤ hh c - Y - 3 := by
  unfold mhi
  split_ifs with h
  · exact le_rfl
  · have h1 := hF.hR
    have h2 := R_pos hF
    have h3 : ((j : ℝ) + 3) ≤ c.win := by exact_mod_cast (by omega : j + 3 ≤ c.win)
    unfold hh; nlinarith

theorem m_len (hF : Fine c) {j : ℕ} (hj : j < c.win - 1) : ((j : ℝ) + 1) * R + 3.9 ≤ mhi c j ∧
    mlo (Y := Y) (R := R) j ≤ ((j : ℝ) + 1) * R ∧ mhi c j - mlo (Y := Y) (R := R) j ≤ 2 * R ∧ mhi c j ≤ ((j : ℝ) + 2) * R := by
  have h1 := hF.hR
  have h2 := R_pos hF
  have hY := hF.hY
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlo : mlo (Y := Y) (R := R) j ≤ ((j : ℝ) + 1) * R := by
    unfold mlo; split_ifs with h
    · rw [h]; simp; linarith
    · exact le_rfl
  have hhi : mhi c j ≤ ((j : ℝ) + 2) * R := by
    unfold mhi; split_ifs with h
    · have : (c.win : ℝ) = j + 2 := by exact_mod_cast h.symm
      unfold hh; rw [this]; linarith
    · exact le_rfl
  refine ⟨?_, hlo, ?_, hhi⟩
  · unfold mhi; split_ifs with h
    · have : (c.win : ℝ) = j + 2 := by exact_mod_cast h.symm
      unfold hh; rw [this]; nlinarith
    · nlinarith
  · unfold mlo; split_ifs with h
    · rw [h] at hhi ⊢; simp at hhi; linarith
    · nlinarith

theorem Mb_InM (hF : Fine c) {s : Bool} {j : ℕ} (hj : j < c.win - 1) {w : ℂ} (hw : w ∈ Mb c s j) : InM c s w := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have h5 := mlo_ge hF j
  have h6 := mhi_le hF hj
  have h7 := vv_add (c := c) w
  refine ⟨h1, h2, fun e => ?_⟩
  cases e
  · linarith
  · linarith

theorem Mb_core (hF : Fine c) {s : Bool} {j : ℕ} (hj : j < c.win - 1) : Mb c s j ⊆ core c := fun w hw => by
  have h := Mb_InM hF hj hw
  have := hF.hY
  exact ⟨fun s' => by linarith [h.other hF s'], fun e => by linarith [h.2.2 e]⟩

theorem Mb_window (hF : Fine c) {s : Bool} {j : ℕ} (hj : j < c.win - 1) :
    Mb c s j ⊆ Xw c s ⟨j, by omega⟩ ∪ Xw c s ⟨j + 1, by omega⟩ := by
  intro w hw
  have h := Mb_InM hF hj hw
  obtain ⟨-, -, h3, h4⟩ := hw
  obtain ⟨-, -, -, h5⟩ := m_len hF hj
  have h2 := R_pos hF
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rcases le_total (vv c false w) (((j : ℝ) + 1) * R) with h6 | h6
  · refine Or.inl ⟨h, ?_, h6⟩
    simp only
    unfold mlo at h3
    split_ifs at h3 with hj0
    · rw [hj0]; have := hF.hY; simp; linarith
    · linarith
  · refine Or.inr ⟨h, ?_, ?_⟩
    · push_cast; exact h6
    · push_cast; linarith

/-- The heights of `TT`. -/
theorem TT_mem (hF : Fine c) {s : Bool} {j : ℕ} (hj : j < c.win - 1) {t : ℝ} {w : ℂ} (hw : w ∈ TT c s j t) :
    ∀ e, Y + 3 < vv c e w := by
  obtain ⟨-, -, h3, h4⟩ := hw
  have h1 := hF.hR
  have h2 := R_pos hF
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h7 := vv_add (c := c) w
  have h8 : ((j : ℝ) + 2) ≤ c.win := by exact_mod_cast (by omega : j + 2 ≤ c.win)
  have h9 : ((j : ℝ) + 2) * R ≤ hh c := mul_le_mul_of_nonneg_right h8 (by linarith)
  intro e
  cases e <;> nlinarith

/-! ## Generic points -/

/-- `w` is on none of the lines that bound the rectangles. -/
structure Gn (c : Cut D κ T m Y R η βl βr) (w : ℂ) : Prop where
  u2 : ∀ s, uu c s w ≠ 2 ∧ uu c s w ≠ -2
  vY : ∀ e, vv c e w ≠ Y + 3 ∧ vv c e w ≠ 4
  vj : ∀ j : ℕ, j ≤ c.win → vv c false w ≠ j * R ∧ vv c false w ≠ j * R - 3.9 ∧ vv c false w ≠ j * R + 3.9
  x : ∀ k : ℕ, k ≤ nc c → w.re ≠ c.xl - 6 + k * wc c

theorem ae_re (x : ℝ) : ∀ᵐ w : ℂ, w.re ≠ x := by
  have := U.Flat.line_null (b := 1) one_ne_zero x
  simp only [mul_one] at this
  exact measure_eq_zero_iff_ae_notMem.1 this

theorem ae_im (y : ℝ) : ∀ᵐ w : ℂ, w.im ≠ y := by
  have := U.Flat.line_null (b := -Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) y
  have e : ∀ z : ℂ, (z * -Complex.I).re = z.im := fun z => by simp
  simp only [e] at this
  exact measure_eq_zero_iff_ae_notMem.1 this

theorem ae_uu (s : Bool) (a : ℝ) : ∀ᵐ w : ℂ, uu c s w ≠ a := by
  filter_upwards [ae_re (xs c s + sg s * a)] with w hw h
  apply hw
  rw [← h, uu, ← mul_assoc, sg_sq, one_mul]; ring

theorem ae_vv (e : Bool) (a : ℝ) : ∀ᵐ w : ℂ, vv c e w ≠ a := by
  cases e
  · filter_upwards [ae_im (bb c + a)] with w hw h
    apply hw; rw [← h]; simp [vv]
  · filter_upwards [ae_im (bb c + hh c - a)] with w hw h
    apply hw; rw [← h]; simp [vv]

theorem ae_gn (c : Cut D κ T m Y R η βl βr) : ∀ᵐ w : ℂ, Gn c w := by
  have h1 : ∀ᵐ w : ℂ, ∀ s, uu c s w ≠ 2 ∧ uu c s w ≠ -2 := eventually_all.2 fun s => (ae_uu s 2).and (ae_uu s (-2))
  have h2 : ∀ᵐ w : ℂ, ∀ e, vv c e w ≠ Y + 3 ∧ vv c e w ≠ 4 := eventually_all.2 fun e => (ae_vv e _).and (ae_vv e _)
  have h3 : ∀ᵐ w : ℂ, ∀ j : ℕ, j ≤ c.win → vv c false w ≠ j * R ∧ vv c false w ≠ j * R - 3.9 ∧ vv c false w ≠ j * R + 3.9 := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ae_vv (c := c) false (j * R), ae_vv (c := c) false (j * R - 3.9), ae_vv (c := c) false (j * R + 3.9)]
      with w a1 a2 a3 _ using ⟨a1, a2, a3⟩
  have h4 : ∀ᵐ w : ℂ, ∀ k : ℕ, k ≤ nc c → w.re ≠ c.xl - 6 + k * wc c :=
    ae_all_iff.2 fun k => (ae_re _).mono fun w hw _ => hw
  filter_upwards [h1, h2, h3, h4] with w a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩

/-! ## The classification -/

theorem mem_SS {tT tB : Bool → ℕ → ℝ} {w : ℂ} : w ∈ SS c tT tB ↔ (w ∈ core c ∨ ∃ t ∈ US c, w ∈ hx c t) ∨
    (∃ s, ∃ j < c.win - 1, w ∈ Tb c s j (tT s j)) ∨ ∃ e, ∃ k < nc c, w ∈ Bb c e k (tB e k) := by
  simp only [SS, mem_union, mem_iUnion, Finset.mem_range, exists_prop, or_assoc]

theorem Tb_mem (hF : Fine c) {s : Bool} {j : ℕ} (hj : j < c.win - 1) {t : ℝ} {w : ℂ} (hw : w ∈ Tb c s j t) :
    ∀ e, Y + 3 < vv c e w := by
  obtain ⟨-, -, h3, h4⟩ := hw
  have h1 := hF.hR
  have h2 := R_pos hF
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h7 := vv_add (c := c) w
  have h8 : ((j : ℝ) + 2) ≤ c.win := by exact_mod_cast (by omega : j + 2 ≤ c.win)
  have h9 : ((j : ℝ) + 2) * R ≤ hh c := mul_le_mul_of_nonneg_right h8 (by linarith)
  intro e
  cases e <;> nlinarith

/-- In the exact lattice: beyond `uu = 2`, away from the gaps. -/
def OutP (c : Cut D κ T m Y R η βl βr) (w : ℂ) : Prop := ∃ (s : Bool) (i : Fin c.win), 2 < uu c s w ∧ (∀ e, Y + 2 ≤ vv c e w) ∧
  (i : ℝ) * R + 2 ≤ vv c false w ∧ vv c false w ≤ ((i : ℝ) + 1) * R - 2 ∧ (uu c s w ≤ 3 ∨ ∃ t ∈ ZZ c, w ∈ hx c t)

theorem gap_dist (hF : Fine c) {j j' : ℕ} {v : ℝ} (h1 : ((j : ℝ) + 1) * R - 3.9 < v) (h2 : v < ((j : ℝ) + 1) * R + 3.9)
    (h3 : ((j' : ℝ) + 1) * R - 3.9 < v) (h4 : v < ((j' : ℝ) + 1) * R + 3.9) : j = j' := by
  have hR := R_pos hF
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith
  · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith

theorem classify (hF : Fine c) {tT tB : Bool → ℕ → ℝ} (hT : ∀ s j, 0 ≤ tT s j) (hB : ∀ e k, 0 ≤ tB e k) {w : ℂ} (hg : Gn c w)
    (hw : w ∈ SS c tT tB) :
    (∃ e, ∃ k < nc c, w ∈ Bb c e k (tB e k)) ∨ (∃ s, ∃ j < c.win - 1, w ∈ Mb c s j) ∨
      (∃ s, ∃ j < c.win - 1, w ∈ TT c s j (tT s j)) ∨ ((∀ s, uu c s w ≤ -2) ∧ ∀ e, Y + 3 ≤ vv c e w) ∨ OutP c w := by
  have hY := hF.hY
  have hR := R_pos hF
  have hR' := hF.hR
  rw [mem_SS] at hw
  by_cases hlow : ∃ e, vv c e w < Y + 3
  · -- an end
    obtain ⟨e, he⟩ := hlow
    have key : (∀ s, uu c s w < 6) → 4 ≤ vv c e w → ∃ e, ∃ k < nc c, w ∈ Bb c e k (tB e k) := fun h1 h2 => by
      obtain ⟨k, hk, h3, h4⟩ := exists_col hF h1 hg.x
      exact ⟨e, k, hk, h3, h4, by linarith [hB e k, lt_of_le_of_ne h2 (hg.vY e).2.symm], he⟩
    refine Or.inl ?_
    rcases hw with (h | ⟨t, ht, h⟩) | ⟨s, j, hj, h⟩ | ⟨e', k, hk, h⟩
    · exact key (fun s => by linarith [h.1 s]) (h.2 e)
    · obtain ⟨a1, a2⟩ := uu_lt_of_used hF ht h
      exact key (fun s => by linarith [a1 s]) (by linarith [a2 e])
    · exact absurd he (not_lt.2 (Tb_mem hF hj h e).le)
    · exact ⟨e', k, hk, h⟩
  · push Not at hlow
    have hv := iw_spec hF (w := w) (by linarith [hlow false]) (by linarith [hlow true])
    set i := iw c w with hi
    have hi' : (i : ℕ) < c.win := i.2
    have hvs := vv_add (c := c) w
    refine Or.inr ?_
    by_cases hM : ∃ s, -2 < uu c s w ∧ uu c s w < 2
    · -- a main rectangle
      obtain ⟨s, h1, h2⟩ := hM
      refine Or.inl ⟨s, ?_⟩
      have hhi : ∀ j : ℕ, j < c.win - 1 → vv c false w < ((j : ℝ) + 2) * R → vv c false w < mhi c j := fun j hj h => by
        unfold mhi
        split_ifs with h'
        · have := lt_of_le_of_ne (hlow true) (hg.vY true).1.symm; linarith
        · exact h
      by_cases h0 : (i : ℕ) = 0
      · have hv2 := hv.2
        rw [h0] at hv2
        refine ⟨0, by have := hF.hwin; omega, h1, h2, ?_, hhi 0 (by have := hF.hwin; omega) ?_⟩
        · simp only [mlo, if_true]; exact lt_of_le_of_ne (hlow false) (hg.vY false).1.symm
        · push_cast at hv2 ⊢; linarith
      · have h5 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℕ) - 1 := by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; ring
        have h6 := lt_of_le_of_ne hv.1 (hg.vj i hi'.le).1.symm
        have h7 := lt_of_le_of_ne hv.2 (by have := (hg.vj (i + 1) hi').1; push_cast at this; exact this)
        refine ⟨(i : ℕ) - 1, by omega, h1, h2, ?_, hhi _ (by omega) ?_⟩
        · unfold mlo
          split_ifs
          · exact lt_of_le_of_ne (hlow false) (hg.vY false).1.symm
          · rw [h5]; linarith
        · rw [h5]; linarith
    · push Not at hM
      by_cases hU : ∃ s, 2 < uu c s w
      · obtain ⟨s, hs⟩ := hU
        by_cases hgap : ∃ j < c.win - 1, ((j : ℝ) + 1) * R - 3.9 < vv c false w ∧ vv c false w < ((j : ℝ) + 1) * R + 3.9
        · -- a gap
          obtain ⟨j, hj, h1, h2⟩ := hgap
          refine Or.inr (Or.inl ⟨s, j, hj, hs, ?_, h1, h2⟩)
          have ht := hT s j
          rcases hw with (h | ⟨t, htU, h⟩) | ⟨s', j', hj', h⟩ | ⟨e', k, hk, h⟩
          · linarith [h.1 s]
          · linarith [(uu_lt_of_used hF htU h).1 s]
          · have h3 : s' = s := by
              by_contra hne
              have := uu_other hF hne w
              linarith [h.1]
            subst h3
            have h4 := gap_dist hF h1 h2 h.2.2.1 h.2.2.2
            rw [h4]; exact h.2.1
          · linarith [Bb_x hF hk h s]
        · -- the exact lattice
          push Not at hgap
          refine Or.inr (Or.inr (Or.inr ⟨s, i, hs, fun e => by linarith [hlow e], ?_, ?_, ?_⟩))
          · by_cases h0 : (i : ℕ) = 0
            · rw [h0]; simp; linarith [hlow false]
            · have h5 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℕ) - 1 := by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; ring
              have h6 := hgap ((i : ℕ) - 1) (by omega)
              rw [h5] at h6
              have h7 := h6 (by linarith [hv.1])
              linarith
          · by_cases h0 : (i : ℕ) = c.win - 1
            · have h5 : ((i : ℕ) : ℝ) + 1 = c.win := by
                have : (i : ℕ) + 1 = c.win := by omega
                exact_mod_cast this
              rw [h5]
              have := hlow true
              unfold hh at hvs; linarith
            · by_contra h'
              push Not at h'
              have h6 := hgap i (by omega) (by linarith)
              linarith [hv.2]
          · rcases hw with (h | ⟨t, htU, h⟩) | ⟨s', j', hj', h⟩ | ⟨e', k, hk, h⟩
            · exact Or.inl (h.1 s)
            · exact Or.inr ⟨t, US_sub htU, h⟩
            · have := hgap j' hj' h.2.2.1; linarith [h.2.2.2]
            · linarith [h.2.2.2, hlow e']
      · push Not at hU
        refine Or.inr (Or.inr (Or.inl ⟨fun s => ?_, hlow⟩))
        by_contra h'
        push Not at h'
        have h1 := hM s h'
        exact (hg.u2 s).1 (le_antisymm (hU s) h1)

end Paper3.SqrtLimit.X.GlueAux
