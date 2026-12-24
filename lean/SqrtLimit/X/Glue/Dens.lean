import SqrtLimit.X.Glue.Block

/-!
# Node X7, part 22: the densities on the rectangles

The index type `IX` of the rectangles, the disjoint boxes `BX` that carry the density, and the densities `fd` of mean
`0`: the flux of a main rectangle is moved to its gap by a constant density on `Db`. Their sum is `ff` on the block.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The index type: main rectangles, gaps, end columns. -/
abbrev IX (c : Cut D κ T m Y R η βl βr) : Type := (Bool × Fin (c.win - 1)) ⊕ (Bool × Fin (c.win - 1)) ⊕ (Bool × Fin (nc c))

variable (ch : Choice c)

def rx0 : IX c → ℝ := Sum.elim (fun b => xlo c b.1 (-2) 2) (Sum.elim (fun b => xlo c b.1 1 (6 + ch.tT b.1 b.2))
  fun b => c.xl - 6 + (b.2 : ℕ) * wc c)
def rx1 : IX c → ℝ := Sum.elim (fun b => xhi c b.1 (-2) 2) (Sum.elim (fun b => xhi c b.1 1 (6 + ch.tT b.1 b.2))
  fun b => c.xl - 6 + ((b.2 : ℕ) + 1) * wc c)
def ry0 : IX c → ℝ := Sum.elim (fun b => bb c + mlo (Y := Y) (R := R) b.2) (Sum.elim (fun b => bb c + (((b.2 : ℕ) + 1) * R - 3.9))
  fun b => blo c b.1 (ch.tB b.1 b.2))
def ry1 : IX c → ℝ := Sum.elim (fun b => bb c + mhi c b.2) (Sum.elim (fun b => bb c + (((b.2 : ℕ) + 1) * R + 3.9))
  fun b => bhi c b.1 (ch.tB b.1 b.2))

/-- The rectangles. -/
def RB : IX c → Set ℂ := Sum.elim (fun b => Mb c b.1 b.2) (Sum.elim (fun b => Tb c b.1 b.2 (ch.tT b.1 b.2))
  fun b => Bb c b.1 b.2 (ch.tB b.1 b.2))

/-- The disjoint boxes. -/
def BX : IX c → Set ℂ := Sum.elim (fun b => Mb c b.1 b.2) (Sum.elim (fun b => TT c b.1 b.2 (ch.tT b.1 b.2))
  fun b => Bb c b.1 b.2 (ch.tB b.1 b.2))

theorem RB_eq (i : IX c) : boxC (rx0 ch i) (rx1 ch i) (ry0 ch i) (ry1 ch i) = RB ch i := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · exact (sbox_eq _ _ _ _ _).symm
  · exact (sbox_eq _ _ _ _ _).symm
  · exact (Bb_eq _ _ _).symm

theorem RB_fin (i : IX c) : volume (RB ch i) ≠ ⊤ := by rw [← RB_eq]; exact boxC_fin _ _ _ _

theorem BX_sub_RB (i : IX c) : BX ch i ⊆ RB ch i := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · exact subset_rfl
  · exact fun w hw => ⟨by linarith [hw.1], hw.2⟩
  · exact subset_rfl

theorem BX_meas (i : IX c) : MeasurableSet (BX ch i) := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · exact Mb_meas s j
  · exact (isOpen_sbox _ _ _ _ _).measurableSet
  · exact (isOpen_Bb _ _ _).measurableSet

variable {ch}

theorem RB_dim (hF : Fine c) (i : IX c) : rx0 ch i < rx1 ch i ∧ ry0 ch i < ry1 ch i := by
  have hR := R_pos hF
  have hY := hF.hY
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · obtain ⟨h1, h2, -, -⟩ := m_len hF j.2
    have := xhi_sub (c := c) s (-2) 2
    exact ⟨by change xlo c s (-2) 2 < xhi c s (-2) 2; linarith, by
      change bb c + mlo (Y := Y) (R := R) (j : ℕ) < bb c + mhi c j; linarith⟩
  · have := xhi_sub (c := c) s 1 (6 + ch.tT s j)
    have h := (ch.tT_mem s j).1
    exact ⟨by change xlo c s 1 (6 + ch.tT s j) < xhi c s 1 (6 + ch.tT s j); linarith, by
      change bb c + (((j : ℕ) + 1 : ℝ) * R - 3.9) < bb c + (((j : ℕ) + 1 : ℝ) * R + 3.9); linarith⟩
  · obtain ⟨-, h1, -, -⟩ := nc_facts hF
    have := bhi_sub (c := c) e (ch.tB e k)
    have h := (ch.tB_mem e k).1
    exact ⟨by change c.xl - 6 + (k : ℕ) * wc c < c.xl - 6 + ((k : ℕ) + 1) * wc c; linarith, by
      change blo c e (ch.tB e k) < bhi c e (ch.tB e k); linarith⟩

theorem RB_Sc (hF : Fine c) (i : IX c) : RB ch i ⊆ Sc ch := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · exact (Mb_core hF j.2).trans (Sc_ok hF ch).core_sub
  · exact fun w hw => mem_Sc.2 (Or.inr (Or.inl ⟨s, j, j.2, hw⟩))
  · exact fun w hw => mem_Sc.2 (Or.inr (Or.inr ⟨e, k, k.2, hw⟩))

/-! ## Disjointness -/

theorem Mb_disj (hF : Fine c) {s s' : Bool} {j j' : ℕ} (hj : j < c.win - 1) (hj' : j' < c.win - 1) (h : (s, j) ≠ (s', j')) :
    Disjoint (Mb c s j) (Mb c s' j') := by
  have hR := R_pos hF
  have key : ∀ {s : Bool} {j j' : ℕ}, j < c.win - 1 → j < j' → ∀ w, w ∈ Mb c s j → w ∉ Mb c s j' := by
    intro s j j' hj hlt w h1 h2
    obtain ⟨-, -, -, h3⟩ := m_len hF hj
    have h4 := h1.2.2.2
    have h5 := h2.2.2.1
    have h6 : (j : ℝ) + 2 ≤ j' + 1 := by exact_mod_cast (by omega : j + 2 ≤ j' + 1)
    have h7 : ((j : ℝ) + 2) * R ≤ ((j' : ℝ) + 1) * R := mul_le_mul_of_nonneg_right h6 (by linarith)
    unfold mlo at h5
    rw [if_neg (by omega)] at h5
    linarith
  refine disjoint_left.2 fun w h1 h2 => ?_
  by_cases hs : s = s'
  · subst hs
    have hne : j ≠ j' := fun hj => h (by rw [hj])
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key hj hlt w h1 h2
    · exact key hj' hlt w h2 h1
  · have := uu_other hF hs w
    have := hF.hY
    linarith [h1.1, h2.1]

theorem Tb_disj (hF : Fine c) {s s' : Bool} {j j' : ℕ} (h : (s, j) ≠ (s', j')) (t t' : ℝ) :
    Disjoint (Tb c s j t) (Tb c s' j' t') := by
  refine disjoint_left.2 fun w h1 h2 => ?_
  by_cases hs : s = s'
  · subst hs
    exact h (by rw [gap_dist hF h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2])
  · have := uu_other hF hs w
    have := hF.hY
    linarith [h1.1, h2.1]

theorem fin_ne {n : ℕ} {s s' : Bool} {j j' : Fin n} (h : (s, j) ≠ (s', j')) : (s, (j : ℕ)) ≠ (s', (j' : ℕ)) := fun h' => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  exact h (by rw [h1, Fin.ext h2])

theorem BX_disj (hF : Fine c) (i i' : IX c) (h : i ≠ i') : Disjoint (BX ch i) (BX ch i') := by
  have mt : ∀ (s : Bool) (j : Fin (c.win - 1)) (s' : Bool) (j' : Fin (c.win - 1)) (t : ℝ), Disjoint (Mb c s j) (TT c s' j' t) :=
    fun s j s' j' t => disjoint_left.2 fun w h1 h2 => by
      have a1 := (Mb_InM hF j.2 h1).other hF s'
      linarith [h2.1]
  have mb : ∀ (s : Bool) (j : Fin (c.win - 1)) (e : Bool) (k : Fin (nc c)) (t : ℝ), Disjoint (Mb c s j) (Bb c e k t) :=
    fun s j e k t => disjoint_left.2 fun w h1 h2 => by
      have a1 := (Mb_InM hF j.2 h1).2.2 e
      linarith [h2.2.2.2]
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩ <;> rcases i' with ⟨s', j'⟩ | ⟨s', j'⟩ | ⟨e', k'⟩
  · exact Mb_disj hF j.2 j'.2 (fin_ne fun h' => h (by rw [h']))
  · exact mt _ _ _ _ _
  · exact mb _ _ _ _ _
  · exact (mt _ _ _ _ _).symm
  · exact TT_disj hF (fin_ne fun h' => h (by rw [h'])) _ _
  · exact TT_Bb_disj hF s j.2 _ _ _ _
  · exact (mb _ _ _ _ _).symm
  · exact (TT_Bb_disj hF s' j'.2 _ _ _ _).symm
  · exact Bb_disj hF (fin_ne fun h' => h (by rw [h'])) _ _

theorem sum_ind_le_one {ι : Type*} [Fintype ι] (B : ι → Set ℂ) (h : ∀ i i', i ≠ i' → Disjoint (B i) (B i')) (w : ℂ) :
    ∑ i, (B i).indicator (fun _ => (1 : ℝ)) w ≤ 1 := by
  classical
  by_cases hw : ∃ i, w ∈ B i
  · obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hne => indicator_of_notMem (fun hw' =>
      disjoint_left.1 (h i' i hne) hw' hi) _, indicator_of_mem hi]
  · push Not at hw
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hw i) _]; exact zero_le_one

theorem RB_overlap (hF : Fine c) (w : ℂ) : ∑ i, (RB ch i).indicator (fun _ => (1 : ℝ)) w ≤ 4 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 := sum_ind_le_one (fun b : Bool × Fin (c.win - 1) => Mb c b.1 b.2)
    (fun b b' h => Mb_disj hF b.2.2 b'.2.2 (fin_ne h)) w
  have h2 := sum_ind_le_one (fun b : Bool × Fin (c.win - 1) => Tb c b.1 b.2 (ch.tT b.1 b.2))
    (fun b b' h => Tb_disj hF (fin_ne h) _ _) w
  have h3 := sum_ind_le_one (fun b : Bool × Fin (nc c) => Bb c b.1 b.2 (ch.tB b.1 b.2))
    (fun b b' h => Bb_disj hF (fin_ne h) _ _) w
  change _ + (_ + _) ≤ _
  linarith!

/-! ## The densities -/

/-- The flux of a main rectangle. -/
def qq (ch : Choice c) (s : Bool) (j : ℕ) : ℝ := ∫ w in Mb c s j, ff c ch.Q w

def dd (c : Cut D κ T m Y R η βl βr) (s : Bool) (j : ℕ) (w : ℂ) : ℝ := (Db c s j).indicator (fun _ => (1 : ℝ)) w

/-- The densities of mean `0`. -/
def fd (ch : Choice c) : IX c → ℂ → ℝ := Sum.elim
  (fun b w => (Mb c b.1 b.2).indicator (ff c ch.Q) w - qq ch b.1 b.2 / 3.9 * dd c b.1 b.2 w)
  (Sum.elim (fun b w => (TT c b.1 b.2 (ch.tT b.1 b.2)).indicator (ff c ch.Q) w + qq ch b.1 b.2 / 3.9 * dd c b.1 b.2 w)
    fun b w => (Bb c b.1 b.2 (ch.tB b.1 b.2)).indicator (ff c ch.Q) w)

theorem Db_meas (s : Bool) (j : ℕ) : MeasurableSet (Db c s j) := (isOpen_sbox _ _ _ _ _).measurableSet

theorem Db_vol (s : Bool) (j : ℕ) : volume.real (Db c s j) = 3.9 := by
  unfold Db; rw [volume_sbox s (by norm_num) (by linarith)]; ring

theorem Db_fin (s : Bool) (j : ℕ) : volume (Db c s j) ≠ ⊤ := sbox_fin _ _ _ _ _

theorem Db_Mb (hF : Fine c) (s : Bool) {j : ℕ} (hj : j < c.win - 1) : Db c s j ⊆ Mb c s j := fun w ⟨h1, h2, h3, h4⟩ => by
  obtain ⟨a1, a2, -, -⟩ := m_len hF hj
  exact ⟨by linarith, h2, by linarith, by linarith⟩

theorem Db_Tb (s : Bool) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : Db c s j ⊆ Tb c s j t := fun w ⟨h1, h2, h3, h4⟩ =>
  ⟨h1, by linarith, by linarith, h4⟩

theorem dd_int (s : Bool) (j : ℕ) : Integrable (dd c s j) ∧ ∫ w, dd c s j w = 3.9 := by
  refine ⟨(integrable_indicator_iff (Db_meas s j)).2 (integrableOn_const (Db_fin s j)), ?_⟩
  unfold dd
  rw [integral_indicator (Db_meas s j), setIntegral_const, Db_vol]; simp

theorem fd_meas (i : IX c) : Measurable (fd ch i) := by
  have hd (s j) : Measurable (dd c s j) := measurable_const.indicator (Db_meas s j)
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · exact ((measurable_ff _).indicator (Mb_meas s j)).sub ((hd s j).const_mul _)
  · exact ((measurable_ff _).indicator (isOpen_sbox _ _ _ _ _).measurableSet).add ((hd s j).const_mul _)
  · exact (measurable_ff _).indicator (isOpen_Bb _ _ _).measurableSet

theorem fd_bdd (hF : Fine c) (ch : Choice c) : ∃ M : ℝ, ∀ i w, |fd ch i w| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := ff_bdd hF ch.Q
  have hi (X : Set ℂ) (w : ℂ) : |X.indicator (ff c ch.Q) w| ≤ M := by
    by_cases h : w ∈ X
    · rw [indicator_of_mem h]; exact hM w
    · rw [indicator_of_notMem h, abs_zero]; exact hM0
  have hd (s j w) : |dd c s j w| ≤ 1 := by
    unfold dd
    by_cases h : w ∈ Db c s j
    · rw [indicator_of_mem h, abs_one]
    · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hq (b : Bool × Fin (c.win - 1)) (w : ℂ) : |qq ch b.1 b.2 / 3.9 * dd c b.1 b.2 w| ≤
      ∑ b : Bool × Fin (c.win - 1), |qq ch b.1 b.2 / 3.9| := by
    rw [abs_mul]
    calc _ ≤ |qq ch b.1 b.2 / 3.9| * 1 := mul_le_mul_of_nonneg_left (hd _ _ w) (abs_nonneg _)
      _ = |qq ch b.1 b.2 / 3.9| := mul_one _
      _ ≤ _ := Finset.single_le_sum (f := fun b : Bool × Fin (c.win - 1) => |qq ch b.1 b.2 / 3.9|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h0 : 0 ≤ ∑ b : Bool × Fin (c.win - 1), |qq ch b.1 b.2 / 3.9| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M + ∑ b : Bool × Fin (c.win - 1), |qq ch b.1 b.2 / 3.9|, fun i w => ?_⟩
  rcases i with b | b | b
  · exact (abs_sub _ _).trans (add_le_add (hi _ w) (hq b w))
  · exact (abs_add_le _ _).trans (add_le_add (hi _ w) (hq b w))
  · exact (hi _ w).trans (le_add_of_nonneg_right h0)

theorem fd_off (hF : Fine c) (i : IX c) {w : ℂ} (hw : w ∉ RB ch i) : fd ch i w = 0 := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · have h1 : w ∉ Mb c s j := hw
    have h2 : w ∉ Db c s j := fun h => h1 (Db_Mb hF s j.2 h)
    change (Mb c s j).indicator (ff c ch.Q) w - qq ch s j / 3.9 * dd c s j w = 0
    rw [dd, indicator_of_notMem h1, indicator_of_notMem h2]; ring
  · have h1 : w ∉ TT c s j (ch.tT s j) := fun h => hw (BX_sub_RB ch (Sum.inr (Sum.inl (s, j))) h)
    have h2 : w ∉ Db c s j := fun h => hw (Db_Tb s j (ch.tT_mem s j).1 h)
    change (TT c s j (ch.tT s j)).indicator (ff c ch.Q) w + qq ch s j / 3.9 * dd c s j w = 0
    rw [dd, indicator_of_notMem h1, indicator_of_notMem h2]; ring
  · exact indicator_of_notMem (show w ∉ Bb c e k (ch.tB e k) from hw) _

/-- A choice whose rectangles are neutral. -/
def Neutral (ch : Choice c) : Prop :=
  (∀ s, ∀ j < c.win - 1, (∫ w in TT c s j (ch.tT s j), ff c ch.Q w) + ∫ w in Mb c s j, ff c ch.Q w = 0) ∧
    ∀ e, ∀ k < nc c, ∫ w in Bb c e k (ch.tB e k), ff c ch.Q w = 0

theorem ffi_int (hF : Fine c) {X : Set ℂ} (hX : MeasurableSet X) (hf : volume X ≠ ⊤) :
    Integrable (X.indicator (ff c ch.Q)) := (integrable_indicator_iff hX).2 (ff_int hF ch.Q hf).1

theorem fd_int (hF : Fine c) (i : IX c) : Integrable (fd ch i) := by
  obtain ⟨M, hM⟩ := fd_bdd hF ch
  refine integrable_off (B := RB ch i) (fun w hw => fd_off hF i hw) ?_
  exact Measure.integrableOn_of_bounded (M := M) (RB_fin ch i) (fd_meas i).aestronglyMeasurable
    (Eventually.of_forall fun w => hM i w)

theorem fd_neutral (hF : Fine c) (hn : Neutral ch) (i : IX c) : ∫ w, fd ch i w = 0 := by
  rcases i with ⟨s, j⟩ | ⟨s, j⟩ | ⟨e, k⟩
  · change ∫ w, ((Mb c s j).indicator (ff c ch.Q) w - qq ch s j / 3.9 * dd c s j w) = 0
    rw [integral_sub (ffi_int hF (Mb_meas s j) (Mb_fin s j)) ((dd_int s j).1.const_mul _), integral_const_mul,
      (dd_int s j).2, integral_indicator (Mb_meas s j)]
    unfold qq; ring
  · have hT : MeasurableSet (TT c s j (ch.tT s j)) := (isOpen_sbox _ _ _ _ _).measurableSet
    change ∫ w, ((TT c s j (ch.tT s j)).indicator (ff c ch.Q) w + qq ch s j / 3.9 * dd c s j w) = 0
    rw [integral_add (ffi_int hF hT (sbox_fin _ _ _ _ _)) ((dd_int s j).1.const_mul _), integral_const_mul,
      (dd_int s j).2, integral_indicator hT]
    unfold qq
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact hn.1 s j j.2
  · change ∫ w, (Bb c e k (ch.tB e k)).indicator (ff c ch.Q) w = 0
    rw [integral_indicator (isOpen_Bb _ _ _).measurableSet]
    exact hn.2 e k k.2

/-! ## The sum -/

/-- Almost every point of the block outside the boxes is in the bulk or in the exact lattice. -/
theorem ae_class (hF : Fine c) (ch : Choice c) : ∀ᵐ w : ℂ, w ∈ Sc ch → (∀ i, w ∉ BX ch i) →
    ((∀ s, uu c s w ≤ -2) ∧ ∀ e, Y + 3 ≤ vv c e w) ∨ OutP c w := by
  filter_upwards [ae_gn c] with w hg hw hB
  rcases classify hF (fun s j => (ch.tT_mem s j).1) (fun e k => (ch.tB_mem e k).1) hg hw with
    ⟨e, k, hk, h⟩ | ⟨s, j, hj, h⟩ | ⟨s, j, hj, h⟩ | h | h
  · exact absurd h (hB (Sum.inr (Sum.inr (e, ⟨k, hk⟩))))
  · exact absurd h (hB (Sum.inl (s, ⟨j, hj⟩)))
  · exact absurd h (hB (Sum.inr (Sum.inl (s, ⟨j, hj⟩))))
  · exact Or.inl h
  · exact Or.inr h

theorem sum_BX (hF : Fine c) (ch : Choice c) (g : ℂ → ℝ) (w : ℂ) : ∑ i, (BX ch i).indicator g w = (⋃ i, BX ch i).indicator g w := by
  classical
  by_cases hw : ∃ i, w ∈ BX ch i
  · obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hne => indicator_of_notMem (fun hw' =>
      disjoint_left.1 (BX_disj hF i' i hne) hw' hi) _, indicator_of_mem hi, indicator_of_mem (mem_iUnion.2 ⟨i, hi⟩)]
  · rw [indicator_of_notMem fun h => hw (mem_iUnion.1 h)]
    push Not at hw
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (hw i) _

theorem BX_Sc (hF : Fine c) (i : IX c) : BX ch i ⊆ Sc ch := (BX_sub_RB ch i).trans (RB_Sc hF i)

theorem sum_fd (hF : Fine c) (hQ : FreeQ c ch.Q) : ∀ᵐ w : ℂ, ∑ i, fd ch i w = (Sc ch).indicator (ff c ch.Q) w := by
  filter_upwards [ae_class hF ch, ae_gen hF ch.Q, ae_oneHx hF] with w h1 hG hO
  have e1 : ∑ i, fd ch i w = ∑ i, (BX ch i).indicator (ff c ch.Q) w := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [fd, BX, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [e1, sum_BX hF ch]
  by_cases hw : ∃ i, w ∈ BX ch i
  · obtain ⟨i, hi⟩ := hw
    rw [indicator_of_mem (mem_iUnion.2 ⟨i, hi⟩), indicator_of_mem (BX_Sc hF i hi)]
  · rw [indicator_of_notMem fun h => hw (mem_iUnion.1 h)]
    push Not at hw
    by_cases hS : w ∈ Sc ch
    · rw [indicator_of_mem hS]
      rcases h1 hS hw with ⟨a1, a2⟩ | ⟨s, i, a1, a2, a3, a4, a5⟩
      · exact (bulk hF hQ hG a1 fun e => by linarith [a2 e]).2.2.2.1.symm
      · exact (outer hF hQ hG hO a1 a2 a3 a4 a5).2.1.symm
    · rw [indicator_of_notMem hS]

/-! ## The weak identity on the block -/

theorem rho_off (hF : Fine c) (ch : Choice c) {w : ℂ} (hw : w ∉ Sc ch) : rho c ch.Q w = 0 ∧ E1 c ch.Q w = 0 := by
  have h1 : w ∉ core c := fun h => hw ((Sc_ok hF ch).core_sub h)
  have h2 : ∀ t ∈ ZZ c, w ∉ hx c t := fun t ht h => hw (ZZ_Sc hF ch ht h)
  have h3 : ∀ q ∈ ch.Q, w ∉ ball q (1 / 20) := fun q hq h => hw ((Sc_ok hF ch).new_sub q hq h)
  have hd : dep c w < -(1 / 4) := by
    by_contra h'
    push Not at h'
    obtain ⟨a1, a2⟩ := dep_ge.1 h'
    have := hF.hY
    exact h1 ⟨fun s => by linarith [a1 s], fun e => by linarith [a2 e]⟩
  refine ⟨?_, E1_off hF h1 h2 h3⟩
  have hN : NN c w = 0 := Finset.sum_eq_zero fun t ht => indicator_of_notMem (h2 t ht) _
  rw [rho, chi_out hd.le, hN, grad_chi_out hd, inner_zero_right, Finset.sum_eq_zero fun q hq => indicator_of_notMem (h3 q hq) _]
  ring

/-- A `C¹` function agrees near a bounded set with a bounded Lipschitz one. -/
theorem exists_lb {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∃ ψ : ℂ → ℝ, Lb ψ ∧ ∀ w ∈ S, ψ w = φ w ∧ gradient ψ w = gradient φ w := by
  obtain ⟨r, hr0, hr⟩ := hS.subset_ball_lt 0 0
  let b : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr0, by linarith⟩
  have hc : ContDiff ℝ 1 fun w => b w * φ w := b.contDiff.mul hφ
  have hs : HasCompactSupport fun w => b w * φ w := b.hasCompactSupport.mul_right
  obtain ⟨K, hK⟩ := hc.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨M, hM⟩ := hc.continuous.bounded_above_of_compact_support hs
  refine ⟨_, lb_of hK hM, fun w hw => ?_⟩
  have hev : (fun w => b w * φ w) =ᶠ[𝓝 w] φ := by
    filter_upwards [isOpen_ball.mem_nhds (hr hw)] with v hv
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hv), one_mul]
  exact ⟨hev.eq_of_nhds, gradient_congr_nhds hev⟩

/-- **The weak identity of the glued block.** -/
theorem weak_Sc (hF : Fine c) (hQ : FreeQ c ch.Q) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => ⟪E1 c ch.Q z, gradient φ z⟫_ℝ) (Sc ch) ∧ ∫ z in Sc ch, ⟪E1 c ch.Q z, gradient φ z⟫_ℝ =
      2 * π * (∑ p ∈ pt c ch.Q, φ p) - 2 * π * (∫ z in Sc ch, φ z) + ∑ j, ∫ w, fd ch j w * φ w := by
  have hSb := (Sc_ok hF ch).bdd
  have hSm := Sc_meas ch
  obtain ⟨ψ, hψ, hψφ⟩ := exists_lb hφ hSb
  obtain ⟨i1, i2, W⟩ := E1_wk hF hQ
  have hrepl : ∀ g : ℂ → ℝ, (∀ w, w ∉ Sc ch → g w = 0) → ∫ w, g w = ∫ w in Sc ch, g w := fun g hg =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
  have hEψ : ∀ w ∈ Sc ch, ⟪E1 c ch.Q w, gradient ψ w⟫_ℝ = ⟪E1 c ch.Q w, gradient φ w⟫_ℝ := fun w hw => by rw [(hψφ w hw).2]
  have k1 := (hψ.integrable_inner i1).integrableOn (s := Sc ch)
  refine ⟨k1.congr_fun hEψ hSm, ?_⟩
  have h := W ψ hψ
  rw [hrepl _ fun w hw => by rw [(rho_off hF ch hw).2, inner_zero_left],
    hrepl _ fun w hw => by rw [(rho_off hF ch hw).1, zero_mul], setIntegral_congr_fun hSm hEψ] at h
  rw [h]
  have e1 : ∑ p ∈ pt c ch.Q, 2 * π * ψ p = 2 * π * ∑ p ∈ pt c ch.Q, φ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hψφ p ((balls_S hF hQ (Sc_ok hF ch)).ball_sub p hp (mem_ball_self (rr_pos _ _)))).1]
  have hfin : volume (Sc ch) ≠ ⊤ := hSb.measure_lt_top.ne
  have iφ : IntegrableOn φ (Sc ch) := (hφ.continuous.locallyIntegrable.integrableOn_isCompact
    hSb.isCompact_closure).mono_set subset_closure
  have iρ : IntegrableOn (fun w => rho c ch.Q w * φ w) (Sc ch) :=
    ((hψ.integrable_mul i2).integrableOn).congr_fun (fun w hw => by simp only [(hψφ w hw).1]) hSm
  have e2 : ∫ w in Sc ch, rho c ch.Q w * ψ w = ∫ w in Sc ch, rho c ch.Q w * φ w :=
    setIntegral_congr_fun hSm fun w hw => by simp only [(hψφ w hw).1]
  have e3 : ∑ j, ∫ w, fd ch j w * φ w = ∫ w in Sc ch, (2 * π * φ w - rho c ch.Q w * φ w) := by
    have k2 : ∀ j, Integrable fun w => fd ch j w * φ w := fun j => by
      refine (hψ.integrable_mul (fd_int (ch := ch) hF j)).congr (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ RB ch j
      · simp only [(hψφ w (RB_Sc hF j hw)).1]
      · simp only [fd_off hF j hw, zero_mul]
    rw [← integral_finsetSum _ fun j _ => k2 j, ← integral_indicator hSm]
    refine integral_congr_ae ?_
    filter_upwards [sum_fd hF hQ] with w hw
    rw [← Finset.sum_mul, hw]
    by_cases h : w ∈ Sc ch
    · rw [indicator_of_mem h, indicator_of_mem h, ff]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [e1, e2, e3, integral_sub (iφ.const_mul _) iρ, integral_const_mul]
  ring

end Paper3.SqrtLimit.X.GlueAux
