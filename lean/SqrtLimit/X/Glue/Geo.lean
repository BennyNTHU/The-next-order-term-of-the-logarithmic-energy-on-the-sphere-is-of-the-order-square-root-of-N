import SqrtLimit.X.Glue.Defs

/-!
# Node X7, part 6: geometry of the zone

Points, partners in the window lattices, hexagons against pole balls, the cut-offs and where they are constant.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-! ## Coordinates -/

theorem sg_sq (s : Bool) : sg s * sg s = 1 := by cases s <;> norm_num [sg]

theorem abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> norm_num [sg]

theorem uu_sub (s : Bool) (w w' : ℂ) : uu c s w - uu c s w' = sg s * (w - w').re := by
  simp only [uu, Complex.sub_re]; ring

theorem abs_uu_sub (s : Bool) (w w' : ℂ) : |uu c s w - uu c s w'| ≤ ‖w - w'‖ := by
  rw [uu_sub, abs_mul, abs_sg, one_mul]; exact Complex.abs_re_le_norm _

theorem abs_vv_sub (e : Bool) (w w' : ℂ) : |vv c e w - vv c e w'| ≤ ‖w - w'‖ := by
  have h : |vv c e w - vv c e w'| = |(w - w').im| := by
    cases e
    · simp only [vv, cond_false, Complex.sub_im]; congr 1; ring
    · simp only [vv, cond_true, Complex.sub_im]; rw [abs_sub_comm w.im]; congr 1; ring
  rw [h]; exact Complex.abs_im_le_norm _

theorem lip_uu (s : Bool) : LipschitzWith 1 (uu c s) :=
  LipschitzWith.of_dist_le_mul fun w w' => by rw [Real.dist_eq, dist_eq_norm]; simpa using abs_uu_sub s w w'

theorem lip_vv (e : Bool) : LipschitzWith 1 (vv c e) :=
  LipschitzWith.of_dist_le_mul fun w w' => by rw [Real.dist_eq, dist_eq_norm]; simpa using abs_vv_sub e w w'

theorem continuous_uu (s : Bool) : Continuous (uu c s) := (lip_uu s).continuous
theorem continuous_vv (e : Bool) : Continuous (vv c e) := (lip_vv e).continuous

theorem lip_dep : LipschitzWith 1 (dep c) := by
  have h (e : Bool) : LipschitzWith 1 fun w => vv c e w - Y := by
    simpa using (lip_vv (c := c) e).sub (LipschitzWith.const Y)
  have := ((lip_uu (c := c) true).neg.min (lip_uu (c := c) false).neg).min ((h false).min (h true))
  simp only [max_self] at this
  exact this

theorem abs_dep_sub (w w' : ℂ) : |dep c w - dep c w'| ≤ ‖w - w'‖ := by
  have := (lip_dep (c := c)).dist_le_mul w w'
  rw [Real.dist_eq, dist_eq_norm] at this; simpa using this

theorem dep_ge {a : ℝ} {w : ℂ} : a ≤ dep c w ↔ (∀ s, uu c s w ≤ -a) ∧ ∀ e, Y + a ≤ vv c e w := by
  simp only [dep, le_min_iff, Bool.forall_bool]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem uu_add (w : ℂ) : uu c true w + uu c false w = -(c.xr - c.xl) := by simp [uu, sg, xs]

theorem vv_add (w : ℂ) : vv c true w + vv c false w = hh c := by simp [vv]

/-- The other side is far. -/
theorem uu_other (hF : Fine c) {s s' : Bool} (h : s ≠ s') (w : ℂ) : uu c s w + uu c s' w ≤ -(8 * Y + 80) := by
  have h1 := uu_add (c := c) w
  have h2 := c.wide
  have h3 := hF.hR
  cases s <;> cases s' <;> first | exact absurd rfl h | linarith

theorem hh_ge (hF : Fine c) : 4 * R ≤ hh c := by
  have h1 : (4 : ℝ) ≤ c.win := by exact_mod_cast hF.hwin
  have h2 := hF.hR
  have h3 := hF.hY
  unfold hh; nlinarith

theorem R_pos (hF : Fine c) : 120 ≤ R := by linarith [hF.hR, hF.hY]

/-- The block lies well inside the piece. -/
theorem mem_inner (hF : Fine c) {w : ℂ} (h1 : ∀ s, uu c s w ≤ 10) (h2 : ∀ e, -10 ≤ vv c e w) : w ∈ inner A L := by
  have a1 := h1 true
  have a2 := h1 false
  have a3 := h2 true
  have a4 := h2 false
  simp only [uu, sg, xs, vv, hh, bb, cond_true, cond_false] at a1 a2 a3 a4
  have h3 := c.left_room
  have h4 := c.right_room
  have h5 := c.low_room
  have h6 := c.high_room
  have h7 := R_pos hF
  have h8 := hF.hY
  have h9 := hF.hR
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem inner_sub : inner A L ⊆ recC (-A) A 0 L := fun w ⟨h1, h2, h3, h4⟩ =>
  ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mem_inner_of_core (hF : Fine c) {w : ℂ} (h : w ∈ core c) : w ∈ inner A L :=
  mem_inner hF (fun s => (h.1 s).trans (by norm_num)) fun e => by linarith [h.2 e]

/-! ## Points of the piece -/

theorem mem_P1 {p : ℂ} : p ∈ P1 c ↔ p ∈ D.P ∧ 0 ≤ dep c p := by simp [P1]
theorem mem_P0 {p : ℂ} : p ∈ P0 c ↔ p ∈ D.P ∧ dep c p < 0 := by simp [P0]

theorem mem_ZZ {t : Bool × ℂ} : t ∈ ZZ c ↔ t.2 ∈ D.P ∧ (∀ e, Y ≤ vv c e t.2) ∧ -3 ≤ uu c t.1 t.2 ∧ uu c t.1 (ct c t) < 5 := by
  simp [ZZ]

theorem mem_US {t : Bool × ℂ} : t ∈ US c ↔ t ∈ ZZ c ∧ 0 < uu c t.1 t.2 := by simp [US]

theorem US_sub : US c ⊆ ZZ c := fun _ h => (mem_US.1 h).1

theorem P_far {p p' : ℂ} (hp : p ∈ D.P) (hp' : p' ∈ D.P) {w : ℂ} (h : ‖w - p‖ + ‖w - p'‖ < 1 / 2) : p = p' := by
  by_contra hne
  have h1 := D.sep p hp p' hp' hne
  have h2 : ‖p - p'‖ ≤ ‖w - p‖ + ‖w - p'‖ := by
    rw [show p - p' = (w - p') - (w - p) by ring, add_comm]; exact norm_sub_le _ _
  linarith

/-! ## Windows -/

theorem iw_spec (hF : Fine c) {w : ℂ} (h0 : 0 ≤ vv c false w) (h1 : 0 ≤ vv c true w) :
    ((iw c w : ℕ) : ℝ) * R ≤ vv c false w ∧ vv c false w ≤ (((iw c w : ℕ) : ℝ) + 1) * R := by
  have hR := R_pos hF
  have hR0 : 0 < R := by linarith
  have hw := c.win_pos
  have hv := vv_add (c := c) w
  set v := vv c false w
  have hf := Nat.floor_le (show 0 ≤ v / R by positivity)
  have hf2 := Nat.lt_floor_add_one (v / R)
  rw [le_div_iff₀ hR0] at hf
  rw [div_lt_iff₀ hR0] at hf2
  simp only [iw]
  rcases le_total ⌊v / R⌋₊ (c.win - 1) with h | h
  · rw [min_eq_left h]; exact ⟨hf, hf2.le⟩
  · rw [min_eq_right h]
    have h2 : ((c.win - 1 : ℕ) : ℝ) ≤ ⌊v / R⌋₊ := by exact_mod_cast h
    have h3 : ((c.win - 1 : ℕ) : ℝ) = c.win - 1 := by push_cast [Nat.cast_sub hw]; ring
    refine ⟨le_trans (by gcongr) hf, ?_⟩
    rw [h3]; unfold hh at hv; linarith

theorem iw_eq (hF : Fine c) {w : ℂ} (h1 : 0 ≤ vv c true w) {i : ℕ} (h2 : (i : ℝ) * R < vv c false w)
    (h3 : vv c false w < ((i : ℝ) + 1) * R) : (iw c w : ℕ) = i := by
  have hR0 : 0 < R := by linarith [R_pos hF]
  obtain ⟨a1, a2⟩ := iw_spec hF (w := w) (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) h1
  have b1 : ((iw c w : ℕ) : ℝ) < i + 1 := lt_of_mul_lt_mul_right (a1.trans_lt h3) hR0.le
  have b2 : (i : ℝ) < (iw c w : ℕ) + 1 := lt_of_mul_lt_mul_right (h2.trans_le a2) hR0.le
  have b3 : (iw c w : ℕ) < i + 1 := by exact_mod_cast b1
  have b4 : i < (iw c w : ℕ) + 1 := by exact_mod_cast b2
  omega

/-- The centre of window `i` on side `s`. -/
def cen (c : Cut D κ T m Y R η βl βr) (s : Bool) (i : Fin c.win) : ℂ := ⟨xs c s, c.y₀ - Y + ((i : ℝ) + 1 / 2) * R⟩

theorem closeW (s : Bool) (i : Fin c.win) : D.Close (cen c s i) (2 * R) (al c s i) (oo c s i) η := by
  cases s
  · exact c.closeL i
  · exact c.closeR i

theorem mem_window (hF : Fine c) {s : Bool} {i : Fin c.win} {w : ℂ} (h1 : |uu c s w| ≤ 12)
    (h2 : (i : ℝ) * R - 12 ≤ vv c false w) (h3 : vv c false w ≤ ((i : ℝ) + 1) * R + 12) : ‖w - cen c s i‖ < 2 * R := by
  have hR := R_pos hF
  have e1 : |(w - cen c s i).re| ≤ 12 := by
    have : uu c s w = sg s * (w - cen c s i).re := by simp [uu, cen]
    rwa [this, abs_mul, abs_sg, one_mul] at h1
  have e2 : (w - cen c s i).im = vv c false w - ((i : ℝ) + 1 / 2) * R := by simp [cen, vv, bb]; ring
  have e3 : |(w - cen c s i).im| ≤ R / 2 + 12 := by rw [e2, abs_le]; constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  linarith

/-- The window lattice point of `p`: always within `η`. -/
theorem norm_lamW (hF : Fine c) (s : Bool) (i : Fin c.win) (p : ℂ) : ‖p - lamW c s i p‖ ≤ η := by
  classical
  unfold lamW
  split_ifs with h
  · exact h.choose_spec.2
  · simpa using hF.hη0.le

theorem lamW_mem (hF : Fine c) {s : Bool} {i : Fin c.win} {p : ℂ} (hp : p ∈ D.P) (h1 : |uu c s p| ≤ 12)
    (h2 : (i : ℝ) * R - 12 ≤ vv c false p) (h3 : vv c false p ≤ ((i : ℝ) + 1) * R + 12) :
    lamW c s i p ∈ Lat (al c s i) (oo c s i) := by
  classical
  have h := (closeW s i).near_lattice p hp (mem_window hF h1 h2 h3)
  unfold lamW
  rw [dif_pos h]; exact h.choose_spec.1

/-- The partner of a lattice point. -/
theorem exists_partner (hF : Fine c) {s : Bool} {i : Fin c.win} {l : ℂ} (hl : l ∈ Lat (al c s i) (oo c s i))
    (h1 : |uu c s l| ≤ 11) (h2 : (i : ℝ) * R - 11 ≤ vv c false l) (h3 : vv c false l ≤ ((i : ℝ) + 1) * R + 11) :
    ∃ p ∈ D.P, ‖p - l‖ ≤ η ∧ lamW c s i p = l := by
  obtain ⟨p, hp, h⟩ := (closeW s i).near_point l hl
    (mem_window hF (h1.trans (by norm_num)) (by linarith) (by linarith))
  have hη := hF.hη
  have a1 := abs_le.1 (abs_uu_sub (c := c) s p l)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false p l)
  have a3 := abs_le.1 h1
  have h4 := lamW_mem hF (s := s) (i := i) hp (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
  refine ⟨p, hp, h, lat_sep h4 hl ?_⟩
  have h5 := norm_lamW hF s i p
  rw [show lamW c s i p - l = (p - l) - (p - lamW c s i p) by ring]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith

/-! ## The zone -/

section Zone

variable {t : Bool × ℂ}

theorem ZZ_ct (hF : Fine c) (t : Bool × ℂ) : ‖t.2 - ct c t‖ ≤ η := norm_lamW hF _ _ _

theorem ZZ_uu (hF : Fine c) (ht : t ∈ ZZ c) : -3 ≤ uu c t.1 t.2 ∧ uu c t.1 t.2 ≤ 5.001 := by
  obtain ⟨-, -, h1, h2⟩ := mem_ZZ.1 ht
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 t.2 (ct c t))
  have := ZZ_ct hF t
  have := hF.hη
  exact ⟨h1, by linarith⟩

theorem ZZ_win (hF : Fine c) (ht : t ∈ ZZ c) :
    ((iw c t.2 : ℕ) : ℝ) * R ≤ vv c false t.2 ∧ vv c false t.2 ≤ (((iw c t.2 : ℕ) : ℝ) + 1) * R := by
  obtain ⟨-, h, -⟩ := mem_ZZ.1 ht
  have := hF.hY
  exact iw_spec hF (by linarith [h false]) (by linarith [h true])

theorem ZZ_lat (hF : Fine c) (ht : t ∈ ZZ c) : ct c t ∈ Lat (an c t) (ot c t) := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  exact lamW_mem hF (mem_ZZ.1 ht).1 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)

theorem hx_norm (hF : Fine c) {w : ℂ} (hw : w ∈ hx c t) : ‖w - t.2‖ ≤ 0.861 := by
  have h1 := hexCell_norm hw
  have h2 := ZZ_ct hF t
  have h3 := hF.hη
  rw [show w - t.2 = (w - ct c t) - (t.2 - ct c t) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The hexagon of `t` avoids the balls around the other points. -/
theorem hx_ball (hF : Fine c) (ht : t ∈ ZZ c) {p' w : ℂ} (hp' : p' ∈ D.P) (hw : w ∈ hx c t) (h : ‖w - p'‖ ≤ 1 / 4) :
    p' = t.2 := by
  have hη := hF.hη
  have h1 := hx_norm hF hw
  have h2 : ‖p' - t.2‖ ≤ 1.2 := by
    rw [show p' - t.2 = (w - t.2) - (w - p') by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨h3, h4⟩ := ZZ_uu hF ht
  obtain ⟨h5, h6⟩ := ZZ_win hF ht
  have a1 := abs_le.1 (abs_uu_sub (c := c) t.1 p' t.2)
  have a2 := abs_le.1 (abs_vv_sub (c := c) false p' t.2)
  have h7 := lamW_mem hF (s := t.1) (i := iw c t.2) hp' (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    (by linarith)
  have h8 := norm_lamW hF t.1 (iw c t.2) p'
  have h9 : lamW c t.1 (iw c t.2) p' = ct c t := by
    refine hexCell_near h7 (ZZ_lat hF ht) (w := w) ?_ hw
    rw [show w - lamW c t.1 (iw c t.2) p' = (w - p') + (p' - lamW c t.1 (iw c t.2) p') by ring]
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [h9] at h8
  have h10 := ZZ_ct hF t
  refine P_far hp' (mem_ZZ.1 ht).1 (w := ct c t) ?_
  rw [norm_sub_rev _ p', norm_sub_rev _ t.2]; linarith

/-- The side is determined by the point. -/
theorem ZZ_side (hF : Fine c) {t t' : Bool × ℂ} (ht : t ∈ ZZ c) (ht' : t' ∈ ZZ c) (h : ‖t.2 - t'.2‖ ≤ 2) : t.1 = t'.1 := by
  by_contra hne
  have h1 := uu_other hF hne t.2
  have h2 := (ZZ_uu hF ht).1
  have h3 := (ZZ_uu hF ht').1
  have h4 := abs_le.1 (abs_uu_sub (c := c) t'.1 t.2 t'.2)
  have := hF.hY
  linarith

theorem ZZ_ext (hF : Fine c) {t t' : Bool × ℂ} (ht : t ∈ ZZ c) (ht' : t' ∈ ZZ c) (h : t.2 = t'.2) : t = t' :=
  Prod.ext (ZZ_side hF ht ht' (by rw [h, sub_self, norm_zero]; norm_num)) h

theorem ct_inj (hF : Fine c) {t t' : Bool × ℂ} (ht : t ∈ ZZ c) (ht' : t' ∈ ZZ c) (h : ct c t = ct c t') : t = t' := by
  have hη := hF.hη
  refine ZZ_ext hF ht ht' (P_far (mem_ZZ.1 ht).1 (mem_ZZ.1 ht').1 (w := ct c t) ?_)
  have h1 := ZZ_ct hF t
  have h2 := ZZ_ct hF t'
  rw [norm_sub_rev, h, norm_sub_rev _ t'.2, ← h]
  rw [← h] at h2; linarith

theorem ZZ_inner (hF : Fine c) (ht : t ∈ ZZ c) {w : ℂ} (hw : ‖w - t.2‖ ≤ 3) : w ∈ inner A L := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  have h5 := (mem_ZZ.1 ht).2.1
  have hY := hF.hY
  refine mem_inner hF (fun s => ?_) fun e => ?_
  · have a1 := abs_le.1 (abs_uu_sub (c := c) s w t.2)
    by_cases hs : s = t.1
    · subst hs; linarith
    · have := uu_other hF hs t.2; linarith
  · have a1 := abs_le.1 (abs_vv_sub (c := c) e w t.2)
    linarith [h5 e]

/-- The cell of the piece is the hexagon up to `η`. -/
theorem ZZ_cell (hF : Fine c) (ht : t ∈ ZZ c) : volume.real (symmDiff (D.K t.2) (hx c t)) ≤ η := by
  obtain ⟨h1, h2⟩ := ZZ_uu hF ht
  obtain ⟨h3, h4⟩ := ZZ_win hF ht
  refine (closeW t.1 (iw c t.2)).cells t.2 (mem_ZZ.1 ht).1
    (mem_window hF (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)) _ (ZZ_lat hF ht) ?_
  exact (ZZ_ct hF t).trans (by linarith [hF.hη])

theorem US_P0 {t : Bool × ℂ} (ht : t ∈ US c) : t.2 ∈ P0 c := by
  obtain ⟨h1, h2⟩ := mem_US.1 ht
  refine mem_P0.2 ⟨(mem_ZZ.1 h1).1, ?_⟩
  by_contra h
  push Not at h
  have := (dep_ge.1 h).1 t.1
  linarith

theorem ZZ_P1 {t : Bool × ℂ} (ht : t ∈ ZZ c) (h : t ∉ US c) (hF : Fine c) : t.2 ∈ P1 c := by
  have h1 : uu c t.1 t.2 ≤ 0 := by
    by_contra h'; push Not at h'; exact h (mem_US.2 ⟨ht, h'⟩)
  refine mem_P1.2 ⟨(mem_ZZ.1 ht).1, dep_ge.2 ⟨fun s => ?_, fun e => by simpa using (mem_ZZ.1 ht).2.1 e⟩⟩
  by_cases hs : s = t.1
  · subst hs; simpa using h1
  · have := uu_other hF hs t.2
    have := (ZZ_uu hF ht).1
    have := hF.hY
    linarith

end Zone

/-! ## The cut-off of the field -/

theorem lip_tent (p : ℂ) : LipschitzWith 10 (tent p) := by
  have h1 : LipschitzWith 1 fun w : ℂ => ‖w - p‖ :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      have := abs_norm_sub_norm_le (w - p) (w' - p)
      rwa [sub_sub_sub_cancel_right] at this
  have h2 : LipschitzWith 10 fun w : ℂ => 10 * (1 / 4 - ‖w - p‖) :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      have := h1.dist_le_mul w w'
      rw [Real.dist_eq] at *
      rw [show 10 * (1 / 4 - ‖w - p‖) - 10 * (1 / 4 - ‖w' - p‖) = -(10 * (‖w - p‖ - ‖w' - p‖)) by ring, abs_neg, abs_mul]
      rw [NNReal.coe_one, one_mul] at this
      have h3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
      rw [h3, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
      linarith
  exact (h2.const_min 1).const_max 0

theorem tent_eq_one {p w : ℂ} (h : ‖w - p‖ ≤ 0.15) : tent p w = 1 := by
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tent_eq_zero {p w : ℂ} (h : 1 / 4 ≤ ‖w - p‖) : tent p w = 0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem tent_le (p w : ℂ) : tent p w ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem lip_tents (P : Finset ℂ) : LipschitzWith 10 (tents P) := by
  classical
  unfold tents
  induction P using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : ℝ)).weaken (zero_le (a := (10 : ℝ≥0)))
  | insert p T hp ih =>
    simp only [Finset.fold_insert hp]
    simpa only [max_self] using (lip_tent p).max ih

theorem tents_mem (P : Finset ℂ) (w : ℂ) : 0 ≤ tents P w ∧ tents P w ≤ 1 :=
  ⟨Finset.le_fold_max 0 |>.2 (Or.inl le_rfl), Finset.fold_max_le 1 |>.2 ⟨zero_le_one, fun p _ => tent_le p w⟩⟩

theorem tents_eq_one {P : Finset ℂ} {p w : ℂ} (hp : p ∈ P) (h : ‖w - p‖ ≤ 0.15) : tents P w = 1 :=
  le_antisymm (tents_mem P w).2 ((Finset.le_fold_max 1).2 (Or.inr ⟨p, hp, (tent_eq_one h).ge⟩))

theorem tents_eq_zero {P : Finset ℂ} {w : ℂ} (h : ∀ p ∈ P, 1 / 4 ≤ ‖w - p‖) : tents P w = 0 :=
  le_antisymm ((Finset.fold_max_le 0).2 ⟨le_rfl, fun p hp => (tent_eq_zero (h p hp)).le⟩) (tents_mem P w).1

theorem lip_step {f : ℂ → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) : LipschitzWith K fun w => max 0 (min 1 (f w)) :=
  (h.const_min 1).const_max 0

theorem lip_chi : LipschitzWith 10 (chi c) := by
  have h1 : LipschitzWith 10 fun w => max 0 (min 1 (2 * dep c w)) := by
    refine lip_step (LipschitzWith.of_dist_le_mul fun w w' => ?_)
    have := abs_dep_sub (c := c) w w'
    rw [Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul]
    have h3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [h3, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg (w - w')]
  have h2 := h1.max (lip_tents (P1 c))
  have h3 : LipschitzWith 10 fun w => 1 - tents (P0 c) w := by
    simpa using (LipschitzWith.const (1 : ℝ)).sub (lip_tents (P0 c))
  have h4 := h2.min h3
  simp only [max_self] at h4
  exact h4

theorem chi_mem (w : ℂ) : 0 ≤ chi c w ∧ chi c w ≤ 1 := by
  have h1 := tents_mem (P0 c) w
  have h2 := tents_mem (P1 c) w
  exact ⟨le_min (le_max_of_le_left (le_max_left _ _)) (by linarith), (min_le_right _ _).trans (by linarith)⟩

theorem lb_chi : Lb (chi c) := lb_of lip_chi (M := 1) fun w => by
  rw [abs_of_nonneg (chi_mem w).1]; exact (chi_mem w).2

theorem P1_P0 {p p' : ℂ} (hp : p ∈ P1 c) (hp' : p' ∈ P0 c) : p ≠ p' := by
  rintro rfl; exact absurd (mem_P1.1 hp).2 (not_le.2 (mem_P0.1 hp').2)

/-- `χ = 1` near the kept points. -/
theorem chi_P1 {p w : ℂ} (hp : p ∈ P1 c) (h : ‖w - p‖ ≤ 0.15) : chi c w = 1 := by
  have h0 : tents (P0 c) w = 0 := tents_eq_zero fun p' hp' => by
    by_contra h'
    push Not at h'
    exact P1_P0 hp hp' (P_far (mem_P1.1 hp).1 (mem_P0.1 hp').1 (w := w) (by linarith))
  unfold chi
  rw [h0, tents_eq_one hp h, max_eq_right (max_le zero_le_one (min_le_left _ _)), sub_zero, min_self]

/-- `χ = 0` near the dropped points. -/
theorem chi_P0 {p w : ℂ} (hp : p ∈ P0 c) (h : ‖w - p‖ ≤ 0.15) : chi c w = 0 := by
  unfold chi
  rw [tents_eq_one hp h, sub_self]
  exact min_eq_right (le_max_of_le_left (le_max_left _ _))

theorem chi_deep {w : ℂ} (h : 3 / 4 ≤ dep c w) : chi c w = 1 := by
  have h0 : tents (P0 c) w = 0 := tents_eq_zero fun p' hp' => by
    have := abs_le.1 (abs_dep_sub (c := c) w p')
    have := (mem_P0.1 hp').2
    linarith
  unfold chi
  rw [h0, min_eq_left (show (1 : ℝ) ≤ 2 * dep c w by linarith), max_eq_right zero_le_one, sub_zero,
    max_eq_left (tents_mem _ _).2, min_self]

theorem chi_out {w : ℂ} (h : dep c w ≤ -(1 / 4)) : chi c w = 0 := by
  have h0 : tents (P1 c) w = 0 := tents_eq_zero fun p' hp' => by
    have := abs_le.1 (abs_dep_sub (c := c) w p')
    have := (mem_P1.1 hp').2
    linarith
  unfold chi
  rw [h0, min_eq_right (show 2 * dep c w ≤ 1 by linarith), max_eq_left (show 2 * dep c w ≤ 0 by linarith), max_self]
  exact min_eq_left (by linarith [(tents_mem (P0 c) w).2])

theorem norm_grad_chi (w : ℂ) : ‖gradient (chi c) w‖ ≤ 10 := by simpa using X.norm_gradient_le (lip_chi (c := c)) w

theorem grad_chi_near {p w : ℂ} (hp : p ∈ D.P) (h : ‖w - p‖ < 0.15) : gradient (chi c) w = 0 := by
  have ho : ∀ᶠ v in 𝓝 w, ‖v - p‖ < 0.15 :=
    (by fun_prop : Continuous fun v : ℂ => ‖v - p‖).continuousAt.eventually (gt_mem_nhds h)
  by_cases h1 : 0 ≤ dep c p
  · exact gradient_eq_zero_of (c := 1) (ho.mono fun v hv => chi_P1 (mem_P1.2 ⟨hp, h1⟩) hv.le)
  · exact gradient_eq_zero_of (c := 0) (ho.mono fun v hv => chi_P0 (mem_P0.2 ⟨hp, not_le.1 h1⟩) hv.le)

theorem grad_chi_deep {w : ℂ} (h : 3 / 4 < dep c w) : gradient (chi c) w = 0 :=
  gradient_eq_zero_of (c := 1) (((lip_dep (c := c)).continuous.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ hv => chi_deep hv.le)

theorem grad_chi_out {w : ℂ} (h : dep c w < -(1 / 4)) : gradient (chi c) w = 0 :=
  gradient_eq_zero_of (c := 0) (((lip_dep (c := c)).continuous.continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ hv => chi_out hv.le)

theorem chi_core (hF : Fine c) {w : ℂ} (h : chi c w ≠ 0) : w ∈ core c := by
  have h1 : -(1 / 4) < dep c w := by by_contra h'; push Not at h'; exact h (chi_out h')
  obtain ⟨h2, h3⟩ := dep_ge.1 h1.le
  have := hF.hY
  exact ⟨fun s => by linarith [h2 s], fun e => by linarith [h3 e]⟩

theorem chi_supp (hF : Fine c) (w : ℂ) (h : chi c w ≠ 0) : w ∈ recC (-A + 1) (A - 1) 1 (L - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_inner_of_core hF (chi_core hF h)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The cut-off of the trial function -/

theorem lip_th : LipschitzWith 1 (th c) := by
  have h1 (s : Bool) : LipschitzWith 1 fun w => 2 - uu c s w := by
    simpa using (LipschitzWith.const (2 : ℝ)).sub (lip_uu (c := c) s)
  have h2 (e : Bool) : LipschitzWith 1 fun w => vv c e w - Y + 1 := by
    simpa using ((lip_vv (c := c) e).sub (LipschitzWith.const Y)).add (LipschitzWith.const (1 : ℝ))
  have h3 := ((h1 true).min (h1 false)).min ((h2 false).min (h2 true))
  simp only [max_self] at h3
  exact lip_step (by simpa using (LipschitzWith.const (1 : ℝ)).add h3)

theorem th_mem (w : ℂ) : 0 ≤ th c w ∧ th c w ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lb_th : Lb (th c) := lb_of lip_th (M := 1) fun w => by
  rw [abs_of_nonneg (th_mem w).1]; exact (th_mem w).2

theorem th_eq_one {w : ℂ} (h1 : ∀ s, uu c s w ≤ 2) (h2 : ∀ e, Y - 1 ≤ vv c e w) : th c w = 1 := by
  unfold th
  have : 0 ≤ min (min (2 - uu c true w) (2 - uu c false w)) (min (vv c false w - Y + 1) (vv c true w - Y + 1)) :=
    le_min (le_min (by linarith [h1 true]) (by linarith [h1 false])) (le_min (by linarith [h2 false]) (by linarith [h2 true]))
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem th_ne_zero {w : ℂ} (h : th c w ≠ 0) : (∀ s, uu c s w ≤ 3) ∧ ∀ e, Y - 2 ≤ vv c e w := by
  by_contra h'
  apply h
  unfold th
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rw [not_and_or] at h'
  rcases h' with h' | h' <;> push Not at h' <;> obtain ⟨s, hs⟩ := h' <;> cases s <;>
    simp only [min_def] <;> split_ifs <;> linarith

theorem th_core (hF : Fine c) {w : ℂ} (h : th c w ≠ 0) : w ∈ core c := by
  obtain ⟨h1, h2⟩ := th_ne_zero h
  have := hF.hY
  exact ⟨h1, fun e => by linarith [h2 e]⟩

theorem lip_psi (p : ℂ) : LipschitzWith 17 (psi p) := by
  refine lip_step (LipschitzWith.of_dist_le_mul fun w w' => ?_)
  have h := abs_norm_sub_norm_le (w - p) (w' - p)
  rw [sub_sub_sub_cancel_right] at h
  rw [Real.dist_eq, dist_eq_norm, show 3 - ‖w - p‖ / 0.06 - (3 - ‖w' - p‖ / 0.06) = -((‖w - p‖ - ‖w' - p‖) / 0.06) by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 0.06), div_le_iff₀ (by norm_num)]
  have h3 : ((17 : ℝ≥0) : ℝ) = 17 := by norm_num
  rw [h3]; nlinarith [norm_nonneg (w - w')]

theorem psi_mem (p w : ℂ) : 0 ≤ psi p w ∧ psi p w ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lb_psi (p : ℂ) : Lb (psi p) := lb_of (lip_psi p) (M := 1) fun w => by
  rw [abs_of_nonneg (psi_mem p w).1]; exact (psi_mem p w).2

theorem psi_eq_one {p w : ℂ} (h : ‖w - p‖ ≤ 0.12) : psi p w = 1 := by
  unfold psi
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_sub_comm, div_le_iff₀ (by norm_num)]; linarith

theorem psi_eq_zero {p w : ℂ} (h : 0.18 ≤ ‖w - p‖) : psi p w = 0 := by
  unfold psi
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rw [sub_nonpos, le_div_iff₀ (by norm_num)]; linarith

theorem grad_psi_in {p w : ℂ} (h : ‖w - p‖ < 0.12) : gradient (psi p) w = 0 :=
  gradient_eq_zero_of (c := 1) (((by fun_prop : Continuous fun v : ℂ => ‖v - p‖).continuousAt.eventually
    (gt_mem_nhds h)).mono fun _ hv => psi_eq_one hv.le)

theorem grad_psi_out {p w : ℂ} (h : 0.18 < ‖w - p‖) : gradient (psi p) w = 0 :=
  gradient_eq_zero_of (c := 0) (((by fun_prop : Continuous fun v : ℂ => ‖v - p‖).continuousAt.eventually
    (lt_mem_nhds h)).mono fun _ hv => psi_eq_zero hv.le)

theorem norm_grad_psi (p w : ℂ) : ‖gradient (psi p) w‖ ≤ 17 := by simpa using X.norm_gradient_le (lip_psi p) w

end Paper3.SqrtLimit.X.GlueAux
