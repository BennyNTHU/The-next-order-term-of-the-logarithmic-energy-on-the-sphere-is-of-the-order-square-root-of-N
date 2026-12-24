import SqrtLimit.X.Glue.Select
import SqrtLimit.X.Glue.Shift

/-!
# Node X7, part 21: the shape of the block

`SS_ok`: the set of the block contains what the energy needs. `side_iff`: in the windows `1, …, win − 2` the sides of the
block are sides of the window lattices. `shape`: the `Shape` in the coordinates of the block.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open Paper3.SqrtUpper (rhoOf hexAt triLattice)

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The set of a choice. -/
def Sc (ch : Choice c) : Set ℂ := SS c ch.tT ch.tB

theorem mem_Sc {ch : Choice c} {w : ℂ} : w ∈ Sc ch ↔ (w ∈ core c ∨ ∃ t ∈ US c, w ∈ hx c t) ∨
    (∃ s, ∃ j < c.win - 1, w ∈ Tb c s j (ch.tT s j)) ∨ ∃ e, ∃ k < nc c, w ∈ Bb c e k (ch.tB e k) := mem_SS

theorem Sc_bounds (hF : Fine c) {ch : Choice c} {w : ℂ} (hw : w ∈ Sc ch) : (∀ s, uu c s w < 7) ∧ ∀ e, 3 < vv c e w := by
  have hY := hF.hY
  rcases mem_Sc.1 hw with (h | ⟨t, ht, h⟩) | ⟨s, j, hj, h⟩ | ⟨e, k, hk, h⟩
  · exact ⟨fun s => by linarith [h.1 s], fun e => by linarith [h.2 e]⟩
  · obtain ⟨a1, a2⟩ := uu_lt_of_used hF ht h
    exact ⟨fun s => by linarith [a1 s], fun e => by linarith [a2 e]⟩
  · refine ⟨fun s' => ?_, fun e => by linarith [Tb_mem hF hj h e]⟩
    by_cases hs : s' = s
    · subst hs; linarith [h.2.1, (ch.tT_mem s' j).2]
    · have := uu_other hF hs w; linarith [h.1]
  · refine ⟨fun s => by linarith [Bb_x hF hk h s], fun e' => ?_⟩
    have a1 := h.2.2.1
    have a2 := h.2.2.2
    by_cases he : e' = e
    · subst he; linarith [(ch.tB_mem e' k).2]
    · have hv := vv_add (c := c) w
      have hhg := hh_ge hF
      have := hF.hR
      have := R_pos hF
      cases e <;> cases e' <;> first | exact absurd rfl he | linarith

theorem Sc_inner (hF : Fine c) (ch : Choice c) : Sc ch ⊆ inner A L := fun w hw => by
  obtain ⟨h1, h2⟩ := Sc_bounds hF hw
  exact mem_inner hF (fun s => by linarith [h1 s]) fun e => by linarith [h2 e]

theorem isClosed_core : IsClosed (core c) := by
  have : core c = (⋂ s, {w | uu c s w ≤ 3}) ∩ ⋂ e, {w | 4 ≤ vv c e w} := by ext w; simp [core]
  rw [this]
  exact (isClosed_iInter fun s => isClosed_le (continuous_uu s) continuous_const).inter
    (isClosed_iInter fun e => isClosed_le continuous_const (continuous_vv e))

theorem Sc_meas (ch : Choice c) : MeasurableSet (Sc ch) := by
  unfold Sc SS
  refine ((isClosed_core.measurableSet.union ?_).union ?_).union ?_
  · exact (US c).measurableSet_biUnion fun t _ => measurableSet_hx t
  · exact MeasurableSet.iUnion fun s => (Finset.range _).measurableSet_biUnion fun j _ => (isOpen_sbox _ _ _ _ _).measurableSet
  · exact MeasurableSet.iUnion fun e => (Finset.range _).measurableSet_biUnion fun k _ => (isOpen_Bb _ _ _).measurableSet

theorem Tb_sub (s : Bool) (j : ℕ) {t t' : ℝ} (h : t ≤ t') : Tb c s j t ⊆ Tb c s j t' := fun _ hw =>
  ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩

theorem Sc_ok (hF : Fine c) (ch : Choice c) : SetOK c ch.Q (Sc ch) where
  meas := Sc_meas ch
  bdd := (isBounded_recC _ _ _ _).subset (Sc_inner hF ch)
  core_sub := fun _ h => mem_Sc.2 (Or.inl (Or.inl h))
  hx_sub := fun t ht _ h => mem_Sc.2 (Or.inl (Or.inr ⟨t, ht, h⟩))
  new_sub := fun q hq w hw => by
    rcases ch.place q hq with ⟨s, j, hj, h⟩ | ⟨e, k, hk, h⟩
    · exact mem_Sc.2 (Or.inr (Or.inl ⟨s, j, hj, Tb_sub s j (ch.tT_mem s j).1 (h hw)⟩))
    · exact mem_Sc.2 (Or.inr (Or.inr ⟨e, k, hk, Bb_sub e k (ch.tB_mem e k).1 (h hw)⟩))

/-- All hexagons of the zone lie in the block. -/
theorem ZZ_Sc (hF : Fine c) (ch : Choice c) {t : Bool × ℂ} (ht : t ∈ ZZ c) : hx c t ⊆ Sc ch := by
  by_cases hu : t ∈ US c
  · exact (Sc_ok hF ch).hx_sub t hu
  · intro w hw
    have hp := P1_sub (ZZ_P1 ht hu hF)
    have h1 := hx_norm hF hw
    have := hF.hY
    refine (Sc_ok hF ch).core_sub ⟨fun s => ?_, fun e => by linarith [hx_vv hF ht hw e]⟩
    have := abs_le.1 (abs_uu_sub (c := c) s w t.2); linarith [hp.1 s]

/-! ## The sides -/

theorem side_iff (hF : Fine c) (ch : Choice c) (s : Bool) {i : Fin c.win} (hi0 : (i : ℕ) ≠ 0) (hi1 : (i : ℕ) ≠ c.win - 1) {w : ℂ}
    (h1 : 3 ≤ uu c s w) (h2 : (i : ℝ) * R + 4 ≤ vv c false w) (h3 : vv c false w ≤ ((i : ℝ) + 1) * R - 4) :
    w ∈ Sc ch ↔ ∃ l ∈ Lat (al c s i) (oo c s i), uu c s l < 5 ∧ w ∈ hexCell (al c s i) l := by
  have hη := hF.hη
  have hY := hF.hY
  have hR := R_pos hF
  have hR' := hF.hR
  have hil := i.2
  have hi2 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
  have hi3 : ((i : ℕ) : ℝ) + 2 ≤ c.win := by exact_mod_cast (by omega : (i : ℕ) + 2 ≤ c.win)
  have hv := vv_add (c := c) w
  have hv1 : R + 4 ≤ vv c false w := by nlinarith
  have hv2 : R + 4 ≤ vv c true w := by unfold hh at hv; nlinarith
  have hrow (e) : R + 4 ≤ vv c e w := by cases e <;> assumption
  constructor
  · intro hw
    rcases mem_Sc.1 hw with (h | ⟨t, ht, h⟩) | ⟨s', j, hj, h⟩ | ⟨e, k, hk, h⟩
    · obtain ⟨l, hl, hwl⟩ := exists_hexCell (al c s i) (oo c s i) w
      have a1 := abs_le.1 (abs_uu_sub (c := c) s w l)
      have := hexCell_norm hwl
      exact ⟨l, hl, by linarith [h.1 s], hwl⟩
    · have hZ := US_sub ht
      have b1 := hx_norm hF h
      have b2 (e) := abs_le.1 (abs_vv_sub (c := c) e w t.2)
      have b3 := abs_le.1 (abs_uu_sub (c := c) t.1 w t.2)
      have b4 : t.1 = s := by
        by_contra hne
        have := uu_other hF hne w
        have := (ZZ_uu hF hZ).1
        linarith
      have b5 : iw c t.2 = i := Fin.ext (iw_eq hF (by linarith [(b2 true).2]) (by linarith [(b2 false).2])
        (by linarith [(b2 false).1]))
      have b6 := ZZ_lat hF hZ
      have b7 := (mem_ZZ.1 hZ).2.2.2
      have b8 : w ∈ hexCell (an c t) (ct c t) := h
      unfold an ot at b6
      unfold an at b8
      rw [b4, b5] at b6 b8
      rw [b4] at b7
      exact ⟨ct c t, b6, b7, b8⟩
    · exfalso
      obtain ⟨-, -, h4, h5⟩ := h
      rcases Nat.lt_or_ge j i with hlt | hge
      · have : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
        nlinarith
      · have : ((i : ℕ) : ℝ) ≤ j := by exact_mod_cast hge
        nlinarith
    · exfalso; linarith [h.2.2.2, hrow e]
  · rintro ⟨l, hl, hlu, hwl⟩
    have k1 := hexCell_norm hwl
    have a1 := abs_le.1 (abs_uu_sub (c := c) s w l)
    have a2 := abs_le.1 (abs_vv_sub (c := c) false w l)
    obtain ⟨p, hp, h6, h7⟩ := exists_partner hF hl (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
    have h8 : ‖w - p‖ ≤ 0.861 := by
      rw [show w - p = (w - l) - (p - l) by ring]; exact (norm_sub_le _ _).trans (by linarith)
    have a3 (e) := abs_le.1 (abs_vv_sub (c := c) e w p)
    have a4 := abs_le.1 (abs_uu_sub (c := c) s w p)
    have hiw : iw c p = i := Fin.ext (iw_eq hF (by linarith [(a3 true).2]) (by linarith [(a3 false).2])
      (by linarith [(a3 false).1]))
    have hct : ct c (s, p) = l := by unfold ct; simp only [hiw]; exact h7
    have hZ : (s, p) ∈ ZZ c := mem_ZZ.2 ⟨hp, fun e => by simp only; linarith [hrow e, (a3 e).2], by simp only; linarith, by
      rw [hct]; exact hlu⟩
    have hU : (s, p) ∈ US c := mem_US.2 ⟨hZ, by simp only; linarith⟩
    refine (Sc_ok hF ch).hx_sub _ hU ?_
    have : hx c (s, p) = hexCell (al c s i) l := by unfold hx an; rw [hct]; simp only [hiw]
    rwa [this]

/-- The definition of `hexLeft`, `hexRight` in terms of the lattice. -/
theorem hex_iff (b α : ℝ) (o z : ℂ) (Pr : ℂ → Prop) :
    (∃ p ∈ triLattice (rhoOf 1) 0, Pr (sh (-b) o + Complex.exp (α * Complex.I) * p) ∧
      Complex.exp (-(α * Complex.I)) * (z - sh (-b) o) ∈ hexAt 1 p) ↔
      ∃ l ∈ Lat α o, Pr (sh (-b) l) ∧ sh b z ∈ hexCell α l := by
  have key : ∀ p : ℂ, Complex.exp (-(α * Complex.I)) * (z - sh (-b) o) ∈ hexAt 1 p ↔
      sh b z ∈ hexCell α (o + Complex.exp (α * Complex.I) * p) := fun p => by
    have e : (Complex.exp (-(α * Complex.I)) * (z - sh (-b) o) - p) =
        Complex.exp (-(α * Complex.I)) * (sh b z - (o + Complex.exp (α * Complex.I) * p)) - 0 := by
      have h : Complex.exp (-(α * Complex.I)) * Complex.exp (α * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      simp only [sh]; push_cast; linear_combination p * h
    simp only [hexCell, hexAt, mem_setOf_eq, e]
  have e2 : ∀ p : ℂ, sh (-b) o + Complex.exp (α * Complex.I) * p = sh (-b) (o + Complex.exp (α * Complex.I) * p) := fun p => by
    simp only [sh]; ring
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by rwa [← e2], (key p).1 h2⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨p, hp, by rwa [e2], (key p).2 h2⟩

theorem uu_sh (s : Bool) (z : ℂ) : uu c s (sh (bb c) z) = uu c s z := by simp [uu, sh_re]
theorem vv_sh (z : ℂ) : vv c false (sh (bb c) z) = z.im ∧ vv c true (sh (bb c) z) = c.win * R - z.im := by
  constructor
  · simp [vv, sh_im]
  · simp [vv, sh_im, hh]; ring

/-- **The shape of the block.** -/
theorem shape (hF : Fine c) (hm : 0 < m) (hm1 : m ≤ 1) (ch : Choice c) (hQ : FreeQ c ch.Q) : ∃ Sh : Shape,
    Sh.S = sh (bb c) ⁻¹' Sc ch ∧ pt c ch.Q = Sh.pts.image (sh (bb c)) ∧ Sh.pts.card = (pt c ch.Q).card ∧ Sh.win = c.win ∧
      Sh.R = R ∧ Sh.m = m ∧ Sh.βl = βl ∧ Sh.βr = βr ∧ Sh.bad.card ≤ c.bad.card + 2 ∧ Sh.xr - Sh.xl ≤ 2 * A := by
  classical
  have hR := R_pos hF
  have hwin := c.win_pos
  have hwide := c.wide
  let i₀ : Fin c.win := ⟨0, hwin⟩
  let i₁ : Fin c.win := ⟨c.win - 1, by omega⟩
  have hS1 : ∀ z, z ∈ sh (bb c) ⁻¹' Sc ch → c.xl - 7 < z.re ∧ z.re < c.xr + 7 ∧ 3 < z.im ∧ z.im < c.win * R - 3 := fun z hz => by
    obtain ⟨h1, h2⟩ := Sc_bounds hF hz
    have a1 := h1 true
    have a2 := h1 false
    have a3 := h2 false
    have a4 := h2 true
    rw [uu_sh] at a1 a2
    rw [(vv_sh z).1] at a3
    rw [(vv_sh z).2] at a4
    simp only [uu, sg, xs, cond_true, cond_false] at a1 a2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨{ pts := (pt c ch.Q).image (sh (-(bb c)))
            S := sh (bb c) ⁻¹' Sc ch
            win := c.win
            R := R
            m := m
            xl := c.xl - 5
            xr := c.xr + 5
            βl := βl
            βr := βr
            αl := c.αl
            αr := c.αr
            ol := fun i => sh (-(bb c)) (c.ol i)
            or := fun i => sh (-(bb c)) (c.or i)
            bad := c.bad ∪ {i₀, i₁}
            win_pos := hwin
            R_ge := by linarith
            m_pos := hm
            m_le := hm1
            xl_lt := by linarith
            measurableSet_S := (sh_mp _).measurable (Sc_meas ch)
            S_subset := fun z hz => by
              obtain ⟨h1, h2, h3, h4⟩ := hS1 z hz
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩
            S_core := fun z h1 h2 h3 h4 => by
              refine (Sc_ok hF ch).core_sub ⟨fun s => ?_, fun e => ?_⟩
              · rw [uu_sh]; cases s <;> simp only [uu, sg, xs, cond_true, cond_false] <;> linarith
              · cases e
                · rw [(vv_sh z).1]; exact h3
                · rw [(vv_sh z).2]; linarith
            pts_interior := fun p hp => by
              obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
              refine ⟨rr ch.Q p', rr_pos _ _, ?_⟩
              rw [← sh_ball (bb c), sh_neg]
              exact preimage_mono ((balls_S hF hQ (Sc_ok hF ch)).ball_sub p' hp')
            right := fun i hi => ?_
            left := fun i hi => ?_ }, rfl, ?_, Finset.card_image_of_injective _ (sh_inj _), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · -- the right side
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨h0, h1, h2⟩ := hi
    refine ⟨(c.aligned i h0).2, fun z hz1 hz2 hz3 => ?_⟩
    have hs := side_iff hF ch true (i := i) (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)) (w := sh (bb c) z)
      (by rw [uu_sh]; simp only [uu, sg, xs, cond_true]; linarith) (by rw [(vv_sh z).1]; exact hz2) (by rw [(vv_sh z).1]; exact hz3)
    refine hs.trans ((exists_congr fun l => and_congr_right fun _ => and_congr_left fun _ => ?_).trans
      (hex_iff (bb c) (c.αr i) (c.or i) z fun l => l.re < c.xr + 5).symm)
    rw [sh_re]; simp only [uu, sg, xs, cond_true]
    constructor <;> intro h <;> linarith
  · -- the left side
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨h0, h1, h2⟩ := hi
    refine ⟨(c.aligned i h0).1, fun z hz1 hz2 hz3 => ?_⟩
    have hs := side_iff hF ch false (i := i) (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)) (w := sh (bb c) z)
      (by rw [uu_sh]; simp only [uu, sg, xs, cond_false]; linarith) (by rw [(vv_sh z).1]; exact hz2) (by rw [(vv_sh z).1]; exact hz3)
    refine hs.trans ((exists_congr fun l => and_congr_right fun _ => and_congr_left fun _ => ?_).trans
      (hex_iff (bb c) (c.αl i) (c.ol i) z fun l => c.xl - 5 < l.re).symm)
    rw [sh_re]; simp only [uu, sg, xs, cond_false]
    constructor <;> intro h <;> linarith
  · rw [Finset.image_image]
    have : sh (bb c) ∘ sh (-(bb c)) = id := funext fun z => sh_neg _ z
    rw [this, Finset.image_id]
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
  · have := (A_ge hF).1; linarith

end Paper3.SqrtLimit.X.GlueAux
