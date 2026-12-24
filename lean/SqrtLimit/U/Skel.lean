import SqrtLimit.U.SkelSide

/-!
# Node U, (K): `SkeletonProp`

A pattern is turned into regions and arcs. Regions: `(q, b)`, the part of the open square `q` on the right (`b = true`) or
left side of its moved chord (`Nrm`), with the frame `twist (frameQ q) (th b q)`. Arcs: `inl q`, the chord of `q`;
`inr (p, b)`, the piece `b` of the side `p = (q, k)`, where of the two names `p`, `nb p` of a side only one is used (`Sel`).
All arcs are open intervals of great circles; `exists_skeleton` (`SkelRaw`) shortens them.
-/

noncomputable section

open Metric Set Real Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Skel

open SphericalLogEnergy CubeMis
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat

/-! ## Regions -/

section

variable (P : Pattern) (s : ℝ)

/-- The region `(q, b)`. -/
def Om (x : Sq P.J × Bool) : Set Point := {y | (y : Space) ∈ sqo x.1 ∧ ⟪(y : Space), sN x.2 (Nrm P s x.1)⟫_ℝ < 0}

/-- Its frame. -/
def Hf (x : Sq P.J × Bool) : Frame := twist (frameQ x.1) (th P x.2 x.1)

/-- The great circle of the moved chord of `q` meets the open square. -/
def Meets (q : Sq P.J) : Prop := ∃ x : Space, ‖x‖ = 1 ∧ ⟪x, Nrm P s q⟫_ℝ = 0 ∧ x ∈ sqo q

/-- The properties of the frame of the chord. -/
def CFspec (q : Sq P.J) (F : Frame) : Prop := F.w = -(‖Nrm P s q‖⁻¹ • Nrm P s q) ∧
  ∀ x : Space, ‖x‖ = 1 → ⟪x, Nrm P s q⟫_ℝ = 0 → Closed q x → ∃ t ∈ Ioo (-1 : ℝ) 1, x = arc F t

open Classical in
/-- The frame of the chord. -/
def CF (q : Sq P.J) : Frame := if h : ∃ F, CFspec P s q F then h.choose else frameQ q

/-- The parameters of the chord. -/
def Tc (q : Sq P.J) : Set ℝ := ⋂ k, HS (CF P s q) (S q k).w

/-- One name for each side. -/
def Sel (p : Sq P.J × Fin 4) : Prop := Fintype.equivFin (Sq P.J) p.1 < Fintype.equivFin (Sq P.J) (nb p).1

/-- The names of the arcs. -/
abbrev Ix := Sq P.J ⊕ ((Sq P.J × Fin 4) × (Bool × Bool))

def Valid : Ix P → Prop
  | .inl q => Meets P s q
  | .inr x => Sel P x.1 ∧ (Ts P s x.1 x.2).Nonempty

def Fr : Ix P → Frame
  | .inl q => CF P s q
  | .inr x => S x.1.1 x.1.2

def TT : Ix P → Set ℝ
  | .inl q => Tc P s q
  | .inr x => Ts P s x.1 x.2

def lf : Ix P → Sq P.J × Bool
  | .inl q => (q, false)
  | .inr x => ((nb x.1).1, x.2.2)

def rt : Ix P → Sq P.J × Bool
  | .inl q => (q, true)
  | .inr x => (x.1.1, x.2.1)

end

variable {P : Pattern} {s : ℝ}

theorem mem_Tc {q : Sq P.J} {t : ℝ} : t ∈ Tc P s q ↔ t ∈ Ioo (-1 : ℝ) 1 ∧ arc (CF P s q) t ∈ sqo q := by
  rw [mem_sqo_iff]
  simp only [Tc, HS, mem_iInter, mem_setOf_eq]
  exact ⟨fun h => ⟨(h 0).1, fun k => (h k).2⟩, fun h k => ⟨h.1, h.2 k⟩⟩

theorem CF_spec {q : Sq P.J} (hN : Nrm P s q ≠ 0) (h : Meets P s q) : CFspec P s q (CF P s q) := by
  obtain ⟨x, h1, h2, h3⟩ := h
  have hex : ∃ F, CFspec P s q F := exists_chordFrame q hN ⟨x, h1, h2, closed_of_sqo h3⟩
  rw [CF, dif_pos hex]
  exact hex.choose_spec

theorem arc_CF {q : Sq P.J} (hN : Nrm P s q ≠ 0) (h : Meets P s q) (t : ℝ) :
    ⟪arc (CF P s q) t, Nrm P s q⟫_ℝ = 0 := by
  have h1 := inner_arc_w (CF P s q) t
  rw [(CF_spec hN h).1, inner_neg_right, inner_smul_right, neg_eq_zero, mul_eq_zero] at h1
  exact h1.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hN))

theorem Meets_chord {q : Sq P.J} (h : Meets P s q) : ∃ c, P.chord q = some c := by
  obtain ⟨x, h1, h2, h3⟩ := h
  cases hc : P.chord q with
  | none =>
    rw [Nrm_none hc] at h2
    exact absurd h2 (inner_centre_pos h1 (closed_of_sqo h3)).ne'
  | some c => exact ⟨c, rfl⟩

theorem TT_nonempty (hN : ∀ q, Nrm P s q ≠ 0) {i : Ix P} (h : Valid P s i) : (TT P s i).Nonempty := by
  rcases i with q | x
  · obtain ⟨x, h1, h2, h3⟩ := id h
    obtain ⟨t, ht, rfl⟩ := (CF_spec (hN q) h).2 x h1 h2 (closed_of_sqo h3)
    exact ⟨t, mem_Tc.mpr ⟨ht, h3⟩⟩
  · exact h.2

theorem TT_open (i : Ix P) : IsOpen (TT P s i) := by
  rcases i with q | x
  · exact isOpen_iInter_of_finite fun _ => isOpen_HS _ _
  · exact isOpen_Ts _ _ _

theorem TT_conn (i : Ix P) : (TT P s i).OrdConnected := by
  rcases i with q | x
  · exact ordConnected_iInter fun _ => ordConnected_HS _ _
  · exact ordConnected_Ts _ _ _

theorem TT_sub (i : Ix P) : TT P s i ⊆ Ioo (-1) 1 := by
  rcases i with q | x
  · exact fun t ht => (mem_Tc.mp ht).1
  · exact Ts_sub _ _ _

/-! ## The two sides of an arc -/

theorem eventually_re (t : ℝ) : ∀ᶠ z : ℂ in 𝓝 ((t : ℂ) * Complex.I), |z.re| < 1 := by
  have hc : Continuous fun z : ℂ => |z.re| := by fun_prop
  exact (hc.tendsto _).eventually_lt_const (by simp)

theorem eventually_inner {F : Frame} {t : ℝ} {n : Space} (h : ⟪arc F t, n⟫_ℝ < 0) :
    ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), ⟪wallChart F z, n⟫_ℝ < 0 := by
  have hc : Continuous fun z : ℂ => ⟪wallChart F z, n⟫_ℝ := (continuous_wall F).inner continuous_const
  exact (hc.tendsto _).eventually_lt_const h

theorem chord_sides {q : Sq P.J} (hN : Nrm P s q ≠ 0) (h : Meets P s q) {t : ℝ} (ht : t ∈ Tc P s q) :
    ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I),
      (z.re < 0 → ∃ y ∈ Om P s (q, false), (y : Space) = wallChart (CF P s q) z) ∧
      (0 < z.re → ∃ y ∈ Om P s (q, true), (y : Space) = wallChart (CF P s q) z) := by
  have h1 := (mem_Tc.mp ht).2
  have h2 : ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), wallChart (CF P s q) z ∈ sqo q := by
    simp only [mem_sqo_iff] at h1 ⊢
    rw [eventually_all]
    exact fun k => eventually_inner (h1 k)
  filter_upwards [eventually_re t, h2] with z hz hz2
  have hn := norm_wall (CF P s q) hz
  have hw := inner_wall_w (CF P s q) z
  have hN0 : 0 < ‖Nrm P s q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hN)
  rw [(CF_spec hN h).1, inner_neg_right, inner_smul_right, neg_inj] at hw
  refine ⟨fun hre => ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨hz2, ?_⟩, rfl⟩,
    fun hre => ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨hz2, ?_⟩, rfl⟩⟩
  · refine (sN_false _ _).mpr (neg_of_mul_neg_right ?_ hN0.le)
    rw [hw]; exact hre
  · refine (sN_true _ _).mpr (pos_of_mul_pos_right ?_ hN0.le)
    rw [hw]; exact hre

theorem side_sides {p : Sq P.J × Fin 4} {b : Bool × Bool} {t : ℝ} (ht : t ∈ Ts P s p b) :
    ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I),
      (z.re < 0 → ∃ y ∈ Om P s ((nb p).1, b.2), (y : Space) = wallChart (S p.1 p.2) z) ∧
      (0 < z.re → ∃ y ∈ Om P s (p.1, b.1), (y : Space) = wallChart (S p.1 p.2) z) := by
  obtain ⟨-, h1, h2, h3⟩ := mem_Ts.mp ht
  have h1' := nb_openSide (norm_arc _ _) h1
  have e1 : ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), ∀ j, j ≠ p.2 → ⟪wallChart (S p.1 p.2) z, (S p.1 j).w⟫_ℝ < 0 := by
    rw [eventually_all]
    intro j
    rw [eventually_imp_distrib_left]
    exact fun hj => eventually_inner (h1.2 j hj)
  have e2 : ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), ∀ j, j ≠ (nb p).2 →
      ⟪wallChart (S p.1 p.2) z, (S (nb p).1 j).w⟫_ℝ < 0 := by
    rw [eventually_all]
    intro j
    rw [eventually_imp_distrib_left]
    exact fun hj => eventually_inner (h1'.2 j hj)
  filter_upwards [eventually_re t, e1, e2, eventually_inner h2, eventually_inner h3] with z hz g1 g2 g3 g4
  have hn := norm_wall (S p.1 p.2) hz
  have hw := inner_wall_w (S p.1 p.2) z
  refine ⟨fun hre => ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨(mem_sqo_iff _ _).mpr fun j => ?_, g4⟩, rfl⟩,
    fun hre => ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨(mem_sqo_iff _ _).mpr fun j => ?_, g3⟩, rfl⟩⟩
  · by_cases hj : j = (nb p).2
    · rw [hj, (nb_spec p).2.1, inner_neg_right, hw, neg_neg]; exact hre
    · exact g2 j hj
  · by_cases hj : j = p.2
    · rw [hj, hw]; linarith
    · exact g1 j hj

/-! ## Different arcs are disjoint -/

theorem Sel_nb {p : Sq P.J × Fin 4} (h : ¬ Sel P p) : Sel P (nb p) := by
  unfold Sel at *
  rw [nb_nb]
  refine lt_of_le_of_ne (not_lt.mp h) fun e => (nb_spec p).1 ?_
  exact (Fintype.equivFin (Sq P.J)).injective e

theorem arcs_ne {i i' : Ix P} (hi : Valid P s i) (hi' : Valid P s i') (hne : i ≠ i')
    {t t' : ℝ} (ht : t ∈ TT P s i) (ht' : t' ∈ TT P s i') : arc (Fr P s i) t ≠ arc (Fr P s i') t' := by
  intro e
  rcases i with q | ⟨p, b⟩ <;> rcases i' with q' | ⟨p', b'⟩ <;> simp only [Fr, TT] at e ht ht'
  · have h1 := (mem_Tc.mp ht).2
    have h2 := (mem_Tc.mp ht').2
    rw [e] at h1
    exact hne (by rw [sqo_unique h1 h2])
  · have h1 := (mem_Tc.mp ht).2
    have h2 := (mem_Ts.mp ht').2.1
    rw [← e] at h2
    exact sqo_openSide h1 h2
  · have h1 := (mem_Tc.mp ht').2
    have h2 := (mem_Ts.mp ht).2.1
    rw [e] at h2
    exact sqo_openSide h1 h2
  · obtain ⟨-, h1, h2, h3⟩ := mem_Ts.mp ht
    obtain ⟨-, h1', h2', h3'⟩ := mem_Ts.mp ht'
    rw [← e] at h1' h2' h3'
    rcases openSide_unique (norm_arc _ _) h1 h1' with h | h
    · subst h
      exact hne (by rw [show b = b' from Prod.ext (sN_unique h2 h2') (sN_unique h3 h3')])
    · have a1 := hi.1
      have a2 := hi'.1
      simp only [Sel] at a1 a2
      rw [h, nb_nb] at a2
      exact lt_asymm a1 a2

/-! ## The arcs and regions cover the sphere -/

theorem cover_all (hN : ∀ q, Nrm P s q ≠ 0) (h0 : ∀ q k, ⟪sPt q k 0, Nrm P s q⟫_ℝ ≠ 0) (y : Point) :
    (∃ x, y ∈ Om P s x) ∨ ∃ i, Valid P s i ∧ ∃ t ∈ closure (TT P s i), (y : Space) = arc (Fr P s i) t := by
  have hy : ‖(y : Space)‖ = 1 := by simp
  obtain ⟨q, hq⟩ := exists_closed (J := P.J) hy
  rcases closed_cases hq with h | ⟨k, hk⟩
  · by_cases hz : ⟪(y : Space), Nrm P s q⟫_ℝ = 0
    · have hm : Meets P s q := ⟨y, hy, hz, h⟩
      obtain ⟨t, ht, e⟩ := (CF_spec (hN q) hm).2 y hy hz hq
      exact Or.inr ⟨.inl q, hm, t, subset_closure (mem_Tc.mpr ⟨ht, by rw [← e]; exact h⟩), e⟩
    · obtain ⟨b, hb⟩ := sN_exists hz
      exact Or.inl ⟨(q, b), h, hb⟩
  · right
    have key : ∀ p : Sq P.J × Fin 4, Sel P p → ∀ t ∈ Icc (-1 : ℝ) 1, (y : Space) = sPt p.1 p.2 t →
        ∃ i, Valid P s i ∧ ∃ t ∈ closure (TT P s i), (y : Space) = arc (Fr P s i) t := by
      intro p hp t ht e
      have h2 : ⟪sPt p.1 p.2 0, Nrm P s (nb p).1⟫_ℝ ≠ 0 := by
        obtain ⟨-, -, ς, -, hs⟩ := nb_spec p
        have := hs 0
        rw [mul_zero] at this
        rw [← this]; exact h0 _ _
      obtain ⟨b, hb⟩ := cover_side (h0 p.1 p.2) h2 ht
      refine ⟨.inr (p, b), ⟨hp, ?_⟩, _, hb, by rw [e, sPt_eq_arc]; rfl⟩
      exact closure_nonempty_iff.mp ⟨_, hb⟩
    obtain ⟨t, ht, e⟩ := closedSide_param hy hq hk
    by_cases hs : Sel P (q, k)
    · exact key _ hs t ht e
    · obtain ⟨t', ht', e'⟩ := nb_sPt (q, k) ht
      exact key _ (Sel_nb hs) t' ht' (e.trans e')

/-! ## The chord blocks fit -/

theorem relAng_chord {q : Sq P.J} (hN : Nrm P s q ≠ 0) (h : Meets P s q) {c : Chord q} (hc : P.chord q = some c)
    (θ : ℝ) : ∃ k : ℤ, relAng (CF P s q) (twist (frameQ q) θ) = θ - angleIn (frameQ q) c.n + 2 * π * k := by
  have hN0 : 0 < ‖Nrm P s q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hN)
  have hw := (CF_spec hN h).1
  have ha : angleIn (frameQ q) (-(CF P s q).w) = angleIn (frameQ q) c.n := by
    rw [hw, neg_neg, angleIn_smul _ _ hN0, Nrm_some hc, angleIn_add_u]
  rw [← ha]
  refine relAng_twist _ _ _ fun hz => ?_
  rw [hw, neg_neg, Hol.zE_smul, mul_eq_zero] at hz
  have hz' : Hol.zE (frameQ q) (Nrm P s q) = 0 := hz.resolve_left (by exact_mod_cast hN0.ne')
  obtain ⟨x, h1, h2, h3⟩ := h
  have hv : ⟪Nrm P s q, (frameQ q).v⟫_ℝ = 0 := congrArg Complex.re hz'
  have hw' : ⟪Nrm P s q, (frameQ q).w⟫_ℝ = 0 := congrArg Complex.im hz'
  have e := (frameQ q).expand (Nrm P s q)
  rw [hv, hw', zero_smul, zero_smul, add_zero, add_zero] at e
  have h4 := inner_centre_pos h1 (closed_of_sqo h3)
  rw [e, inner_smul_right, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · rw [h2, zero_smul] at e; exact hN e
  · exact h4.ne' h2

/-! ## The raw skeleton of a pattern -/

/-- The properties of a block chosen on the piece `b` of the side `p`. -/
def Fits (P : Pattern) (m₁ Λ : ℝ) (p : Sq P.J × Fin 4) (b : Bool × Bool) (B : Block) : Prop :=
  misor (relAng (S p.1 p.2) (Hf P (p.1, b.1)) - B.βr - 3 * B.m) ≤ 21 / 20 * B.m ∧
  misor (relAng (S p.1 p.2) (Hf P ((nb p).1, b.2)) - B.βl - 3 * B.m) ≤ 21 / 20 * B.m ∧
  B.m ≤ m₁ ∧ Λ * (1 / 4) ^ P.J ≤ B.m

/-- The blocks. -/
def bk (P : Pattern) (o : (Sq P.J × Fin 4) → (Bool × Bool) → Option Block) : Ix P → Option Block
  | .inl q => (P.chord q).map Chord.block
  | .inr x => o x.1 x.2

theorem near_centre {q : Sq P.J} {y : Point} (h : (y : Space) ∈ sqo q) :
    ‖(y : Space) - (frameQ q).u‖ ≤ 3 / 2 * (1 / 2) ^ P.J := by
  have hy : ‖(y : Space)‖ = 1 := by simp
  have h1 := dist_centre_sq ((mem_cellS_iff q hy).mpr (closed_of_sqo h))
  rw [norm_sub_rev] at h1
  refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
  rw [mul_pow, ← pow_mul, mul_comm P.J 2, pow_mul]
  have : (0 : ℝ) ≤ (1 / 4) ^ P.J := by positivity
  linarith

/-- **The raw skeleton.** -/
theorem exists_raw (hN : ∀ q, Nrm P s q ≠ 0) (h0 : ∀ q k, ⟪sPt q k 0, Nrm P s q⟫_ℝ ≠ 0) {m₁ Λ : ℝ}
    (hm : ∀ q, ∀ c ∈ P.chord q, c.block.m ≤ m₁ ∧ Λ * (1 / 4) ^ P.J ≤ c.block.m)
    (o : (Sq P.J × Fin 4) → (Bool × Bool) → Option Block) (ho : ∀ p b, ∀ B ∈ o p b, Fits P m₁ Λ p b B) :
    ∃ w : Raw (Sq P.J × Bool) {i : Ix P // Valid P s i}, w.Good P.J m₁ Λ ∧
      (∀ i, w.b i - w.a i = volume.real (TT P s i.1)) ∧ ∀ i, w.blk i = bk P o i.1 := by
  have hex : ∀ i : {i : Ix P // Valid P s i}, ∃ a b, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ TT P s i.1 = Ioo a b := fun i =>
    exists_Ioo (TT_open _) (TT_conn _) (TT_sub _) (TT_nonempty hN i.2)
  choose a b h1 h2 h3 h4 using hex
  refine ⟨⟨Om P s, Hf P, fun i => Fr P s i.1, a, b, fun i => lf P i.1, fun i => rt P i.1, fun i => bk P o i.1⟩,
    ?_, ?_, fun _ => rfl⟩
  · constructor
    · intro x
      exact ((isOpen_sqo x.1).preimage continuous_subtype_val).inter
        (isOpen_lt (f := fun y : Point => ⟪(y : Space), sN x.2 (Nrm P s x.1)⟫_ℝ)
          (continuous_subtype_val.inner continuous_const) continuous_const)
    · rintro ⟨q, b⟩ ⟨q', b'⟩ hne
      rw [Set.disjoint_left]
      rintro y ⟨g1, g2⟩ ⟨g3, g4⟩
      have := sqo_unique g1 g3
      simp only at this
      subst this
      have e : b = b' := sN_unique g2 g4
      exact hne (by rw [e])
    · exact fun x y hy => near_centre hy.1
    · exact h1
    · exact h2
    · exact h3
    · rintro ⟨i, hi⟩ t ht
      simp only at ht ⊢
      rw [← h4] at ht
      rcases i with q | x
      · exact chord_sides (hN q) hi ht
      · exact side_sides ht
    · rintro i i' hne t ht t' ht'
      simp only at ht ht'
      rw [← h4] at ht ht'
      exact arcs_ne i.2 i'.2 (fun e => hne (Subtype.ext e)) ht ht'
    · intro y
      rcases cover_all hN h0 y with h | ⟨i, hi, t, ht, e⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨i, hi⟩, t, ?_⟩
        rw [h4 ⟨i, hi⟩, closure_Ioo (h2 _).ne] at ht
        exact ⟨ht.1, ht.2, e⟩
    · rintro ⟨i, hi⟩ B hB
      rcases i with q | ⟨p, b⟩
      · obtain ⟨c, hc⟩ := Meets_chord hi
        have : B = c.block := by simpa [bk, hc, eq_comm] using hB
        subst this
        obtain ⟨k, hk⟩ := relAng_chord (hN q) hi hc (P.θr q)
        have := (P.fit q c hc).1
        change misor (relAng (CF P s q) (twist (frameQ q) (P.θr q)) - _ - _) ≤ _
        rw [hk, show P.θr q - angleIn (frameQ q) c.n + 2 * π * k - c.block.βr - 3 * c.block.m =
          P.θr q - angleIn (frameQ q) c.n - c.block.βr - 3 * c.block.m + 2 * π * k by ring, misor_add_two_pi]
        linarith [c.block.m_pos]
      · exact (ho p b B hB).1
    · rintro ⟨i, hi⟩ B hB
      rcases i with q | ⟨p, b⟩
      · obtain ⟨c, hc⟩ := Meets_chord hi
        have : B = c.block := by simpa [bk, hc, eq_comm] using hB
        subst this
        obtain ⟨k, hk⟩ := relAng_chord (hN q) hi hc (P.θl q)
        have := (P.fit q c hc).2
        change misor (relAng (CF P s q) (twist (frameQ q) (P.θl q)) - _ - _) ≤ _
        rw [hk, show P.θl q - angleIn (frameQ q) c.n + 2 * π * k - c.block.βl - 3 * c.block.m =
          P.θl q - angleIn (frameQ q) c.n - c.block.βl - 3 * c.block.m + 2 * π * k by ring, misor_add_two_pi]
        linarith [c.block.m_pos]
      · exact (ho p b B hB).2.1
    · rintro ⟨i, hi⟩ B hB
      rcases i with q | ⟨p, b⟩
      · obtain ⟨c, hc⟩ := Meets_chord hi
        have : B = c.block := by simpa [bk, hc, eq_comm] using hB
        subst this
        exact (hm q c hc).1
      · exact (ho p b B hB).2.2.1
    · rintro ⟨i, hi⟩ B hB
      rcases i with q | ⟨p, b⟩
      · obtain ⟨c, hc⟩ := Meets_chord hi
        have : B = c.block := by simpa [bk, hc, eq_comm] using hB
        subst this
        exact (hm q c hc).2
      · exact (ho p b B hB).2.2.2
  · intro i
    simp only
    rw [h4 i, Real.volume_real_Ioo_of_le (h2 i).le]

/-! ## Lengths and costs -/

/-- The length of a moved chord. -/
theorem vol_chord {q : Sq P.J} (hN : Nrm P s q ≠ 0) (h : Meets P s q) {c : Chord q} (hc : P.chord q = some c)
    {ε : ℝ} (hang : ∀ x y : Space, ‖x‖ = 1 → Closed q x → ‖y‖ = 1 → Closed q y →
      ⟪x, c.n + s • (frameQ q).u⟫_ℝ = 0 → ⟪y, c.n + s • (frameQ q).u⟫_ℝ = 0 →
      InnerProductGeometry.angle x y ≤ c.len + ε) : volume.real (Tc P s q) ≤ c.len + ε := by
  obtain ⟨x, h1, h2, h3⟩ := id h
  obtain ⟨t₀, ht₀, e⟩ := (CF_spec hN h).2 x h1 h2 (closed_of_sqo h3)
  have hne : (Tc P s q).Nonempty := ⟨t₀, mem_Tc.mpr ⟨ht₀, by rw [← e]; exact h3⟩⟩
  obtain ⟨a, b, ha, hab, hb, hT⟩ := exists_Ioo (TT_open (s := s) (.inl q)) (TT_conn (.inl q)) (TT_sub (.inl q)) hne
  change Tc P s q = _ at hT
  rw [hT, Real.volume_real_Ioo_of_le hab.le]
  refine length_le (F := CF P s q) ha hab hb fun t ht t' ht' => ?_
  rw [← hT] at ht ht'
  refine hang _ _ (norm_arc _ _) (closed_of_sqo (mem_Tc.mp ht).2) (norm_arc _ _) (closed_of_sqo (mem_Tc.mp ht').2)
    ?_ ?_ <;> rw [← Nrm_some hc] <;> exact arc_CF hN h _

/-- `h(mis)` on the side `p`. -/
def cr (P : Pattern) (p : Sq P.J × Fin 4) : ℝ :=
  ∫ t in (-1 : ℝ)..1, hRS (P.mis p.1 (nb p).1 (P.sidePt p.1 p.2 t))

theorem crude_term_nonneg (q q' : Sq P.J) (k : Fin 4) : 0 ≤ ((1 : ℝ) / 2) ^ P.J * ∫ t in (-1 : ℝ)..1,
    (open Classical in if P.sidePt q k t ∈ cellS q' then hRS (P.mis q q' (P.sidePt q k t)) else 0) := by
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_)
  split_ifs
  · exact (hRS_misor _).1
  · exact le_rfl

theorem crude_nonneg (P : Pattern) : 0 ≤ P.crude :=
  Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q' _ => crude_term_nonneg q q' k

theorem sum_cr_le (P : Pattern) : ∑ p, eps P.J * cr P p ≤ P.crude := by
  rw [Fintype.sum_prod_type, Pattern.crude]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => ?_
  have hm : (nb (q, k)).1 ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨(nb_spec (q, k)).1, Finset.mem_univ _⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun q' _ => crude_term_nonneg q q' k) hm)
  change eps P.J * cr P (q, k) = eps P.J * _
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  obtain ⟨t', ht', e⟩ := nb_sPt (q, k) ht
  have : P.sidePt q k t ∈ cellS (nb (q, k)).1 := by
    rw [sidePt_eq, mem_cellS_iff _ (norm_sPt _ _ _)]
    change Closed _ (sPt (q, k).1 (q, k).2 t)
    rw [e]; exact sPt_closed _ _ ht'
  simp only
  rw [if_pos this]

theorem card_side (J : ℕ) : (Fintype.card (Sq J × Fin 4) : ℝ) = 24 * 4 ^ J := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [show (4 : ℝ) ^ J = 2 ^ J * 2 ^ J by rw [← mul_pow]; norm_num]; ring

theorem card_reg (J : ℕ) : (Fintype.card (Sq J × Bool) : ℝ) = 12 * 4 ^ J := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [show (4 : ℝ) ^ J = 2 ^ J * 2 ^ J by rw [← mul_pow]; norm_num]; ring

/-- The misorientation of the skeleton on a piece of a side, from the shared lemma. -/
theorem mis_side (P : Pattern) (p : Sq P.J × Fin 4) (b : Bool × Bool) :
    misor (relAng (S p.1 p.2) (Hf P ((nb p).1, b.2)) - relAng (S p.1 p.2) (Hf P (p.1, b.1))) ≤
      mu P p b + 160 * (1 / 4) ^ P.J := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hx := norm_sPt p.1 p.2 0
  obtain ⟨t', ht', e⟩ := nb_sPt p h0
  have h1 : sPt p.1 p.2 0 ∈ cellS p.1 := (mem_cellS_iff _ hx).mpr (sPt_closed _ _ h0)
  have h2 : sPt p.1 p.2 0 ∈ cellS (nb p).1 := (mem_cellS_iff _ hx).mpr (by rw [e]; exact sPt_closed _ _ ht')
  have h3 := mis_relAng h1 h2 (S p.1 p.2) (by rw [sPt_eq_arc]; exact inner_arc_w _ _) (th P b.1 p.1) (th P b.2 (nb p).1)
  rw [← misor_neg, neg_sub]
  have := (abs_le.mp h3).1
  change _ ≤ misor (tra P p.1 (nb p).1 + th P b.1 p.1 - th P b.2 (nb p).1) + _
  unfold tra Hf
  linarith

/-- The bound of the price of the sides. -/
theorem sides_le {K' κ ε₂ : ℝ} (hK' : 0 ≤ K') (hκ : 0 ≤ κ)
    (hg : ∀ p : Sq P.J × Fin 4, ∫ t in (-1 : ℝ)..1, gs P s p t ≤ cr P p + ε₂) :
    ∑ p : Sq P.J × Fin 4, ∑ b, volume.real (Ts P s p b) *
      (K' * (hRS (mu P p b) + (P.J + 1) * (1 / 4) ^ P.J) + κ) ≤
    K' * P.crude + 24 * 4 ^ P.J * eps P.J * (K' * ε₂ + 8 * κ) + 192 * K' * ((P.J + 1) / 2 ^ P.J) := by
  have hε := eps_pos P.J
  set X := ((P.J : ℝ) + 1) * (1 / 4) ^ P.J with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ∀ p : Sq P.J × Fin 4, ∑ b, volume.real (Ts P s p b) * (K' * (hRS (mu P p b) + X) + κ) ≤
      K' * (eps P.J * cr P p) + (K' * (eps P.J * ε₂) + 8 * eps P.J * (K' * X + κ)) := by
    intro p
    have e : ∀ b, volume.real (Ts P s p b) * (K' * (hRS (mu P p b) + X) + κ) =
        K' * (volume.real (Ts P s p b) * hRS (mu P p b)) + volume.real (Ts P s p b) * (K' * X + κ) := by
      intro b; ring
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ b, volume.real (Ts P s p b) * (K' * X + κ) ≤ ∑ _b : Bool × Bool, 2 * eps P.J * (K' * X + κ) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (vol_le_two p b) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left ((side_sum s p).trans (mul_le_mul_of_nonneg_left (hg p) hε.le)) hK'
    have h4 : ∑ _b : Bool × Bool, 2 * eps P.J * (K' * X + κ) = 8 * eps P.J * (K' * X + κ) := by
      simp; ring
    linarith
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_side]
  have h2 := mul_le_mul_of_nonneg_left (sum_cr_le P) hK'
  have h3 : (4 : ℝ) ^ P.J * eps P.J * X = (P.J + 1) / 2 ^ P.J := by
    have a : (4 : ℝ) ^ P.J * (1 / 4) ^ P.J = 1 := by rw [← mul_pow]; norm_num
    rw [hX, eps_eq]
    linear_combination ((P.J : ℝ) + 1) / 2 ^ P.J * a
  have h4 : 24 * (4 : ℝ) ^ P.J * (K' * (eps P.J * ε₂) + 8 * eps P.J * (K' * X + κ)) =
      24 * 4 ^ P.J * eps P.J * (K' * ε₂ + 8 * κ) + 192 * K' * (4 ^ P.J * eps P.J * X) := by ring
  rw [h4, h3]
  linarith

end Paper3.SqrtLimit.U.Skel

namespace Paper3.SqrtLimit.U

open Skel Paper3.SqrtUpper.A Paper3.SqrtUpper.A3

/-- **(K) Skeleton of a pattern.** -/
theorem skeletonProp : SkeletonProp := by
  classical
  intro hF K₁ Λ m₁ hK₁ hΛ hm₁
  obtain ⟨K', hK', hblock⟩ := exists_side_block hF hK₁ hΛ hm₁
  refine ⟨K₁ + 193 * K' + 12 * K₁, min m₁ (1 / (1 + Λ)), by positivity, lt_min hm₁ (by positivity), ?_⟩
  intro P hfine ε hε
  have hεJ := eps_pos P.J
  -- the block conditions of the chords
  have hm : ∀ q, ∀ c ∈ P.chord q, c.block.m ≤ m₁ ∧ Λ * (1 / 4) ^ P.J ≤ c.block.m := by
    intro q c hc
    obtain ⟨h1, h2⟩ := hfine q c hc
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    have h3 : c.block.m * (1 + Λ) ≤ 1 := by
      have := h1.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have h4 := c.block.m_pos
    have h5 := mul_le_mul_of_nonneg_left h2 hΛ
    nlinarith
  -- the small quantities
  set D : Sq P.J → ℝ := fun q => (P.chord q).elim 0 fun c => dens K₁ (some c.block) with hD
  have hD0 : ∀ q, 0 ≤ D q := by
    intro q; simp only [hD]
    cases P.chord q with
    | none => exact le_rfl
    | some c => exact dens_nonneg hK₁ (some c.block)
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ * ∑ q, D q ≤ ε / 3 := by
    have h0 : 0 ≤ ∑ q, D q := Finset.sum_nonneg fun q _ => hD0 q
    refine ⟨ε / 3 / (1 + ∑ q, D q), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, 0 < κ ∧ 24 * 4 ^ P.J * eps P.J * (K' * κ + 8 * κ) ≤ ε / 3 := by
    refine ⟨ε / 3 / (24 * 4 ^ P.J * eps P.J * (K' + 8)), by positivity, le_of_eq ?_⟩
    field_simp
  -- the shift of the chords
  obtain ⟨s, h0, hang, hg⟩ : ∃ s : ℝ, (∀ q k, ⟪sPt q k 0, Nrm P s q⟫_ℝ ≠ 0) ∧
      (∀ q c, P.chord q = some c → ∀ x y : SphericalLogEnergy.Space, ‖x‖ = 1 → Closed q x → ‖y‖ = 1 → Closed q y →
        ⟪x, c.n + s • (frameQ q).u⟫_ℝ = 0 → ⟪y, c.n + s • (frameQ q).u⟫_ℝ = 0 →
        InnerProductGeometry.angle x y ≤ c.len + ε₁) ∧
      ∀ p : Sq P.J × Fin 4, ∫ t in (-1 : ℝ)..1, gs P s p t ≤ cr P p + κ := by
    have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q k, ⟪sPt q k 0, Nrm P s q⟫_ℝ ≠ 0 := by
      rw [eventually_all]; intro q
      rw [eventually_all]; intro k
      filter_upwards [eventually_side (norm_sPt q k 0) (sPt_closed q k (by norm_num))] with s hs using hs.1
    have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q c, P.chord q = some c → ∀ x y : SphericalLogEnergy.Space, ‖x‖ = 1 →
        Closed q x → ‖y‖ = 1 → Closed q y → ⟪x, c.n + s • (frameQ q).u⟫_ℝ = 0 →
        ⟪y, c.n + s • (frameQ q).u⟫_ℝ = 0 → InnerProductGeometry.angle x y ≤ c.len + ε₁ := by
      rw [eventually_all]; intro q
      cases hc : P.chord q with
      | none => exact Eventually.of_forall fun s c h => by simp at h
      | some c =>
        filter_upwards [eventually_angle c hε₁] with s hs c' h
        rw [Option.some.injEq] at h
        subst h; exact hs
    have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : Sq P.J × Fin 4, ∫ t in (-1 : ℝ)..1, gs P s p t ≤ cr P p + κ := by
      rw [eventually_all]; intro p
      filter_upwards [(tendsto_gs p).eventually_lt_const (show cr P p < cr P p + κ by linarith)] with s hs using hs.le
    obtain ⟨s, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    exact ⟨s, h1, h2, h3⟩
  have hN : ∀ q, Nrm P s q ≠ 0 := fun q h => h0 q 0 (by rw [h, inner_zero_right])
  -- the blocks of the sides
  have ho : ∀ (p : Sq P.J × Fin 4) (b : Bool × Bool), ∃ o : Option Block, (∀ B ∈ o, Fits P m₁ Λ p b B) ∧
      dens K₁ o ≤ K' * (hRS (mu P p b) + (P.J + 1) * (1 / 4) ^ P.J) + κ := fun p b =>
    hblock P.J _ _ (mu P p b) (CubeMis.misor_nonneg _) (CubeMis.misor_lt_one _).le (mis_side P p b) κ hκ
  choose o ho1 ho2 using ho
  obtain ⟨w, hw, hlen, hblk⟩ := exists_raw hN h0 hm o ho1
  obtain ⟨sk, h1, h2, h3⟩ := exists_skeleton w hw K₁ (show 0 < ε / 3 by linarith)
  refine ⟨sk, h1, ?_⟩
  -- the price
  let G : Ix P → ℝ := Sum.elim (fun q => P.chordCost K₁ q + ε₁ * D q)
    (fun x => volume.real (Ts P s x.1 x.2) * (K' * (hRS (mu P x.1 x.2) + (P.J + 1) * (1 / 4) ^ P.J) + κ))
  have hcc : ∀ q, 0 ≤ P.chordCost K₁ q := by
    intro q; unfold Pattern.chordCost
    cases P.chord q with
    | none => exact le_rfl
    | some c => exact mul_nonneg c.len_nonneg (le_max_left _ _)
  have hG0 : ∀ i, 0 ≤ G i := by
    rintro (q | x)
    · exact add_nonneg (hcc q) (mul_nonneg hε₁.le (hD0 q))
    · refine mul_nonneg measureReal_nonneg ?_
      have := (hRS_misor (tra P x.1.1 (nb x.1).1 + th P x.2.1 x.1.1 - th P x.2.2 (nb x.1).1)).1
      change 0 ≤ hRS (mu P x.1 x.2) at this
      positivity
  have hGi : ∀ i, (w.b i - w.a i) * dens K₁ (w.blk i) ≤ G i.1 := by
    rintro ⟨i, hi⟩
    rw [hlen, hblk]
    rcases i with q | x
    · obtain ⟨c, hc⟩ := Meets_chord hi
      have hv := vol_chord (hN q) hi hc (hang q c hc)
      have e1 : bk P o (.inl q) = some c.block := by simp [bk, hc]
      have e2 : D q = dens K₁ (some c.block) := by simp [hD, hc]
      have e3 : P.chordCost K₁ q = c.len * dens K₁ (some c.block) := by rw [Pattern.chordCost, hc]; rfl
      change volume.real (Tc P s q) * dens K₁ (bk P o (.inl q)) ≤ P.chordCost K₁ q + ε₁ * D q
      rw [e1, e2, e3, ← add_mul]
      exact mul_le_mul_of_nonneg_right hv (dens_nonneg hK₁ _)
    · exact mul_le_mul_of_nonneg_left (ho2 x.1 x.2) measureReal_nonneg
  have hsum : ∑ i, (w.b i - w.a i) * dens K₁ (w.blk i) ≤ ∑ i, G i := by
    refine (Finset.sum_le_sum fun i _ => hGi i).trans ?_
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => Valid P s i) G]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hG0 _)
  have hGsum : ∑ i, G i = ∑ q, P.chordCost K₁ q + ε₁ * ∑ q, D q + ∑ p : Sq P.J × Fin 4, ∑ b,
      volume.real (Ts P s p b) * (K' * (hRS (mu P p b) + (P.J + 1) * (1 / 4) ^ P.J) + κ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type (f := fun x => G (Sum.inr x))]
    simp only [G, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.mul_sum]
  have hsides := sides_le (P := P) (s := s) hK' hκ.le hg
  have hnR : (sk.nR : ℝ) * ((P.J + 1) * (1 / 8) ^ P.J) = 12 * ((P.J + 1) / 2 ^ P.J) := by
    rw [h2, card_reg]
    have a : (4 : ℝ) ^ P.J * (1 / 8) ^ P.J = 1 / 2 ^ P.J := by
      rw [← mul_pow, show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num, div_pow, one_pow]
    linear_combination 12 * ((P.J : ℝ) + 1) * a
  have hchord : ∑ q, P.chordCost K₁ q ≤ ∑ q, P.chordCost (K₁ + 193 * K' + 12 * K₁) q := by
    refine Finset.sum_le_sum fun q _ => ?_
    unfold Pattern.chordCost
    cases P.chord q with
    | none => exact le_rfl
    | some c =>
      refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) c.len_nonneg
      have := mul_nonneg (by positivity : 0 ≤ 193 * K' + 12 * K₁) (tol_nonneg c.block)
      nlinarith
  have hcr := crude_nonneg P
  have hY : 0 ≤ ((P.J : ℝ) + 1) / 2 ^ P.J := by positivity
  rw [hnR]
  unfold Pattern.cost
  nlinarith [mul_nonneg hK₁ hcr, mul_nonneg hK' hcr, mul_nonneg hK₁ hY, mul_nonneg hK' hY]

end Paper3.SqrtLimit.U
