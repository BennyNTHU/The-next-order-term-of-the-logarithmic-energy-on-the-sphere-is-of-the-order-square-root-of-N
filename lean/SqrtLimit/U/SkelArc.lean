import SqrtLimit.U.SkelGeom

/-!
# Node U, (K), part 4: arcs in convex cones, the chords and their perturbation

* `HS F n = {t ∈ (−1,1) : ⟨arc F t, n⟩ < 0}` is open and order-connected; an intersection of such sets is an open interval
  (`exists_Ioo`). All arcs of the skeleton are of this form, so no break points have to be sorted.
* `Nrm P s q = n + s·u_q`, the moved normal of the chord of `q` (`u_q` itself if there is no chord). For `s > 0` small the
  points with `⟨x, n⟩ ≥ 0` stay on the right side, `angleIn (frameQ q)` does not change, the chord becomes at most `ε`
  longer (`eventually_angle`), and the chord does not contain a side of the square.
* `exists_chordFrame`: the great circle `n^⊥`, parametrised such that its part in a square lies in `(−1, 1)`.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Skel

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat

/-! ## Intervals -/

/-- The part of an arc in an open half space. -/
def HS (F : Frame) (n : Space) : Set ℝ := {t | t ∈ Ioo (-1 : ℝ) 1 ∧ ⟪arc F t, n⟫_ℝ < 0}

theorem isOpen_HS (F : Frame) (n : Space) : IsOpen (HS F n) :=
  isOpen_Ioo.inter (isOpen_lt (f := fun t => ⟪arc F t, n⟫_ℝ) ((continuous_arc F).inner continuous_const)
    continuous_const)

theorem ordConnected_HS (F : Frame) (n : Space) : (HS F n).OrdConnected := by
  refine ⟨fun t₁ h1 t₂ h2 t ht => ?_⟩
  refine ⟨⟨h1.1.1.trans_le ht.1, ht.2.trans_lt h2.1.2⟩, ?_⟩
  rcases ht.1.eq_or_lt with rfl | h3
  · exact h1.2
  rcases ht.2.eq_or_lt with rfl | h4
  · exact h2.2
  have hπ := pi_gt_three
  have b1 := h1.1.1
  have b2 := h2.1.2
  have s0 : 0 < sin (t₂ - t₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 : 0 < sin (t₂ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < sin (t - t₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : sin (t₂ - t₁) * ⟪arc F t, n⟫_ℝ = sin (t₂ - t) * ⟪arc F t₁, n⟫_ℝ + sin (t - t₁) * ⟪arc F t₂, n⟫_ℝ := by
    simp only [arc_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, sin_sub]
    ring
  have h5 := h1.2
  have h6 := h2.2
  have : sin (t₂ - t₁) * ⟪arc F t, n⟫_ℝ < 0 := by
    rw [e]; exact add_neg (mul_neg_of_pos_of_neg s1 h5) (mul_neg_of_pos_of_neg s2 h6)
  exact neg_of_mul_neg_right this s0.le

theorem exists_Ioo {T : Set ℝ} (ho : IsOpen T) (hc : T.OrdConnected) (hs : T ⊆ Ioo (-1) 1) (hne : T.Nonempty) :
    ∃ a b, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ T = Ioo a b := by
  have hb : BddBelow T := ⟨-1, fun t ht => (hs ht).1.le⟩
  have hB : BddAbove T := ⟨1, fun t ht => (hs ht).2.le⟩
  have hT : T = Ioo (sInf T) (sSup T) := by
    apply Subset.antisymm
    · intro t ht
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho t ht
      have a1 : t - δ / 2 ∈ T := hsub (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      have a2 : t + δ / 2 ∈ T := hsub (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      exact ⟨(csInf_le hb a1).trans_lt (by linarith), (by linarith : t < t + δ / 2).trans_le (le_csSup hB a2)⟩
    · intro t ht
      obtain ⟨t₁, h1, h1'⟩ := exists_lt_of_csInf_lt hne ht.1
      obtain ⟨t₂, h2, h2'⟩ := exists_lt_of_lt_csSup hne ht.2
      exact hc.out h1 h2 ⟨h1'.le, h2'.le⟩
  refine ⟨sInf T, sSup T, le_csInf hne fun t ht => (hs ht).1.le, ?_, csSup_le hne fun t ht => (hs ht).2.le, hT⟩
  obtain ⟨t, ht⟩ := hne
  rw [hT] at ht
  exact ht.1.trans ht.2

theorem angle_arc (F : Frame) {t t' : ℝ} (h : t ≤ t') (h' : t' - t ≤ π) :
    InnerProductGeometry.angle (arc F t) (arc F t') = t' - t := by
  have e : ⟪arc F t, arc F t'⟫_ℝ = cos (t' - t) := by
    simp only [arc_eq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      F.uu, F.vv, F.uv, real_inner_comm F.u F.v, cos_sub]
    ring
  rw [InnerProductGeometry.angle, e, norm_arc, norm_arc, mul_one, div_one, Real.arccos_cos (by linarith) h']

/-- The length of an arc from the angular distance of its points. -/
theorem length_le {F : Frame} {a b L : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, InnerProductGeometry.angle (arc F t) (arc F t') ≤ L) : b - a ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hπ := pi_gt_three
  set δ := min (ε / 2) ((b - a) / 3) with hδ
  have h0 : 0 < δ := lt_min (by linarith) (by linarith)
  have h1 : δ ≤ ε / 2 := min_le_left _ _
  have h2 : δ ≤ (b - a) / 3 := min_le_right _ _
  have := h (a + δ) ⟨by linarith, by linarith⟩ (b - δ) ⟨by linarith, by linarith⟩
  rw [angle_arc F (by linarith) (by linarith)] at this
  linarith

/-! ## The great circle of a chord -/

theorem closed_u_sq {q : Sq J} {x : Space} (hx : ‖x‖ = 1) (h : Closed q x) : 1 / 3 ≤ ⟪x, (face q.1).u⟫_ℝ ^ 2 := by
  obtain ⟨h1, h2⟩ := (closed_iff q x).mp h
  have h0 := closed_u_pos hx h
  have key : ∀ a c : ℝ, |a - c * ⟪x, (face q.1).u⟫_ℝ| ≤ eps J * ⟪x, (face q.1).u⟫_ℝ → |c| ≤ 1 - eps J →
      a ^ 2 ≤ ⟪x, (face q.1).u⟫_ℝ ^ 2 := by
    intro a c h hc
    rw [abs_le] at h hc
    have h3 := mul_le_mul_of_nonneg_right hc.1 h0.le
    have h4 := mul_le_mul_of_nonneg_right hc.2 h0.le
    exact sq_le_sq' (by linarith [h.1]) (by linarith [h.2])
  have k1 := key _ _ h1 (by simpa [dc] using dc_abs q 3)
  have k2 := key _ _ h2 (by simpa [dc] using dc_abs q 0)
  have := Defect.frame_sq (face q.1) hx
  linarith

/-- The great circle `n^⊥`, with `n` on the right side of the block (`F.w = −n/‖n‖`), parametrised such that its part in
the square `q` has parameters in `(−1, 1)`. -/
theorem exists_chordFrame (q : Sq J) {n : Space} (hn : n ≠ 0)
    (hex : ∃ x : Space, ‖x‖ = 1 ∧ ⟪x, n⟫_ℝ = 0 ∧ Closed q x) :
    ∃ F : Frame, F.w = -(‖n‖⁻¹ • n) ∧ ∀ x : Space, ‖x‖ = 1 → ⟪x, n⟫_ℝ = 0 → Closed q x →
      ∃ t ∈ Ioo (-1 : ℝ) 1, x = arc F t := by
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  set U := (face q.1).u with hU
  have hUU : ⟪U, U⟫_ℝ = 1 := (face q.1).uu
  set w := -(‖n‖⁻¹ • n) with hw
  have hww : ⟪w, w⟫_ℝ = 1 := by
    rw [hw, inner_neg_neg, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    field_simp
  have hxw : ∀ x : Space, ⟪x, n⟫_ℝ = 0 → ⟪x, w⟫_ℝ = 0 := by
    intro x hx; rw [hw, inner_neg_right, inner_smul_right, hx]; simp
  set m := U - ⟪U, w⟫_ℝ • w with hm
  have hmw : ⟪m, w⟫_ℝ = 0 := by rw [hm, inner_sub_left, inner_smul_left, hww]; simp
  have hxm : ∀ x : Space, ⟪x, n⟫_ℝ = 0 → ⟪x, m⟫_ℝ = ⟪x, U⟫_ℝ := by
    intro x hx; rw [hm, inner_sub_right, inner_smul_right, hxw x hx]; ring
  have hm1 : ‖m‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪m, m⟫_ℝ = 1 - ⟪U, w⟫_ℝ ^ 2 := by
      conv_lhs => rw [hm]
      rw [inner_sub_left, inner_smul_left, ← hm, real_inner_comm m w, hmw, hm, inner_sub_right, inner_smul_right, hUU,
        RCLike.conj_to_real]; ring
    rw [this]; nlinarith [sq_nonneg ⟪U, w⟫_ℝ]
  have hm0 : 0 < ‖m‖ := by
    obtain ⟨x, h1, h2, h3⟩ := hex
    rw [norm_pos_iff]
    intro h
    have h4 := closed_u_pos h1 h3
    rw [← hxm x h2, h, inner_zero_right] at h4
    exact lt_irrefl _ h4
  have huu : ⟪‖m‖⁻¹ • m, ‖m‖⁻¹ • m⟫_ℝ = 1 := by
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]; field_simp
  refine ⟨Paper3.SqrtUpper.P1.frameOf (‖m‖⁻¹ • m) w huu hww (by rw [inner_smul_left, hmw, mul_zero]), rfl, ?_⟩
  intro x hx hxn hxq
  set F := Paper3.SqrtUpper.P1.frameOf (‖m‖⁻¹ • m) w huu hww (by rw [inner_smul_left, hmw, mul_zero]) with hF
  have hFu : F.u = ‖m‖⁻¹ • m := rfl
  have hFw : F.w = w := rfl
  have h1 := Defect.frame_sq F hx
  have h2 : ⟪x, F.w⟫_ℝ = 0 := hxw x hxn
  have h3 : ⟪x, F.u⟫_ℝ = ‖m‖⁻¹ * ⟪x, U⟫_ℝ := by rw [hFu, inner_smul_right, hxm x hxn]
  have hU0 := closed_u_pos hx hxq
  have h4 : ⟪x, U⟫_ℝ ≤ ⟪x, F.u⟫_ℝ := by
    rw [h3]
    refine le_mul_of_one_le_left hU0.le (one_le_inv_iff₀.mpr ⟨hm0, ?_⟩)
    nlinarith
  have h5 : 1 / 3 ≤ ⟪x, F.u⟫_ℝ ^ 2 :=
    (closed_u_sq hx hxq).trans (pow_le_pow_left₀ hU0.le h4 2)
  have h6 : 0 < ⟪x, F.u⟫_ℝ := hU0.trans_le h4
  rw [h2] at h1
  have h7 : |⟪x, F.v⟫_ℝ| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪x, F.u⟫_ℝ]
  rw [abs_le] at h7
  have hsin := Real.sin_arcsin h7.1 h7.2
  have hcos : cos (arcsin ⟪x, F.v⟫_ℝ) = ⟪x, F.u⟫_ℝ := by
    rw [Real.cos_arcsin, show 1 - ⟪x, F.v⟫_ℝ ^ 2 = ⟪x, F.u⟫_ℝ ^ 2 by linarith, Real.sqrt_sq h6.le]
  refine ⟨arcsin ⟪x, F.v⟫_ℝ, ?_, ?_⟩
  · refine abs_lt.mp ?_
    by_contra hcon
    push Not at hcon
    have h8 : cos |arcsin ⟪x, F.v⟫_ℝ| ≤ cos 1 := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) ?_ hcon
      have := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin ⟪x, F.v⟫_ℝ, Real.arcsin_le_pi_div_two ⟪x, F.v⟫_ℝ⟩
      have := pi_pos; linarith
    rw [Real.cos_abs, hcos] at h8
    have := Real.cos_one_le
    nlinarith
  · rw [arc_eq, hsin, hcos]
    conv_lhs => rw [F.expand x, h2]
    simp

/-! ## The moved normals -/

variable (P : Pattern)

/-- The moved normal of the chord of `q`; `u_q` if there is no chord. -/
def Nrm (s : ℝ) (q : Sq P.J) : Space :=
  match P.chord q with
  | none => (frameQ q).u
  | some c => c.n + s • (frameQ q).u

variable {P}

theorem Nrm_none {s : ℝ} {q : Sq P.J} (h : P.chord q = none) : Nrm P s q = (frameQ q).u := by rw [Nrm, h]

theorem Nrm_some {s : ℝ} {q : Sq P.J} {c : Chord q} (h : P.chord q = some c) :
    Nrm P s q = c.n + s • (frameQ q).u := by rw [Nrm, h]

/-- For small `s > 0` a given point of the square lies on the side of the moved chord given by `angleAt`, never on it. -/
theorem eventually_side {q : Sq P.J} {x : Space} (hx : ‖x‖ = 1) (h : Closed q x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ⟪x, Nrm P s q⟫_ℝ ≠ 0 ∧
      P.angleAt q x = if ⟪x, Nrm P s q⟫_ℝ < 0 then P.θl q else P.θr q := by
  have hu := inner_centre_pos hx h
  cases hc : P.chord q with
  | none =>
    refine Eventually.of_forall fun s => ?_
    rw [Nrm_none hc, if_neg (not_lt.mpr hu.le)]
    refine ⟨hu.ne', ?_⟩
    rw [Pattern.angleAt, hc]
  | some c =>
    have hA : P.angleAt q x = if ⟪x, c.n⟫_ℝ < 0 then P.θl q else P.θr q := by rw [Pattern.angleAt, hc]
    simp only [Nrm_some hc, hA, inner_add_right, inner_smul_right]
    rcases lt_or_ge ⟪x, c.n⟫_ℝ 0 with h1 | h1
    · have ht : Tendsto (fun s : ℝ => ⟪x, c.n⟫_ℝ + s * ⟪x, (frameQ q).u⟫_ℝ) (𝓝[>] 0)
          (𝓝 (⟪x, c.n⟫_ℝ + 0 * ⟪x, (frameQ q).u⟫_ℝ)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually_lt_const (by simpa using h1)] with s hs
      exact ⟨hs.ne, by rw [if_pos h1, if_pos hs]⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : 0 < ⟪x, c.n⟫_ℝ + s * ⟪x, (frameQ q).u⟫_ℝ := add_pos_of_nonneg_of_pos h1 (mul_pos hs hu)
      exact ⟨this.ne', by rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr this.le)]⟩

theorem isCompact_closed (q : Sq J) : IsCompact {x : Space | ‖x‖ = 1 ∧ Closed q x} := by
  have : {x : Space | ‖x‖ = 1 ∧ Closed q x} = sphere (0 : Space) 1 ∩ {x | Closed q x} := by
    ext x; simp
  rw [this]
  exact (isCompact_sphere _ _).inter_right (isClosed_closed q)

/-- The moved chord is at most `ε` longer than the chord. -/
theorem eventually_angle {q : Sq P.J} (c : Chord q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x y : Space, ‖x‖ = 1 → Closed q x → ‖y‖ = 1 → Closed q y →
      ⟪x, c.n + s • (frameQ q).u⟫_ℝ = 0 → ⟪y, c.n + s • (frameQ q).u⟫_ℝ = 0 →
      InnerProductGeometry.angle x y ≤ c.len + ε := by
  have hK := (isCompact_closed q).prod (isCompact_closed q)
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s xy => ⟪xy.1, c.n + s • (frameQ q).u⟫_ℝ = 0 → ⟪xy.2, c.n + s • (frameQ q).u⟫_ℝ = 0 →
      InnerProductGeometry.angle xy.1 xy.2 ≤ c.len + ε) ?_
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs x y h1 h2 h3 h4
    exact hs (x, y) ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨x, y⟩ ⟨⟨hx, hxq⟩, hy, hyq⟩
    simp only at hx hxq hy hyq
    by_cases h1 : ⟪x, c.n⟫_ℝ = 0
    · by_cases h2 : ⟪y, c.n⟫_ℝ = 0
      · obtain ⟨x₀, x₁, -, -, harc⟩ := c.arc
        have a1 := harc x ((mem_cellS_iff q hx).mpr hxq) h1
        have a2 := harc y ((mem_cellS_iff q hy).mpr hyq) h2
        have a3 := InnerProductGeometry.angle_le_angle_add_angle x x₀ y
        have a4 := InnerProductGeometry.angle_le_angle_add_angle x x₁ y
        rw [InnerProductGeometry.angle_comm x x₀] at a3
        rw [InnerProductGeometry.angle_comm x₁ y] at a4
        have a5 : InnerProductGeometry.angle x y < c.len + ε := by linarith
        have hc : ContinuousAt (fun z : ℝ × Space × Space => InnerProductGeometry.angle z.2.1 z.2.2) (0, x, y) := by
          have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hx]; norm_num
          have hy0 : y ≠ 0 := by rw [← norm_pos_iff, hy]; norm_num
          exact ContinuousAt.comp (g := fun y : Space × Space => InnerProductGeometry.angle y.1 y.2)
            (f := fun z : ℝ × Space × Space => z.2) (x := ((0 : ℝ), x, y))
            (InnerProductGeometry.continuousAt_angle hx0 hy0) continuousAt_snd
        filter_upwards [hc.eventually_lt_const a5] with z hz _ _
        exact hz.le
      · have hc : Continuous fun z : ℝ × Space × Space => ⟪z.2.2, c.n + z.1 • (frameQ q).u⟫_ℝ := by fun_prop
        have : ∀ᶠ z in 𝓝 ((0 : ℝ), x, y), ⟪z.2.2, c.n + z.1 • (frameQ q).u⟫_ℝ ≠ 0 :=
          hc.continuousAt.eventually_ne (by simpa using h2)
        filter_upwards [this] with z hz _ h4
        exact absurd h4 hz
    · have hc : Continuous fun z : ℝ × Space × Space => ⟪z.2.1, c.n + z.1 • (frameQ q).u⟫_ℝ := by fun_prop
      have : ∀ᶠ z in 𝓝 ((0 : ℝ), x, y), ⟪z.2.1, c.n + z.1 • (frameQ q).u⟫_ℝ ≠ 0 :=
        hc.continuousAt.eventually_ne (by simpa using h1)
      filter_upwards [this] with z hz h4
      exact absurd h4 hz

end Paper3.SqrtLimit.U.Skel
