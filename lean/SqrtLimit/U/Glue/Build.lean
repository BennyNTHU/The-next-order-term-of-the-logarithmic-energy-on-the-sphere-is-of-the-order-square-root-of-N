import SqrtLimit.U.Glue.Sums
import SqrtLimit.U.Glue.Angle
import SqrtLimit.U.Glue.Avg
import SqrtLimit.U.Glue.Interval

/-!
# `GlueProp`, part 9: the data from a patch and rotations

`g i` is the rotation of the region `i`. `side g i j q`: the parameters of the arc `j` that lie in the rotated pure part
`q` of the region `i`. The strips are indexed by the nonempty `cut`s: intersections of a left and a right `side`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoOf hexAt CellChart CellPacking CoveredBy)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (transport IsLat)
open Paper3.SqrtUpper.A3 (wallChart)

theorem frame_ext {F G : Frame} (hu : F.u = G.u) (hv : F.v = G.v) (hw : F.w = G.w) : F = G := by
  cases F; cases G; cases hu; cases hv; cases hw; rfl

theorem rotTo_frame (E F : Frame) : (rotTo E F).frame E = F := by
  refine frame_ext ?_ ?_ ?_
  · rw [Rot.frame_u, rotTo_apply, comb, E.uu, E.uv, E.uw]; simp
  · rw [Rot.frame_v, rotTo_apply, comb, E.vv, E.vw, real_inner_comm, E.uv]; simp
  · rw [Rot.frame_w, rotTo_apply, comb, E.ww, real_inner_comm, E.uw, real_inner_comm, E.vw]; simp

/-- Distances to a rotated frame. -/
theorem dist_rot (g : Rot) (x y : Space) : ‖g.L.symm x - y‖ = ‖x - g.L y‖ := by
  rw [← g.L.norm_map (g.L.symm x - y), map_sub, g.L.apply_symm_apply]

variable {A : ℝ} {sk : Skeleton}

/-- The arcs lie near the centres of their regions. -/
theorem arc_near {J : ℕ} {m₁ Λ : ℝ} (hsk : sk.Good J m₁ Λ) (j : Fin sk.nB) {t : ℝ} (h1 : sk.a j ≤ t)
    (h2 : t ≤ sk.b j) :
    ‖arc (sk.F j) t - (sk.H (sk.l j)).u‖ ≤ 3 / 2 * (1 / 2) ^ J ∧
      ‖arc (sk.F j) t - (sk.H (sk.r j)).u‖ ≤ 3 / 2 * (1 / 2) ^ J := by
  obtain ⟨w₀, hw, htu, -⟩ := hsk.tube
  have key : ∀ i : Fin sk.nR, ∀ σ' : ℝ, |σ'| = 1 →
      (∀ e : ℝ, 0 < e → e < w₀ → ∃ P ∈ sk.Ω i, (P : Space) = wallChart (sk.F j) ⟨σ' * e, t⟩) →
      ‖arc (sk.F j) t - (sk.H i).u‖ ≤ 3 / 2 * (1 / 2) ^ J := by
    intro i σ' hσ h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set e := min (min (w₀ / 2) (1 / 2)) (ε / 2) with he
    have he0 : 0 < e := by positivity
    have e1 : e ≤ w₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : e ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : e ≤ ε / 2 := min_le_right _ _
    obtain ⟨P, hP, hPe⟩ := h e he0 (by linarith)
    have n1 := hsk.near i P hP
    have hre : |σ' * e| = e := by rw [abs_mul, hσ, one_mul, abs_of_pos he0]
    have n2 : ‖arc (sk.F j) t - P‖ ≤ 3 / 2 * e := by
      rw [hPe, arc]
      refine (wall_lip _ (by simp) (by show |σ' * e| ≤ 1 / 2; rw [hre]; exact e2)).trans ?_
      have : ‖(t : ℂ) * Complex.I - ⟨σ' * e, t⟩‖ ≤ e := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp [abs_mul, hσ, abs_of_pos he0]
      linarith
    have : arc (sk.F j) t - (sk.H i).u = (arc (sk.F j) t - P) + (P - (sk.H i).u) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  constructor
  · refine key _ (-1) (by simp) fun e he hew => ?_
    exact (htu j ⟨-1 * e, t⟩ (by show |-1 * e| < w₀; rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos he]; exact hew)
      h1 h2).1 (by show -1 * e < 0; linarith)
  · refine key _ 1 (by simp) fun e he hew => ?_
    exact (htu j ⟨1 * e, t⟩ (by show |1 * e| < w₀; rw [one_mul, abs_of_pos he]; exact hew)
      h1 h2).2 (by show 0 < 1 * e; linarith)

variable (pt : Patch A) (g : Fin sk.nR → Rot)

/-- Parameters of the arc `j` in the rotated pure part `q` of the region `i`. -/
def side (i : Fin sk.nR) (j : Fin sk.nB) (q : Fin pt.Q) : Set ℝ :=
  {t | t ∈ Icc (sk.a j) (sk.b j) ∧ (g i).pt.symm (arcP (sk.F j) t) ∈ pt.pure q}

/-- An interval with the same fine squares on both sides. -/
def cut (j : Fin sk.nB) (p : Fin pt.Q × Fin pt.Q) : Set ℝ := side pt g (sk.l j) j p.1 ∩ side pt g (sk.r j) j p.2

/-- Index set of the strips. -/
abbrev Ix : Type := Σ j : Fin sk.nB, {p : Fin pt.Q × Fin pt.Q // (cut pt g j p).Nonempty}

theorem side_conv {J : ℕ} {H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H s₀ c₀ C κ r B)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1) (i : Fin sk.nR) (j : Fin sk.nB) (q : Fin pt.Q) :
    OrdConnected (side pt g i j q) := by
  have h := hpt.pure_conv q ((g i).inv.frame (sk.F j))
  have e : side pt g i j q = Icc (sk.a j) (sk.b j) ∩
      {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ ∃ P ∈ pt.pure q, (P : Space) = arc ((g i).inv.frame (sk.F j)) t} := by
    ext t
    simp only [side, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨by linarith [h1.1, hab j], by linarith [h1.2, hab j]⟩, _, h2, by rw [Rot.frame_arc]; rfl⟩
    · rintro ⟨h1, -, P, hP, h2⟩
      refine ⟨h1, ?_⟩
      have : (g i).pt.symm (arcP (sk.F j) t) = P := Subtype.ext (by rw [h2, Rot.frame_arc]; rfl)
      rw [this]; exact hP
  rw [e]; exact ordConnected_Icc.inter h

theorem side_disj {J : ℕ} {H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H s₀ c₀ C κ r B)
    (i : Fin sk.nR) (j : Fin sk.nB) {q q' : Fin pt.Q} (h : q ≠ q') :
    Disjoint (side pt g i j q) (side pt g i j q') :=
  Set.disjoint_left.mpr fun _ ht ht' => Set.disjoint_left.mp (hpt.pure_disj q q' h) ht.2 ht'.2

/-- Everything about the ends of a cut. -/
theorem cut_ends {J : ℕ} {H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H s₀ c₀ C κ r B)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1) (s : Ix pt g) :
    sk.a s.1 ≤ sInf (cut pt g s.1 s.2.1) ∧ sInf (cut pt g s.1 s.2.1) ≤ sSup (cut pt g s.1 s.2.1) ∧
      sSup (cut pt g s.1 s.2.1) ≤ sk.b s.1 ∧
      cut pt g s.1 s.2.1 ⊆ Icc (sInf (cut pt g s.1 s.2.1)) (sSup (cut pt g s.1 s.2.1)) ∧
      Ioo (sInf (cut pt g s.1 s.2.1)) (sSup (cut pt g s.1 s.2.1)) ⊆ cut pt g s.1 s.2.1 ∧
      Icc (sInf (cut pt g s.1 s.2.1)) (sSup (cut pt g s.1 s.2.1)) ⊆ closure (cut pt g s.1 s.2.1) :=
  ends_mem ((side_conv pt g hpt hab _ _ _).inter (side_conv pt g hpt hab _ _ _)) s.2.2 fun _ ht => ht.1.1

open Classical in
theorem card_Ix {J : ℕ} {H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H s₀ c₀ C κ r B)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1) : Fintype.card (Ix pt g) ≤ sk.nB * (2 * pt.Q) := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (2 * pt.Q) fun j _ => ?_).trans (by simp)
  rw [← Nat.card_eq_fintype_card]
  exact card_pairs _ _ (fun q => side_conv pt g hpt hab _ _ q) (fun q => side_conv pt g hpt hab _ _ q)
    (fun q q' h => side_disj pt g hpt _ _ h) (fun q q' h => side_disj pt g hpt _ _ h)

/-- On a cut the arc is near the centres of the two fine squares. -/
theorem near_G {J : ℕ} {H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H s₀ c₀ C κ r B)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1) (s : Ix pt g) {t : ℝ} (h0 : sInf (cut pt g s.1 s.2.1) ≤ t)
    (h1 : t ≤ sSup (cut pt g s.1 s.2.1)) :
    ‖arc (sk.F s.1) t - ((g (sk.l s.1)).frame (pt.fr s.2.1.1)).u‖ ≤ κ ∧
      ‖arc (sk.F s.1) t - ((g (sk.r s.1)).frame (pt.fr s.2.1.2)).u‖ ≤ κ := by
  have hcl := (cut_ends pt g hpt hab s).2.2.2.2.2 ⟨h0, h1⟩
  have key : ∀ i q, (∀ t ∈ cut pt g s.1 s.2.1, (g i).pt.symm (arcP (sk.F s.1) t) ∈ pt.pure q) →
      ‖arc (sk.F s.1) t - ((g i).frame (pt.fr q)).u‖ ≤ κ := by
    intro i q h
    have hc : IsClosed {t : ℝ | ‖arc (sk.F s.1) t - ((g i).frame (pt.fr q)).u‖ ≤ κ} :=
      isClosed_le ((continuous_arc _).sub continuous_const).norm continuous_const
    refine closure_minimal (fun t ht => ?_) hc hcl
    have := hpt.near q _ (h t ht)
    rw [Rot.coe_pt_symm, dist_rot] at this
    exact this
  exact ⟨key _ _ fun t ht => ht.1.2, key _ _ fun t ht => ht.2.2⟩

/-- **The angle condition of `StripProp`.** -/
theorem angle_ok {J : ℕ} {H₀ H₀' H F : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H₀ s₀ c₀ C κ r B) {g : Rot}
    (hg : g.frame H₀' = H) (hC : 0 ≤ C) (hκ : κ ≤ (1 / 4) ^ J / 100)
    (hu : ‖H₀'.u - H₀.u‖ ≤ (1 / 4) ^ J / 100) (hv : ‖H₀'.v - H₀.v‖ ≤ (1 / 4) ^ J / 100)
    (hw : ‖H₀'.w - H₀.w‖ ≤ (1 / 4) ^ J / 100) {q : Fin pt.Q} {t : ℝ} (ht : g.pt.symm (arcP F t) ∈ pt.pure q)
    (hH : ‖arc F t - H.u‖ ≤ 3 / 2 * (1 / 2) ^ J) {m β : ℝ} (hm : m ≤ 1)
    (hΛ : (10000 + 200 * C) * (1 / 4) ^ J ≤ m) (hfit : misor (relAng F H - β - 3 * m) ≤ 21 / 20 * m) :
    misor (relAng F (g.frame (pt.fr q)) - β - 3 * m) ≤ 11 / 10 * m := by
  set P : Space := g.L.symm (arc F t) with hP
  set y : ℝ := (1 / 2) ^ J with hy
  have hy0 : 0 < y := by positivity
  have hq : (1 / 4 : ℝ) ^ J = y ^ 2 := by rw [hy, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hq] at hκ hu hv hw hΛ
  have hCy : 0 ≤ C * y ^ 2 := by positivity
  have hy2 : y ^ 2 ≤ 1 / 10000 := by nlinarith
  have hy1 : y ≤ 1 / 100 := by
    rw [← pow_le_pow_iff_left₀ hy0.le (by norm_num) two_ne_zero]; linarith
  have p1 : ‖P - H₀'.u‖ ≤ 3 / 2 * y := by
    rw [hP, dist_rot, show g.L H₀'.u = H.u by rw [← hg]; rfl]; exact hH
  have p2 : ‖P - (pt.fr q).u‖ ≤ y ^ 2 / 100 := (hpt.near q _ ht).trans hκ
  have p3 : ‖P - H₀.u‖ ≤ 3 / 2 * y + y ^ 2 / 100 := by
    rw [show P - H₀.u = (P - H₀'.u) + (H₀'.u - H₀.u) by abel]
    exact (norm_add_le _ _).trans (add_le_add p1 hu)
  have p4 : ‖(pt.fr q).u - H₀.u‖ ≤ 38 / 25 * y := by
    rw [show (pt.fr q).u - H₀.u = (P - H₀.u) - (P - (pt.fr q).u) by abel]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hc := hpt.turn q ⟨_, ht, by
    show ‖P - H₀.u‖ ≤ 2 * (1 / 2) ^ J
    refine p3.trans ?_
    rw [← hy]; nlinarith⟩
  rw [hq] at hc
  have h := misor_relAng g (F := F) (H := H) (H₀ := H₀) (H₀' := H₀') (G := pt.fr q) hg (P := P)
    (by rw [hP, g.L.apply_symm_apply]; exact inner_arc_w F t) p2 p4 (by linarith) (by linarith) hc hv hw
    (by nlinarith) (β := β + 3 * m) (η := 21 / 20 * m) (by rwa [← sub_sub])
  rw [← sub_sub] at h
  refine h.trans ?_
  nlinarith

/-- Lattice cells with centre near the arc are cells of the rotated patch. -/
theorem lat_ok {J : ℕ} {H₀ F : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H₀ s₀ c₀ C κ r B) (g : Rot)
    {q : Fin pt.Q} {p z : ℂ} (hc : CentreAt A F (g.frame (pt.fr q)) p z)
    (ht : g.pt.symm (arcP F z.im) ∈ pt.pure q) {W : ℝ} (hW : W ≤ 1 / 2) (hz : |z.re| ≤ W)
    (hr : 3 / 2 * W ≤ r * rhoOf A) :
    ∃ c, ((g.packing pt.pk).chart c).image = latCell A (g.frame (pt.fr q)) p := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨c, hc⟩ := hpt.cells_mem q _ ht p h1 h2 (by
    rw [Rot.coe_pt_symm, norm_sub_rev, dist_rot, ← Rot.frame_Ψ, h3, norm_sub_rev]
    show ‖wallChart F z - arc F z.im‖ ≤ _
    rw [arc]
    refine (wall_lip F (hz.trans hW) (by simp)).trans (le_trans ?_ hr)
    have : ‖z - (z.im : ℂ) * Complex.I‖ ≤ W := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simpa using hz
    linarith)
  exact ⟨c, by rw [show (g.packing pt.pk).chart c = g.chart (pt.pk.chart c) from rfl, Rot.chart_image, hc,
    Rot.latCell_image]⟩

open Classical in
/-- The data. -/
def mkD (w : Fin sk.nB → ℝ) (st : Ix pt g → Strip A) : GData A sk where
  pc := fun i => (g i).packing pt.pk
  S := Ix pt g
  fin := inferInstance
  j := fun s => s.1
  t₀ := fun s => sInf (cut pt g s.1 s.2.1)
  t₁ := fun s => sSup (cut pt g s.1 s.2.1)
  Gl := fun s => (g (sk.l s.1)).frame (pt.fr s.2.1.1)
  Gr := fun s => (g (sk.r s.1)).frame (pt.fr s.2.1.2)
  st := st
  w := w

theorem mkD_good {J : ℕ} {H₀ : Frame} {s₀ c₀ C κ r B m₁ Λ : ℝ} (hpt : pt.Good J H₀ s₀ c₀ C κ r B)
    (hsk : sk.Good J m₁ Λ) (hA : 0 < A) (hs₀ : s₀ ≤ 1 / 2) (hρ : rhoOf A ≤ 1 / 40) {w : Fin sk.nB → ℝ}
    (hw : ∀ j, 10 ≤ w j) (hr : ∀ j, 2 * w j ≤ r) {w₀ : ℝ} (hw₀ : w₀ ≤ 1 / 2)
    (htube : (∀ j, ∀ z : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j →
        (z.re < 0 → ∃ P ∈ sk.Ω (sk.l j), (P : Space) = wallChart (sk.F j) z) ∧
        (0 < z.re → ∃ P ∈ sk.Ω (sk.r j), (P : Space) = wallChart (sk.F j) z)) ∧
      ∀ j j', j ≠ j' → ∀ z z' : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j →
        |z'.re| < w₀ → sk.a j' ≤ z'.im → z'.im ≤ sk.b j' → wallChart (sk.F j) z ≠ wallChart (sk.F j') z')
    (hw1 : ∀ j, w j * rhoOf A + 4 * rhoOf A < w₀) (hw2 : ∀ j, w j * rhoOf A + 4 * rhoOf A ≤ 1 / 8)
    {st : Ix pt g → Strip A} {cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ}
    (hst : ∀ s : Ix pt g, (st s).Good (sk.blk s.1) (sk.F s.1) ((g (sk.l s.1)).frame (pt.fr s.2.1.1))
      ((g (sk.r s.1)).frame (pt.fr s.2.1.2)) (w s.1 * rhoOf A) (sInf (cut pt g s.1 s.2.1))
      (sSup (cut pt g s.1 s.2.1)) s₀ cS CS (C₁ s.1) κ₁) :
    (mkD pt g w st).Good w₀ s₀ cS CS κ₁ C₁ := by
  have hρ0 : 0 < rhoOf A := SqrtUpper.P1.rhoOf_pos hA
  have hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1 := fun j => ⟨(hsk.ab j).1, (hsk.ab j).2.2⟩
  have hrW : ∀ j, 3 / 2 * (w j * rhoOf A) ≤ r * rhoOf A := fun j => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hr j, hw j]) hρ0.le
  refine
    { hA := hA
      s₀_le := hs₀
      ρ_le := hρ
      w₀_le := hw₀
      w_ge := hw
      w_lt := hw1
      w_le := hw2
      ab := hab
      tube_l := fun j z h1 h2 h3 h4 => (htube.1 j z h1 h2 h3).1 h4
      tube_r := fun j z h1 h2 h3 h4 => (htube.1 j z h1 h2 h3).2 h4
      tube_d := htube.2
      isOpen_Ω := hsk.isOpen_Ω
      disj := hsk.disj
      cover := hsk.cover
      s_pc := fun i c => hpt.s_le c
      range := fun s => ?_
      dis := ?_
      lat_l := ?_
      lat_r := ?_
      st_good := hst }
  · have h := cut_ends pt g hpt hab s
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨j, p⟩ ⟨j', p'⟩ hne (hj : j = j')
    subst hj
    have h1 := (cut_ends pt g hpt hab ⟨j, p⟩).2.2.2.2.1
    have h2 := (cut_ends pt g hpt hab ⟨j, p'⟩).2.2.2.2.1
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    have a1 := h1 ht
    have a2 := h2 ht'
    refine hne ?_
    have hp : p.1.1 = p'.1.1 := by
      by_contra h; exact Set.disjoint_left.mp (side_disj pt g hpt _ _ h) a1.1 a2.1
    have hp' : p.1.2 = p'.1.2 := by
      by_contra h; exact Set.disjoint_left.mp (side_disj pt g hpt _ _ h) a1.2 a2.2
    rw [Subtype.ext (Prod.ext hp hp')]
  · intro s p z hc hz h1 h2
    have := (cut_ends pt g hpt hab s).2.2.2.2.1 ⟨h1, h2⟩
    exact lat_ok pt hpt _ hc this.1.2 (W := w s.1 * rhoOf A) (by linarith [hw2 s.1]) hz (hrW _)
  · intro s p z hc hz h1 h2
    have := (cut_ends pt g hpt hab s).2.2.2.2.1 ⟨h1, h2⟩
    exact lat_ok pt hpt _ hc this.2.2 (W := w s.1 * rhoOf A) (by linarith [hw2 s.1]) hz (hrW _)

/-- The part of an arc outside the strips is not in the pure parts of both sides. -/
theorem bad_sub {J : ℕ} {H₀ : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H₀ s₀ c₀ C κ r B)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1) (w : Fin sk.nB → ℝ) (st : Ix pt g → Strip A) (j : Fin sk.nB) :
    (mkD pt g w st).bad j ⊆
      {t ∈ Icc (sk.a j) (sk.b j) | (g (sk.l j)).pt.symm (arcP (sk.F j) t) ∈ (⋃ q, pt.pure q)ᶜ} ∪
      {t ∈ Icc (sk.a j) (sk.b j) | (g (sk.r j)).pt.symm (arcP (sk.F j) t) ∈ (⋃ q, pt.pure q)ᶜ} := by
  rintro t ⟨ht, hb⟩
  by_cases h1 : (g (sk.l j)).pt.symm (arcP (sk.F j) t) ∈ ⋃ q, pt.pure q
  swap
  · exact Or.inl ⟨ht, h1⟩
  by_cases h2 : (g (sk.r j)).pt.symm (arcP (sk.F j) t) ∈ ⋃ q, pt.pure q
  swap
  · exact Or.inr ⟨ht, h2⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp h1
  obtain ⟨q', hq'⟩ := mem_iUnion.mp h2
  have hc : t ∈ cut pt g j (q, q') := ⟨⟨ht, hq⟩, ⟨ht, hq'⟩⟩
  exact absurd ((cut_ends pt g hpt hab ⟨j, (q, q'), t, hc⟩).2.2.2.1 hc) (hb ⟨j, (q, q'), t, hc⟩ rfl)

/-- The cells and lumps of the rotated patch in a region. -/
theorem patch_budget {J : ℕ} {H₀ H₀' H : Frame} {s₀ c₀ C κ r B : ℝ} (hpt : pt.Good J H₀ s₀ c₀ C κ r B) (g : Rot)
    (hg : g.frame H₀' = H) (hu : ‖H₀'.u - H₀.u‖ ≤ (1 / 4) ^ J / 100) {Ω : Set Point}
    (hΩ : ∀ P ∈ Ω, ‖(P : Space) - H.u‖ ≤ 3 / 2 * (1 / 2) ^ J) (hρ : 0 ≤ rhoOf A) :
    Spread c₀ (rhoOf A) ((g.packing pt.pk).rest ∩ Ω) (B / rhoOf A) ∧
    ∀ T : Finset (Fin (g.packing pt.pk).m), (∀ c ∈ T, ((g.packing pt.pk).chart c).image ⊆ Ω) →
      ∑ c ∈ T, (((g.packing pt.pk).chart c).s ^ 2 + ((g.packing pt.pk).chart c).o) ≤ B / rhoOf A := by
  have near : ∀ P ∈ Ω, ‖(g.pt.symm P : Space) - H₀.u‖ ≤ 2 * (1 / 2) ^ J := by
    intro P hP
    have h1 : ‖(g.pt.symm P : Space) - H₀'.u‖ ≤ 3 / 2 * (1 / 2) ^ J := by
      rw [Rot.coe_pt_symm, dist_rot, show g.L H₀'.u = H.u by rw [← hg]; rfl]; exact hΩ P hP
    rw [show (g.pt.symm P : Space) - H₀.u = ((g.pt.symm P : Space) - H₀'.u) + (H₀'.u - H₀.u) by abel]
    refine (norm_add_le _ _).trans ((add_le_add h1 hu).trans ?_)
    have : (1 / 4 : ℝ) ^ J ≤ (1 / 2) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have : (0 : ℝ) < (1 / 2) ^ J := by positivity
    linarith
  constructor
  · refine spread_mono (g.spread hpt.rest) hρ le_rfl ?_ le_rfl
    rintro P ⟨h1, h2⟩
    rw [Rot.packing_rest] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    have := near _ h2
    rwa [g.pt.symm_apply_apply] at this
  · intro T hT
    refine hpt.strain T fun c hc => ?_
    obtain ⟨y, hy⟩ := image_nonempty (pt.pk.chart c)
    refine ⟨y, hy, ?_⟩
    have := near _ (hT c hc (by
      show g.pt y ∈ (g.chart (pt.pk.chart c)).image
      rw [Rot.chart_image]; exact mem_image_of_mem _ hy))
    rwa [g.pt.symm_apply_apply] at this

end Paper3.SqrtLimit.U.GlueAux
