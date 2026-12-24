import SqrtLimit.U.Glue.Geom

/-!
# `GlueProp`, part 7: the mixed packing

`GData`: rotated packings `pc i` for the regions, strips `st s` on the intervals `[t₀ s, t₁ s]` of the block arcs.
A cell of `pc i` is kept (`Kept`) iff it lies in `Ω i`, avoids the inner tubes and is not one of the lattice cells with
centre in a tube. `GData.mix` is the packing of the kept cells, the cells and the blocks of the strips; `mix_rest` lists
where its leftover region lies.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoOf hexAt CellChart CellPacking CoveredBy)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A3 (wallChart norm_wall wall_injective)

/-- Rotated packings and strips. -/
structure GData (A : ℝ) (sk : Skeleton) where
  pc : Fin sk.nR → CellPacking A
  S : Type
  fin : Fintype S
  j : S → Fin sk.nB
  t₀ : S → ℝ
  t₁ : S → ℝ
  Gl : S → Frame
  Gr : S → Frame
  st : S → Strip A
  w : Fin sk.nB → ℝ

namespace GData

variable {A : ℝ} {sk : Skeleton} (D : GData A sk)

instance : Fintype D.S := D.fin

/-- The half-width of the tube of the strip `s`. -/
def W (s : D.S) : ℝ := D.w (D.j s) * rhoOf A

/-- The frame of the arc of the strip `s`. -/
def Fr (s : D.S) : Frame := sk.F (D.j s)

/-- The inner tube. -/
def tp (s : D.S) : Set Point := tube (D.Fr s) (D.W s - 5 * rhoOf A) (D.t₀ s + rhoOf A) (D.t₁ s - rhoOf A)

/-- The cell `c` of the region `i` is kept. -/
def Kept (i : Fin sk.nR) (c : Fin (D.pc i).m) : Prop :=
  ((D.pc i).chart c).image ⊆ sk.Ω i ∧ ∀ s, Disjoint ((D.pc i).chart c).image (D.tp s) ∧
    ∀ p z, D.t₀ s + 5 * rhoOf A ≤ z.im → z.im ≤ D.t₁ s - 5 * rhoOf A →
      (-D.W s ≤ z.re → z.re < 0 → CentreAt A (D.Fr s) (D.Gl s) p z →
        ((D.pc i).chart c).image ≠ latCell A (D.Gl s) p) ∧
      (0 < z.re → z.re ≤ D.W s → CentreAt A (D.Fr s) (D.Gr s) p z →
        ((D.pc i).chart c).image ≠ latCell A (D.Gr s) p)

/-- The hypotheses. -/
structure Good (w₀ s₀ cS CS κ₁ : ℝ) (C₁ : Fin sk.nB → ℝ) : Prop where
  hA : 0 < A
  s₀_le : s₀ ≤ 1 / 2
  ρ_le : rhoOf A ≤ 1 / 40
  w₀_le : w₀ ≤ 1 / 2
  w_ge : ∀ j, 10 ≤ D.w j
  w_lt : ∀ j, D.w j * rhoOf A + 4 * rhoOf A < w₀
  w_le : ∀ j, D.w j * rhoOf A + 4 * rhoOf A ≤ 1 / 8
  ab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1
  tube_l : ∀ j, ∀ z : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j → z.re < 0 →
    ∃ P ∈ sk.Ω (sk.l j), (P : Space) = wallChart (sk.F j) z
  tube_r : ∀ j, ∀ z : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j → 0 < z.re →
    ∃ P ∈ sk.Ω (sk.r j), (P : Space) = wallChart (sk.F j) z
  tube_d : ∀ j j', j ≠ j' → ∀ z z' : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j →
      |z'.re| < w₀ → sk.a j' ≤ z'.im → z'.im ≤ sk.b j' → wallChart (sk.F j) z ≠ wallChart (sk.F j') z'
  isOpen_Ω : ∀ i, IsOpen (sk.Ω i)
  disj : ∀ i i', i ≠ i' → Disjoint (sk.Ω i) (sk.Ω i')
  cover : ∀ P : Point, (∃ i, P ∈ sk.Ω i) ∨
    (∃ j t, sk.a j ≤ t ∧ t ≤ sk.b j ∧ (P : Space) = arc (sk.F j) t) ∨
    ∃ j t, sk.a' j ≤ t ∧ t ≤ sk.b' j ∧ (P : Space) = arc (sk.F' j) t
  s_pc : ∀ i c, ((D.pc i).chart c).s ≤ s₀
  range : ∀ s, sk.a (D.j s) ≤ D.t₀ s ∧ D.t₀ s ≤ D.t₁ s ∧ D.t₁ s ≤ sk.b (D.j s)
  dis : ∀ s s', s ≠ s' → D.j s = D.j s' → Disjoint (Ioo (D.t₀ s) (D.t₁ s)) (Ioo (D.t₀ s') (D.t₁ s'))
  lat_l : ∀ s p z, CentreAt A (D.Fr s) (D.Gl s) p z → |z.re| ≤ D.W s → D.t₀ s < z.im → z.im < D.t₁ s →
    ∃ c, ((D.pc (sk.l (D.j s))).chart c).image = latCell A (D.Gl s) p
  lat_r : ∀ s p z, CentreAt A (D.Fr s) (D.Gr s) p z → |z.re| ≤ D.W s → D.t₀ s < z.im → z.im < D.t₁ s →
    ∃ c, ((D.pc (sk.r (D.j s))).chart c).image = latCell A (D.Gr s) p
  st_good : ∀ s, (D.st s).Good (sk.blk (D.j s)) (D.Fr s) (D.Gl s) (D.Gr s) (D.W s) (D.t₀ s) (D.t₁ s)
    s₀ cS CS (C₁ (D.j s)) κ₁

namespace Good

variable {D} {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁)
include H

theorem ρ_pos : 0 < rhoOf A := SqrtUpper.P1.rhoOf_pos H.hA

theorem W_ge (s : D.S) : 10 * rhoOf A ≤ D.W s := mul_le_mul_of_nonneg_right (H.w_ge _) H.ρ_pos.le
theorem W_lt (s : D.S) : D.W s + 4 * rhoOf A < w₀ := H.w_lt _
theorem W_le (s : D.S) : D.W s + 4 * rhoOf A ≤ 1 / 8 := H.w_le _

/-- The points of a cell near a point with coordinate `z`. -/
theorem coords (c : CellChart A) (hc : c.s ≤ s₀) (F : Frame) {z : ℂ} (hz : |z.re| ≤ 1 / 8) {P Q : Point}
    (hP : P ∈ c.image) (hQ : Q ∈ c.image) (h : (Q : Space) = wallChart F z) :
    ∃ z' : ℂ, wallChart F z' = P ∧ |z'.re - z.re| ≤ 2 * rhoOf A ∧ |z'.im - z.im| ≤ 4 * rhoOf A := by
  have h1 := chart_diam H.hA c (hc.trans H.s₀_le) hP hQ
  rw [h] at h1
  obtain ⟨z', a1, a2, a3⟩ := wall_near F hz (by simp) h1 (by linarith [H.ρ_le])
  exact ⟨z', a1, a2, by linarith⟩

omit H in
/-- The centre of a lattice cell. -/
theorem centre_mem {F G : Frame} {p z : ℂ} (h : CentreAt A F G p z) (hz : |z.re| ≤ 1 / 8) :
    ∃ Q ∈ latCell A G p, (Q : Space) = wallChart F z := by
  have hn : ‖wallChart F z‖ = 1 := norm_wall F (by linarith)
  exact ⟨⟨wallChart F z, by simp [hn]⟩, ⟨p, SqrtUpper.C.center_mem_hexAt p, h.2.2⟩, rfl⟩

/-- The three kinds of cells of a strip. -/
theorem strip_cell (s : D.S) (c : Fin (D.st s).pk.m) :
    ((D.st s).pk.chart c).image ⊆ D.tp s ∨
    (∃ p z, D.t₀ s + 5 * rhoOf A ≤ z.im ∧ z.im ≤ D.t₁ s - 5 * rhoOf A ∧ -D.W s ≤ z.re ∧ z.re < 0 ∧
      CentreAt A (D.Fr s) (D.Gl s) p z ∧ ((D.st s).pk.chart c).image = latCell A (D.Gl s) p ∧
      ∀ P ∈ ((D.st s).pk.chart c).image, ∃ z', wallChart (D.Fr s) z' = P ∧ |z'.re| < w₀ ∧ z'.re < 0 ∧
        D.t₀ s < z'.im ∧ z'.im < D.t₁ s) ∨
    (∃ p z, D.t₀ s + 5 * rhoOf A ≤ z.im ∧ z.im ≤ D.t₁ s - 5 * rhoOf A ∧ 0 < z.re ∧ z.re ≤ D.W s ∧
      CentreAt A (D.Fr s) (D.Gr s) p z ∧ ((D.st s).pk.chart c).image = latCell A (D.Gr s) p ∧
      ∀ P ∈ ((D.st s).pk.chart c).image, ∃ z', wallChart (D.Fr s) z' = P ∧ |z'.re| < w₀ ∧ 0 < z'.re ∧
        D.t₀ s < z'.im ∧ z'.im < D.t₁ s) := by
  have hρ := H.ρ_pos
  have hW := H.W_ge s
  have hW1 := H.W_lt s
  have hW2 := H.W_le s
  have hG := H.st_good s
  rcases hG.cells_in c with h | ⟨p, z, h1, h2, h⟩
  · left
    refine h.trans ?_
    rintro P ⟨z, a1, a2, a3, a4⟩
    exact ⟨z, a1, by linarith, by linarith, a4⟩
  · rcases h with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩
    · have hz : |z.re| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨Q, hQ, hQz⟩ := centre_mem h5 hz
      rw [← h6] at hQ
      have key := fun P hP => H.coords _ (hG.s_le c) (D.Fr s) hz (P := P) hP hQ hQz
      by_cases h7 : -(D.W s - 7 * rhoOf A) ≤ z.re
      · left
        intro P hP
        obtain ⟨z', a1, a2, a3⟩ := key P hP
        rw [abs_le] at a2 a3
        exact ⟨z', abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, a1⟩
      · right; left
        refine ⟨p, z, h1, h2, h3, h4, h5, h6, fun P hP => ?_⟩
        obtain ⟨z', a1, a2, a3⟩ := key P hP
        rw [abs_le] at a2 a3
        exact ⟨z', a1, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
    · have hz : |z.re| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨Q, hQ, hQz⟩ := centre_mem h5 hz
      rw [← h6] at hQ
      have key := fun P hP => H.coords _ (hG.s_le c) (D.Fr s) hz (P := P) hP hQ hQz
      by_cases h7 : z.re ≤ D.W s - 7 * rhoOf A
      · left
        intro P hP
        obtain ⟨z', a1, a2, a3⟩ := key P hP
        rw [abs_le] at a2 a3
        exact ⟨z', abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, a1⟩
      · right; right
        refine ⟨p, z, h1, h2, h3, h4, h5, h6, fun P hP => ?_⟩
        obtain ⟨z', a1, a2, a3⟩ := key P hP
        rw [abs_le] at a2 a3
        exact ⟨z', a1, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- The region of a strip. -/
theorem tp_reg (s : D.S) {P : Point} (hP : P ∈ D.tp s) :
    ∃ z, wallChart (D.Fr s) z = P ∧ |z.re| < w₀ ∧ D.t₀ s < z.im ∧ z.im < D.t₁ s := by
  have hρ := H.ρ_pos
  obtain ⟨z, a1, a2, a3, a4⟩ := hP
  exact ⟨z, a4, by linarith [H.W_lt s], by linarith, by linarith⟩

theorem cell_reg (s : D.S) (c : Fin (D.st s).pk.m) {P : Point} (hP : P ∈ ((D.st s).pk.chart c).image) :
    ∃ z, wallChart (D.Fr s) z = P ∧ |z.re| < w₀ ∧ D.t₀ s < z.im ∧ z.im < D.t₁ s := by
  rcases H.strip_cell s c with h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact H.tp_reg s (h hP)
  · obtain ⟨z, a1, a2, -, a3⟩ := h P hP; exact ⟨z, a1, a2, a3⟩
  · obtain ⟨z, a1, a2, -, a3⟩ := h P hP; exact ⟨z, a1, a2, a3⟩

theorem block_tp (s : D.S) (x : Fin (D.st s).k) :
    blockImg (sk.blk (D.j s)) (D.Fr s) A ((D.st s).τ x) ⊆ D.tp s := by
  have hρ := H.ρ_pos
  refine ((H.st_good s).blocks_in x).trans ?_
  rintro P ⟨z, a1, a2, a3, a4⟩
  exact ⟨z, a1, by linarith, by linarith, a4⟩

/-- The regions of different strips are disjoint. -/
theorem reg_disj {s s' : D.S} (hs : s ≠ s') {P : Point}
    (h : ∃ z, wallChart (D.Fr s) z = P ∧ |z.re| < w₀ ∧ D.t₀ s < z.im ∧ z.im < D.t₁ s)
    (h' : ∃ z, wallChart (D.Fr s') z = P ∧ |z.re| < w₀ ∧ D.t₀ s' < z.im ∧ z.im < D.t₁ s') : False := by
  obtain ⟨z, a1, a2, a3, a4⟩ := h
  obtain ⟨z', b1, b2, b3, b4⟩ := h'
  have r := H.range s
  have r' := H.range s'
  by_cases hj : D.j s = D.j s'
  · have e : D.Fr s = D.Fr s' := by unfold Fr; rw [hj]
    rw [← e] at b1
    have hzz : z.im = z'.im := by
      have hπ := pi_gt_three
      have i1 := H.ab (D.j s)
      have i2 := H.ab (D.j s')
      have := wall_injective (D.Fr s) (by linarith [H.w₀_le]) (z' := z')
        (by rw [abs_lt]; constructor <;> linarith) (a1.trans b1.symm)
      rw [this]
    exact Set.disjoint_left.mp (H.dis s s' hs hj) ⟨a3, a4⟩ (by rw [hzz]; exact ⟨b3, b4⟩)
  · exact H.tube_d _ _ hj z z' a2 (by linarith) (by linarith) b2 (by linarith) (by linarith) (a1.trans b1.symm)

/-- A kept cell and a cell of a strip overlap in a null set: in the second and third case of `strip_cell` the cell of
the strip is a cell of the rotated packing of the region on its side. -/
theorem null_kept_strip {i : Fin sk.nR} {c : Fin (D.pc i).m} (hc : D.Kept i c) (s : D.S) (c' : Fin (D.st s).pk.m) :
    σ (((D.pc i).chart c).image ∩ ((D.st s).pk.chart c').image) = 0 := by
  have hρ := H.ρ_pos
  have r := H.range s
  have emp : ∀ {S T : Set Point}, Disjoint S T → σ (S ∩ T) = 0 := fun h => by rw [h.inter_eq, measure_empty]
  rcases H.strip_cell s c' with h | ⟨p, z, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨p, z, h1, h2, h3, h4, h5, h6, h7⟩
  · exact emp ((hc.2 s).1.mono_right h)
  · by_cases hi : i = sk.l (D.j s)
    · subst hi
      obtain ⟨c'', hc''⟩ := H.lat_l s p z h5 (abs_le.mpr ⟨h3, by linarith [H.W_ge s]⟩) (by linarith) (by linarith)
      have hne := ((hc.2 s).2 p z h1 h2).1 h3 h4 h5
      rw [h6, ← hc'']
      exact (D.pc _).null_inter _ _ fun e => hne (by rw [e, hc''])
    · refine emp (Set.disjoint_left.mpr fun P hP hP' => ?_)
      obtain ⟨z', a1, a2, a3, a4, a5⟩ := h7 P hP'
      obtain ⟨P', hP'Ω, e⟩ := H.tube_l (D.j s) z' a2 (by linarith) (by linarith) a3
      have : P = P' := Subtype.ext (a1.symm.trans e.symm)
      exact Set.disjoint_left.mp (H.disj _ _ hi) (hc.1 hP) (this ▸ hP'Ω)
  · by_cases hi : i = sk.r (D.j s)
    · subst hi
      obtain ⟨c'', hc''⟩ := H.lat_r s p z h5 (abs_le.mpr ⟨by linarith [H.W_ge s], h4⟩) (by linarith) (by linarith)
      have hne := ((hc.2 s).2 p z h1 h2).2 h3 h4 h5
      rw [h6, ← hc'']
      exact (D.pc _).null_inter _ _ fun e => hne (by rw [e, hc''])
    · refine emp (Set.disjoint_left.mpr fun P hP hP' => ?_)
      obtain ⟨z', a1, a2, a3, a4, a5⟩ := h7 P hP'
      obtain ⟨P', hP'Ω, e⟩ := H.tube_r (D.j s) z' a2 (by linarith) (by linarith) a3
      have : P = P' := Subtype.ext (a1.symm.trans e.symm)
      exact Set.disjoint_left.mp (H.disj _ _ hi) (hc.1 hP) (this ▸ hP'Ω)

end Good

/-! ### The mixed packing -/

/-- The cells. -/
abbrev IC : Type := (Σ i, {c : Fin (D.pc i).m // D.Kept i c}) ⊕ (Σ s, Fin (D.st s).pk.m)
/-- The copies. -/
abbrev IK : Type := Σ s, Fin (D.st s).k

open Classical in
instance : Fintype D.IC := inferInstance

/-- The charts. -/
def chC : D.IC → CellChart A := Sum.elim (fun x => (D.pc x.1).chart x.2.1) (fun x => (D.st x.1).pk.chart x.2)

/-- The copy. -/
def imK (x : D.IK) : Set Point := blockImg (sk.blk (D.j x.1)) (sk.F (D.j x.1)) A ((D.st x.1).τ x.2)

variable {D}

theorem Good.null_C {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁) (x y : D.IC)
    (h : x ≠ y) : σ ((D.chC x).image ∩ (D.chC y).image) = 0 := by
  have emp : ∀ {S T : Set Point}, Disjoint S T → σ (S ∩ T) = 0 := fun h => by rw [h.inter_eq, measure_empty]
  rcases x with ⟨i, c⟩ | ⟨s, c⟩ <;> rcases y with ⟨i', c'⟩ | ⟨s', c'⟩
  · show σ (((D.pc i).chart c.1).image ∩ ((D.pc i').chart c'.1).image) = 0
    by_cases hi : i = i'
    · subst hi
      exact (D.pc i).null_inter _ _ fun e => h (by rw [Subtype.ext e])
    · exact emp ((H.disj _ _ hi).mono c.2.1 c'.2.1)
  · exact H.null_kept_strip c.2 s' c'
  · rw [inter_comm]; exact H.null_kept_strip c'.2 s c
  · show σ (((D.st s).pk.chart c).image ∩ ((D.st s').pk.chart c').image) = 0
    by_cases hs : s = s'
    · subst hs
      exact (D.st s).pk.null_inter _ _ fun e => h (by rw [e])
    · exact emp (Set.disjoint_left.mpr fun P hP hP' => H.reg_disj hs (H.cell_reg s c hP) (H.cell_reg s' c' hP'))

theorem Good.null_K {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁) (x y : D.IK)
    (h : x ≠ y) : σ (D.imK x ∩ D.imK y) = 0 := by
  obtain ⟨s, c⟩ := x
  obtain ⟨s', c'⟩ := y
  by_cases hs : s = s'
  · subst hs
    exact (H.st_good s).null_blocks _ _ fun e => h (congrArg (Sigma.mk s) e)
  · have : Disjoint (D.imK ⟨s, c⟩) (D.imK ⟨s', c'⟩) := Set.disjoint_left.mpr fun P hP hP' =>
      H.reg_disj hs (H.tp_reg s (H.block_tp s c hP)) (H.tp_reg s' (H.block_tp s' c' hP'))
    rw [this.inter_eq, measure_empty]

theorem Good.null_CK {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁) (x : D.IC)
    (y : D.IK) : σ ((D.chC x).image ∩ D.imK y) = 0 := by
  have emp : ∀ {S T : Set Point}, Disjoint S T → σ (S ∩ T) = 0 := fun h => by rw [h.inter_eq, measure_empty]
  obtain ⟨s', c'⟩ := y
  rcases x with ⟨i, c⟩ | ⟨s, c⟩
  · exact emp ((c.2.2 s').1.mono_right (H.block_tp s' c'))
  · by_cases hs : s = s'
    · subst hs; exact (H.st_good s).null_mix c c'
    · exact emp (Set.disjoint_left.mpr fun P hP hP' =>
        H.reg_disj hs (H.cell_reg s c hP) (H.tp_reg s' (H.block_tp s' c' hP')))

/-- **The mixed packing.** -/
def mix {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁) : MixPack A sk where
  pk :=
    { m := Fintype.card D.IC
      chart := fun x => D.chC ((Fintype.equivFin D.IC).symm x)
      null_inter := fun _ _ h => H.null_C _ _ fun e => h ((Fintype.equivFin D.IC).symm.injective e) }
  k := Fintype.card D.IK
  j := fun x => D.j ((Fintype.equivFin D.IK).symm x).1
  τ := fun x => (D.st ((Fintype.equivFin D.IK).symm x).1).τ ((Fintype.equivFin D.IK).symm x).2

variable {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ} (H : D.Good w₀ s₀ cS CS κ₁ C₁)

theorem mix_img (x : Fin (mix H).k) : (mix H).img x = D.imK ((Fintype.equivFin D.IK).symm x) := rfl

theorem mem_mix_rest {P : Point} (h : P ∈ (mix H).rest) :
    (∀ x : D.IC, P ∉ (D.chC x).image) ∧ ∀ y : D.IK, P ∉ D.imK y := by
  obtain ⟨h1, h2⟩ := h
  simp only [CellPacking.rest, mem_compl_iff, mem_iUnion, not_exists] at h1 h2
  refine ⟨fun x hx => h1 ((Fintype.equivFin D.IC) x) ?_, fun y hy => h2 ((Fintype.equivFin D.IK) y) ?_⟩
  · show P ∈ (D.chC ((Fintype.equivFin D.IC).symm _)).image
    rw [Equiv.symm_apply_apply]; exact hx
  · rw [mix_img, Equiv.symm_apply_apply]; exact hy

/-- The radius of the end pieces, in units of `ρ`. -/
def Rd (j : Fin sk.nB) : ℝ := 2 * D.w j + 33

/-- The parameters of the arc `j` outside the strips. -/
def bad (D : GData A sk) (j : Fin sk.nB) : Set ℝ :=
  {t | t ∈ Icc (sk.a j) (sk.b j) ∧ ∀ s, D.j s = j → t ∉ Icc (D.t₀ s) (D.t₁ s)}

/-- The end pieces of the strip `s`. -/
def endB (D : GData A sk) (s : D.S) : Set Point :=
  {P | ‖(P : Space) - arc (D.Fr s) (D.t₀ s)‖ ≤ Rd (D := D) (D.j s) * rhoOf A} ∪
    {P | ‖(P : Space) - arc (D.Fr s) (D.t₁ s)‖ ≤ Rd (D := D) (D.j s) * rhoOf A}

/-- The five kinds of leftovers. -/
def Left (D : GData A sk) : Set Point :=
  (((⋃ i, (D.pc i).rest ∩ sk.Ω i) ∪ ⋃ s, (D.st s).rest (sk.blk (D.j s)) (D.Fr s) (D.W s) (D.t₀ s) (D.t₁ s)) ∪
    ⋃ s, D.endB s) ∪
  ((⋃ j, {P : Point | ∃ t ∈ D.bad j, ‖(P : Space) - arc (sk.F j) t‖ ≤ 2 * rhoOf A}) ∪
    ⋃ j, {P : Point | ∃ t ∈ Icc (sk.a' j) (sk.b' j), ‖(P : Space) - arc (sk.F' j) t‖ ≤ 2 * rhoOf A})

include H in
theorem end_near (s : D.S) {P : Point} {z : ℂ} {t : ℝ} (hP : wallChart (D.Fr s) z = P)
    (h1 : |z.re| ≤ D.W s + 2 * rhoOf A) (h2 : |z.im - t| ≤ 20 * rhoOf A) :
    ‖(P : Space) - arc (D.Fr s) t‖ ≤ Rd (D := D) (D.j s) * rhoOf A := by
  have hρ := H.ρ_pos
  rw [← hP, arc]
  refine (wall_lip (D.Fr s) (by linarith [H.W_le s]) (by simp)).trans ?_
  have h3 : ‖z - (t : ℂ) * Complex.I‖ ≤ (D.W s + 2 * rhoOf A) + 20 * rhoOf A := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · simpa using h1
    · simpa using h2
  have hw := H.w_ge (D.j s)
  have e : D.W s = D.w (D.j s) * rhoOf A := rfl
  unfold Rd
  nlinarith

include H in
/-- Leftover points with coordinates in a slightly longer tube. -/
theorem in_tube (s : D.S) {P : Point} (hr : P ∈ (mix H).rest) {z : ℂ} (hP : wallChart (D.Fr s) z = P)
    (h1 : |z.re| ≤ D.W s - 2 * rhoOf A) (h2 : D.t₀ s - 20 * rhoOf A ≤ z.im) (h3 : z.im ≤ D.t₁ s + 20 * rhoOf A) :
    P ∈ D.Left := by
  have hρ := H.ρ_pos
  obtain ⟨m1, m2⟩ := mem_mix_rest H hr
  by_cases h4 : D.t₀ s ≤ z.im
  · by_cases h5 : z.im ≤ D.t₁ s
    · refine Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨s, ⟨⟨z, h1, h4, h5, hP⟩, ?_⟩, ?_⟩)))
      · simp only [CellPacking.rest, mem_compl_iff, mem_iUnion, not_exists]
        exact fun c hc => m1 (Sum.inr ⟨s, c⟩) hc
      · simp only [mem_iUnion, not_exists]
        exact fun c hc => m2 ⟨s, c⟩ hc
    · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨s, Or.inr (end_near H s hP (by linarith) ?_)⟩))
      rw [abs_le]; constructor <;> linarith
  · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨s, Or.inl (end_near H s hP (by linarith) ?_)⟩))
    rw [abs_le]; constructor <;> linarith

include H in
/-- Leftover points near an arc. -/
theorem near_arcs {P y : Point} (hr : P ∈ (mix H).rest) (hPy : ‖(P : Space) - y‖ ≤ 2 * rhoOf A)
    (hy : ∀ i, y ∉ sk.Ω i) : P ∈ D.Left := by
  have hρ := H.ρ_pos
  rcases H.cover y with ⟨i, hi⟩ | ⟨j, t, h1, h2, h3⟩ | ⟨j, t, h1, h2, h3⟩
  · exact absurd hi (hy i)
  · rw [h3] at hPy
    by_cases hb : t ∈ D.bad j
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, t, hb, hPy⟩))
    · have : ∃ s, D.j s = j ∧ t ∈ Icc (D.t₀ s) (D.t₁ s) := by
        by_contra h; push Not at h; exact hb ⟨⟨h1, h2⟩, h⟩
      obtain ⟨s, rfl, ht⟩ := this
      obtain ⟨z', a1, a2, a3⟩ := wall_near (sk.F (D.j s)) (z := (t : ℂ) * Complex.I) (by simp) (P := P) (by simp)
        hPy (by linarith [H.ρ_le])
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero] at a2 a3
      rw [abs_le] at a3
      refine in_tube H s hr a1 (by linarith [H.W_ge s]) (by linarith [ht.1]) (by linarith [ht.2])
  · rw [h3] at hPy
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, t, ⟨h1, h2⟩, hPy⟩))

include H in
/-- **The leftover region.** -/
theorem mix_rest : (mix H).rest ⊆ D.Left := by
  intro P hr
  have hρ := H.ρ_pos
  obtain ⟨m1, m2⟩ := mem_mix_rest H hr
  by_cases hΩ : ∃ i, P ∈ sk.Ω i
  swap
  · exact near_arcs H hr (y := P) (by simp; linarith) (by simpa using hΩ)
  obtain ⟨i, hi⟩ := hΩ
  by_cases hc : ∃ c, P ∈ ((D.pc i).chart c).image
  swap
  · refine Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, ?_, hi⟩)))
    simpa [CellPacking.rest] using hc
  obtain ⟨c, hP⟩ := hc
  have hnk : ¬ D.Kept i c := fun hk => m1 (Sum.inl ⟨i, c, hk⟩) hP
  have hsc := H.s_pc i c
  by_cases hsub : ((D.pc i).chart c).image ⊆ sk.Ω i
  swap
  · have : ∃ y ∈ ((D.pc i).chart c).image, ∀ i, y ∉ sk.Ω i := by
      by_contra h
      push Not at h
      exact hsub (subset_of_connected (image_preconnected H.hA _) sk.Ω H.isOpen_Ω H.disj ⟨P, hP, hi⟩ h)
    obtain ⟨y, hy, hyΩ⟩ := this
    exact near_arcs H hr (chart_diam H.hA _ (hsc.trans H.s₀_le) hP hy) hyΩ
  simp only [Kept, not_and, not_forall] at hnk
  obtain ⟨s, hs⟩ := hnk hsub
  have hW1 := H.W_le s
  have hW2 := H.W_ge s
  by_cases hd : Disjoint ((D.pc i).chart c).image (D.tp s)
  swap
  · obtain ⟨Q, hQ, z, a1, a2, a3, a4⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨z', b1, b2, b3⟩ := H.coords _ hsc (D.Fr s) (by linarith) hP hQ a4.symm
    have : |z'.re| ≤ D.W s - 3 * rhoOf A := by
      have := abs_add_le (z'.re - z.re) z.re
      rw [sub_add_cancel] at this; linarith
    rw [abs_le] at b3
    exact in_tube H s hr b1 (by linarith) (by linarith) (by linarith)
  obtain ⟨p, z, h1, h2, h3⟩ := hs hd
  have fin : ∀ G : Frame, |z.re| ≤ D.W s → CentreAt A (D.Fr s) G p z → ((D.pc i).chart c).image = latCell A G p →
      (D.W s - 4 * rhoOf A < |z.re| → D.t₀ s + 10 * rhoOf A ≤ z.im → z.im ≤ D.t₁ s - 10 * rhoOf A →
        ∃ c', ((D.st s).pk.chart c').image = latCell A G p) → P ∈ D.Left := by
    intro G g1 g2 g3 g4
    have hz : |z.re| ≤ 1 / 8 := by linarith
    obtain ⟨Q, hQ, hQz⟩ := Good.centre_mem g2 hz
    rw [← g3] at hQ
    obtain ⟨z', b1, b2, b3⟩ := H.coords _ hsc (D.Fr s) hz hP hQ hQz
    have b4 := abs_add_le (z'.re - z.re) z.re
    rw [sub_add_cancel] at b4
    rw [abs_le] at b3
    by_cases k1 : |z.re| ≤ D.W s - 4 * rhoOf A
    · exact in_tube H s hr b1 (by linarith) (by linarith) (by linarith)
    by_cases k2 : D.t₀ s + 10 * rhoOf A ≤ z.im
    · by_cases k3 : z.im ≤ D.t₁ s - 10 * rhoOf A
      · obtain ⟨c', hc'⟩ := g4 (not_le.mp k1) k2 k3
        refine absurd ?_ (m1 (Sum.inr ⟨s, c'⟩))
        show P ∈ ((D.st s).pk.chart c').image
        rw [hc', ← g3]; exact hP
      · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨s, Or.inr (end_near H s b1 (by linarith) ?_)⟩))
        rw [abs_le]; constructor <;> linarith
    · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨s, Or.inl (end_near H s b1 (by linarith) ?_)⟩))
      rw [abs_le]; constructor <;> linarith
  by_cases hL : -D.W s ≤ z.re → z.re < 0 → CentreAt A (D.Fr s) (D.Gl s) p z →
      ((D.pc i).chart c).image ≠ latCell A (D.Gl s) p
  swap
  · simp only [ne_eq, Classical.not_imp, not_not] at hL
    obtain ⟨g1, g2, g3, g4⟩ := hL
    refine fin _ (abs_le.mpr ⟨g1, by linarith⟩) g3 g4 fun k1 k2 k3 => ?_
    rw [abs_of_neg g2] at k1
    exact (H.st_good s).complete_l p z g3 g1 (by linarith) k2 k3
  · obtain ⟨g1, g2, g3, g4⟩ := h3 hL
    refine fin _ (abs_le.mpr ⟨by linarith, g2⟩) g3 (not_not.mp g4) fun k1 k2 k3 => ?_
    rw [abs_of_pos g1] at k1
    exact (H.st_good s).complete_r p z g3 (by linarith) g2 k2 k3

end GData
end Paper3.SqrtLimit.U.GlueAux
