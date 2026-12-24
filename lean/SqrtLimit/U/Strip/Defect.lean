import SqrtLimit.U.Strip.Side

/-!
# Strips, part 6: what the charts of one side leave over

`Keep`: the cells that are used. `SegDef i`: the defect set of the segment `i` (the whole segment up to the wall line if it
is bad; else its two ends, the neighbourhoods of the cores, and the end of the wall). `DefOut`: below the first and above
the last segment. `coverage`: every other point of the strip lies in a kept cell, or in a hexagon of the lattice of
a good segment with centre left of `Xr` (these belong to the block).
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

/-- The cells that are kept. -/
def Keep : S.ι → ℂ → Prop :=
  Sum.elim (fun i p => S.Xr ≤ (S.o i.1 + S.a i.1 * p).re)
    (Sum.elim (fun _ _ => True) fun _ p => ∃ Z ∈ S.DG, Tr.Tf S.F S.G Z = p ∧
      7 * S.ρ ≤ Z.im ∧ Z.im ≤ S.T - 7 * S.ρ ∧ Z.re ≤ S.W)

/-- The size of the neighbourhoods, in units of `ρ`. -/
def Kc (_S : Side C₃ C₄ s₀) : ℝ := C₃ + 620

/-- The height of the core `k` of the segment `i`. -/
def cy (i : S.GI) (k : ℕ) : ℝ := S.Yb i.1 + 5 * S.ρ + (S.wl i).y k

/-- The defect set of the segment `i`. -/
def SegDef (i : Fin S.J) : Set ℂ :=
  {Z | (S.bad i ∧ (S.Xr - 2 * S.ρ ≤ Z.re ∧ Z.re ≤ S.Xw + S.Kc * S.ρ) ∧ S.Yb i ≤ Z.im ∧ Z.im ≤ S.Yb i + S.ℓ) ∨
    ∃ h : ¬ S.bad i,
      ((S.Xr - 2 * S.ρ ≤ Z.re ∧ Z.re ≤ S.Xw + 7 * S.ρ) ∧
        (S.Yb i ≤ Z.im ∧ Z.im ≤ S.Yb i + 11 * S.ρ ∨ S.Yb i + S.ℓ - 11 * S.ρ ≤ Z.im ∧ Z.im ≤ S.Yb i + S.ℓ)) ∨
      (|Z.re - S.Xw| ≤ S.Kc * S.ρ ∧ ∃ k ≤ (S.wl ⟨i, h⟩).n, |Z.im - S.cy ⟨i, h⟩ k| ≤ S.Kc * S.ρ) ∨
      (|Z.re - S.Xw| ≤ S.Kc * S.ρ ∧ S.cy ⟨i, h⟩ (S.wl ⟨i, h⟩).n ≤ Z.im ∧ Z.im ≤ S.Yb i + S.ℓ)}

/-- Below the first and above the last segment. -/
def DefOut : Set ℂ :=
  {Z | (S.Xr - 2 * S.ρ ≤ Z.re ∧ Z.re ≤ S.W) ∧ (0 ≤ Z.im ∧ Z.im ≤ S.Y0 ∨ S.Yb S.J ≤ Z.im ∧ Z.im ≤ S.T)}

theorem sub_bounds {Z Z' : ℂ} {d : ℝ} (h : ‖Z' - Z‖ < d) :
    Z.re - d < Z'.re ∧ Z'.re < Z.re + d ∧ Z.im - d < Z'.im ∧ Z'.im < Z.im + d := by
  have a1 := abs_lt.mp ((Complex.abs_re_le_norm (Z' - Z)).trans_lt h)
  have a2 := abs_lt.mp ((Complex.abs_im_le_norm (Z' - Z)).trans_lt h)
  rw [Complex.sub_re] at a1; rw [Complex.sub_im] at a2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Near a point of a lens interval where the gap is large, everything lies in the lens. -/
theorem lens_ball (x : S.LensIx) {Z' Z : ℂ} (hd : ‖Z' - Z‖ < 6 * S.ρ)
    (hg : (C₃ + 600) * S.ρ ≤ gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im)
    (hx : |(Z' - S.base x.1.1).re| ≤
      gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im / 4 + 6 * S.ρ)
    (Z'' : ℂ) (hd' : ‖Z'' - Z‖ < 6 * S.ρ) : Z'' ∈ S.Dl x := by
  have hρ := S.ρ_pos
  have hC := S.hC₃
  have h12 : ‖Z'' - Z'‖ < 12 * S.ρ := by
    have := norm_sub_le_norm_sub_add_norm_sub Z'' Z Z'
    rw [norm_sub_rev Z Z'] at this; linarith
  have h1 := (S.L x).gap_lip (Z' - S.base x.1.1).im (Z'' - S.base x.1.1).im
  rw [(S.wl x.1).y₀_eq, (S.wl x.1).y₁_eq] at h1
  have h2 := Complex.abs_im_le_norm (Z'' - Z')
  have h3 := Complex.abs_re_le_norm (Z'' - Z')
  have e1 : (Z' - S.base x.1.1).im - (Z'' - S.base x.1.1).im = -(Z'' - Z').im := by
    simp only [Complex.sub_im]; ring
  have e2 : (Z'' - S.base x.1.1).re = (Z' - S.base x.1.1).re + (Z'' - Z').re := by
    simp only [Complex.sub_re]; ring
  rw [e1, abs_neg] at h1
  have h4 := abs_add_le (Z' - S.base x.1.1).re (Z'' - Z').re
  rw [← e2] at h4
  have h5 : 600 * S.ρ ≤ (C₃ + 600) * S.ρ := by nlinarith
  have h6 : (C₃ + 20) * S.ρ = (C₃ + 600) * S.ρ - 580 * S.ρ := by ring
  show |(Z'' - S.base x.1.1).re| + 4 * S.ρ < 3 / 10 * gapDist (S.L x).y₀ (S.L x).y₁ (Z'' - S.base x.1.1).im ∧
    (C₃ + 20) * S.ρ < gapDist (S.L x).y₀ (S.L x).y₁ (Z'' - S.base x.1.1).im
  rw [(S.wl x.1).y₀_eq, (S.wl x.1).y₁_eq]
  constructor
  · nlinarith
  · linarith

/-- If the gap is small, the point is near a core. -/
theorem core_near (x : S.LensIx) {Z' Z : ℂ} (hd : ‖Z' - Z‖ < 6 * S.ρ)
    (h0 : (S.wl x.1).y x.2 ≤ (Z' - S.base x.1.1).im) (h1 : (Z' - S.base x.1.1).im ≤ (S.wl x.1).y (x.2 + 1))
    (hg : gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im < (C₃ + 600) * S.ρ)
    (hx : |(Z' - S.base x.1.1).re| ≤
      gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im / 4 + 6 * S.ρ) :
    Z ∈ S.SegDef x.1.1 := by
  have hρ := S.ρ_pos
  have hC := S.hC₃
  obtain ⟨b1, b2, b3, b4⟩ := sub_bounds hd
  have hK : S.Kc * S.ρ = (C₃ + 600) * S.ρ + 20 * S.ρ := by unfold Kc; ring
  have h5 : 600 * S.ρ ≤ (C₃ + 600) * S.ρ := by nlinarith
  rw [Complex.sub_re, base_re] at hx
  rw [Complex.sub_im, base_im] at h0 h1 hg hx
  have hx' := abs_le.mp hx
  refine Or.inr ⟨x.1.2, Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩)⟩
  show ∃ k ≤ (S.wl x.1).n, |Z.im - S.cy x.1 k| ≤ S.Kc * S.ρ
  unfold gapDist at hg
  rcases min_lt_iff.mp hg with h | h
  · refine ⟨x.2, x.2.isLt.le, ?_⟩
    rw [cy, abs_le]; constructor <;> linarith
  · refine ⟨x.2 + 1, x.2.isLt, ?_⟩
    rw [cy, abs_le]; constructor <;> linarith

/-- Away from the defect set, the ball of radius `6ρ` lies in one chart. -/
theorem ball_cases {Z : ℂ} (hx0 : S.Xr - 2 * S.ρ ≤ Z.re) (hx1 : Z.re ≤ S.W - 2 * S.ρ) (hy0 : 0 ≤ Z.im)
    (hy1 : Z.im ≤ S.T) : Z ∈ S.DefOut ∨ (∃ i, Z ∈ S.SegDef i) ∨
      ∃ κ, ∀ Z', ‖Z' - Z‖ < 6 * S.ρ → Z' ∈ S.Dom κ := by
  have hρ := S.ρ_pos
  have hC := S.hC₃
  by_cases hmid : ∃ Z', ‖Z' - Z‖ < 6 * S.ρ ∧ ∃ x, Z' ∈ S.mid x
  · obtain ⟨Z', hd, x, hZ', hw⟩ := hmid
    right
    have hVb := S.Dl_Vb hZ'
    have him := (S.L x).im_mem S.params hVb
    rw [(S.wl x.1).y₀_eq, (S.wl x.1).y₁_eq] at him
    have h1 := (S.wl x.1).w_le x.2 _ ((S.L x).sub hVb)
    have h2 : |(Z' - S.base x.1.1).re| ≤
        gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im / 4 + 6 * S.ρ := by
      linarith
    rcases le_or_gt ((C₃ + 600) * S.ρ)
      (gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z' - S.base x.1.1).im) with h | h
    · exact Or.inr ⟨Sum.inr (Sum.inl x), S.lens_ball x hd h h2⟩
    · exact Or.inl ⟨x.1.1, S.core_near x hd him.1.le him.2.le h h2⟩
  push Not at hmid
  by_cases h0 : Z.im ≤ S.Y0
  · exact Or.inl ⟨⟨hx0, by linarith⟩, Or.inl ⟨hy0, h0⟩⟩
  by_cases h1 : S.Yb S.J ≤ Z.im
  · exact Or.inl ⟨⟨hx0, by linarith⟩, Or.inr ⟨h1, hy1⟩⟩
  push Not at h0 h1
  right
  obtain ⟨i, hi, hi0, hi1⟩ := Defect.exists_step S.Yb S.J (by simpa [Yb] using h0.le) h1
  rw [S.Yb_succ] at hi1
  rcases lt_or_ge (S.Xw + 6 * S.ρ) Z.re with hu | hu
  · refine Or.inr ⟨Sum.inr (Sum.inr ()), fun Z' hd => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := sub_bounds hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hmid Z' hd⟩
  have hKρ : 621 * S.ρ ≤ S.Kc * S.ρ := mul_le_mul_of_nonneg_right (by unfold Kc; linarith) hρ.le
  by_cases hb : S.bad i
  · exact Or.inl ⟨⟨i, hi⟩, Or.inl ⟨hb, ⟨hx0, by linarith⟩, hi0, hi1⟩⟩
  by_cases hg0 : Z.im ≤ S.Yb i + 11 * S.ρ
  · exact Or.inl ⟨⟨i, hi⟩, Or.inr ⟨hb, Or.inl ⟨⟨hx0, by linarith⟩, Or.inl ⟨hi0, hg0⟩⟩⟩⟩
  by_cases hg1 : S.Yb i + S.ℓ - 11 * S.ρ ≤ Z.im
  · exact Or.inl ⟨⟨i, hi⟩, Or.inr ⟨hb, Or.inl ⟨⟨hx0, by linarith⟩, Or.inr ⟨hg1, hi1⟩⟩⟩⟩
  push Not at hg0 hg1
  set I : S.GI := ⟨⟨i, hi⟩, hb⟩ with hI
  rcases lt_or_ge Z.re (S.Xw - 6 * S.ρ) with hu' | hu'
  · refine Or.inr ⟨Sum.inl I, fun Z' hd => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := sub_bounds hd
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, hmid Z' hd⟩
    · show S.Yb i + 4 * S.ρ < Z'.im; linarith
    · show Z'.im < S.Yb i + S.ℓ - 4 * S.ρ; linarith
  by_cases he : S.cy I (S.wl I).n ≤ Z.im
  · exact Or.inl ⟨⟨i, hi⟩, Or.inr ⟨hb, Or.inr (Or.inr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, he, hi1⟩)⟩⟩
  push Not at he
  have hcy : ∀ k, S.cy I k = S.Yb i + 5 * S.ρ + (S.wl I).y k := fun k => rfl
  rw [hcy] at he
  obtain ⟨k, hk, hk0, hk1⟩ := Defect.exists_step (S.wl I).y (t := Z.im - (S.Yb i + 5 * S.ρ)) (S.wl I).n
    (by rw [(S.wl I).y_zero]; linarith) (by linarith)
  let x : S.LensIx := ⟨I, ⟨k, hk⟩⟩
  have him : (Z - S.base x.1.1).im = Z.im - (S.Yb i + 5 * S.ρ) := by
    rw [Complex.sub_im, base_im]
  have hre : (Z - S.base x.1.1).re = Z.re - S.Xw := by rw [Complex.sub_re, base_re]
  have hself : ‖Z - Z‖ < 6 * S.ρ := by simpa using hρ
  have h2 : |(Z - S.base x.1.1).re| ≤
      gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z - S.base x.1.1).im / 4 + 6 * S.ρ := by
    have : 0 ≤ gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z - S.base x.1.1).im := by
      rw [him]; exact le_min (by show 0 ≤ _ - (S.wl I).y k; linarith) (by show 0 ≤ (S.wl I).y (k + 1) - _; linarith)
    rw [hre]
    have : |Z.re - S.Xw| ≤ 6 * S.ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rcases le_or_gt ((C₃ + 600) * S.ρ)
    (gapDist ((S.wl x.1).y x.2) ((S.wl x.1).y (x.2 + 1)) (Z - S.base x.1.1).im) with h | h
  · exact Or.inr ⟨Sum.inr (Sum.inl x), S.lens_ball x hself h h2⟩
  · exact Or.inl ⟨x.1.1, S.core_near x hself (by rw [him]; exact hk0) (by rw [him]; exact hk1) h h2⟩

/-- **Coverage** of the strip `Xr − 2ρ ≤ x ≤ W − 2ρ`. -/
theorem coverage {Z : ℂ} (hx0 : S.Xr - 2 * S.ρ ≤ Z.re) (hx1 : Z.re ≤ S.W - 2 * S.ρ) (hy0 : 0 ≤ Z.im)
    (hy1 : Z.im ≤ S.T) {P : Point} (hP : (P : Space) = wallChart S.F Z) :
    (Z ∈ S.DefOut ∨ ∃ i, Z ∈ S.SegDef i) ∨
    (∃ κ p, S.atlas.Adm κ p ∧ S.Keep κ p ∧ P ∈ S.atlas.cell κ p) ∨
    ∃ i : S.GI, (S.Yb i.1 + 4 * S.ρ < Z.im ∧ Z.im < S.Yb i.1 + S.ℓ - 4 * S.ρ) ∧
      ∃ q, IsLat S.A q ∧ (S.o i.1 + S.a i.1 * q).re < S.Xr ∧ conj (S.a i.1) * (Z - S.o i.1) ∈ hexAt S.A q := by
  have hρ := S.ρ_pos
  rcases S.ball_cases hx0 hx1 hy0 hy1 with h | h | ⟨κ, hκ⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  have hbox := S.Dom_box κ (hκ Z (by simpa using hρ))
  obtain ⟨κ', p, hadm, hPc⟩ := S.exists_cell_of_ball hκ hP
  obtain ⟨Zp, hZp, hg, hcell⟩ := S.cell_pt hadm
  obtain ⟨Z₁, hZ₁, h1, h2, h3⟩ := hcell P hPc
  have hZZ : Z = Z₁ := S.box_inj hbox (S.Dom_box _ hZ₁) (hP.symm.trans h1)
  subst hZZ
  by_cases hk : S.Keep κ' p
  · exact Or.inr (Or.inl ⟨κ', p, hadm, hk, hPc⟩)
  rcases κ' with i | x | u
  · exact Or.inr (Or.inr ⟨i, hZ₁.2.1, p, hadm.1, not_le.mp hk, h2⟩)
  · exact absurd trivial hk
  · left; left
    rw [norm_sub_rev] at h3
    obtain ⟨b1, b2, b3, b4⟩ := sub_bounds (h3.trans_lt (by linarith : 21 / 20 * S.ρ < 2 * S.ρ))
    have hk' : ¬ (7 * S.ρ ≤ Zp.im ∧ Zp.im ≤ S.T - 7 * S.ρ ∧ Zp.re ≤ S.W) := fun h =>
      hk ⟨Zp, hZp, hg, h⟩
    refine ⟨⟨hx0, by linarith⟩, ?_⟩
    by_cases c1 : 7 * S.ρ ≤ Zp.im
    · by_cases c2 : Zp.im ≤ S.T - 7 * S.ρ
      · exact absurd ⟨c1, c2, by linarith⟩ hk'
      · right
        have := S.Yb_le le_rfl
        exact ⟨by linarith, hy1⟩
    · left
      have := S.Y0_ge
      exact ⟨hy0, by linarith⟩

end Side

end Paper3.SqrtLimit.U.StripAux
