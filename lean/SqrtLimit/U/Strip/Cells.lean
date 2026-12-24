import SqrtLimit.U.Strip.Defect

/-!
# Strips, part 7: the kept cells of one side

Their strain is `≤ s₀`, their position, and near the long side `x = W` they are exactly the lattice cells of `G`.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

theorem W_pos : 100 * S.H ≤ S.W := by
  have h1 : |S.Xr| + 100 * S.H ≤ S.W := S.W_ge
  linarith [abs_nonneg S.Xr]

/-- The strain of an admissible cell. -/
theorem s_le (hr : 36 * S.r ^ 2 ≤ s₀) {κ : S.ι} {p : ℂ} (h : S.atlas.Adm κ p) : S.atlas.s κ p ≤ s₀ := by
  have hr2 := S.r2_le
  have h0 := sq_nonneg S.r
  rcases κ with i | x | u
  · show 2 * S.r ^ 4 ≤ s₀
    nlinarith
  · show sLs (S.L x) S.params (S.r ^ 2) (S.a x.1.1) p ≤ s₀
    have hW : hexAt S.A p ⊆ (S.L x).W (S.a x.1.1) := by
      refine Subset.trans ?_ (S.lens_W x)
      have := h.2.1
      exact this
    have hz := (S.L x).Vo_sub_Vb S.params ((S.L x).inv_mem_Vo S.params (hW (P1.self_mem_hexAt _ p)))
    have h1 := (S.L x).dTs _ ((S.L x).sub hz)
    have hw := (S.L x).w_pos S.params hz
    unfold sLs
    rw [abs_of_pos hw]
    nlinarith [S.s₀_pos]
  · show 18 * S.r ^ 2 ≤ s₀
    linarith

/-- The cells of a segment lattice. -/
theorem win_cell {i : S.GI} {p : ℂ} (h : S.atlas.Adm (Sum.inl i) p) {Z : ℂ} (hZ : conj (S.a i.1) * (Z - S.o i.1) ∈ hexAt S.A p) :
    Z ∈ S.Dw i := by
  have hW : hexAt S.A p ⊆ S.g (Sum.inl i) '' S.Dom (Sum.inl i) := h.2.1
  obtain ⟨Z', hZ', he⟩ := hW hZ
  have he' : conj (S.a i.1) * (Z' - S.o i.1) = conj (S.a i.1) * (Z - S.o i.1) := he
  have hne : conj (S.a i.1) ≠ 0 := by simpa using S.a_ne i.1
  rw [← sub_left_injective (mul_left_cancel₀ hne he')]
  exact hZ'

theorem win_image {i : S.GI} {p : ℂ} (h : S.atlas.Adm (Sum.inl i) p) {P : Point} (hP : P ∈ S.atlas.cell (Sum.inl i) p) :
    ∃ Z, conj (S.a i.1) * (Z - S.o i.1) ∈ hexAt S.A p ∧ (P : Space) = wallChart S.F Z := by
  obtain ⟨Zp, hZp, hg, hcell⟩ := S.cell_pt h
  obtain ⟨Z, hZ, h1, h2, h3⟩ := hcell P hP
  exact ⟨Z, h2, h1⟩

/-- Position of the kept cells. -/
theorem keep_pos {κ : S.ι} {p : ℂ} (h : S.atlas.Adm κ p) (hk : S.Keep κ p) {P : Point} (hP : P ∈ S.atlas.cell κ p) :
    ∃ Z ∈ S.Box, (P : Space) = wallChart S.F Z ∧ S.Xr - S.ρ ≤ Z.re ∧ ((∃ i, κ = Sum.inl i) ∨ S.Xr + 3 * S.ρ ≤ Z.re) := by
  have hρ := S.ρ_pos
  have hH := S.H_ge
  obtain ⟨x1, -, -⟩ := S.Xw_facts
  obtain ⟨Zp, hZp, hg, hcell⟩ := S.cell_pt h
  obtain ⟨Z, hZ, h1, h2, h3⟩ := hcell P hP
  refine ⟨Z, S.Dom_box _ hZ, h1, ?_⟩
  rcases κ with i | x | u
  · refine ⟨?_, Or.inl ⟨i, rfl⟩⟩
    have hk' : S.Xr ≤ (S.o i.1 + S.a i.1 * p).re := hk
    have e : Z - (S.o i.1 + S.a i.1 * p) = S.a i.1 * (S.g (Sum.inl i) Z - p) := by
      show _ = S.a i.1 * (conj (S.a i.1) * (Z - S.o i.1) - p)
      linear_combination (-(Z - S.o i.1)) * S.unit_mul i.1
    have h4 := P1.norm_sub_le_of_mem_hexAt S.hA h2
    have h5 := Complex.abs_re_le_norm (Z - (S.o i.1 + S.a i.1 * p))
    rw [e, norm_mul, S.norm_a, one_mul, ← e, Complex.sub_re] at h5
    have h4' : ‖S.g (Sum.inl i) Z - p‖ ≤ 4 / 5 * S.ρ := h4
    linarith [(abs_le.mp (h5.trans h4')).1]
  · have h4 := (S.Dl_pos hZ).1
    rw [S.D_eq] at h4
    have := (abs_le.mp h4).1
    exact ⟨by linarith, Or.inr (by linarith)⟩
  · have h4 : S.Xw < Z.re := hZ.1.1
    exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Near the long side there are only lattice cells of `G`. -/
theorem keep_in {κ : S.ι} {p : ℂ} (h : S.atlas.Adm κ p) (hk : S.Keep κ p) :
    S.atlas.cell κ p ⊆ tube S.F (S.W - 5 * S.ρ) (5 * S.ρ) (S.T - 5 * S.ρ) ∨
    ∃ p' z, 5 * S.ρ ≤ z.im ∧ z.im ≤ S.T - 5 * S.ρ ∧ 0 < z.re ∧ z.re ≤ S.W ∧ CentreAt S.A S.F S.G p' z ∧
      S.atlas.cell κ p = latCell S.A S.G p' := by
  have hρ := S.ρ_pos
  have hH := S.H_ge
  obtain ⟨x1, x2, x3⟩ := S.Xw_facts
  have x2' := abs_le.mp x2
  have x3' := abs_le.mp x3
  have hW := S.W_pos
  obtain ⟨Zp, hZp, hg, hcell⟩ := S.cell_pt h
  rcases κ with i | x | u
  · left
    intro P hP
    obtain ⟨Z, hZ, h1, h2, h3⟩ := hcell P hP
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := hZ
    have := S.Yb_ge i.1; have := S.Yb_end i
    exact ⟨Z, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, h1.symm⟩
  · left
    intro P hP
    obtain ⟨Z, hZ, h1, h2, h3⟩ := hcell P hP
    obtain ⟨b1, -, -, b4, b5⟩ := S.Dl_pos hZ
    rw [S.D_eq] at b1
    have b1' := abs_le.mp b1
    have := S.Yb_ge x.1.1; have := S.Yb_end x.1
    exact ⟨Z, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, h1.symm⟩
  · obtain ⟨Zq, hZq, hTf, c1, c2, c3⟩ := hk
    have hZZ : Zq = Zp := by
      refine S.box_inj (S.Dom_box (Sum.inr (Sum.inr ())) hZq) (S.Dom_box _ hZp) ?_
      rw [← (S.Tf_bounds (S.Dom_box (Sum.inr (Sum.inr ())) hZq)).1, ← (S.Tf_bounds (S.Dom_box _ hZp)).1, hTf]
      congr 1; exact hg.symm
    subst hZZ
    rcases le_or_gt Zq.re (S.W / 2) with hx | hx
    · left
      intro P hP
      obtain ⟨Z, hZ, h1, h2, h3⟩ := hcell P hP
      obtain ⟨b1, b2, b3, b4⟩ := sub_bounds (h3.trans_lt (by linarith : 21 / 20 * S.ρ < 2 * S.ρ))
      have : S.Xw < Zq.re := hZq.1.1
      exact ⟨Z, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, h1.symm⟩
    · right
      obtain ⟨d1, d2, d3⟩ := S.Tf_bounds (S.Dom_box _ hZp)
      refine ⟨p, Zq, by linarith, by linarith, by linarith, c3, ⟨h.1, ?_, ?_⟩, rfl⟩
      · rw [← hTf]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        linarith [S.r_le]
      · rw [← hTf]; exact d1

/-- … and all of them. -/
theorem complete {p z : ℂ} (h : CentreAt S.A S.F S.G p z) (h1 : S.W - 5 * S.ρ ≤ z.re) (h2 : z.re ≤ S.W)
    (h3 : 10 * S.ρ ≤ z.im) (h4 : z.im ≤ S.T - 10 * S.ρ) :
    S.atlas.Adm (Sum.inr (Sum.inr ())) p ∧ S.Keep (Sum.inr (Sum.inr ())) p ∧
      S.atlas.cell (Sum.inr (Sum.inr ())) p = latCell S.A S.G p := by
  have hρ := S.ρ_pos
  have hH := S.H_ge
  obtain ⟨x1, x2, x3⟩ := S.Xw_facts
  have x3' := abs_le.mp x3
  obtain ⟨hp, hp1, hpz⟩ := h
  have hball : ∀ Z', ‖Z' - z‖ < 4 * S.ρ → Z' ∈ S.DG := by
    intro Z' hd
    obtain ⟨b1, b2, b3, b4⟩ := sub_bounds hd
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
    have := (S.Dl_pos hx.1).1
    rw [S.D_eq] at this
    linarith [(abs_le.mp this).2]
  have hzD : z ∈ S.DG := hball z (by simpa using hρ)
  have hbox := S.Dom_box (Sum.inr (Sum.inr ())) hzD
  obtain ⟨d1, d2, d3⟩ := S.Tf_bounds hbox
  have hTf : Tr.Tf S.F S.G z = p := by
    have i1 : |(Tr.Tf S.F S.G z).im| < 1 := by linarith [S.r_le]
    refine S.G.injective_Ψ i1 ?_ (d1.trans hpz.symm)
    have := abs_sub (Tr.Tf S.F S.G z).re p.re
    have := Complex.abs_re_le_norm p
    linarith [S.r_le, pi_gt_three]
  exact ⟨S.adm_of_ball (κ := Sum.inr (Sum.inr ())) hp hzD hTf hball, ⟨z, hzD, hTf, by linarith, by linarith, h2⟩, rfl⟩

end Side

end Paper3.SqrtLimit.U.StripAux
