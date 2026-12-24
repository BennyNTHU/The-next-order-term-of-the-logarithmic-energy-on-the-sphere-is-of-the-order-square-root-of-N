import SqrtLimit.U.Strip.Middle

/-!
# Strips, part 14: gluing the two sides and the copies

`glue`: a strip from the outputs of the two sides (`SideOut`, right side in the frame `shiftF F t₀`, left side in
`flipF (shiftF F t₁)`), for `T = t₁ − t₀ ≥ 20ρ`. `empty_strip`: the strip without cells for `T < 20ρ`.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-! ## Changing the frame -/

theorem tube_shift (F : Frame) {w a c t₀ : ℝ} {x y : ℝ} (hx : x = t₀ + a) (hy : y = t₀ + c) :
    tube (shiftF F t₀) w a c ⊆ tube F w x y := by
  rintro P ⟨Z, h1, h2, h3, h4⟩
  refine ⟨Z + (t₀ : ℂ) * Complex.I, by simpa using h1, ?_, ?_, by rw [← wall_shift]; exact h4⟩
  · simp; linarith
  · simp; linarith

/-- The turned chart in terms of the shifted one. -/
theorem wall_flip' (F : Frame) (t₁ : ℝ) (Z : ℂ) :
    wallChart (flipF (shiftF F t₁)) Z = wallChart F ((t₁ : ℂ) * Complex.I - Z) := by
  rw [wall_flip, wall_shift]; congr 1; ring

theorem wall_flip'' (F : Frame) (t₀ T : ℝ) (Z : ℂ) :
    wallChart (flipF (shiftF F (t₀ + T))) Z = wallChart (shiftF F t₀) ((T : ℂ) * Complex.I - Z) := by
  rw [wall_flip', wall_shift]; congr 1; push_cast; ring

theorem tube_flip (F : Frame) {w a c t₁ : ℝ} {x y : ℝ} (hx : x = t₁ - c) (hy : y = t₁ - a) :
    tube (flipF (shiftF F t₁)) w a c ⊆ tube F w x y := by
  rintro P ⟨Z, h1, h2, h3, h4⟩
  refine ⟨(t₁ : ℂ) * Complex.I - Z, by simpa using h1, ?_, ?_, by rw [← wall_flip']; exact h4⟩
  · simp; linarith
  · simp; linarith

/-! ## The blocks -/

section Copies

set_option linter.unusedSectionVars false

variable {b : Block} {A : ℝ} {F : Frame} {t₀ T : ℝ} {k : ℕ} (hA : 0 < A) (hT : T ≤ 1 / 10)
  (hk : Tau b A k ≤ T - 10 * rhoOf A) (hx : (|b.xl| + |b.xr| + 3) * rhoOf A ≤ 1 / 100)
include hA hT hk hx

theorem xs_bounds : |√A * b.xl| ≤ |b.xl| * rhoOf A ∧ |√A * b.xr| ≤ |b.xr| * rhoOf A ∧
    0 ≤ |b.xl| * rhoOf A ∧ 0 ≤ |b.xr| * rhoOf A ∧ |b.xl| * rhoOf A + |b.xr| * rhoOf A + 3 * rhoOf A ≤ 1 / 100 := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  have h : ∀ x : ℝ, |√A * x| ≤ |x| * rhoOf A := fun x => by
    rw [abs_mul, abs_of_pos l0, mul_comm]; exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
  exact ⟨h _, h _, by positivity, by positivity, by linarith⟩

theorem copy_pos {c : ℕ} (hc : c < k) {P : Point} (h : P ∈ blockImg b F A (t₀ + Tau b A c)) :
    ∃ Z : ℂ, (P : Space) = wallChart (shiftF F t₀) Z ∧ (Tau b A c ≤ Z.im ∧ Z.im ≤ Tau b A (c + 1)) ∧
      |Z.re| ≤ |b.xl| * rhoOf A + |b.xr| * rhoOf A + 2 * rhoOf A ∧ |Z.re| ≤ 1 / 50 ∧ |Z.im| ≤ 1 / 10 ∧
      10 * rhoOf A ≤ Z.im ∧ Z.im ≤ T - 10 * rhoOf A := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  obtain ⟨x1, x2, x3, x4, x5⟩ := xs_bounds hA hT hk hx
  obtain ⟨z, hz, e1, e2, e3, e4, e5⟩ := mem_copy hA h
  have h5 := tau_mono (b := b) hA (show c + 1 ≤ k from hc)
  have h6 := tau_mono (b := b) hA (Nat.zero_le c)
  have hT0 : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
  have x1' := abs_le.mp x1; have x2' := abs_le.mp x2
  have hre : |((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).re| ≤ |b.xl| * rhoOf A + |b.xr| * rhoOf A + 2 * rhoOf A :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨_, e1, ⟨e2, e3⟩, hre, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem null_lt {c c' : ℕ} (hc' : c' < k) (h : c < c') :
    σ (blockImg b F A (t₀ + Tau b A c) ∩ blockImg b F A (t₀ + Tau b A c')) = 0 := by
  have hρ := P1.rhoOf_pos hA
  refine measure_mono_null ?_ (P1.null_curve (fun t : ℝ => wallChart (shiftF F t₀) ((t : ℂ) + (Tau b A c' : ℂ) * Complex.I))
    (R := 1 / 50) (L := 101 / 100) (by norm_num) (by norm_num) ?_ ?_)
  · rintro P ⟨h1, h2⟩
    obtain ⟨Z, e1, ⟨e2, e3⟩, -, e4, e5, -, -⟩ := copy_pos hA hT hk hx (h.trans hc') h1
    obtain ⟨Z', f1, ⟨f2, f3⟩, -, f4, f5, -, -⟩ := copy_pos hA hT hk hx hc' h2
    have hZ : Z = Z' := by
      refine wall_injective _ (by linarith) ?_ (e1.symm.trans f1)
      have := abs_sub Z.im Z'.im
      linarith [pi_gt_three]
    subst hZ
    have h5 := tau_mono (b := b) hA (Nat.succ_le_of_lt h)
    have him : Z.im = Tau b A c' := le_antisymm (e3.trans h5) f2
    refine ⟨Z.re, abs_le.mp e4, ?_⟩
    rw [e1, ← him, Complex.re_add_im]
  · intro t ht
    have := abs_le.mpr ht
    exact norm_wall _ (by simp; linarith)
  · intro t ht t' ht'
    have h1 := abs_le.mpr ht; have h2 := abs_le.mpr ht'
    refine (wall_upper _ (by simp; linarith) (by simp; linarith)).trans (le_of_eq ?_)
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem null_copies {c c' : ℕ} (hc : c < k) (hc' : c' < k) (h : c ≠ c') :
    σ (blockImg b F A (t₀ + Tau b A c) ∩ blockImg b F A (t₀ + Tau b A c')) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact null_lt hA hT hk hx hc' h
  · rw [inter_comm]; exact null_lt hA hT hk hx hc h

/-- **Gluing.** -/
theorem glue {Gl Gr : Frame} {s₀ W : ℝ} {ar or al ol : ℕ → ℂ} {br bl : ℕ → Prop} {pkr pkl : CellPacking A} {Dr Dl : Set Point}
    {ℓ Yr Yl : ℝ} {Jr Jl : ℕ} (hW : (|b.xl| + |b.xr| + 7) * rhoOf A ≤ W)
    (hWs : W ≤ 1 / 50) (hρ3 : rhoOf A ≤ 1 / 1000)
    (hr : SideOut A (shiftF F t₀) Gr s₀ W T ℓ Yr (√A * b.xr) Jr ar or br pkr Dr)
    (hl : SideOut A (flipF (shiftF F (t₀ + T))) Gl s₀ W T ℓ Yl (-(√A * b.xl)) Jl al ol bl pkl Dl)
    (hBr : BSide A (shiftF F t₀) ℓ Yr (√A * b.xr) Jr ar or br (Bl b F A t₀ k))
    (hBl : BSide A (flipF (shiftF F (t₀ + T))) ℓ Yl (-(√A * b.xl)) Jl al ol bl (Bl b F A t₀ k))
    (har : ∀ i, ‖ar i‖ = 1) (hal : ∀ i, ‖al i‖ = 1) {c₀ C C₁ κ M Q : ℝ}
    (hct : T - Tau b A k ≤ (C₁ - 10) * rhoOf A)
    (hD : Spread c₀ (rhoOf A) (Dr ∪ (Dl ∪ Mid b A F t₀ T k)) M)
    (hM : M ≤ T / rhoOf A * (C * b.tol + κ) + C₁ * (1 + log (1 / rhoOf A)))
    (hs : ∑ j, ((pkr.chart j).s ^ 2 + (pkr.chart j).o) + ∑ j, ((pkl.chart j).s ^ 2 + (pkl.chart j).o) ≤ Q)
    (hQ : Q ≤ T / rhoOf A * (C * b.tol + κ) + C₁) :
    ∃ st : Strip A, st.Good b F Gl Gr W t₀ (t₀ + T) s₀ c₀ C C₁ κ := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  obtain ⟨x1, x2, x3, x4, x5⟩ := xs_bounds hA hT hk hx
  have x1' := abs_le.mp x1; have x2' := abs_le.mp x2
  have hxx := mul_le_mul_of_nonneg_left b.xl_lt l0.le
  have hW' : |b.xl| * rhoOf A + |b.xr| * rhoOf A + 7 * rhoOf A ≤ W := by
    linarith [show (|b.xl| + |b.xr| + 7) * rhoOf A = |b.xl| * rhoOf A + |b.xr| * rhoOf A + 7 * rhoOf A by ring]
  have hflip := wall_flip'' F t₀ T
  -- the union of the packings
  obtain ⟨pk, u1, u2, u3, u4⟩ := exists_union pkr pkl (fun i j => by
    have : (pkr.chart i).image ∩ (pkl.chart j).image = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro P ⟨h1, h2⟩
      obtain ⟨Z, a1, a2, a3, a4⟩ := hr.pos i P h1
      obtain ⟨Z', b1, b2, b3, b4⟩ := hl.pos j P h2
      rw [hflip] at b3
      have e1 := inner_wall_w (shiftF F t₀) Z
      have e2 := inner_wall_w (shiftF F t₀) ((T : ℂ) * Complex.I - Z')
      rw [← a3] at e1; rw [← b3] at e2
      have e3 : ((T : ℂ) * Complex.I - Z').re = -Z'.re := by simp
      rw [e3] at e2
      linarith
    rw [this, measure_empty])
  refine ⟨⟨pk, k, fun c => t₀ + Tau b A c⟩, ?_⟩
  have hsub : ∀ c : Fin k, blockImg b F A (t₀ + Tau b A c) ⊆ Bl b F A t₀ k := fun c =>
    subset_iUnion (fun c : Fin k => blockImg b F A (t₀ + Tau b A c)) c
  exact
  { s_le := fun j => by
      rcases u1 j with ⟨i, hi⟩ | ⟨i, hi⟩
      · show (pk.chart j).s ≤ _; rw [hi]; exact hr.s_le i
      · show (pk.chart j).s ≤ _; rw [hi]; exact hl.s_le i
    null_blocks := fun c c' h => null_copies hA hT hk hx c.isLt c'.isLt fun e => h (Fin.ext e)
    null_mix := fun j c => by
      refine measure_mono_null (inter_subset_inter_right _ (hsub c)) ?_
      rcases u1 j with ⟨i, hi⟩ | ⟨i, hi⟩
      · show σ ((pk.chart j).image ∩ _) = 0
        rw [hi]; exact hBr.null_mix hA hρ3 har hr i
      · show σ ((pk.chart j).image ∩ _) = 0
        rw [hi]; exact hBl.null_mix hA hρ3 hal hl i
    blocks_in := fun c P hP => by
      obtain ⟨Z, e1, -, e2, -, -, e3, e4⟩ := copy_pos hA hT hk hx c.isLt hP
      exact tube_shift F (a := 5 * rhoOf A) (c := T - 5 * rhoOf A) rfl (by ring)
        ⟨Z, by linarith, by linarith, by linarith, e1.symm⟩
    cells_in := fun j => by
      show (pk.chart j).image ⊆ _ ∨ ∃ p z, _ ∧ _ ∧ (_ ∧ _ ∧ _ ∧ (pk.chart j).image = _ ∨ _ ∧ _ ∧ _ ∧ (pk.chart j).image = _)
      rcases u1 j with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi]
        rcases hr.cells_in i with h | ⟨p, z, a1, a2, a3, a4, ⟨a5, a6, a7⟩, a8⟩
        · exact Or.inl (h.trans (tube_shift F rfl (by ring)))
        · refine Or.inr ⟨p, z + (t₀ : ℂ) * Complex.I, ?_, ?_, Or.inr ⟨?_, ?_, ⟨a5, a6, ?_⟩, a8⟩⟩
          · simp; linarith
          · simp; linarith
          · simpa using a3
          · simpa using a4
          · rw [a7, wall_shift]
      · rw [hi]
        rcases hl.cells_in i with h | ⟨p, z, a1, a2, a3, a4, ⟨a5, a6, a7⟩, a8⟩
        · exact Or.inl (h.trans (tube_flip F (by ring) rfl))
        · refine Or.inr ⟨p, ((t₀ + T : ℝ) : ℂ) * Complex.I - z, ?_, ?_, Or.inl ⟨?_, ?_, ⟨a5, a6, ?_⟩, a8⟩⟩
          · simp; linarith
          · simp; linarith
          · simp; linarith
          · simp; linarith
          · rw [a7, wall_flip']
    complete_l := fun p z hc a1 a2 a3 a4 => by
      obtain ⟨i, hi⟩ := hl.complete p (((t₀ + T : ℝ) : ℂ) * Complex.I - z)
        ⟨hc.1, hc.2.1, by rw [wall_flip', sub_sub_cancel]; exact hc.2.2⟩
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      obtain ⟨j, hj⟩ := u3 i
      exact ⟨j, by show (pk.chart j).image = _; rw [hj]; exact hi⟩
    complete_r := fun p z hc a1 a2 a3 a4 => by
      obtain ⟨i, hi⟩ := hr.complete p (z - (t₀ : ℂ) * Complex.I)
        ⟨hc.1, hc.2.1, by rw [wall_shift, sub_add_cancel]; exact hc.2.2⟩
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      obtain ⟨j, hj⟩ := u2 i
      exact ⟨j, by show (pk.chart j).image = _; rw [hj]; exact hi⟩
    count_le := by
      show (k : ℝ) * (b.len * √A) ≤ _
      unfold Tau at hk; linarith
    count_ge := by
      show _ ≤ (k : ℝ) * (b.len * √A) + _
      unfold Tau at hct; linarith
    rest := by
      rw [show t₀ + T - t₀ = T by ring]
      refine spread_mono hD le_rfl hρ ?_ hM
      rintro P ⟨⟨⟨z, g1, g2, g3, g4⟩, hrest⟩, hPB⟩
      have hPB' : P ∉ Bl b F A t₀ k := hPB
      have hncell : ∀ j, P ∉ (pk.chart j).image := fun j hj => hrest (mem_iUnion.mpr ⟨j, hj⟩)
      set Z := z - (t₀ : ℂ) * Complex.I with hZ
      have hP : (P : Space) = wallChart (shiftF F t₀) Z := by rw [wall_shift, hZ, sub_add_cancel]; exact g4.symm
      have ere : Z.re = z.re := by simp [hZ]
      have eim : Z.im = z.im - t₀ := by simp [hZ]
      have g1' := abs_le.mp g1
      have hZr : |Z.re| ≤ 1 / 50 := by rw [ere]; linarith
      have hi0 : 0 ≤ Z.im := by rw [eim]; linarith
      have hi1 : Z.im ≤ T := by rw [eim]; linarith
      have hZi : |Z.im| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
      by_cases c1 : √A * b.xr - 2 * √A ≤ Z.re
      · rcases hr.cover Z P (by linarith) (by rw [ere]; linarith) hi0 hi1 hP with h | ⟨i, h⟩ | ⟨i, h1, h2, ⟨h3, h4⟩, h5⟩
        · exact Or.inl h
        · obtain ⟨j, hj⟩ := u2 i
          exact absurd (by rw [hj]; exact h) (hncell j)
        · exact absurd ((hBr.iff i h1 h2 Z P hP hZr hZi c1 h3.le h4.le).mpr h5) hPB'
      by_cases c2 : Z.re ≤ √A * b.xl + 2 * √A
      · have hP' : (P : Space) = wallChart (flipF (shiftF F (t₀ + T))) ((T : ℂ) * Complex.I - Z) := by
          rw [hflip, sub_sub_cancel]; exact hP
        have ere' : ((T : ℂ) * Complex.I - Z).re = -Z.re := by simp
        have eim' : ((T : ℂ) * Complex.I - Z).im = T - Z.im := by simp
        rcases hl.cover _ P (by rw [ere']; linarith) (by rw [ere', ere]; linarith) (by rw [eim']; linarith)
          (by rw [eim']; linarith) hP' with h | ⟨i, h⟩ | ⟨i, h1, h2, ⟨h3, h4⟩, h5⟩
        · exact Or.inr (Or.inl h)
        · obtain ⟨j, hj⟩ := u3 i
          exact absurd (by rw [hj]; exact h) (hncell j)
        · refine absurd ((hBl.iff i h1 h2 _ P hP' (by rw [ere', abs_neg]; exact hZr) ?_ (by rw [ere']; linarith)
            h3.le h4.le).mpr h5) hPB'
          rw [eim', abs_le]; constructor <;> linarith
      push Not at c1 c2
      exact Or.inr (Or.inr ⟨Z, ⟨c2.le, c1.le⟩, ⟨hi0, hi1⟩, hP, hPB'⟩)
    strain := by
      rw [show t₀ + T - t₀ = T by ring]
      show ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤ _
      rw [u4]; exact hs.trans hQ }

end Copies

/-- The packing without cells. -/
def emptyPk (A : ℝ) : CellPacking A := ⟨0, Fin.elim0, fun i => i.elim0⟩

/-- **Very short strips**: no cells and no copies. -/
theorem empty_strip {b : Block} {A : ℝ} (hA : 0 < A) (hρ1 : rhoOf A ≤ 1) {F Gl Gr : Frame} {t₀ t₁ s₀ w K₀ C C₁ κ : ℝ} (hK : 1 ≤ K₀)
    (h01 : t₀ ≤ t₁) (hT : t₁ - t₀ < 20 * rhoOf A) (hw : 0 ≤ w) (hws : w * rhoOf A ≤ 1 / 50) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (htol : 0 ≤ b.tol)
    (hC₁ : 20 ≤ C₁) (hC₁' : (2 * w + 1) * 84 ≤ C₁) :
    ∃ st : Strip A, st.Good b F Gl Gr (w * rhoOf A) t₀ t₁ s₀ (3 * K₀) C C₁ κ := by
  have hρ := P1.rhoOf_pos hA
  have hL : 0 ≤ log (1 / rhoOf A) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have ht : 0 ≤ (t₁ - t₀) / rhoOf A * (C * b.tol + κ) :=
    mul_nonneg (div_nonneg (by linarith) hρ.le) (by positivity)
  refine ⟨⟨emptyPk A, 0, Fin.elim0⟩, ?_⟩
  exact
  { s_le := fun j => j.elim0
    null_blocks := fun i => i.elim0
    null_mix := fun j => j.elim0
    blocks_in := fun i => i.elim0
    cells_in := fun j => j.elim0
    complete_l := fun p z _ _ _ a3 a4 => by linarith
    complete_r := fun p z _ _ _ a3 a4 => by linarith
    count_le := by simp [h01]
    count_ge := by
      have := mul_le_mul_of_nonneg_right hC₁ hρ.le
      simp; linarith
    rest := by
      have h1 := spread_box F (x₀ := -(w * rhoOf A)) (y₀ := t₀) (X := 2 * w * rhoOf A) (Y := 20 * rhoOf A) (K₀ := K₀)
        (by positivity) (by positivity) hρ hρ1 hK (by linarith) (by linarith)
      refine spread_mono h1 le_rfl hρ ?_ ?_
      · rintro P ⟨⟨⟨z, g1, g2, g3, g4⟩, -⟩, -⟩
        have g1' := abs_le.mp g1
        exact ⟨z, ⟨by linarith, by linarith⟩, ⟨g2, by linarith⟩, g4.symm⟩
      · have e1 : 2 * w * rhoOf A / rhoOf A = 2 * w := by field_simp
        have e2 : 20 * rhoOf A / rhoOf A = 20 := by field_simp
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_right hC₁' (by linarith : 0 ≤ 1 + log (1 / rhoOf A))
        linarith
    strain := by
      show ∑ j : Fin 0, _ ≤ _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      linarith }

end Paper3.SqrtLimit.U.StripAux
