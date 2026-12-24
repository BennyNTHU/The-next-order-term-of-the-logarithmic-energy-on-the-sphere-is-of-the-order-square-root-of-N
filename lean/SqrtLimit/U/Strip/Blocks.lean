import SqrtLimit.U.Strip.SideMain

/-!
# Strips, part 12: the copies of the block

The copies lie end to end, copy `c` starts at `t₀ + 10ρ + c·len·√A`. In the plane of the wall chart of `shiftF F t₀`
(right side) resp. `flipF (shiftF F t₁)` (left side) the two sides of the copies have the form that `SideOut` needs:
`BSide`. `BSide.null_mix`: the kept cells meet the copies in null sets.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-- The side of a union `B` of blocks, in the plane of the wall chart of `F`. -/
structure BSide (A : ℝ) (F : Frame) (ℓ Y0 Xr : ℝ) (J : ℕ) (a o : ℕ → ℂ) (bad : ℕ → Prop) (B : Set Point) : Prop where
  iff : ∀ i < J, ¬ bad i → ∀ (Z : ℂ) (P : Point), (P : Space) = wallChart F Z → |Z.re| ≤ 1 / 50 → |Z.im| ≤ 1 / 10 →
    Xr - 2 * √A ≤ Z.re → Y0 + i * ℓ + 4 * rhoOf A ≤ Z.im → Z.im ≤ Y0 + i * ℓ + ℓ - 4 * rhoOf A →
    (P ∈ B ↔ ∃ q, IsLat A q ∧ (o i + a i * q).re < Xr ∧ conj (a i) * (Z - o i) ∈ hexAt A q)
  le : ∀ (Z : ℂ) (P : Point), (P : Space) = wallChart F Z → |Z.re| ≤ 1 / 50 → |Z.im| ≤ 1 / 10 → P ∈ B →
    Z.re ≤ Xr + 2 * √A

/-- The kept cells meet the blocks in null sets. -/
theorem BSide.null_mix {A s₀ W T ℓ Y0 Xr : ℝ} {F G : Frame} {J : ℕ} {a o : ℕ → ℂ} {bad : ℕ → Prop} {B : Set Point}
    {pk : CellPacking A} {Def : Set Point} (hB : BSide A F ℓ Y0 Xr J a o bad B) (hA : 0 < A) (hρ1 : rhoOf A ≤ 1 / 1000)
    (ha : ∀ i, ‖a i‖ = 1) (h : SideOut A F G s₀ W T ℓ Y0 Xr J a o bad pk Def) (j : Fin pk.m) :
    σ ((pk.chart j).image ∩ B) = 0 := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  rcases h.kind j with ⟨i, hi, hb, q, hq, hqX, him⟩ | h2
  · rcases ((pk.chart j).image ∩ B).eq_empty_or_nonempty with h0 | ⟨P₀, hP₀, -⟩
    · rw [h0, measure_empty]
    obtain ⟨Z₀, b1, b2, hZ₀, -⟩ := him P₀ hP₀
    set g : ℂ → Space := fun ζ => wallChart F (o i + a i * ζ) with hg
    have hu : a i * conj (a i) = 1 := by rw [mul_comm]; exact conj_mul_unit (ha i)
    have hsmall : ∀ ζ ∈ ball q (2 * rhoOf A), |(o i + a i * ζ).re| ≤ 1 / 20 := by
      intro ζ hζ
      have h3 := P1.norm_sub_le_of_mem_hexAt hA b1
      rw [mem_ball, dist_eq_norm] at hζ
      have e : o i + a i * ζ - Z₀ = a i * ((ζ - q) - (conj (a i) * (Z₀ - o i) - q)) := by
        linear_combination (Z₀ - o i) * hu
      have h4 : ‖o i + a i * ζ - Z₀‖ ≤ 3 * rhoOf A := by
        rw [e, norm_mul, ha, one_mul]
        exact (norm_sub_le _ _).trans (by linarith)
      have h5 := (Complex.abs_re_le_norm _).trans h4
      rw [Complex.sub_re] at h5
      have := abs_sub_abs_le_abs_sub (o i + a i * ζ).re Z₀.re
      linarith
    have hnull : σ (⋃ q' ∈ {q' : ℂ | IsLat A q' ∧ q' ≠ q},
        {y : Point | ∃ z ∈ hexAt A q ∩ hexAt A q', g z = y}) = 0 := by
      refine (measure_biUnion_null_iff ((countable_lat A).mono fun q' hq' => hq'.1)).mpr fun q' hq' => ?_
      refine hex_inter_null hA g hq hq'.1 hq'.2 (fun z hz => norm_wall F (by linarith [hsmall z hz])) fun z hz z' hz' => ?_
      refine (wall_upper F (hsmall z hz) (hsmall z' hz')).trans ?_
      rw [show o i + a i * z - (o i + a i * z') = a i * (z - z') by ring, norm_mul, ha, one_mul]
      nlinarith [norm_nonneg (z - z')]
    refine measure_mono_null ?_ hnull
    rintro P ⟨hP, hPB⟩
    obtain ⟨Z, d1, d2, d3, d4, d5, d6⟩ := him P hP
    have hre : Xr - 2 * √A ≤ Z.re := by
      have h3 := P1.norm_sub_le_of_mem_hexAt hA d1
      have e : Z - (o i + a i * q) = a i * (conj (a i) * (Z - o i) - q) := by
        linear_combination (-(Z - o i)) * hu
      have h5 := Complex.abs_re_le_norm (Z - (o i + a i * q))
      rw [e, norm_mul, ha, one_mul, ← e, Complex.sub_re] at h5
      linarith [(abs_le.mp (h5.trans h3)).1]
    obtain ⟨q', hq', hqX', hz'⟩ := (hB.iff i hi hb Z P d2 d3 (by linarith) hre d5.le d6.le).mp hPB
    refine mem_iUnion₂.mpr ⟨q', ⟨hq', fun e => ?_⟩, conj (a i) * (Z - o i), ⟨d1, hz'⟩, ?_⟩
    · rw [e] at hqX'; linarith
    · rw [hg, d2]; dsimp only; congr 1; linear_combination (Z - o i) * hu
  · have : (pk.chart j).image ∩ B = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro P ⟨hP, hPB⟩
      obtain ⟨Z, d1, d2, d3, d4⟩ := h2 P hP
      have := hB.le Z P d3 d1 (by linarith) hPB
      linarith
    rw [this, measure_empty]

/-! ## The copies of a block -/

/-- The planar beginning of the copy `c`. -/
def Tau (b : Block) (A : ℝ) (c : ℕ) : ℝ := 10 * rhoOf A + c * (b.len * √A)

/-- The window that is the segment `i`. -/
def vw (b : Block) (i : ℕ) : Fin b.win := ⟨i % b.win, Nat.mod_lt _ b.win_pos⟩

/-- All copies. -/
def Bl (b : Block) (F : Frame) (A t₀ : ℝ) (k : ℕ) : Set Point := ⋃ c : Fin k, blockImg b F A (t₀ + Tau b A c)

theorem len_ge (b : Block) : b.R ≤ b.len := by
  have : (1 : ℝ) ≤ b.win := by exact_mod_cast b.win_pos
  have := b.R_ge
  unfold Block.len; nlinarith

theorem seg_split (b : Block) (A : ℝ) (i : ℕ) :
    10 * rhoOf A + i * (b.R * √A) = Tau b A (i / b.win) + ((i % b.win : ℕ) : ℝ) * (b.R * √A) := by
  have h : (i : ℝ) = b.win * ((i / b.win : ℕ) : ℝ) + ((i % b.win : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod i b.win).symm
  rw [Tau, Block.len]
  nth_rw 1 [h]; ring

section Copies

set_option linter.unusedSectionVars false

variable {b : Block} {A : ℝ} {F : Frame} {t₀ T : ℝ} {k : ℕ} (hA : 0 < A) (hT : T ≤ 1 / 10)
  (hk : Tau b A k ≤ T)
include hA

theorem tau_mono {c c' : ℕ} (h : c ≤ c') : Tau b A c ≤ Tau b A c' := by
  have h1 : (c : ℝ) ≤ c' := by exact_mod_cast h
  have h2 : 0 ≤ b.len * √A := mul_nonneg (by linarith [len_ge b, b.R_ge]) (sqrt_nonneg _)
  unfold Tau; nlinarith

theorem tau_succ (c : ℕ) : Tau b A (c + 1) = Tau b A c + b.len * √A := by unfold Tau; push_cast; ring

/-- The planar coordinate of a point of a copy. -/
theorem mem_copy {c : ℕ} {P : Point} (h : P ∈ blockImg b F A (t₀ + Tau b A c)) :
    ∃ z ∈ b.S, (P : Space) = wallChart (shiftF F t₀) ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I) ∧
      Tau b A c ≤ ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).im ∧
      ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).im ≤ Tau b A (c + 1) ∧
      √A * b.xl - 2 * √A ≤ ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).re ∧
      ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).re ≤ √A * b.xr + 2 * √A := by
  obtain ⟨z, hz, hzP⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := b.S_subset z hz
  have hl := sqrt_nonneg A
  have e1 : ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).im = √A * z.im + Tau b A c := by simp
  have e2 : ((√A : ℂ) * z + (Tau b A c : ℂ) * Complex.I).re = √A * z.re := by simp
  refine ⟨z, hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wall_shift, ← hzP]; congr 1; push_cast; ring
  · rw [e1]; nlinarith
  · rw [e1, tau_succ hA]; unfold Block.len; nlinarith
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

include hT hk

theorem copy_inj {c : ℕ} (hc : c < k) {Z Z' : ℂ} (h1 : |Z.re| ≤ 1 / 50) (h2 : |Z.im| ≤ 1 / 10)
    (h3 : Tau b A c ≤ Z'.im) (h4 : Z'.im ≤ Tau b A (c + 1))
    (h : wallChart (shiftF F t₀) Z = wallChart (shiftF F t₀) Z') : Z = Z' := by
  have h5 := tau_mono (b := b) hA (show c + 1 ≤ k from hc)
  have h6 : 0 ≤ Tau b A c := by
    have := tau_mono (b := b) hA (Nat.zero_le c)
    have := P1.rhoOf_pos hA
    have : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
    linarith
  refine wall_injective _ (by linarith) ?_ h
  have := abs_le.mp h2
  rw [abs_lt]; constructor <;> linarith [pi_gt_three]

/-- Membership in the copies inside one copy interval. -/
theorem mem_Bl {c : ℕ} (hc : c < k) {Z : ℂ} {P : Point} (hP : (P : Space) = wallChart (shiftF F t₀) Z)
    (h1 : |Z.re| ≤ 1 / 50) (h2 : |Z.im| ≤ 1 / 10) (h3 : Tau b A c < Z.im) (h4 : Z.im < Tau b A (c + 1)) :
    P ∈ Bl b F A t₀ k ↔ (Z - (Tau b A c : ℂ) * Complex.I) / (√A : ℂ) ∈ b.S := by
  have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  constructor
  · intro h
    obtain ⟨c', hc'⟩ := mem_iUnion.mp h
    obtain ⟨z, hz, e1, e2, e3, -, -⟩ := mem_copy hA hc'
    have hZ := copy_inj hA hT hk c'.isLt h1 h2 e2 e3 (hP.symm.trans e1)
    have hcc : (c' : ℕ) = c := by
      rw [← hZ] at e2 e3
      rcases lt_trichotomy (c' : ℕ) c with h | h | h
      · linarith [tau_mono (b := b) hA (Nat.succ_le_of_lt h)]
      · exact h
      · linarith [tau_mono (b := b) hA (Nat.succ_le_of_lt h)]
    rw [hcc] at hZ
    rw [hZ, add_sub_cancel_right, mul_div_cancel_left₀ _ h0]; exact hz
  · intro h
    refine mem_iUnion.mpr ⟨⟨c, hc⟩, _, h, ?_⟩
    rw [mul_div_cancel₀ _ h0, hP, wall_shift]; congr 1; push_cast; ring

/-- The interval of the segment `i` lies in the one of its copy. -/
theorem seg_in {i : ℕ} (hi : i < k * b.win) : i / b.win < k ∧ Tau b A (i / b.win) ≤ 10 * rhoOf A + i * (b.R * √A) ∧
    10 * rhoOf A + i * (b.R * √A) + b.R * √A ≤ Tau b A (i / b.win + 1) := by
  have hw := b.win_pos
  have hl := sqrt_nonneg A
  have hR : 0 ≤ b.R * √A := mul_nonneg (by linarith [b.R_ge]) hl
  have hm : ((i % b.win : ℕ) : ℝ) + 1 ≤ b.win := by exact_mod_cast Nat.mod_lt i hw
  have hm0 : (0 : ℝ) ≤ ((i % b.win : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_, ?_⟩
  · rw [seg_split]; have := mul_nonneg hm0 hR; linarith
  · rw [seg_split, tau_succ hA, Block.len]
    have := mul_le_mul_of_nonneg_right hm hR
    linarith

/-- The coordinates of `z = (Z − iτ_c)/√A` in the segment `i`. -/
theorem seg_z {i : ℕ} {Z : ℂ} (h1 : 10 * rhoOf A + i * (b.R * √A) + 4 * rhoOf A ≤ Z.im)
    (h2 : Z.im ≤ 10 * rhoOf A + i * (b.R * √A) + b.R * √A - 4 * rhoOf A) :
    ((Z - (Tau b A (i / b.win) : ℂ) * Complex.I) / (√A : ℂ)).re = Z.re / √A ∧
    ((vw b i : Fin b.win) : ℝ) * b.R + 4 ≤ ((Z - (Tau b A (i / b.win) : ℂ) * Complex.I) / (√A : ℂ)).im ∧
    ((Z - (Tau b A (i / b.win) : ℂ) * Complex.I) / (√A : ℂ)).im ≤ (((vw b i : Fin b.win) : ℝ) + 1) * b.R - 4 := by
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  rw [seg_split] at h1 h2
  have ev : ((vw b i : Fin b.win) : ℝ) = ((i % b.win : ℕ) : ℝ) := rfl
  have e1 : ((Z - (Tau b A (i / b.win) : ℂ) * Complex.I) / (√A : ℂ)).im = (Z.im - Tau b A (i / b.win)) / √A := by
    rw [Complex.div_ofReal_im]; simp
  have e2 : ((Z - (Tau b A (i / b.win) : ℂ) * Complex.I) / (√A : ℂ)).re = Z.re / √A := by
    rw [Complex.div_ofReal_re]; simp
  refine ⟨e2, ?_, ?_⟩
  · rw [ev, e1, le_div_iff₀ l0]; linarith
  · rw [ev, e1, div_le_iff₀ l0]; linarith

/-- **The right side of the copies.** -/
theorem right_side (kr : ℤ) : BSide A (shiftF F t₀) (b.R * √A) (10 * rhoOf A) (√A * b.xr) (k * b.win)
    (fun i => uk (b.αr (vw b i)) kr)
    (fun i => (√A : ℂ) * b.or (vw b i) + (Tau b A (i / b.win) : ℂ) * Complex.I) (fun i => vw b i ∈ b.bad)
    (Bl b F A t₀ k) where
  iff := by
    intro i hi hb Z P hP h1 h2 h3 h4 h5
    have hρ := P1.rhoOf_pos hA
    have hl := sqrt_pos.mpr hA
    have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    obtain ⟨c1, c2, c3⟩ := seg_in hA hT hk hi
    obtain ⟨d1, d2, d3⟩ := seg_z hA hT hk h4 h5
    rw [mem_Bl hA hT hk c1 hP h1 h2 (by linarith) (by linarith)]
    rw [(b.right _ hb).2 _ (by rw [d1, le_div_iff₀ hl]; linarith) d2 d3, mem_hexLeft_scaled hA _ _ kr,
      mul_div_cancel₀ _ h0]
    refine exists_congr fun q => and_congr_right fun _ => and_congr ?_ ?_
    · have : (((√A : ℂ) * b.or (vw b i) + (Tau b A (i / b.win) : ℂ) * Complex.I + uk (b.αr (vw b i)) kr * q)).re =
          ((√A : ℂ) * b.or (vw b i) + uk (b.αr (vw b i)) kr * q).re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]; ring
      rw [this]
    · rw [show Z - (Tau b A (i / b.win) : ℂ) * Complex.I - (√A : ℂ) * b.or (vw b i) =
        Z - ((√A : ℂ) * b.or (vw b i) + (Tau b A (i / b.win) : ℂ) * Complex.I) by ring]
  le := by
    intro Z P hP h1 h2 h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨z, hz, e1, e2, e3, -, e5⟩ := mem_copy hA hc
    rwa [← copy_inj hA hT hk c.isLt h1 h2 e2 e3 (hP.symm.trans e1)] at e5

/-- **The left side of the copies**, turned by `π`. -/
theorem left_side (kl : ℤ) {t₁ : ℝ} (ht : t₁ = t₀ + T) :
    BSide A (flipF (shiftF F t₁)) (b.R * √A) (T - 10 * rhoOf A - (k * b.win : ℕ) * (b.R * √A)) (-(√A * b.xl)) (k * b.win)
    (fun i => -uk (b.αl (vw b (k * b.win - 1 - i))) kl)
    (fun i => (T : ℂ) * Complex.I - ((√A : ℂ) * b.ol (vw b (k * b.win - 1 - i)) +
      (Tau b A ((k * b.win - 1 - i) / b.win) : ℂ) * Complex.I)) (fun i => vw b (k * b.win - 1 - i) ∈ b.bad)
    (Bl b F A t₀ k) where
  iff := by
    intro i hi hb Z' P hP h1 h2 h3 h4 h5
    have hρ := P1.rhoOf_pos hA
    have hl := sqrt_pos.mpr hA
    have h0 : (√A : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    set Z : ℂ := (T : ℂ) * Complex.I - Z' with hZ
    have hP' : (P : Space) = wallChart (shiftF F t₀) Z := by
      rw [hP, wall_flip, wall_shift, wall_shift, hZ, ht]; congr 1; push_cast; ring
    have eim : Z.im = T - Z'.im := by simp [hZ]
    have ere : Z.re = -Z'.re := by simp [hZ]
    set j := k * b.win - 1 - i with hj
    have hjJ : j < k * b.win := by omega
    have hij : ((k * b.win : ℕ) : ℝ) = i + j + 1 := by
      have : k * b.win = i + j + 1 := by omega
      rw [this]; push_cast; ring
    rw [hij] at h4 h5
    have h4' : 10 * rhoOf A + j * (b.R * √A) + 4 * rhoOf A ≤ Z.im := by rw [eim]; linarith
    have h5' : Z.im ≤ 10 * rhoOf A + j * (b.R * √A) + b.R * √A - 4 * rhoOf A := by rw [eim]; linarith
    obtain ⟨c1, c2, c3⟩ := seg_in hA hT hk hjJ
    obtain ⟨d1, d2, d3⟩ := seg_z hA hT hk h4' h5'
    have hZim : |Z.im| ≤ 1 / 10 := by
      have := tau_mono (b := b) hA (Nat.zero_le (j / b.win))
      have hT0 : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
      have := tau_mono (b := b) hA (show j / b.win + 1 ≤ k from c1)
      rw [abs_le]; constructor <;> linarith
    rw [mem_Bl hA hT hk c1 hP' (by rwa [ere, abs_neg]) hZim (by linarith) (by linarith)]
    rw [(b.left _ hb).2 _ (by rw [d1, div_le_iff₀ hl, ere]; linarith) d2 d3, mem_hexRight_scaled hA _ _ kl,
      mul_div_cancel₀ _ h0]
    refine exists_congr fun q => and_congr_right fun _ => and_congr ?_ ?_
    · have : ((T : ℂ) * Complex.I - ((√A : ℂ) * b.ol (vw b j) + (Tau b A (j / b.win) : ℂ) * Complex.I) +
          -uk (b.αl (vw b j)) kl * q).re = -((√A : ℂ) * b.ol (vw b j) + uk (b.αl (vw b j)) kl * q).re := by
        simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, neg_mul, Complex.neg_re]; ring
      rw [this, neg_lt_neg_iff]
    · rw [show conj (-uk (b.αl (vw b j)) kl) * (Z' - ((T : ℂ) * Complex.I -
          ((√A : ℂ) * b.ol (vw b j) + (Tau b A (j / b.win) : ℂ) * Complex.I))) =
        conj (uk (b.αl (vw b j)) kl) * (Z - (Tau b A (j / b.win) : ℂ) * Complex.I - (√A : ℂ) * b.ol (vw b j)) by
          rw [hZ, map_neg]; ring]
  le := by
    intro Z' P hP h1 h2 h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨z, hz, e1, e2, e3, e4, -⟩ := mem_copy hA hc
    have hP' : (P : Space) = wallChart (shiftF F t₀) ((T : ℂ) * Complex.I - Z') := by
      rw [hP, wall_flip, wall_shift, wall_shift, ht]; congr 1; push_cast; ring
    have h5 := tau_mono (b := b) hA (show (c : ℕ) + 1 ≤ k from c.isLt)
    have h6 := tau_mono (b := b) hA (Nat.zero_le (c : ℕ))
    have hT0 : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
    have hρ := P1.rhoOf_pos hA
    have eim : ((T : ℂ) * Complex.I - Z').im = T - Z'.im := by simp
    have ere : ((T : ℂ) * Complex.I - Z').re = -Z'.re := by simp
    have := abs_le.mp h2
    have hZ := wall_injective _ (by rw [ere, abs_neg]; linarith) (by
      rw [eim, abs_lt]; constructor <;> linarith [pi_gt_three]) (hP'.symm.trans e1)
    rw [← hZ, ere] at e4
    linarith

end Copies

end Paper3.SqrtLimit.U.StripAux
