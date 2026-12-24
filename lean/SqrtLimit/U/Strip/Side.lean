import SqrtLimit.U.Strip.Wall
import SqrtLimit.U.Strip.Packing
import SqrtUpper.A.Compat

/-!
# Strips, part 5: the charts of the right side of a strip

`Side`: the data on the right of the copies of the block, in the plane of the wall chart of `F`. The segments
`Yb i ≤ y ≤ Yb i + ℓ`, `i < J`, are the windows of all copies; segment `i` carries the lattice `o i + a i · Λ` unless it is
`bad`; the wall line of all segments is `x = Xw = Xr + 10ρ/m`.

Charts: `win i` (lattice of the segment, `Xr − 10ρ < x < Xw`), `lens`, and `G` (`Xw < x < W + 10ρ`), the first and the last
without the lens middles `mid`. Every chart is given by a map `g` from its planar domain `Dom` to the plane of the
lattice. `compat`: two charts differ by a lattice vector. `adm_of_ball`, `exists_cell_of_ball`: cells from planar balls.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

theorem hasFDerivAt_rigid (F : Frame) (o a : ℂ) {ζ : ℂ} (hz : |(o + a * ζ).re| < 1) :
    HasFDerivAt (fun ζ => wallChart F (o + a * ζ)) ((dWall F (o + a * ζ)).comp (mulL a)) ζ :=
  HasFDerivAt.comp (g := wallChart F) (f := fun ζ => o + a * ζ) ζ (hasFDerivAt_wall F hz)
    ((hasFDerivAt_mul a ζ).const_add o)

theorem rigid_area (F : Frame) (o : ℂ) {a ζ : ℂ} (ha : ‖a‖ = 1) (hz : |(o + a * ζ).re| < 1) :
    tripleProduct (wallChart F (o + a * ζ)) (fderiv ℝ (fun ζ => wallChart F (o + a * ζ)) ζ 1)
      (fderiv ℝ (fun ζ => wallChart F (o + a * ζ)) ζ Complex.I) = 1 := by
  rw [(hasFDerivAt_rigid F o a hz).fderiv]
  have h := triple_comp (wallChart F (o + a * ζ)) (dWall F (o + a * ζ)) (mulL a)
  rw [triple_wall F hz, mul_one, Lens.det_mulL ha] at h
  exact h

/-- The data of one side of a strip. -/
structure Side (C₃ C₄ s₀ : ℝ) where
  A : ℝ
  F : Frame
  G : Frame
  m : ℝ
  r : ℝ
  ℓ : ℝ
  Y0 : ℝ
  T : ℝ
  W : ℝ
  Xr : ℝ
  J : ℕ
  a : ℕ → ℂ
  o : ℕ → ℂ
  bad : ℕ → Prop
  hC₃ : 1 ≤ C₃
  hC₄ : 1 ≤ C₄
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  hA : 0 < A
  m_pos : 0 < m
  m_le : m ≤ 1 / 200
  r_le : r ≤ 1 / 100
  hu : ‖G.u - F.u‖ ≤ r
  norm_a : ∀ i, ‖a i‖ = 1
  ℓ_ge : 14 * rhoOf A ≤ ℓ
  Y0_ge : 10 * rhoOf A ≤ Y0
  Y_end : Y0 + J * ℓ ≤ T - 10 * rhoOf A
  T_le : T + 20 * rhoOf A ≤ r
  W_ge : |Xr| + 100 * (rhoOf A / m) ≤ W
  W_le : W + 20 * rhoOf A ≤ r ^ 2
  wall : ∀ i, i < J → ¬ bad i → SWall A (7 / 5 * m) (ℓ - 10 * rhoOf A) C₃ C₄ s₀ F G
    (((Xr + 10 * (rhoOf A / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * rhoOf A : ℝ) : ℂ) * Complex.I) (a i)
    (((Xr + 10 * (rhoOf A / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * rhoOf A : ℝ) : ℂ) * Complex.I - o i)

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

abbrev ρ : ℝ := rhoOf S.A
/-- `ρ/m`. -/
abbrev H : ℝ := S.ρ / S.m
/-- The dislocation distance. -/
abbrev D : ℝ := S.ρ / (7 / 5 * S.m)
/-- The wall line. -/
def Xw : ℝ := S.Xr + 10 * S.H
/-- The beginning of the segment `i`. -/
def Yb (i : ℕ) : ℝ := S.Y0 + i * S.ℓ
/-- The origin of the wall of the segment `i`. -/
def base (i : ℕ) : ℂ := ((S.Xw : ℝ) : ℂ) + ((S.Yb i + 5 * S.ρ : ℝ) : ℂ) * Complex.I

theorem base_re (i : ℕ) : (S.base i).re = S.Xw := by simp [base]
theorem base_im (i : ℕ) : (S.base i).im = S.Yb i + 5 * S.ρ := by simp [base]

/-- The good segments. -/
abbrev GI := {i : Fin S.J // ¬ S.bad i}
instance : Fintype S.GI := by classical exact Subtype.fintype _

/-- The wall of a good segment. -/
def wl (i : S.GI) : SWall S.A (7 / 5 * S.m) (S.ℓ - 10 * S.ρ) C₃ C₄ s₀ S.F S.G (S.base i.1) (S.a i.1)
    (S.base i.1 - S.o i.1) := S.wall i.1 i.1.isLt i.2

abbrev LensIx := Σ i : S.GI, Fin (S.wl i).n

/-- The lens `x`. -/
abbrev L (x : S.LensIx) : Lens S.ρ S.D C₃ C₄ 0 0 s₀ := (S.wl x.1).lens x.2

theorem ρ_pos : 0 < S.ρ := P1.rhoOf_pos S.hA

theorem H_ge : 200 * S.ρ ≤ S.H := by
  rw [H, le_div_iff₀ S.m_pos]; nlinarith [S.ρ_pos, S.m_le]

theorem H_pos : 0 < S.H := div_pos S.ρ_pos S.m_pos

theorem D_eq : S.D = 5 / 7 * S.H := by
  have := S.m_pos.ne'
  rw [D, H]; field_simp

theorem D_pos : 0 < S.D := by rw [S.D_eq]; linarith [S.H_pos]

theorem r_pos : 0 < S.r := by
  have := S.T_le; have := S.Y_end; have := S.Y0_ge; have := S.ρ_pos
  have : 0 ≤ (S.J : ℝ) * S.ℓ := mul_nonneg (Nat.cast_nonneg _) (by linarith [S.ℓ_ge])
  linarith

theorem r2_le : S.r ^ 2 ≤ 1 / 1600 := by
  have := S.r_le; have := S.r_pos; nlinarith

theorem params : LensParams S.ρ S.D C₃ C₄ 0 0 s₀ where
  ρ_pos := S.ρ_pos
  D_le := by
    have h1 := S.W_ge; have h2 := S.W_le; have h3 := S.r2_le; have h4 := abs_nonneg S.Xr
    have h5 := S.ρ_pos; have h6 := S.D_eq
    have h7 : S.ρ / S.m = S.H := rfl
    rw [h7] at h1; linarith
  C₃_ge := S.hC₃
  C₄_ge := S.hC₄
  δ_nonneg := le_rfl
  δ'_nonneg := le_rfl
  s₀_pos := S.s₀_pos
  s₀_le := S.s₀_le

/-- Position facts of the wall line. -/
theorem Xw_facts : S.Xr = S.Xw - 10 * S.H ∧ |S.Xr| ≤ S.W - 100 * S.H ∧ |S.Xw| ≤ S.W - 90 * S.H := by
  have h1 : |S.Xr| + 100 * S.H ≤ S.W := S.W_ge
  have h2 := S.H_pos
  refine ⟨by unfold Xw; ring, by linarith, ?_⟩
  unfold Xw
  have := abs_add_le S.Xr (10 * S.H)
  rw [abs_of_pos (by linarith : 0 < 10 * S.H)] at this
  linarith

theorem base_small (i : ℕ) : |(S.base i).re| ≤ 1 / 100 := by
  rw [S.base_re]
  have := S.Xw_facts.2.2; have := S.H_pos; have := S.W_le; have := S.r2_le; have := S.ρ_pos
  linarith

theorem base_B (i : ℕ) : |(S.base i).re| + 4 * S.D ≤ S.r ^ 2 := by
  rw [S.base_re, S.D_eq]
  have := S.Xw_facts.2.2; have := S.H_pos; have := S.W_le; have := S.ρ_pos
  linarith

theorem Yb_ge (i : ℕ) : 10 * S.ρ ≤ S.Yb i := by
  have : 0 ≤ (i : ℝ) * S.ℓ := mul_nonneg (Nat.cast_nonneg _) (by linarith [S.ℓ_ge, S.ρ_pos])
  unfold Yb; linarith [S.Y0_ge]

theorem Yb_succ (i : ℕ) : S.Yb (i + 1) = S.Yb i + S.ℓ := by unfold Yb; push_cast; ring

theorem Yb_mono {i j : ℕ} (h : i ≤ j) : S.Yb i ≤ S.Yb j := by
  unfold Yb
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right this (by linarith [S.ℓ_ge, S.ρ_pos] : 0 ≤ S.ℓ)
  linarith

theorem Yb_le {i : ℕ} (h : i ≤ S.J) : S.Yb i ≤ S.T - 10 * S.ρ :=
  (S.Yb_mono h).trans S.Y_end

theorem Yb_end (i : S.GI) : S.Yb i.1 + S.ℓ ≤ S.T - 10 * S.ρ := by
  rw [← S.Yb_succ]; exact S.Yb_le i.1.isLt

/-! ## The planar domains -/

/-- The preimage of a lens domain. -/
def Dl (x : S.LensIx) : Set ℂ := {Z | Z - S.base x.1.1 ∈ (S.L x).Vo}

/-- The middle of a lens. -/
def mid (x : S.LensIx) : Set ℂ :=
  {Z | Z ∈ S.Dl x ∧ |(Z - S.base x.1.1).re| ≤ (S.L x).w (Z - S.base x.1.1) / 8}

/-- The domain of the lattice of the segment `i`. -/
def Dw (i : S.GI) : Set ℂ :=
  {Z | (S.Xr - 10 * S.ρ < Z.re ∧ Z.re < S.Xw) ∧ (S.Yb i.1 + 4 * S.ρ < Z.im ∧ Z.im < S.Yb i.1 + S.ℓ - 4 * S.ρ) ∧
    ∀ x, Z ∉ S.mid x}

/-- The domain of the chart of `G`. -/
def DG : Set ℂ :=
  {Z | (S.Xw < Z.re ∧ Z.re < S.W + 10 * S.ρ) ∧ (-(10 * S.ρ) < Z.im ∧ Z.im < S.T + 10 * S.ρ) ∧ ∀ x, Z ∉ S.mid x}

/-- The box that contains everything. -/
def Box : Set ℂ := {Z | |Z.re| ≤ S.r ^ 2 ∧ |Z.im| ≤ S.r}

theorem Dl_Vb {x : S.LensIx} {Z : ℂ} (h : Z ∈ S.Dl x) : Z - S.base x.1.1 ∈ (S.L x).Vb :=
  (S.L x).Vo_sub_Vb S.params h

/-- Position of a point of a lens. -/
theorem Dl_pos {x : S.LensIx} {Z : ℂ} (h : Z ∈ S.Dl x) :
    |Z.re - S.Xw| ≤ 2.4 * S.D ∧ S.Yb x.1.1 + 5 * S.ρ + (S.wl x.1).y x.2 < Z.im ∧
      Z.im < S.Yb x.1.1 + 5 * S.ρ + (S.wl x.1).y (x.2 + 1) ∧
      S.Yb x.1.1 + 5 * S.ρ < Z.im ∧ Z.im < S.Yb x.1.1 + S.ℓ - 5 * S.ρ := by
  have h1 := (S.L x).im_mem S.params (S.Dl_Vb h)
  rw [(S.wl x.1).y₀_eq, (S.wl x.1).y₁_eq, Complex.sub_im, base_im] at h1
  have h2 := h.1
  have h3 := (S.L x).gap_le (Z - S.base x.1.1).im
  have h4 := (S.L x).span
  rw [Complex.sub_re, base_re] at h2
  have h5 := ((S.wl x.1).y_range S.D_pos x.2.isLt.le).1
  have h6 := ((S.wl x.1).y_range S.D_pos (k := x.2 + 1) x.2.isLt).2
  have := S.ρ_pos
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

theorem lens_unique {x x' : S.LensIx} {Z : ℂ} (h : Z ∈ S.Dl x) (h' : Z ∈ S.Dl x') : x = x' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := S.Dl_pos h
  obtain ⟨-, b1, b2, b3, b4⟩ := S.Dl_pos h'
  have hρ := S.ρ_pos
  obtain ⟨i, k⟩ := x
  obtain ⟨i', k'⟩ := x'
  simp only at a1 a2 a3 a4 b1 b2 b3 b4
  have hii : i = i' := by
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy (i.1 : ℕ) i'.1 with h | h | h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
    · exact h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
  subst hii
  have hkk : (k : ℕ) = k' := by
    rcases lt_trichotomy (k : ℕ) k' with h | h | h
    · linarith [(S.wl i).y_mono S.D_pos (Nat.succ_le_of_lt h) k'.isLt.le]
    · exact h
    · linarith [(S.wl i).y_mono S.D_pos (Nat.succ_le_of_lt h) k.isLt.le]
  rw [Fin.ext hkk]

/-! ## The charts -/

abbrev ι := S.GI ⊕ S.LensIx ⊕ Unit

/-- The planar domain. -/
def Dom : S.ι → Set ℂ := Sum.elim S.Dw (Sum.elim S.Dl fun _ => S.DG)

/-- The chart, as a map from the planar domain. -/
def g : S.ι → ℂ → ℂ := Sum.elim (fun i Z => conj (S.a i.1) * (Z - S.o i.1))
  (Sum.elim (fun x Z => conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1)) fun _ Z => Tr.Tf S.F S.G Z)

theorem Dom_box (κ : S.ι) : S.Dom κ ⊆ S.Box := by
  intro Z hZ
  have hρ := S.ρ_pos
  obtain ⟨x1, x2, x3⟩ := S.Xw_facts
  have hH := S.H_pos
  have hHρ := S.H_ge
  have hW := S.W_le
  have hT := S.T_le
  have a1 := abs_le.mp x2
  have a2 := abs_le.mp x3
  have hT0 : 0 ≤ S.T := by linarith [S.Yb_ge 0, S.Yb_le (Nat.zero_le S.J)]
  rcases κ with i | x | u
  · obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := hZ
    have := S.Yb_ge i.1; have := S.Yb_end i
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨b1, -, -, b4, b5⟩ := S.Dl_pos hZ
    rw [S.D_eq] at b1
    have b1' := abs_le.mp b1
    have := S.Yb_ge x.1.1; have := S.Yb_end x.1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := hZ
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem box_ball {Z Z' : ℂ} (h : Z ∈ S.Box) (hd : ‖Z' - Z‖ ≤ 1 / 100) :
    |Z'.re| ≤ 1 / 50 ∧ |Z'.im| ≤ 1 / 8 := by
  have h1 := h.1.trans S.r2_le
  have h2 := h.2.trans S.r_le
  have a1 := Complex.abs_re_le_norm (Z' - Z)
  have a2 := Complex.abs_im_le_norm (Z' - Z)
  rw [Complex.sub_re] at a1; rw [Complex.sub_im] at a2
  have b1 := abs_sub_abs_le_abs_sub Z'.re Z.re
  have b2 := abs_sub_abs_le_abs_sub Z'.im Z.im
  constructor <;> linarith

theorem ρ_small : S.ρ ≤ 1 / 30000 := by
  have := S.W_le; have := S.W_ge; have := abs_nonneg S.Xr; have := S.r2_le; have := S.H_pos
  have h : 0 < S.ρ / S.m := S.H_pos
  linarith

theorem unit_mul (i : ℕ) : S.a i * conj (S.a i) = 1 := by
  rw [mul_comm]; exact conj_mul_unit (S.norm_a i)

theorem a_ne (i : ℕ) : S.a i ≠ 0 := fun h => by
  have := S.norm_a i; rw [h, norm_zero] at this; norm_num at this

/-- The chart of the lattice of a segment. -/
def winChart (i : S.GI) : ChartData S.A where
  Ψ := fun ζ => wallChart S.F (S.o i.1 + S.a i.1 * ζ)
  U := {ζ | |(S.o i.1 + S.a i.1 * ζ).re| < 1 / 50 ∧ |(S.o i.1 + S.a i.1 * ζ).im| < 1 / 8}
  W := S.g (Sum.inl i) '' S.Dom (Sum.inl i)
  s := fun _ => 2 * S.r ^ 4
  o := fun _ => 4 * S.r ^ 2 * S.ρ
  isOpen_U := by
    have c1 : Continuous fun ζ : ℂ => |(S.o i.1 + S.a i.1 * ζ).re| := by fun_prop
    have c2 : Continuous fun ζ : ℂ => |(S.o i.1 + S.a i.1 * ζ).im| := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  contDiffOn := fun ζ hζ =>
    ((contDiffAt_wall S.F (lt_trans hζ.1 (by norm_num))).comp ζ
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt).contDiffWithinAt
  injOn := fun ζ hζ ζ' hζ' h => by
    have := wall_injective S.F (lt_trans hζ.1 (by norm_num)) (by
      have h1 := abs_sub (S.o i.1 + S.a i.1 * ζ).im (S.o i.1 + S.a i.1 * ζ').im
      linarith [hζ.2, hζ'.2, pi_gt_three]) h
    exact mul_left_cancel₀ (S.a_ne i.1) (add_left_cancel this)
  norm_eq_one := fun ζ hζ => norm_wall S.F (lt_trans hζ.1 (by norm_num))
  area_preserving := fun ζ hζ => rigid_area S.F _ (S.norm_a i.1) (lt_trans hζ.1 (by norm_num))
  norm_fderiv_le := fun ζ hζ => by
    have hz : |(S.o i.1 + S.a i.1 * ζ).re| < 1 := lt_trans hζ.1 (by norm_num)
    have hd : HasFDerivAt (fun ζ => wallChart S.F (S.o i.1 + S.a i.1 * ζ))
        ((dWall S.F (S.o i.1 + S.a i.1 * ζ)).comp (mulL (S.a i.1))) ζ :=
      hasFDerivAt_rigid S.F _ _ hz
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h1 := Lens.norm_dWall_le S.F (z := S.o i.1 + S.a i.1 * ζ) (by
      rw [← sq_abs]; nlinarith [abs_nonneg (S.o i.1 + S.a i.1 * ζ).re, hζ.1]) (S.a i.1 * v)
    rw [norm_mul, S.norm_a, one_mul] at h1
    refine h1.trans ?_
    nlinarith [norm_nonneg v]
  ball_subset := by
    rintro _ ⟨Z, hZ, rfl⟩ ζ hζ
    have hb := S.Dom_box _ hZ
    rw [mem_ball, dist_eq_norm] at hζ
    have e : S.o i.1 + S.a i.1 * ζ - Z = S.a i.1 * (ζ - S.g (Sum.inl i) Z) := by
      show _ = S.a i.1 * (ζ - conj (S.a i.1) * (Z - S.o i.1))
      linear_combination (Z - S.o i.1) * S.unit_mul i.1
    have hn : ‖S.o i.1 + S.a i.1 * ζ - Z‖ < 1 / 1000 := by
      rw [e, norm_mul, S.norm_a, one_mul]
      refine hζ.trans_le ?_
      have := S.ρ_small; linarith
    have h1 := hb.1.trans S.r2_le
    have h2 := hb.2.trans S.r_le
    have a1 := Complex.abs_re_le_norm (S.o i.1 + S.a i.1 * ζ - Z)
    have a2 := Complex.abs_im_le_norm (S.o i.1 + S.a i.1 * ζ - Z)
    rw [Complex.sub_re] at a1; rw [Complex.sub_im] at a2
    have b1 := abs_sub_abs_le_abs_sub (S.o i.1 + S.a i.1 * ζ).re Z.re
    have b2 := abs_sub_abs_le_abs_sub (S.o i.1 + S.a i.1 * ζ).im Z.im
    constructor <;> linarith
  s_nonneg := fun _ => by positivity
  o_nonneg := fun _ => by have := S.ρ_pos; positivity
  strain := by
    intro p _ hW ζ hζ v
    obtain ⟨Z, hZ, hZζ⟩ := hW hζ
    have hZ' : S.o i.1 + S.a i.1 * ζ = Z := by
      rw [← hZζ]
      show S.o i.1 + S.a i.1 * (conj (S.a i.1) * (Z - S.o i.1)) = Z
      linear_combination (Z - S.o i.1) * S.unit_mul i.1
    have hb := S.Dom_box _ hZ
    have hz : |(S.o i.1 + S.a i.1 * ζ).re| < 1 := by rw [hZ']; linarith [hb.1, S.r2_le]
    have hd : HasFDerivAt (fun ζ => wallChart S.F (S.o i.1 + S.a i.1 * ζ))
        ((dWall S.F (S.o i.1 + S.a i.1 * ζ)).comp (mulL (S.a i.1))) ζ :=
      hasFDerivAt_rigid S.F _ _ hz
    rw [hd.fderiv, hZ']
    have hx : Z.re ^ 2 ≤ (S.r ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb.1 2
    have h1 := strain_wall S.F (z := Z) (by nlinarith [S.r2_le, sq_nonneg S.r]) (S.a i.1 * v)
    rw [norm_mul, S.norm_a, one_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc 2 * Z.re ^ 2 ≤ 2 * (S.r ^ 2) ^ 2 := by linarith
      _ = 2 * S.r ^ 4 := by ring
  strain_lip := by
    intro p _ hW ζ hζ ζ' hζ' v
    have hh : ∀ ζ ∈ hexAt S.A p, |(S.o i.1 + S.a i.1 * ζ).re| ≤ S.r ^ 2 := by
      intro ζ hζ
      obtain ⟨Z, hZ, hZζ⟩ := hW hζ
      have hZ' : S.o i.1 + S.a i.1 * ζ = Z := by
        rw [← hZζ]
        show S.o i.1 + S.a i.1 * (conj (S.a i.1) * (Z - S.o i.1)) = Z
        linear_combination (Z - S.o i.1) * S.unit_mul i.1
      rw [hZ']; exact (S.Dom_box _ hZ).1
    have hd : ∀ ζ ∈ hexAt S.A p, HasFDerivAt (fun ζ => wallChart S.F (S.o i.1 + S.a i.1 * ζ))
        ((dWall S.F (S.o i.1 + S.a i.1 * ζ)).comp (mulL (S.a i.1))) ζ := fun ζ hζ =>
      hasFDerivAt_rigid S.F _ _ (by linarith [hh ζ hζ, S.r2_le])
    rw [(hd ζ hζ).fderiv, (hd ζ' hζ').fderiv]
    have k1 := hh ζ hζ
    have k2 := hh ζ' hζ'
    set z := S.o i.1 + S.a i.1 * ζ with hz
    set z' := S.o i.1 + S.a i.1 * ζ' with hz'
    have hr2 := S.r2_le
    have h1 := strain_lip_wall S.F (z := z) (z' := z')
      (by rw [← sq_abs]; nlinarith [abs_nonneg z.re]) (by rw [← sq_abs]; nlinarith [abs_nonneg z'.re]) (S.a i.1 * v)
    rw [norm_mul, S.norm_a, one_mul] at h1
    refine h1.trans ?_
    have e1 : |z.re - z'.re| ≤ ‖ζ - ζ'‖ := by
      have := Complex.abs_re_le_norm (z - z')
      rwa [Complex.sub_re, show z - z' = S.a i.1 * (ζ - ζ') by rw [hz, hz']; ring, norm_mul, S.norm_a,
        one_mul] at this
    have e2 : |z.re + z'.re| ≤ 2 * S.r ^ 2 := (abs_add_le _ _).trans (by linarith)
    have hρ := S.ρ_pos
    rw [show 4 * S.r ^ 2 * S.ρ / rhoOf S.A = 4 * S.r ^ 2 by
      show 4 * S.r ^ 2 * S.ρ / S.ρ = _; field_simp]
    calc 2 * |z.re - z'.re| * |z.re + z'.re| * ‖v‖ ^ 2
        ≤ 2 * ‖ζ - ζ'‖ * (2 * S.r ^ 2) * ‖v‖ ^ 2 := by gcongr
      _ = 4 * S.r ^ 2 * ‖ζ - ζ'‖ * ‖v‖ ^ 2 := by ring

theorem lens_W (x : S.LensIx) : S.g (Sum.inr (Sum.inl x)) '' S.Dom (Sum.inr (Sum.inl x)) ⊆ (S.L x).W (S.a x.1.1) := by
  rintro _ ⟨Z, hZ, rfl⟩
  refine ⟨Z - S.base x.1.1, hZ, ?_⟩
  show _ = S.a x.1.1 * (conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1))
  rw [← mul_assoc, S.unit_mul, one_mul]

/-- The chart of a lens. -/
def lensChart (x : S.LensIx) : ChartData S.A where
  Ψ := schart S.F (S.L x) S.params (S.base x.1.1) (S.a x.1.1)
  U := (S.L x).U (S.a x.1.1)
  W := S.g (Sum.inr (Sum.inl x)) '' S.Dom (Sum.inr (Sum.inl x))
  s := sLs (S.L x) S.params (S.r ^ 2) (S.a x.1.1)
  o := oLs (S.L x) S.params (S.r ^ 2) (S.a x.1.1)
  isOpen_U := (S.L x).isOpen_U S.params _
  contDiffOn := contDiffOn_schart S.F (S.L x) S.params (S.base_small _) _
  injOn := injOn_schart S.F (S.L x) S.params (S.base_small _) (S.a_ne _)
  norm_eq_one := fun _ hz => norm_schart S.F (S.L x) S.params (S.base_small _) hz
  area_preserving := fun _ hz => area_schart S.F (S.L x) S.params (S.base_small _) (S.norm_a _) hz
  norm_fderiv_le := fun _ hz => norm_fderiv_schart S.F (S.L x) S.params (S.base_small _) (S.norm_a _) hz
  ball_subset := fun _ hz => (S.L x).ball_subset_U S.params (S.norm_a _) (S.lens_W x hz)
  s_nonneg := sLs_nonneg (S.L x) S.params _ _
  o_nonneg := oLs_nonneg (S.L x) S.params (sq_nonneg _) _
  strain := fun _ _ hW _ hz v =>
    strain_schart S.F (S.L x) S.params (S.base_small _) (S.base_B _) S.hA rfl (S.norm_a _)
      (hW.trans (S.lens_W x)) hz v
  strain_lip := fun _ _ hW _ hz _ hz' v =>
    strain_lip_schart S.F (S.L x) S.params (S.base_small _) (S.base_B _) S.hA rfl (S.norm_a _)
      (hW.trans (S.lens_W x)) hz hz' v

/-- The points of the box are near `G.u`. -/
theorem near_G {Z : ℂ} (h : Z ∈ S.Box) : ‖wallChart S.F Z - S.G.u‖ ≤ 21 / 10 * S.r := by
  have h0 : wallChart S.F 0 = S.F.u := by rw [Tr.wall_comb]; simp [rad]
  have h1 := wall_upper S.F (Z := Z) (Z' := 0) (by linarith [h.1, S.r2_le]) (by simp)
  rw [h0, sub_zero] at h1
  have h2 := Complex.norm_le_abs_re_add_abs_im Z
  have h3 := norm_sub_le_norm_sub_add_norm_sub (wallChart S.F Z) S.F.u S.G.u
  have h4 := S.hu
  rw [norm_sub_rev] at h4
  have h5 := S.r_le; have h6 := S.r_pos
  have h7 : S.r ^ 2 ≤ 1 / 40 * S.r := by nlinarith
  linarith [h.1, h.2]

theorem G_bounds {Z : ℂ} (h : Z ∈ S.Box) : 9 / 10 ≤ ⟪wallChart S.F Z, S.G.u⟫_ℝ ∧
    |⟪wallChart S.F Z, S.G.v⟫_ℝ| ≤ 21 / 10 * S.r ∧ |⟪wallChart S.F Z, S.G.w⟫_ℝ| ≤ 21 / 10 * S.r := by
  have h1 := S.near_G h
  have a1 := (Defect.inner_sub_le (wallChart S.F Z) S.G.u S.G.u S.G.uu).trans h1
  have a2 := (Defect.inner_sub_le (wallChart S.F Z) S.G.u S.G.v S.G.vv).trans h1
  have a3 := (Defect.inner_sub_le (wallChart S.F Z) S.G.u S.G.w S.G.ww).trans h1
  rw [S.G.uu] at a1; rw [S.G.uv, sub_zero] at a2; rw [S.G.uw, sub_zero] at a3
  exact ⟨by linarith [(abs_le.mp a1).1, S.r_le], a2, a3⟩

/-- `Tf` on the box: it inverts the chart of `G`. -/
theorem Tf_bounds {Z : ℂ} (h : Z ∈ S.Box) : S.G.Ψ (Tr.Tf S.F S.G Z) = wallChart S.F Z ∧
    |(Tr.Tf S.F S.G Z).re| ≤ 3 * S.r ∧ |(Tr.Tf S.F S.G Z).im| ≤ 3 * S.r := by
  obtain ⟨h1, h2, h3⟩ := S.G_bounds h
  have hr := S.r_pos
  refine ⟨Ψ_Ξ S.G (norm_wall S.F (by linarith [h.1, S.r2_le])) (by linarith), ?_, ?_⟩
  · rw [Tr.Tf, Defect.Ξ_re]
    have h6 := Defect.arctan_lip (⟪wallChart S.F Z, S.G.v⟫_ℝ / ⟪wallChart S.F Z, S.G.u⟫_ℝ) 0
    rw [arctan_zero, sub_zero, sub_zero] at h6
    refine h6.trans ?_
    rw [abs_div, abs_of_pos (by linarith : 0 < ⟪wallChart S.F Z, S.G.u⟫_ℝ), div_le_iff₀ (by linarith)]
    nlinarith
  · rw [Tr.Tf, Defect.Ξ_im]; linarith

/-- The chart of `G`. -/
def GChart : ChartData S.A where
  Ψ := S.G.Ψ
  U := P1.chartU
  W := S.g (Sum.inr (Sum.inr ())) '' S.Dom (Sum.inr (Sum.inr ()))
  s := fun _ => 18 * S.r ^ 2
  o := fun _ => 12 * S.ρ * S.r
  isOpen_U := P1.isOpen_chartU
  contDiffOn := fun z hz => (S.G.contDiffAt_Ψ (by linarith [hz.2])).contDiffWithinAt
  injOn := fun z hz z' hz' h => S.G.injective_Ψ (by linarith [hz.2])
    (by
      have := abs_sub (z.re) (z'.re)
      have := pi_gt_three
      linarith [hz.1, hz'.1]) h
  norm_eq_one := fun z hz => S.G.norm_Ψ (by linarith [hz.2])
  area_preserving := fun z hz => S.G.triple_Ψ (by linarith [hz.2])
  norm_fderiv_le := by
    intro z hz
    have hz1 : |z.im| < 1 := by linarith [hz.2]
    have hy : z.im ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im, hz.2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [S.G.fderiv_Ψ hz1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [S.G.norm_dΨ_sq hz1, mul_pow, normSq_eq v]
    have h1 : v.im ^ 2 / (1 - z.im ^ 2) ≤ 4 / 3 * v.im ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg v.im]
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, mul_nonneg (sq_nonneg z.im) (sq_nonneg v.re)]
  ball_subset := by
    rintro _ ⟨Z, hZ, rfl⟩ z' hz'
    obtain ⟨-, b1, b2⟩ := S.Tf_bounds (S.Dom_box _ hZ)
    have hz2 : ‖z' - Tr.Tf S.F S.G Z‖ < 2 * S.ρ := by
      rw [mem_ball, dist_eq_norm] at hz'; exact hz'
    have hre := (Complex.abs_re_le_norm (z' - Tr.Tf S.F S.G Z)).trans hz2.le
    have him := (Complex.abs_im_le_norm (z' - Tr.Tf S.F S.G Z)).trans hz2.le
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    have a1 := abs_sub_abs_le_abs_sub z'.re (Tr.Tf S.F S.G Z).re
    have a2 := abs_sub_abs_le_abs_sub z'.im (Tr.Tf S.F S.G Z).im
    have := S.ρ_small; have := S.r_le
    exact ⟨by linarith, by linarith⟩
  s_nonneg := fun _ => by positivity
  o_nonneg := fun _ => by have := S.ρ_pos; have := S.r_pos; positivity
  strain := by
    intro p _ hW z hz v
    obtain ⟨Z, hZ, rfl⟩ := hW hz
    have hy := (S.Tf_bounds (S.Dom_box _ hZ)).2.2
    change |(S.g (Sum.inr (Sum.inr ())) Z).im| ≤ _ at hy
    set z := S.g (Sum.inr (Sum.inr ())) Z
    have hy2 : z.im ^ 2 ≤ (3 * S.r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have := S.r2_le; have := S.r_le
    rw [S.G.fderiv_Ψ (by linarith)]
    refine (S.G.strain_Ψ (by nlinarith) v).trans ?_
    nlinarith [sq_nonneg ‖v‖]
  strain_lip := by
    intro p _ hW z hz z' hz' v
    have hh : ∀ z ∈ hexAt S.A p, |z.im| ≤ 3 * S.r := by
      intro z hz
      obtain ⟨Z, hZ, rfl⟩ := hW hz
      exact (S.Tf_bounds (S.Dom_box _ hZ)).2.2
    have hy := hh z hz
    have hy' := hh z' hz'
    have hρ := S.ρ_pos
    have := S.r_le; have hr := S.r_pos
    rw [S.G.fderiv_Ψ (by linarith), S.G.fderiv_Ψ (by linarith)]
    have h2 : z.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have h2' : z'.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z'.im]
    refine (S.G.strain_lip_Ψ h2 h2' v).trans ?_
    have e1 : |z.im - z'.im| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have e2 : |z.im + z'.im| ≤ 6 * S.r := (abs_add_le _ _).trans (by linarith)
    rw [show 12 * S.ρ * S.r / rhoOf S.A = 12 * S.r by
      show 12 * S.ρ * S.r / S.ρ = _; field_simp]
    calc 2 * |z.im - z'.im| * |z.im + z'.im| * ‖v‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (6 * S.r) * ‖v‖ ^ 2 := by gcongr
      _ = 12 * S.r * ‖z - z'‖ * ‖v‖ ^ 2 := by ring

/-- The charts. -/
def chart : S.ι → ChartData S.A := Sum.elim S.winChart (Sum.elim S.lensChart fun _ => S.GChart)

theorem chart_W (κ : S.ι) : (S.chart κ).W = S.g κ '' S.Dom κ := by
  rcases κ with i | x | u <;> rfl

theorem W_sub_U (κ : S.ι) : (S.chart κ).W ⊆ (S.chart κ).U := fun z hz =>
  (S.chart κ).ball_subset z hz (mem_ball_self (by linarith [S.ρ_pos]))

/-- The chart inverts `g`. -/
theorem chart_g {κ : S.ι} {Z : ℂ} (hZ : Z ∈ S.Dom κ) : (S.chart κ).Ψ (S.g κ Z) = wallChart S.F Z := by
  rcases κ with i | x | u
  · show wallChart S.F (S.o i.1 + S.a i.1 * (conj (S.a i.1) * (Z - S.o i.1))) = _
    congr 1
    linear_combination (Z - S.o i.1) * S.unit_mul i.1
  · show wallChart S.F (((S.L x).nearId S.params).inv
      (S.a x.1.1 * (conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1))) + S.base x.1.1) = _
    rw [← mul_assoc, S.unit_mul, one_mul, ((S.L x).nearId S.params).inv_apply (S.Dl_Vb hZ), sub_add_cancel]
  · exact (S.Tf_bounds (S.Dom_box _ hZ)).1

/-- The wall chart is injective on the box. -/
theorem box_inj {Z Z' : ℂ} (h : Z ∈ S.Box) (h' : Z' ∈ S.Box) (he : wallChart S.F Z = wallChart S.F Z') : Z = Z' := by
  refine wall_injective S.F (by linarith [h.1, S.r2_le]) ?_ he
  have := abs_sub Z.im Z'.im
  linarith [h.2, h'.2, S.r_le, pi_gt_three]

/-! ## Compatibility -/

/-- Two maps differ by a lattice vector on the overlap. -/
def Rel (κ κ' : S.ι) : Prop :=
  ∃ μ : ℂ, IsLat S.A μ ∧ ∀ Z, Z ∈ S.Dom κ → Z ∈ S.Dom κ' → S.g κ Z = S.g κ' Z + μ

variable {S} in
theorem Rel.symm {κ κ' : S.ι} (h : S.Rel κ κ') : S.Rel κ' κ := by
  obtain ⟨μ, hμ, h⟩ := h
  exact ⟨-μ, A3.Compat.isLat_neg hμ, fun Z h1 h2 => by rw [h Z h2 h1]; ring⟩

theorem rel_disj {κ κ' : S.ι} (h : ∀ Z, Z ∈ S.Dom κ → Z ∉ S.Dom κ') : S.Rel κ κ' :=
  ⟨0, A3.Compat.isLat_zero _, fun Z h1 h2 => absurd h2 (h Z h1)⟩

theorem rel_lens_win (x : S.LensIx) (i : S.GI) : S.Rel (Sum.inr (Sum.inl x)) (Sum.inl i) := by
  refine ⟨0, A3.Compat.isLat_zero _, fun Z hZ hZ' => ?_⟩
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := hZ'
  obtain ⟨-, -, -, a3, a4⟩ := S.Dl_pos hZ
  have hρ := S.ρ_pos
  have hii : x.1 = i := by
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy (x.1.1 : ℕ) i.1 with h | h | h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
    · exact h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
  subst hii
  have hw : (S.L x).w (Z - S.base x.1.1) / 8 < |(Z - S.base x.1.1).re| := by
    by_contra h
    exact b5 x ⟨hZ, not_lt.mp h⟩
  have hre : (Z - S.base x.1.1).re < 0 := by rw [Complex.sub_re, base_re]; linarith
  rw [abs_of_neg hre] at hw
  have hT := (S.wl x.1).glue_left x.2 _ ((S.L x).sub (S.Dl_Vb hZ)) (by linarith)
  show conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1) = conj (S.a x.1.1) * (Z - S.o x.1.1) + 0
  rw [hT]; ring

theorem rel_lens_G (x : S.LensIx) (u : Unit) : S.Rel (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inr u)) := by
  refine ⟨_, A3.Compat.isLat_neg ((S.wl x.1).lam_lat x.2), fun Z hZ hZ' => ?_⟩
  obtain ⟨⟨b1, b2⟩, -, b5⟩ := hZ'
  have hw : (S.L x).w (Z - S.base x.1.1) / 8 < |(Z - S.base x.1.1).re| := by
    by_contra h
    exact b5 x ⟨hZ, not_lt.mp h⟩
  have hre : 0 < (Z - S.base x.1.1).re := by rw [Complex.sub_re, base_re]; linarith
  rw [abs_of_pos hre] at hw
  have hT := (S.wl x.1).glue_right x.2 _ ((S.L x).sub (S.Dl_Vb hZ)) hw.le
  show conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1) = Tr.Tf S.F S.G Z + _
  rw [hT, Tpl, sub_add_cancel]
  have := conj_mul_unit (S.norm_a x.1.1)
  linear_combination (Tr.Tf S.F S.G Z) * this

theorem rel (κ κ' : S.ι) : S.Rel κ κ' := by
  by_cases h : κ = κ'
  · subst h; exact ⟨0, A3.Compat.isLat_zero _, fun Z _ _ => (add_zero _).symm⟩
  have hρ := S.ρ_pos
  rcases κ with i | x | u <;> rcases κ' with i' | x' | u'
  · refine S.rel_disj fun Z hZ hZ' => h ?_
    obtain ⟨-, ⟨b3, b4⟩, -⟩ := hZ
    obtain ⟨-, ⟨c3, c4⟩, -⟩ := hZ'
    congr 1; apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy (i.1 : ℕ) i'.1 with h | h | h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
    · exact h
    · have := S.Yb_mono (Nat.succ_le_of_lt h); rw [S.Yb_succ] at this; linarith
  · exact (S.rel_lens_win x' i).symm
  · exact S.rel_disj fun Z hZ hZ' => absurd hZ.1.2 (not_lt.mpr hZ'.1.1.le)
  · exact S.rel_lens_win x i'
  · exact S.rel_disj fun Z hZ hZ' => h (by rw [S.lens_unique hZ hZ'])
  · exact S.rel_lens_G x u'
  · exact S.rel_disj fun Z hZ hZ' => absurd hZ'.1.2 (not_lt.mpr hZ.1.1.le)
  · exact (S.rel_lens_G x' u).symm
  · exact absurd rfl h

theorem compat (κ κ' : S.ι) : ∃ μ, IsLat S.A μ ∧ ∀ z ∈ (S.chart κ').W, (S.chart κ').Ψ z ∈ (S.chart κ).Ψ '' (S.chart κ).W →
    z + μ ∈ (S.chart κ).W ∧ (S.chart κ).Ψ (z + μ) = (S.chart κ').Ψ z := by
  obtain ⟨μ, hμ, h⟩ := S.rel κ κ'
  refine ⟨μ, hμ, ?_⟩
  rw [chart_W, chart_W]
  rintro _ ⟨Z', hZ', rfl⟩ ⟨_, ⟨Z, hZ, rfl⟩, he⟩
  rw [S.chart_g hZ, S.chart_g hZ'] at he
  have := S.box_inj (S.Dom_box _ hZ) (S.Dom_box _ hZ') he
  subst this
  rw [← h Z hZ hZ']
  exact ⟨⟨Z, hZ, rfl⟩, by rw [S.chart_g hZ, S.chart_g hZ']⟩

/-! ## The atlas -/

theorem bounded_W (κ : S.ι) : Bornology.IsBounded (S.chart κ).W := by
  rw [chart_W]
  have hB : ∀ Z ∈ S.Box, ‖Z‖ ≤ 1 := fun Z hZ => by
    linarith [Complex.norm_le_abs_re_add_abs_im Z, hZ.1, hZ.2, S.r_le, S.r2_le]
  refine isBounded_iff_forall_norm_le.mpr ?_
  rcases κ with i | x | u
  · refine ⟨1 + ‖S.o i.1‖, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    show ‖conj (S.a i.1) * (Z - S.o i.1)‖ ≤ _
    rw [norm_mul, Complex.norm_conj, S.norm_a, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [hB _ (S.Dom_box _ hZ)])
  · rcases (S.Dl x).eq_empty_or_nonempty with h0 | ⟨Z₀, hZ₀⟩
    · refine ⟨0, ?_⟩
      rintro _ ⟨Z, hZ, rfl⟩
      have : Z ∈ S.Dl x := hZ
      rw [h0] at this; exact absurd this (notMem_empty _)
    · refine ⟨11 / 10 * 2 + ‖(S.L x).T (Z₀ - S.base x.1.1)‖, ?_⟩
      rintro _ ⟨Z, hZ, rfl⟩
      show ‖conj (S.a x.1.1) * (S.L x).T (Z - S.base x.1.1)‖ ≤ _
      rw [norm_mul, Complex.norm_conj, S.norm_a, one_mul]
      have h1 := ((S.L x).nearId S.params).dist_le (S.Dl_Vb hZ) (S.Dl_Vb hZ₀)
      rw [sub_sub_sub_cancel_right] at h1
      have h2 := norm_sub_le Z Z₀
      have h3 := hB _ (S.Dom_box (Sum.inr (Sum.inl x)) hZ)
      have h4 := hB _ (S.Dom_box (Sum.inr (Sum.inl x)) hZ₀)
      have h5 := norm_sub_norm_le ((S.L x).T (Z - S.base x.1.1)) ((S.L x).T (Z₀ - S.base x.1.1))
      linarith
  · refine ⟨1, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨-, b1, b2⟩ := S.Tf_bounds (S.Dom_box _ hZ)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    show |(Tr.Tf S.F S.G Z).re| + |(Tr.Tf S.F S.G Z).im| ≤ 1
    linarith [S.r_le]

/-- The lattice points whose hexagon lies in the domain of the chart `κ`. -/
def pts (κ : S.ι) : Finset ℂ := (finite_lat S.hA (S.bounded_W κ)).toFinset

theorem mem_pts {κ : S.ι} {p : ℂ} : p ∈ S.pts κ ↔ IsLat S.A p ∧ hexAt S.A p ⊆ (S.chart κ).W := by
  simp [pts]

/-- The atlas. -/
def atlas : Atlas S.A := Atlas.ofCharts S.chart S.pts S.compat fun _ _ h1 h2 => S.mem_pts.mpr ⟨h1, h2⟩

/-- `Ψ` is `6/5`-Lipschitz near a point of the domain. -/
theorem chart_lip {κ : S.ι} {z ζ ζ' : ℂ} (hz : z ∈ (S.chart κ).W) (hζ : ζ ∈ ball z (2 * S.ρ))
    (hζ' : ζ' ∈ ball z (2 * S.ρ)) : ‖(S.chart κ).Ψ ζ - (S.chart κ).Ψ ζ'‖ ≤ 6 / 5 * ‖ζ - ζ'‖ :=
  S.atlas.lip (κ := κ) hz hζ hζ'

/-- A ball in the domain gives an admissible cell. -/
theorem adm_of_ball {κ : S.ι} {p Z : ℂ} (hp : IsLat S.A p) (hZ : Z ∈ S.Dom κ) (hg : S.g κ Z = p)
    (hb : ∀ Z', ‖Z' - Z‖ < 4 * S.ρ → Z' ∈ S.Dom κ) : S.atlas.Adm κ p := by
  have hρ := S.ρ_pos
  have hρs := S.ρ_small
  have hbox := S.Dom_box κ hZ
  have hpW : p ∈ (S.chart κ).W := by rw [chart_W]; exact ⟨Z, hZ, hg⟩
  have hU := (S.chart κ).ball_subset p hpW
  have hψ : (S.chart κ).Ψ p = wallChart S.F Z := by rw [← hg, S.chart_g hZ]
  have hloc : ∀ P : Space, ‖P‖ = 1 → ‖P - wallChart S.F Z‖ < 3 * S.ρ →
      ∃ Z' ∈ S.Dom κ, wallChart S.F Z' = P := by
    intro P hP hd
    obtain ⟨Z', h1, h2⟩ := wall_local S.F (S.box_ball hbox (Z' := Z) (by simp)).1
      (S.box_ball hbox (Z' := Z) (by simp)).2 hP (by linarith)
    exact ⟨Z', hb Z' (by linarith), h1⟩
  refine ⟨hp, ?_, ?_⟩
  · intro ζ hζ
    have hζb : ζ ∈ ball p (2 * S.ρ) := Atlas.mem_ball_of_hex S.hA hζ
    have h1 := S.chart_lip hpW hζb (mem_ball_self (by linarith))
    have h2 := P1.norm_sub_le_of_mem_hexAt S.hA hζ
    have h2' : ‖ζ - p‖ ≤ 4 / 5 * S.ρ := h2
    rw [hψ] at h1
    obtain ⟨Z', hZ', h3⟩ := hloc _ ((S.chart κ).norm_eq_one ζ (hU hζb)) (by linarith)
    have h4 : S.g κ Z' ∈ (S.chart κ).W := by rw [chart_W]; exact ⟨Z', hZ', rfl⟩
    have h5 := (S.chart κ).injOn (S.W_sub_U κ h4) (hU hζb) ((S.chart_g hZ').trans h3)
    show ζ ∈ (S.chart κ).W
    rw [← h5]; exact h4
  · intro y hy
    have hy' : ‖(y : Space) - (S.chart κ).Ψ p‖ < 3 * S.ρ := hy
    rw [hψ] at hy'
    obtain ⟨Z', hZ', h3⟩ := hloc y (by simp) hy'
    show _ ∈ (S.chart κ).Ψ '' (S.chart κ).W
    exact ⟨S.g κ Z', by rw [chart_W]; exact ⟨Z', hZ', rfl⟩, (S.chart_g hZ').trans h3⟩

/-- A ball in a domain: its centre lies in an admissible cell. -/
theorem exists_cell_of_ball {κ : S.ι} {Z : ℂ} (hb : ∀ Z', ‖Z' - Z‖ < 6 * S.ρ → Z' ∈ S.Dom κ) {P : Point}
    (hP : (P : Space) = wallChart S.F Z) : ∃ κ' p, S.atlas.Adm κ' p ∧ P ∈ S.atlas.cell κ' p := by
  have hρ := S.ρ_pos
  have hρs := S.ρ_small
  have hbox := S.Dom_box κ (hb Z (by simpa using hρ))
  have hnb : P ∉ S.atlas.bad := by
    intro hbad
    refine hbad κ fun y hy => ?_
    rw [dist_point, hP] at hy
    have hy' : ‖(y : Space) - wallChart S.F Z‖ < 5 * S.ρ := hy
    obtain ⟨Z', h1, h2⟩ := wall_local S.F (S.box_ball hbox (Z' := Z) (by simp)).1
      (S.box_ball hbox (Z' := Z) (by simp)).2 (by simp) (by linarith : ‖(y : Space) - wallChart S.F Z‖ ≤ 1 / 50)
    have hZ' := hb Z' (by linarith)
    show _ ∈ (S.chart κ).Ψ '' (S.chart κ).W
    exact ⟨S.g κ Z', by rw [chart_W]; exact ⟨Z', hZ', rfl⟩, (S.chart_g hZ').trans h1⟩
  obtain ⟨κ', p, h1, -, h2⟩ := S.atlas.exists_cell S.hA hnb
  exact ⟨κ', p, h1, h2⟩

/-- The points of an admissible cell, in the plane of the wall chart. -/
theorem cell_pt {κ : S.ι} {p : ℂ} (h : S.atlas.Adm κ p) :
    ∃ Zp ∈ S.Dom κ, S.g κ Zp = p ∧ ∀ P ∈ S.atlas.cell κ p, ∃ Z ∈ S.Dom κ, (P : Space) = wallChart S.F Z ∧
      S.g κ Z ∈ hexAt S.A p ∧ ‖Z - Zp‖ ≤ 21 / 20 * S.ρ := by
  have hW : hexAt S.A p ⊆ S.g κ '' S.Dom κ := by rw [← chart_W]; exact h.2.1
  obtain ⟨Zp, hZp, hg⟩ := hW (P1.self_mem_hexAt _ p)
  refine ⟨Zp, hZp, hg, fun P hP => ?_⟩
  have h1 := S.atlas.cell_near S.hA h hP
  obtain ⟨z, hz, hzP⟩ := hP
  obtain ⟨Z, hZ, rfl⟩ := hW hz
  have hzP' : (S.chart κ).Ψ (S.g κ Z) = P := hzP
  rw [S.chart_g hZ] at hzP'
  refine ⟨Z, hZ, hzP'.symm, hz, ?_⟩
  have h2 : S.atlas.Ψ κ p = wallChart S.F Zp := by rw [← hg]; exact S.chart_g hZp
  have b1 := S.Dom_box _ hZ
  have b2 := S.Dom_box _ hZp
  have h3 := wall_lower S.F (by linarith [b1.1, S.r2_le]) (by linarith [b2.1, S.r2_le])
    ((abs_sub Z.im Zp.im).trans (by linarith [b1.2, b2.2, S.r_le]))
  rw [← hzP', h2] at h1
  have h1' : ‖wallChart S.F Z - wallChart S.F Zp‖ ≤ 24 / 25 * S.ρ := h1
  linarith [S.ρ_pos]

end Side

end Paper3.SqrtLimit.U.StripAux
