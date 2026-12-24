import SqrtLimit.U.Strip.Defect
import SqrtLimit.U.Strip.Spread

/-!
# Strips, part 10: covering numbers of the defect set of one side

With `e = ℓ/ρ`: a good segment costs `C (e h(m) + 1/m + √e)`, a bad one `C e/m` more.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

/-- The image of a planar set. -/
def im (D : Set ℂ) : Set Point := {P | ∃ Z ∈ D, (P : Space) = wallChart S.F Z}

/-- `e = ℓ/ρ`. -/
def e : ℝ := S.ℓ / S.ρ

/-- `1/m`. -/
def h : ℝ := 1 / S.m

theorem Kc_ge : 621 ≤ S.Kc := by unfold Kc; linarith [S.hC₃]

theorem e_ge : 14 ≤ S.e := by rw [e, le_div_iff₀ S.ρ_pos]; exact S.ℓ_ge

theorem h_ge : 200 ≤ S.h := by rw [h, le_div_iff₀ S.m_pos]; linarith [S.m_le]

theorem H_eq : S.H = S.h * S.ρ := by have := S.m_pos.ne'; rw [H, h]; field_simp

theorem ℓ_eq : S.ℓ = S.e * S.ρ := by rw [e, div_mul_cancel₀ _ S.ρ_pos.ne']

/-- `t/(K M) ≤ t q` for `q = 1/M`, in units `ρ`. -/
theorem div_d (t : ℝ) (l : ℕ) : t * S.ρ / (S.Kc * 2 ^ l * S.ρ) = t / S.Kc * (1 / 2) ^ l := by
  have := S.ρ_pos.ne'
  have : S.Kc ≠ 0 := by linarith [S.Kc_ge]
  rw [half_pow]; field_simp

/-- A box with sides `Xρ`, `Yρ` at the level `l`. -/
theorem cov_bx {x₀ y₀ X Y A B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h0 : -(1 / 20) ≤ x₀) (h1 : x₀ + X * S.ρ ≤ 1 / 20) (l : ℕ)
    (hA : X / S.Kc * (1 / 2) ^ l + 1 ≤ A) (hB : Y / S.Kc * (1 / 2) ^ l + 1 ≤ B) {P : Set Point}
    (hP : P ⊆ bx S.F x₀ y₀ (X * S.ρ) (Y * S.ρ)) : CoveredBy P (3 * S.Kc * 2 ^ l * S.ρ) (A * B) := by
  have hρ := S.ρ_pos
  have hK := S.Kc_ge
  have hK0 : 0 < S.Kc := by linarith
  refine cov_mono (cov_box S.F (by positivity) (by positivity) (by positivity : 0 < S.Kc * 2 ^ l * S.ρ) h0 h1) hP
    (le_of_eq (by ring)) ?_
  rw [S.div_d, S.div_d]
  exact mul_le_mul hA hB (by positivity) (le_trans (by positivity) hA)

open Classical in
/-- The bound for the covering number of a segment at the level `l`. -/
def fseg (i : Fin S.J) (l : ℕ) : ℝ :=
  36 * S.e * min S.m ((1 / 2) ^ l) + 7 * S.h * (1 / 2) ^ l + 23 + if S.bad i then 5 * S.h * S.e * (1 / 2) ^ l else 0

theorem x_facts (hKρ : S.Kc * S.ρ ≤ 1 / 100) : -(1 / 50) ≤ S.Xr - S.Kc * S.ρ - 2 * S.ρ ∧
    S.Xw + S.Kc * S.ρ ≤ 1 / 50 ∧ -(1 / 50) ≤ S.Xw - S.Kc * S.ρ ∧ S.W ≤ 1 / 1600 ∧ -(1 / 1600) ≤ S.Xr := by
  obtain ⟨x1, x2, x3⟩ := S.Xw_facts
  have := abs_le.mp x2; have := abs_le.mp x3
  have := S.H_pos; have := S.W_le; have := S.r2_le; have := S.ρ_pos; have := S.ρ_small
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem q_facts (l : ℕ) : (0 : ℝ) < (1 / 2) ^ l ∧ ((1 : ℝ) / 2) ^ l ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- `t/K · q + 1 ≤ s q + 1` if `t ≤ s K`. -/
theorem side_le {t s : ℝ} (l : ℕ) (h : t ≤ s * S.Kc) : t / S.Kc * (1 / 2) ^ l ≤ s * (1 / 2) ^ l := by
  have hK0 : 0 < S.Kc := by linarith [S.Kc_ge]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hK0).mpr h) (q_facts l).1.le

theorem cov_bad (hKρ : S.Kc * S.ρ ≤ 1 / 100) (i : ℕ) (l : ℕ) {P : Set Point}
    (hP : P ⊆ bx S.F (S.Xr - 2 * S.ρ) (S.Yb i) ((10 * S.h + S.Kc + 2) * S.ρ) (S.e * S.ρ)) :
    CoveredBy P (3 * S.Kc * 2 ^ l * S.ρ) (5 * S.h * S.e * (1 / 2) ^ l + 3) := by
  have hρ := S.ρ_pos
  have hK := S.Kc_ge
  have he := S.e_ge
  have hh := S.h_ge
  obtain ⟨x1, -, -⟩ := S.Xw_facts
  obtain ⟨z1, z2, z3, z4, z5⟩ := S.x_facts hKρ
  obtain ⟨hq0, hq1⟩ := q_facts l
  have hwid : (10 * S.h + S.Kc + 2) * S.ρ = 10 * S.H + S.Kc * S.ρ + 2 * S.ρ := by rw [S.H_eq]; ring
  have a1 := S.side_le (t := 10 * S.h + S.Kc + 2) (s := S.h + 2) l (by nlinarith)
  have a2 := S.side_le (t := S.e) (s := S.e) l (by nlinarith)
  have hKρ0 : 621 * S.ρ ≤ S.Kc * S.ρ := mul_le_mul_of_nonneg_right hK hρ.le
  refine cov_mono (S.cov_bx (by linarith) (by linarith) (by linarith) (by rw [hwid]; linarith) l
    (A := S.h * (1 / 2) ^ l + 3) (B := S.e * (1 / 2) ^ l + 1) (by linarith) (by linarith) hP) subset_rfl le_rfl ?_
  set q := ((1 : ℝ) / 2) ^ l
  have b1 : S.h * q * (S.e * q) ≤ S.h * S.e * q := by
    have h1 : 0 ≤ S.h * S.e * q := by positivity
    have := mul_le_mul_of_nonneg_left hq1 h1
    linarith [show S.h * q * (S.e * q) = S.h * S.e * q * q by ring]
  have b2 : S.e * q ≤ S.h * S.e * q := by
    have h1 : 0 ≤ S.e * q := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ S.h) h1
    linarith [show S.h * (S.e * q) = S.h * S.e * q by ring]
  have b3 : S.h * q ≤ S.h * S.e * q := by
    have h1 : 0 ≤ S.h * q := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ S.e) h1
    linarith [show S.e * (S.h * q) = S.h * S.e * q by ring]
  linarith [show (S.h * q + 3) * (S.e * q + 1) = S.h * q * (S.e * q) + S.h * q + 3 * (S.e * q) + 3 by ring]

theorem cov_gap (hKρ : S.Kc * S.ρ ≤ 1 / 100) (y₀ : ℝ) (l : ℕ) :
    CoveredBy (bx S.F (S.Xr - 2 * S.ρ) y₀ ((10 * S.h + 9) * S.ρ) (11 * S.ρ)) (3 * S.Kc * 2 ^ l * S.ρ)
        ((S.h * (1 / 2) ^ l + 2) * 2) := by
  have hρ := S.ρ_pos
  have hK := S.Kc_ge
  have hh := S.h_ge
  obtain ⟨x1, -, -⟩ := S.Xw_facts
  obtain ⟨z1, z2, z3, z4, z5⟩ := S.x_facts hKρ
  obtain ⟨hq0, hq1⟩ := q_facts l
  have hwid : (10 * S.h + 9) * S.ρ = 10 * S.H + 9 * S.ρ := by rw [S.H_eq]; ring
  have a1 := S.side_le (t := 10 * S.h + 9) (s := S.h + 1) l (by nlinarith)
  have a2 := S.side_le (t := 11) (s := 1) l (by linarith)
  have hKρ0 : 621 * S.ρ ≤ S.Kc * S.ρ := mul_le_mul_of_nonneg_right hK hρ.le
  exact S.cov_bx (by linarith) (by norm_num) (by linarith) (by rw [hwid]; linarith) l (by linarith) (by linarith) subset_rfl

theorem two_K (l : ℕ) : 2 * S.Kc / S.Kc * (1 / 2) ^ l + 1 ≤ 3 := by
  have := S.side_le (t := 2 * S.Kc) (s := 2) l le_rfl
  linarith [(q_facts l).2]

theorem n_le_e (I : S.GI) : ((S.wl I).n : ℝ) ≤ 4 * S.m * S.e := by
  have hρ := S.ρ_pos
  have hD : S.D = 5 / 7 * S.h * S.ρ := by rw [S.D_eq, S.H_eq]; ring
  have h : 0.35 * S.D * (S.wl I).n ≤ S.ℓ - 10 * S.ρ := (S.wl I).n_le
  have hℓ := S.ℓ_eq
  have hmh : S.m * S.h = 1 := by rw [Side.h, mul_one_div_cancel S.m_pos.ne']
  rw [hD] at h
  have h3 : 0.35 * (5 / 7 * S.h) * (S.wl I).n ≤ S.e := by
    refine le_of_mul_le_mul_right ?_ hρ
    rw [← hℓ]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 S.m_pos.le
  have h5 : S.m * (0.35 * (5 / 7 * S.h) * (S.wl I).n) = 0.25 * (S.m * S.h) * (S.wl I).n := by ring
  rw [h5, hmh] at h4; linarith

theorem cov_core (hKρ : S.Kc * S.ρ ≤ 1 / 100) (I : S.GI) (l : ℕ) :
    CoveredBy (S.im {Z | |Z.re - S.Xw| ≤ S.Kc * S.ρ ∧ ∃ k ≤ (S.wl I).n, |Z.im - S.cy I k| ≤ S.Kc * S.ρ})
        (3 * S.Kc * 2 ^ l * S.ρ) (36 * S.e * min S.m ((1 / 2) ^ l) + 9) := by
  have hρ := S.ρ_pos
  have hK := S.Kc_ge
  have he := S.e_ge
  obtain ⟨z1, z2, z3, z4, z5⟩ := S.x_facts hKρ
  obtain ⟨hq0, hq1⟩ := q_facts l
  have h2K := S.two_K l
  have hx2 : S.Xw - S.Kc * S.ρ + 2 * S.Kc * S.ρ ≤ 1 / 20 := by linarith
  have h2 : (0 : ℝ) ≤ 2 * S.Kc := by linarith
  rcases le_total S.m ((1 / 2) ^ l) with hmq | hmq
  · rw [min_eq_left hmq]
    have := cov_iUnion (α := Fin ((S.wl I).n + 1)) (P := fun k =>
      bx S.F (S.Xw - S.Kc * S.ρ) (S.cy I k - S.Kc * S.ρ) (2 * S.Kc * S.ρ) (2 * S.Kc * S.ρ)) (n := fun _ => 3 * 3)
      (fun k => S.cov_bx h2 h2 (by linarith) hx2 l h2K h2K subset_rfl)
    refine cov_mono this ?_ le_rfl ?_
    · rintro P ⟨Z, ⟨a1, k, hk, a2⟩, hP⟩
      have a1' := abs_le.mp a1; have a2' := abs_le.mp a2
      exact mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Z, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hP⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn := S.n_le_e I
      push_cast; linarith
  · rw [min_eq_right hmq]
    have a1 := S.side_le (t := S.e + 2 * S.Kc) (s := S.e + 2) l (by nlinarith)
    have heq : (0 : ℝ) ≤ S.e * (1 / 2) ^ l := by positivity
    refine cov_mono (S.cov_bx (x₀ := S.Xw - S.Kc * S.ρ) (y₀ := S.Yb I.1 + 5 * S.ρ - S.Kc * S.ρ) (X := 2 * S.Kc)
      (Y := S.e + 2 * S.Kc) (B := S.e * (1 / 2) ^ l + 3) h2 (by linarith) (by linarith) hx2 l h2K (by linarith) ?_)
      subset_rfl le_rfl (by linarith)
    rintro P ⟨Z, ⟨a1, k, hk, a2⟩, hP⟩
    have a1' := abs_le.mp a1; have a2' := abs_le.mp a2
    have hcy : S.cy I k = S.Yb I.1 + 5 * S.ρ + (S.wl I).y k := rfl
    rw [hcy] at a2'
    have hy : 0 ≤ (S.wl I).y k ∧ (S.wl I).y k ≤ S.ℓ - 10 * S.ρ := (S.wl I).y_range S.D_pos hk
    refine ⟨Z, ⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], ?_⟩, hP⟩
    rw [add_mul, ← S.ℓ_eq]; linarith [hy.2]

theorem cov_end (hKρ : S.Kc * S.ρ ≤ 1 / 100) (I : S.GI) (l : ℕ) :
    CoveredBy (S.im {Z | |Z.re - S.Xw| ≤ S.Kc * S.ρ ∧ S.cy I (S.wl I).n ≤ Z.im ∧ Z.im ≤ S.Yb I.1 + S.ℓ})
        (3 * S.Kc * 2 ^ l * S.ρ) (3 * (S.h * (1 / 2) ^ l + 2)) := by
  have hρ := S.ρ_pos
  have hK := S.Kc_ge
  have hh := S.h_ge
  obtain ⟨z1, z2, z3, z4, z5⟩ := S.x_facts hKρ
  obtain ⟨hq0, hq1⟩ := q_facts l
  have hx2 : S.Xw - S.Kc * S.ρ + 2 * S.Kc * S.ρ ≤ 1 / 20 := by linarith
  have a1 := S.side_le (t := 80 / 7 * S.h + 5) (s := S.h + 1) l (by nlinarith)
  refine S.cov_bx (x₀ := S.Xw - S.Kc * S.ρ) (y₀ := S.cy I (S.wl I).n) (X := 2 * S.Kc)
      (Y := 80 / 7 * S.h + 5) (by linarith) (by linarith) (by linarith) hx2 l (S.two_K l) (by linarith) ?_
  rintro P ⟨Z, ⟨a1, a2, a3⟩, hP⟩
  have a1' := abs_le.mp a1
  have hend : S.ℓ - 10 * S.ρ - 16 * S.D ≤ (S.wl I).y (S.wl I).n := (S.wl I).y_end
  have hD : 16 * S.D = 80 / 7 * S.h * S.ρ := by rw [S.D_eq, S.H_eq]; ring
  refine ⟨Z, ⟨by linarith, by linarith⟩, ⟨a2, ?_⟩, hP⟩
  have hcy : S.cy I (S.wl I).n = S.Yb I.1 + 5 * S.ρ + (S.wl I).y (S.wl I).n := rfl
  rw [hcy]; linarith

theorem cov_seg (hKρ : S.Kc * S.ρ ≤ 1 / 100) (i : Fin S.J) (l : ℕ) :
    CoveredBy (S.im (S.SegDef i)) (3 * S.Kc * 2 ^ l * S.ρ) (S.fseg i l) := by
  classical
  have hρ := S.ρ_pos
  have he := S.e_ge
  have hh := S.h_ge
  have hℓ := S.ℓ_eq
  obtain ⟨x1, -, -⟩ := S.Xw_facts
  obtain ⟨hq0, hq1⟩ := q_facts l
  have hmin : 0 ≤ min S.m ((1 / 2 : ℝ) ^ l) := le_min S.m_pos.le hq0.le
  by_cases hb : S.bad i
  · refine cov_mono (S.cov_bad hKρ i l ?_) subset_rfl le_rfl ?_
    · rintro P ⟨Z, hZ, hP⟩
      rcases hZ with ⟨-, ⟨a1, a2⟩, a3, a4⟩ | ⟨h, -⟩
      · refine ⟨Z, ⟨a1, ?_⟩, ⟨a3, by rw [← hℓ]; exact a4⟩, hP⟩
        have hwid : (10 * S.h + S.Kc + 2) * S.ρ = 10 * S.H + S.Kc * S.ρ + 2 * S.ρ := by rw [S.H_eq]; ring
        rw [hwid]; linarith
      · exact absurd hb h
    · unfold fseg
      rw [if_pos hb]
      have a1 : 0 ≤ 36 * S.e * min S.m ((1 / 2 : ℝ) ^ l) := by positivity
      have a2 : 0 ≤ 7 * S.h * (1 / 2 : ℝ) ^ l := by positivity
      linarith
  · set I : S.GI := ⟨i, hb⟩ with hI
    refine cov_mono (cov_union (cov_union (S.cov_gap hKρ (S.Yb i) l) (S.cov_gap hKρ (S.Yb i + S.ℓ - 11 * S.ρ) l))
      (cov_union (S.cov_core hKρ I l) (S.cov_end hKρ I l))) ?_ le_rfl ?_
    · rintro P ⟨Z, hZ, hP⟩
      rcases hZ with ⟨h, -⟩ | ⟨_, ⟨⟨a1, a2⟩, a3⟩ | c1 | c1⟩
      · exact absurd h hb
      · left
        have hw : Z.re ≤ S.Xr - 2 * S.ρ + (10 * S.h + 9) * S.ρ := by
          have hwid : (10 * S.h + 9) * S.ρ = 10 * S.H + 9 * S.ρ := by rw [S.H_eq]; ring
          rw [hwid]; linarith
        rcases a3 with a3 | a3
        · exact Or.inl ⟨Z, ⟨a1, hw⟩, a3, hP⟩
        · exact Or.inr ⟨Z, ⟨a1, hw⟩, ⟨a3.1, by linarith [a3.2]⟩, hP⟩
      · right; left; exact ⟨Z, c1, hP⟩
      · right; right; exact ⟨Z, c1, hP⟩
    · unfold fseg
      rw [if_neg hb]; linarith

/-- The number of bad segments. -/
def nb : ℝ := by classical exact ((Finset.univ.filter fun i : Fin S.J => S.bad i).card : ℝ)

/-- **Covering numbers of the defect set.** -/
theorem spread_def (hKρ : S.Kc * S.ρ ≤ 1 / 100) {cY : ℝ} (hY0 : S.Y0 ≤ cY * S.ρ) (hY1 : S.T - S.Yb S.J ≤ cY * S.ρ) :
    Spread (3 * S.Kc) S.ρ (S.im {Z | Z ∈ S.DefOut ∨ ∃ i, Z ∈ S.SegDef i})
      (S.J * (144 * S.e * hRS S.m + 14 * S.h + 92 * √S.e) + S.nb * (10 * S.h * S.e) +
        (S.T / S.ρ + 2 * S.Kc) * (2 * (10 * S.h + 2 * S.Kc + 2) / S.e ^ 2 + 2 / S.e) +
        ((2 * (10 * S.h + 2 * S.Kc + 2) + 1) + 2 * ((2 * (S.W / S.ρ) + 3) * (cY + 1))) * (4 * (1 + log (1 / S.ρ)))) := by
  classical
  have hρ := S.ρ_pos
  have hρ1 : S.ρ ≤ 1 := by linarith [S.ρ_small]
  have hK := S.Kc_ge
  have hK0 : 0 < S.Kc := by linarith
  have he := S.e_ge
  have hh := S.h_ge
  have hm := S.m_pos
  have hH := S.H_eq
  obtain ⟨x1, x2, -⟩ := S.Xw_facts
  obtain ⟨z1, z2, z3, z4, z5⟩ := S.x_facts hKρ
  have x2' := abs_le.mp x2
  have hKρ0 : 621 * S.ρ ≤ S.Kc * S.ρ := mul_le_mul_of_nonneg_right hK hρ.le
  have hT0 : 0 ≤ S.T := by linarith [S.Yb_ge 0, S.Yb_le (Nat.zero_le S.J)]
  have hWp : |S.Xr| + 100 * S.H ≤ S.W := S.W_ge
  have hXa := abs_nonneg S.Xr
  have hHp := S.H_pos
  -- the segments
  set ω := 10 * S.h + 2 * S.Kc + 2 with hω
  have hωρ : ω * S.ρ = 10 * S.H + 2 * (S.Kc * S.ρ) + 2 * S.ρ := by rw [hω, hH]; ring
  have k1 := spread_periodic S.F (x₀ := S.Xr - S.Kc * S.ρ - 2 * S.ρ) (y₀ := -(S.Kc * S.ρ)) (X := ω * S.ρ)
    (Y := S.T + 2 * (S.Kc * S.ρ)) (K₀ := S.Kc) (Λ := S.e) (by positivity) (by positivity) hρ hρ1 (by linarith) (by linarith)
    (by rw [hωρ]; linarith) (by linarith) (P := ⋃ i, S.im (S.SegDef i)) (iUnion_subset fun i => by
      rintro P ⟨Z, hZ, hP⟩
      have hYi := S.Yb_ge i
      have hYe : S.Yb i + S.ℓ ≤ S.T - 10 * S.ρ := by rw [← S.Yb_succ]; exact S.Yb_le i.isLt
      have hℓ := S.ℓ_ge
      have main : (S.Xr - 2 * S.ρ ≤ Z.re ∨ S.Xw - S.Kc * S.ρ ≤ Z.re) ∧ Z.re ≤ S.Xw + S.Kc * S.ρ ∧
          (S.Yb i - S.Kc * S.ρ ≤ Z.im ∧ Z.im ≤ S.Yb i + S.ℓ + S.Kc * S.ρ) := by
        rcases hZ with ⟨-, ⟨a1, a2⟩, a3, a4⟩ | ⟨hb, ⟨⟨a1, a2⟩, a3⟩ | ⟨a1, k, hk, a2⟩ | ⟨a1, a2, a3⟩⟩
        · exact ⟨Or.inl a1, a2, by linarith, by linarith⟩
        · refine ⟨Or.inl a1, by linarith, ?_⟩
          rcases a3 with a3 | a3 <;> constructor <;> linarith [a3.1, a3.2]
        · have a1' := abs_le.mp a1; have a2' := abs_le.mp a2
          have hy : 0 ≤ (S.wl ⟨i, hb⟩).y k ∧ (S.wl ⟨i, hb⟩).y k ≤ S.ℓ - 10 * S.ρ := (S.wl ⟨i, hb⟩).y_range S.D_pos hk
          have hcy : S.cy ⟨i, hb⟩ k = S.Yb i + 5 * S.ρ + (S.wl ⟨i, hb⟩).y k := rfl
          rw [hcy] at a2'
          exact ⟨Or.inr (by linarith), by linarith, by linarith, by linarith⟩
        · have a1' := abs_le.mp a1
          have hy : 0 ≤ (S.wl ⟨i, hb⟩).y (S.wl ⟨i, hb⟩).n ∧ _ := (S.wl ⟨i, hb⟩).y_range S.D_pos le_rfl
          have hcy : S.cy ⟨i, hb⟩ (S.wl ⟨i, hb⟩).n = S.Yb i + 5 * S.ρ + (S.wl ⟨i, hb⟩).y (S.wl ⟨i, hb⟩).n := rfl
          rw [hcy] at a2
          exact ⟨Or.inr (by linarith), by linarith, by linarith [hy.1], by linarith⟩
      obtain ⟨m1, m2, m3, m4⟩ := main
      refine ⟨Z, ⟨?_, by rw [hωρ]; linarith⟩, ⟨by linarith, by linarith⟩, hP⟩
      rcases m1 with m1 | m1 <;> linarith) (fun i => S.im (S.SegDef i)) subset_rfl S.fseg
    (fun i l => by
      have : 0 ≤ min S.m ((1 / 2 : ℝ) ^ l) := le_min hm.le (by positivity)
      unfold fseg; split_ifs <;> positivity)
    (fun i l => S.cov_seg hKρ i l)
    (fun i => 144 * S.e * hRS S.m + 14 * S.h + 92 * √S.e + if S.bad i then 10 * S.h * S.e else 0)
    (fun i n => by
      set s := (Finset.range n).filter (fun i => ¬ S.e < 2 ^ i) with hs
      have b1 : ∑ l ∈ s, min S.m ((1 / 2 : ℝ) ^ l) ≤ 4 * hRS S.m :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          le_min hm.le (by positivity)).trans (sum_min hm (by linarith [S.m_le]) n)
      have b2 := sum_half s
      have b3 := (card_head (by linarith : 1 ≤ S.e) n).trans (mul_le_mul_of_nonneg_left (log_le_sqrt (by linarith : 1 ≤ S.e)) (by norm_num))
      have e1 : ∑ l ∈ s, S.fseg i l = 36 * S.e * ∑ l ∈ s, min S.m ((1 / 2 : ℝ) ^ l) + 7 * S.h * ∑ l ∈ s, (1 / 2 : ℝ) ^ l +
          23 * s.card + (if S.bad i then 5 * S.h * S.e else 0) * ∑ l ∈ s, (1 / 2 : ℝ) ^ l := by
        unfold fseg
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
      rw [e1]
      have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 36 * S.e)
      have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 7 * S.h)
      have c4 : (if S.bad i then 5 * S.h * S.e else 0) * ∑ l ∈ s, (1 / 2 : ℝ) ^ l ≤
          if S.bad i then 10 * S.h * S.e else 0 := by
        split_ifs
        · have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 5 * S.h * S.e); linarith
        · rw [zero_mul]
      have c3 : (23 : ℝ) * s.card ≤ 92 * √S.e := by linarith
      linarith)
  -- the ends
  have hw2 : 2 * (S.W / S.ρ) + 2 = (2 * S.W + 2 * S.ρ) / S.ρ := by field_simp
  have hYJ := S.Yb_le (le_refl S.J)
  have hYJ0 : S.Yb S.J = S.Y0 + S.J * S.ℓ := rfl
  have hcY : 0 ≤ cY := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.mp h) hρ
    linarith [S.Y0_ge]
  have hL := Real.log_nonneg (show 1 ≤ 1 / S.ρ by rw [le_div_iff₀ hρ]; linarith)
  have k2 := spread_box S.F (x₀ := S.Xr - 2 * S.ρ) (y₀ := 0) (X := 2 * S.W + 2 * S.ρ) (Y := cY * S.ρ) (K₀ := S.Kc)
    (by linarith) (by positivity) hρ hρ1 (by linarith) (by linarith) (by linarith [S.ρ_small])
  have k3 := spread_box S.F (x₀ := S.Xr - 2 * S.ρ) (y₀ := S.Yb S.J) (X := 2 * S.W + 2 * S.ρ) (Y := cY * S.ρ) (K₀ := S.Kc)
    (by linarith) (by positivity) hρ hρ1 (by linarith) (by linarith) (by linarith [S.ρ_small])
  refine spread_mono (spread_union k1 (spread_union k2 k3)) le_rfl hρ ?_ ?_
  · rintro P ⟨Z, hZ, hP⟩
    rcases hZ with ⟨⟨a1, a2⟩, a3 | a3⟩ | ⟨i, hi⟩
    · exact Or.inr (Or.inl ⟨Z, ⟨a1, by linarith⟩, ⟨a3.1, by linarith [a3.2]⟩, hP⟩)
    · exact Or.inr (Or.inr ⟨Z, ⟨a1, by linarith⟩, ⟨a3.1, by linarith [a3.2]⟩, hP⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i, Z, hi, hP⟩)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, ← hw2]
    have e1 : ω * S.ρ / S.ρ = ω := by field_simp
    have e2 : (S.T + 2 * (S.Kc * S.ρ)) / S.ρ = S.T / S.ρ + 2 * S.Kc := by field_simp
    have e3 : cY * S.ρ / S.ρ = cY := by field_simp
    have e4 : S.nb = ((Finset.univ.filter fun i : Fin S.J => S.bad i).card : ℝ) := by
      unfold nb; congr
    rw [e1, e2, e3, e4]
    apply le_of_eq; ring

end Side

end Paper3.SqrtLimit.U.StripAux
