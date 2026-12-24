import SqrtLimit.O.Mass
import SqrtLimit.O.Green

/-!
# Node O, part 5: good faces in the gnomonic chart

Lengths in lattice units: `chartPt N F z = gnomF F (ρ z)`, and `Pc X F i` is the coordinate of `x_i`. `Ctx` collects the
standing hypotheses. A good face that meets the disk of radius `R + 5` is a straight triangle in the chart (`reg_iff`),
its squared side lengths are within `3 √|ε_t|² + 6 ρ²(R+10)²` of `1` (`side_len`), and the chord vectors agree with the
planar edge vectors up to `2 ρ²(R+10)²` (`side_dir`).
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)

variable {N : ℕ}

/-- The standing hypotheses. -/
structure Ctx (X : Configuration N) (R : ℝ) : Prop where
  hN : 0 < N
  hs : Separated X (2 / √(N : ℝ))
  hZ : HullConfig (Zc X)
  hρ : rho0 N ≤ 1 / 100
  herr : errB3c * rho0 N ^ 4 ≤ etaS ^ 2 / 6
  hR : 1 ≤ R
  hRρ : rho0 N * (R + 10) ≤ 1 / 20

/-- Coordinates of the points of the configuration, in lattice units. -/
def Pc (X : Configuration N) (F : Frame) (i : Fin N) : ℂ := inv F (Zc X i) / (rhoN N : ℂ)

/-- `θ² = (ρ (R + 10))²`, the size of the distortion. -/
def th (N : ℕ) (R : ℝ) : ℝ := rho0 N * (R + 10)

/-! ## Linear algebra in the frame -/

theorem pln_add (F : Frame) (x y : Space) : pln F (x + y) = pln F x + pln F y := by
  unfold pln; apply Complex.ext <;> simp [inner_add_left]

theorem pln_smul (F : Frame) (r : ℝ) (x : Space) : pln F (r • x) = (r : ℂ) * pln F x := by
  unfold pln; apply Complex.ext <;> simp [real_inner_smul_left]

theorem frame_ext (F : Frame) {x y : Space} (h1 : ⟪x, F.u⟫ = ⟪y, F.u⟫) (h2 : pln F x = pln F y) : x = y := by
  have h := frame_norm F (x - y)
  rw [pln_sub, h2, sub_self, inner_sub_left, h1, sub_self] at h
  simpa [sub_eq_zero] using h

theorem pln_eq_inv (F : Frame) {x : Space} (h0 : 0 < ⟪x, F.u⟫) : pln F x = ((⟪x, F.u⟫ : ℝ) : ℂ) * inv F x := by
  unfold pln inv
  apply Complex.ext <;> simp <;> field_simp

theorem Ctx.ρpos {X : Configuration N} {R : ℝ} (c : Ctx X R) : 0 < rhoN N := by
  rw [rhoN_eq]; exact rho0_pos c.hN

theorem rho_Pc {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) (i : Fin N) :
    (rhoN N : ℂ) * Pc X F i = inv F (Zc X i) := by
  have := c.ρpos.ne'
  unfold Pc
  rw [mul_div_cancel₀]
  exact_mod_cast this

theorem Ctx.scale {X : Configuration N} {R : ℝ} (c : Ctx X R) {z : ℂ} {s : ℝ} (hz : ‖z‖ ≤ R + s) (hs : s ≤ 10) :
    ‖(rhoN N : ℂ) * z‖ ≤ 1 / 20 ∧ ‖(rhoN N : ℂ) * z‖ ≤ th N R := by
  have hρ := c.ρpos
  have h1 : ‖(rhoN N : ℂ) * z‖ ≤ rho0 N * (R + 10) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, ← rhoN_eq]
    gcongr; linarith
  exact ⟨h1.trans c.hRρ, h1⟩

theorem Ctx.th_nonneg {X : Configuration N} {R : ℝ} (c : Ctx X R) : 0 ≤ th N R := by
  have := rho0_pos c.hN
  have := c.hR
  unfold th; positivity

/-- The vertices of a good face near the disk have chart coordinates. -/
theorem Ctx.vert {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
    (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R + 5) (hK : chartPt N F z ∈ region (Zc X) t) {i : Fin N}
    (hi : MemT i t) : 0 < ⟪Zc X i, F.u⟫ ∧ chartPt N F (Pc X F i) = Zc X i ∧ ‖Pc X F i‖ ≤ R + 8 := by
  have hρ := c.ρpos
  obtain ⟨hz1, -⟩ := c.scale hz (by norm_num)
  have h1 := NodeGAux.region_near c.hN c.hρ c.hZ.2.1 hg hK hi
  rw [norm_sub_rev, ← rhoN_eq] at h1
  have h2 : 21 / 10 * rhoN N ≤ 1 / 20 := by have := c.hρ; rw [← rhoN_eq] at this; linarith
  obtain ⟨g1, g2, g3⟩ := chart_near F (by linarith) (c.hZ.2.1 i) h2 h1
  refine ⟨g1, by unfold chartPt; rw [rho_Pc c, g2], ?_⟩
  rw [← rho_Pc c, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at g3
  have h3 : ‖Pc X F i - z‖ ≤ 252 / 100 := by
    have : rhoN N * ‖Pc X F i - z‖ ≤ rhoN N * (252 / 100) := by linarith
    exact le_of_mul_le_mul_left this hρ
  calc ‖Pc X F i‖ = ‖(Pc X F i - z) + z‖ := by ring_nf
    _ ≤ ‖Pc X F i - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ R + 8 := by linarith

/-- **Faces are straight triangles in the chart.** -/
theorem reg_iff {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
    (hv : ∀ i, MemT i t → 0 < ⟪Zc X i, F.u⟫) (z : ℂ) :
    chartPt N F z ∈ region (Zc X) t ↔ z ∈ Tri (Pc X F t.1) (Pc X F t.2.1) (Pc X F t.2.2) := by
  have hρ := c.ρpos
  have hρc : (rhoN N : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set n₁ := ⟪Zc X t.1, F.u⟫ with hn1
  set n₂ := ⟪Zc X t.2.1, F.u⟫ with hn2
  set n₃ := ⟪Zc X t.2.2, F.u⟫ with hn3
  have p1 : 0 < n₁ := hv _ (memT_fst t)
  have p2 : 0 < n₂ := hv _ (memT_snd t)
  have p3 : 0 < n₃ := hv _ (memT_thd t)
  have q : ∀ i, 0 < ⟪Zc X i, F.u⟫ → pln F (Zc X i) = ((⟪Zc X i, F.u⟫ : ℝ) : ℂ) * ((rhoN N : ℂ) * Pc X F i) :=
    fun i hi => by rw [rho_Pc c]; exact pln_eq_inv F hi
  have q1 := q _ p1
  have q2 := q _ p2
  have q3 := q _ p3
  set n := ⟪chartPt N F z, F.u⟫ with hn
  have hn0 : 0 < n := by
    rw [hn, chartPt, SqrtUpper.A.inner_gnomF_u]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have qz : pln F (chartPt N F z) = (n : ℂ) * ((rhoN N : ℂ) * z) := pln_gnomF F _
  constructor
  · rintro ⟨a, b, ha, hb, hab, he⟩
    set k := ‖Bary (Zc X) t a b‖⁻¹ with hk
    have hk0 : 0 ≤ k := inv_nonneg.mpr (norm_nonneg _)
    rw [bary_comb] at he
    have e1 : n = k * ((1 - a - b) * n₁ + a * n₂ + b * n₃) := by
      rw [hn, he, real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
    have e2 : (n : ℂ) * z = (k : ℂ) * (((1 - a - b) * n₁ : ℝ) * Pc X F t.1 + ((a * n₂ : ℝ) : ℂ) * Pc X F t.2.1 +
        ((b * n₃ : ℝ) : ℂ) * Pc X F t.2.2) := by
      apply mul_left_cancel₀ hρc
      have : (rhoN N : ℂ) * ((n : ℂ) * z) = pln F (chartPt N F z) := by rw [qz]; ring
      rw [this, he, pln_smul, pln_add, pln_add, pln_smul, pln_smul, pln_smul, q1, q2, q3]
      push_cast; ring
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    refine ⟨k * (a * n₂) / n, k * (b * n₃) / n, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_le_one hn0]
      have : 0 ≤ k * ((1 - a - b) * n₁) := mul_nonneg hk0 (mul_nonneg (by linarith) p1.le)
      linarith
    · apply mul_left_cancel₀ hnc
      rw [e2]
      have e3 : (n : ℂ) = k * ((1 - a - b) * n₁ + a * n₂ + b * n₃) := by exact_mod_cast e1
      push_cast
      field_simp
      rw [e3]; ring
  · rintro ⟨s, t', hs, ht, hst, he⟩
    refine mem_region_of_cone (gnomF_norm F _) (α := (1 - s - t') * n / n₁) (β := s * n / n₂) (γ := t' * n / n₃)
      (by have : 0 ≤ 1 - s - t' := by linarith
          positivity) (by positivity) (by positivity) ?_
    apply frame_ext F
    · simp only [inner_add_left, real_inner_smul_left]
      change n = _ * n₁ + _ * n₂ + _ * n₃
      field_simp; ring
    · rw [pln_add, pln_add, pln_smul, pln_smul, pln_smul, q1, q2, q3, qz, he]
      have h1c : (n₁ : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
      have h2c : (n₂ : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
      have h3c : (n₃ : ℂ) ≠ 0 := by exact_mod_cast p3.ne'
      push_cast
      field_simp; ring

/-! ## Distortion of the gnomonic chart -/

/-- Chords against planar vectors: `θ` bounds the coordinates. -/
theorem gnom_distort (F : Frame) {p p' : ℂ} {θ : ℝ} (hp : ‖p‖ ≤ θ) (hp' : ‖p'‖ ≤ θ) (hθ : θ ≤ 1 / 10) :
    ‖pln F (gnomF F p' - gnomF F p) - (p' - p)‖ ≤ 3 / 2 * θ ^ 2 * ‖p' - p‖ ∧
      |‖gnomF F p' - gnomF F p‖ ^ 2 - ‖p' - p‖ ^ 2| ≤ 5 * θ ^ 2 * ‖p' - p‖ ^ 2 := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hp
  set n := ⟪gnomF F p, F.u⟫ with hn
  set n' := ⟪gnomF F p', F.u⟫ with hn'
  have en : n = (√(1 + ‖p‖ ^ 2))⁻¹ := SqrtUpper.A.inner_gnomF_u F p
  have en' : n' = (√(1 + ‖p'‖ ^ 2))⁻¹ := SqrtUpper.A.inner_gnomF_u F p'
  set A := √(1 + ‖p‖ ^ 2) with hA
  set B := √(1 + ‖p'‖ ^ 2) with hB
  have hA2 : A ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 1 + ‖p'‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hA1 : 1 ≤ A := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖p‖])
  have hB1 : 1 ≤ B := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖p'‖])
  set L := ‖p' - p‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have hdiff : |‖p'‖ - ‖p‖| ≤ L := abs_norm_sub_norm_le _ _
  have hBA : |B - A| ≤ θ * L := by
    have e : (B - A) * (B + A) = (‖p'‖ - ‖p‖) * (‖p'‖ + ‖p‖) := by nlinarith
    have h1 : |B - A| * (B + A) = |‖p'‖ - ‖p‖| * (‖p'‖ + ‖p‖) := by
      rw [← abs_of_pos (by linarith : 0 < B + A), ← abs_mul, e, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖p'‖ + ‖p‖)]
    have h2 : |‖p'‖ - ‖p‖| * (‖p'‖ + ‖p‖) ≤ L * (2 * θ) := by gcongr; linarith
    nlinarith [abs_nonneg (B - A)]
  have hnn : |n' - n| ≤ θ * L := by
    have e : n' - n = (A - B) / (A * B) := by rw [en, en']; field_simp
    rw [e, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < A * B)]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hBA
  have hn1 : |n' - 1| ≤ θ ^ 2 / 2 := by
    have h1 : B ≤ 1 + θ ^ 2 / 2 := by
      rw [hB, Real.sqrt_le_left (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) hp' 2
      nlinarith [sq_nonneg (θ ^ 2)]
    have h2 : 1 - n' = (B - 1) / B := by rw [en']; field_simp
    rw [abs_sub_comm, h2, abs_of_nonneg (by apply div_nonneg <;> linarith)]
    exact (div_le_self (by linarith) hB1).trans (by linarith)
  have e1 : pln F (gnomF F p' - gnomF F p) - (p' - p) =
      ((n' - 1 : ℝ) : ℂ) * (p' - p) + ((n' - n : ℝ) : ℂ) * p := by
    rw [pln_sub, pln_gnomF, pln_gnomF]; push_cast; ring
  have h1 : ‖pln F (gnomF F p' - gnomF F p) - (p' - p)‖ ≤ 3 / 2 * θ ^ 2 * L := by
    rw [e1]
    calc _ ≤ ‖((n' - 1 : ℝ) : ℂ) * (p' - p)‖ + ‖((n' - n : ℝ) : ℂ) * p‖ := norm_add_le _ _
      _ ≤ θ ^ 2 / 2 * L + (θ * L) * θ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
      _ = _ := by ring
  refine ⟨h1, ?_⟩
  rw [frame_norm F, inner_sub_left, ← hn, ← hn']
  set M := ‖pln F (gnomF F p' - gnomF F p)‖ with hM
  have h2 : |M - L| ≤ 3 / 2 * θ ^ 2 * L := (abs_norm_sub_norm_le _ _).trans h1
  have h3 : (n' - n) ^ 2 ≤ θ ^ 2 * L ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnn 2
  have hθ2 : θ ^ 2 ≤ 1 / 100 := by nlinarith
  have h4 : |M ^ 2 - L ^ 2| ≤ 4 * θ ^ 2 * L ^ 2 := by
    have e : M ^ 2 - L ^ 2 = (M - L) * (M + L) := by ring
    have hM0 : 0 ≤ M := norm_nonneg _
    have h5 : M + L ≤ 21 / 10 * L := by
      have h6 := (abs_le.mp h2).2
      have h7 := mul_le_mul_of_nonneg_right hθ2 hL0
      linarith
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ M + L)]
    calc |M - L| * (M + L) ≤ (3 / 2 * θ ^ 2 * L) * (21 / 10 * L) := by gcongr
      _ ≤ _ := by
        have := mul_nonneg (sq_nonneg θ) (sq_nonneg L)
        linarith
  obtain ⟨k1, k2⟩ := abs_le.mp h4
  have h8 := sq_nonneg (n' - n)
  have h9 := mul_nonneg (sq_nonneg θ) (sq_nonneg L)
  rw [abs_le]; constructor <;> linarith

section Sides

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
  (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R + 5) (hK : chartPt N F z ∈ region (Zc X) t)
include c hg hz hK

/-- Side lengths and directions of a good face in the chart. -/
theorem side {i j : Fin N} (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) :
    |‖Pc X F j - Pc X F i‖ ^ 2 - 1| ≤ 41 / 20 * √(triSq (Zc X) t) + 6 * th N R ^ 2 ∧
      ‖pln F (Zc X j - Zc X i) / (rhoN N : ℂ) - (Pc X F j - Pc X F i)‖ ≤ 2 * th N R ^ 2 := by
  have hρ := c.ρpos
  have hρ' := hρ
  rw [rhoN_eq] at hρ'
  obtain ⟨-, gi, bi⟩ := c.vert F hg hz hK hi
  obtain ⟨-, gj, bj⟩ := c.vert F hg hz hK hj
  obtain ⟨-, si⟩ := c.scale bi (by norm_num)
  obtain ⟨-, sj⟩ := c.scale bj (by norm_num)
  have hθ : th N R ≤ 1 / 20 := c.hRρ
  have hθ0 := c.th_nonneg
  obtain ⟨d1, d2⟩ := gnom_distort F si sj (by linarith)
  change ‖pln F (chartPt N F (Pc X F j) - chartPt N F (Pc X F i)) - _‖ ≤ _ at d1
  change |‖chartPt N F (Pc X F j) - chartPt N F (Pc X F i)‖ ^ 2 - _| ≤ _ at d2
  rw [gi, gj, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at d1 d2
  set L := ‖Pc X F j - Pc X F i‖ with hL
  set θ := th N R with hθdef
  have hL0 : 0 ≤ L := norm_nonneg _
  -- the strain
  set e := eps (Zc X) j i with he
  have hS : ‖Zc X j - Zc X i‖ = rhoN N * (1 + e) := by
    rw [he, eps, rhoN_eq]; field_simp; ring
  have he2 : e ^ 2 ≤ triSq (Zc X) t := eps_sq_le_triSq _ hj hi hij.symm
  set S := √(triSq (Zc X) t) with hSdef
  have heS : |e| ≤ S := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt he2
  have hS20 : S ≤ 1 / 20 := by
    rw [hSdef, Real.sqrt_le_left (by norm_num)]; exact hg
  have hθ2 : θ ^ 2 ≤ 1 / 400 := by nlinarith
  rw [hS] at d2
  have d3 : |(1 + e) ^ 2 - L ^ 2| ≤ 5 * θ ^ 2 * L ^ 2 := by
    have e1 : (rhoN N * (1 + e)) ^ 2 - (rhoN N * L) ^ 2 = rhoN N ^ 2 * ((1 + e) ^ 2 - L ^ 2) := by ring
    have e2 : 5 * θ ^ 2 * (rhoN N * L) ^ 2 = rhoN N ^ 2 * (5 * θ ^ 2 * L ^ 2) := by ring
    rw [e1, e2, abs_mul, abs_of_pos (by positivity : 0 < rhoN N ^ 2)] at d2
    exact le_of_mul_le_mul_left d2 (by positivity)
  obtain ⟨a1, a2⟩ := abs_le.mp heS
  obtain ⟨b1, b2⟩ := abs_le.mp d3
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have he3 : e ^ 2 ≤ S / 20 := by
    have h1 : e ^ 2 ≤ S ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) heS 2
    have h2 := mul_le_mul_of_nonneg_left hS20 hS0
    linarith
  have hq1 : (1 + e) ^ 2 ≤ 1 + 41 / 20 * S := by linarith
  have hq2 : 1 - 41 / 20 * S ≤ (1 + e) ^ 2 := by linarith [sq_nonneg e]
  have hL2 : L ^ 2 ≤ 6 / 5 := by
    have := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg L)
    linarith
  have hLθ : 5 * θ ^ 2 * L ^ 2 ≤ 6 * θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL2 (sq_nonneg θ)
    linarith
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  have hL1 : L ≤ 6 / 5 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hρc : (rhoN N : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have e3 : pln F (Zc X j - Zc X i) / (rhoN N : ℂ) - (Pc X F j - Pc X F i) =
      (pln F (Zc X j - Zc X i) - (rhoN N : ℂ) * (Pc X F j - Pc X F i)) / (rhoN N : ℂ) := by field_simp
  rw [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
  calc _ ≤ _ := d1
    _ ≤ 3 / 2 * θ ^ 2 * (rhoN N * (6 / 5)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg θ) hρ.le]

end Sides

/-- The deviation bound of a face, `E_t ≤ 1/8`. -/
def Et (X : Configuration N) (R : ℝ) (t : Fin N × Fin N × Fin N) : ℝ :=
  41 / 20 * √(triSq (Zc X) t) + 6 * th N R ^ 2

theorem Et_le {X : Configuration N} {R : ℝ} (c : Ctx X R) {t : Fin N × Fin N × Fin N}
    (hg : triSq (Zc X) t ≤ etaS ^ 2) : 0 ≤ Et X R t ∧ Et X R t ≤ 1 / 8 ∧
      Et X R t ^ 2 ≤ 80 * (triSq (Zc X) t + th N R ^ 4) := by
  have h1 : √(triSq (Zc X) t) ≤ 1 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact hg
  have hθ : th N R ≤ 1 / 20 := c.hRρ
  have hθ0 := c.th_nonneg
  have h2 : √(triSq (Zc X) t) ^ 2 = triSq (Zc X) t := Real.sq_sqrt (triSq_nonneg _ _)
  have h3 := Real.sqrt_nonneg (triSq (Zc X) t)
  unfold Et
  have hθ2 : th N R ^ 2 ≤ 1 / 400 := by nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  set S := √(triSq (Zc X) t)
  rw [← h2]
  set W := th N R ^ 2 with hW
  have : th N R ^ 4 = W ^ 2 := by rw [hW]; ring
  rw [this]
  nlinarith [sq_nonneg (41 / 20 * S - 6 * W), sq_nonneg S, sq_nonneg W]

end Paper3.SqrtLimit.O
