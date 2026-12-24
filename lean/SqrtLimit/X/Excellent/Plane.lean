import SqrtLimit.X.Excellent.Trial
import SqrtUpper.P1.Hexagon

/-!
# X3, part 3: separated and covering sets are lattices

A set with separation `≥ s − κ` and covering radius `≤ s/√3 + κ` on a disk (`Net`), with one pair at distance `s ± κ`, is
close to a triangular lattice (`growth`): the third vertex of a triangle over an edge is forced (`flip`), and the lattice
grows from the edge by finitely many flips.
-/

noncomputable section

open Metric Set Real
open scoped ComplexConjugate InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Triangular
open Paper3.SqrtUpper (rhoOf triLattice)

/-! ## Lattice points -/

/-- The two generators. -/
def g1 (α : ℝ) : ℂ := Complex.exp (α * Complex.I) * spacing
def g2 (α : ℝ) : ℂ := Complex.exp (α * Complex.I) * spacing * tau

/-- The lattice point with coordinates `m`. -/
def lp (α : ℝ) (o : ℂ) (m : ℤ × ℤ) : ℂ := o + (m.1 : ℂ) * g1 α + (m.2 : ℂ) * g2 α

theorem rhoOf_one : rhoOf 1 = spacing := by
  rw [Paper3.SqrtUpper.P1.rhoOf_eq zero_le_one, Real.sqrt_one, one_mul]

theorem mem_Lat {α : ℝ} {o l : ℂ} : l ∈ Lat α o ↔ ∃ m, l = lp α o m := by
  unfold Lat triLattice
  constructor
  · rintro ⟨p, ⟨k, m, rfl⟩, rfl⟩
    exact ⟨(k, m), by rw [rhoOf_one, lp, g1, g2]; simp; ring⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨m.1, m.2, rfl⟩, by rw [rhoOf_one, lp, g1, g2]; simp; ring⟩

/-- The quadratic form of the lattice. -/
def Nq (m : ℤ × ℤ) : ℤ := m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2

theorem norm_lp_sub (α : ℝ) (o : ℂ) (m m' : ℤ × ℤ) : ‖lp α o m - lp α o m'‖ ^ 2 = spacing ^ 2 * (Nq (m - m') : ℝ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : lp α o m - lp α o m' = Complex.exp (α * Complex.I) * (spacing * (((m.1 - m'.1 : ℤ) : ℂ) + ((m.2 - m'.2 : ℤ) : ℂ) * tau)) := by
    unfold lp g1 g2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg spacing_pos.le, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  have hr : tau.re = 1 / 2 := rfl
  have hi : tau.im = √3 / 2 := rfl
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, hr, hi, Nq,
    Prod.fst_sub, Prod.snd_sub]
  push_cast
  linear_combination (((m.2 : ℝ) - m'.2) ^ 2 / 4) * h3

theorem norm_g1 (α : ℝ) : ‖g1 α‖ = spacing := by
  rw [g1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg spacing_pos.le]

theorem norm_g2 (α : ℝ) : ‖g2 α‖ = spacing := by
  rw [show g2 α = g1 α * tau from rfl, norm_mul, norm_g1, Paper3.SqrtUpper.H.norm_tau, mul_one]

theorem norm_g12 (α : ℝ) : ‖g1 α - g2 α‖ = spacing := by
  have h : ‖(1 : ℂ) - tau‖ = 1 := by
    have : (1 : ℂ) - tau = conj tau := by apply Complex.ext <;> simp [tau]; ring
    rw [this, Complex.norm_conj, Paper3.SqrtUpper.H.norm_tau]
  rw [show g1 α - g2 α = g1 α * (1 - tau) by unfold g1 g2; ring, norm_mul, norm_g1, h, mul_one]

/-- Every point has a lattice point whose hexagon contains it. -/
theorem exists_hex (α : ℝ) (o w : ℂ) : ∃ m, Complex.exp (-(α * Complex.I)) * (w - lp α o m) ∈ referenceHexagon := by
  obtain ⟨k, l, h⟩ := Paper3.SqrtUpper.P1.exists_mem_refHex (Complex.exp (-(α * Complex.I)) * (w - o))
  refine ⟨(k, l), ?_⟩
  convert h using 1
  have : Complex.exp (-(α * Complex.I)) * Complex.exp (α * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
  unfold lp g1 g2
  linear_combination (-(spacing : ℂ) * (k + l * tau)) * this

theorem norm_expneg (α : ℝ) : ‖Complex.exp (-(α * Complex.I))‖ = 1 := by
  rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem exists_lp_near (α : ℝ) (o w : ℂ) : ∃ m, ‖w - lp α o m‖ ≤ 87 / 100 := by
  obtain ⟨m, h⟩ := exists_hex α o w
  have := Paper3.SqrtUpper.P1.norm_le_of_mem_refHex h
  rw [norm_mul, norm_expneg, one_mul] at this
  exact ⟨m, this.trans (by linarith [spacing_bds.2])⟩

/-! ## The flip -/

/-- Separation and covering on the disk of radius `ϱ`. -/
structure Net (P : Set ℂ) (w₀ : ℂ) (ϱ κ : ℝ) : Prop where
  sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ‖p - w₀‖ ≤ ϱ → ‖q - w₀‖ ≤ ϱ → spacing - κ ≤ ‖p - q‖
  cov : ∀ w, ‖w - w₀‖ ≤ ϱ → ∃ p ∈ P, ‖w - p‖ ≤ clipRadius + κ

theorem Net.mono {P : Set ℂ} {w₀ : ℂ} {ϱ κ κ' : ℝ} (h : Net P w₀ ϱ κ) (hk : κ ≤ κ') : Net P w₀ ϱ κ' :=
  ⟨fun p hp q hq hn h1 h2 => (by linarith : spacing - κ' ≤ spacing - κ).trans (h.sep p hp q hq hn h1 h2),
    fun w hw => by obtain ⟨p, hp, h1⟩ := h.cov w hw; exact ⟨p, hp, by linarith⟩⟩

def NearP (P : Set ℂ) (η : ℝ) (l : ℂ) : Prop := ∃ p ∈ P, ‖p - l‖ ≤ η

theorem NearP.mono {P : Set ℂ} {η η' : ℝ} {l : ℂ} (h : NearP P η l) (hη : η ≤ η') : NearP P η' l := by
  obtain ⟨p, hp, h1⟩ := h; exact ⟨p, hp, h1.trans hη⟩

theorem sq_add (x y : ℂ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_add_sq_real x y

set_option maxHeartbeats 1000000 in
/-- **The flip.** `l₁l₂l₃` and `l₁l₂l₄` are the two triangles over the edge `l₁l₂`. -/
theorem flip {P : Set ℂ} {w₀ : ℂ} {ϱ κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hN : Net P w₀ ϱ κ) {l₁ l₂ l₃ : ℂ}
    (h12 : ‖l₁ - l₂‖ = spacing) (h13 : ‖l₁ - l₃‖ = spacing) (h23 : ‖l₂ - l₃‖ = spacing)
    (hϱ : ‖l₁ + l₂ - l₃ - w₀‖ ≤ ϱ - 13 / 10) (h1 : NearP P κ l₁) (h2 : NearP P κ l₂) :
    NearP P (10 * √κ) (l₁ + l₂ - l₃) := by
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  have hs := spacing_bds
  have hc := clip_bds
  have hsq := spacing_sq
  set l₄ := l₁ + l₂ - l₃ with hl4
  set a := l₁ - l₃ with ha
  set b := l₂ - l₃ with hb
  have hab : 2 * ⟪a, b⟫_ℝ = spacing ^ 2 := by
    have := norm_sub_sq_real a b
    rw [show a - b = l₁ - l₂ by rw [ha, hb]; ring, h12, h13, h23] at this; linarith
  -- the centre
  set v := l₃ + (2 / 3 : ℝ) • (a + b) with hv
  set P1 := l₁ - v with hP1
  set P2 := l₂ - v with hP2
  set U := l₄ - v with hU
  have e1 : P1 = (1 / 3 : ℝ) • a + (-(2 / 3) : ℝ) • b := by
    rw [hP1, hv, ha, hb]; simp only [Complex.real_smul]; push_cast; ring
  have e2 : P2 = (-(2 / 3) : ℝ) • a + (1 / 3 : ℝ) • b := by
    rw [hP2, hv, ha, hb]; simp only [Complex.real_smul]; push_cast; ring
  have e4 : U = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b := by
    rw [hU, hv, hl4, ha, hb]; simp only [Complex.real_smul]; push_cast; ring
  have hU12 : U = -(P1 + P2) := by rw [e1, e2, e4]; module
  have hg : ∀ x y x' y' : ℝ, ⟪x • a + y • b, x' • a + y' • b⟫_ℝ = spacing ^ 2 * (x * x' + y * y' + (x * y' + y * x') / 2) := by
    intro x y x' y'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm a b]
    rw [h13, h23]
    linear_combination ((x * y' + y * x') / 2) * hab
  have n1 : ‖P1‖ ^ 2 = clipRadius ^ 2 := by rw [← real_inner_self_eq_norm_sq, e1, hg, hsq]; ring
  have n2 : ‖P2‖ ^ 2 = clipRadius ^ 2 := by rw [← real_inner_self_eq_norm_sq, e2, hg, hsq]; ring
  have n4 : ‖U‖ ^ 2 = clipRadius ^ 2 := by rw [← real_inner_self_eq_norm_sq, e4, hg, hsq]; ring
  have i1 : ⟪U, P1⟫_ℝ = -(clipRadius ^ 2 / 2) := by rw [e1, e4, hg, hsq]; ring
  have i2 : ⟪U, P2⟫_ℝ = -(clipRadius ^ 2 / 2) := by rw [e2, e4, hg, hsq]; ring
  have nU : ‖U‖ = clipRadius := (pow_left_inj₀ (norm_nonneg _) clip_pos.le two_ne_zero).1 n4
  have nP1 : ‖P1‖ = clipRadius := (pow_left_inj₀ (norm_nonneg _) clip_pos.le two_ne_zero).1 n1
  have nP2 : ‖P2‖ = clipRadius := (pow_left_inj₀ (norm_nonneg _) clip_pos.le two_ne_zero).1 n2
  -- a point of the net near the centre, pushed towards `l₄`
  set w := v + (8 * κ : ℝ) • U with hw
  have hw4 : ‖w - l₄‖ ≤ clipRadius := by
    rw [show w - l₄ = (8 * κ - 1 : ℝ) • U by rw [hw, hU]; module, norm_smul, nU, Real.norm_eq_abs]
    have : |8 * κ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  obtain ⟨r, hr, hrw⟩ := hN.cov w (by
    calc ‖w - w₀‖ = ‖(w - l₄) + (l₄ - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ ϱ := by linarith)
  have hr4 : ‖r - l₄‖ ≤ 126 / 100 := by
    calc ‖r - l₄‖ = ‖(w - l₄) - (w - r)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hr0 : ‖r - w₀‖ ≤ ϱ := by
    calc ‖r - w₀‖ = ‖(r - l₄) + (l₄ - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ ϱ := by linarith
  have far : ∀ {l p' : ℂ}, ‖l - v‖ = clipRadius → ⟪U, l - v⟫_ℝ = -(clipRadius ^ 2 / 2) → ‖p' - l‖ ≤ κ → r ≠ p' := by
    rintro l p' h3 h4 h5 rfl
    have h6 : ‖w - l‖ ^ 2 = clipRadius ^ 2 * (1 + 8 * κ + 64 * κ ^ 2) := by
      rw [show w - l = (8 * κ : ℝ) • U + -(l - v) by rw [hw]; module, sq_add, norm_neg, h3, norm_smul, nU, inner_neg_right,
        real_inner_smul_left, h4, Real.norm_of_nonneg (by positivity)]; ring
    have h7 : ‖w - l‖ ≤ clipRadius + 2 * κ := by
      calc ‖w - l‖ = ‖(w - r) + (r - l)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    rw [h6] at h8
    have h9 : 0 < κ * (8 * clipRadius ^ 2 - 4 * clipRadius - 4 * κ) := mul_pos hκ (by nlinarith)
    nlinarith [mul_pos hκ hκ, mul_pos (mul_pos hκ hκ) (pow_pos clip_pos 2)]
  have hrp := far (l := l₁) nP1 i1 h1
  have hrq := far (l := l₂) nP2 i2 h2
  have near : ∀ {l p' : ℂ}, p' ∈ P → r ≠ p' → ‖p' - l‖ ≤ κ → ‖l - l₄‖ ≤ 1075 / 1000 → spacing - 2 * κ ≤ ‖r - l‖ := by
    intro l p' hp' hne h5 h6
    have h7 := hN.sep r hr p' hp' hne hr0 (by
      calc ‖p' - w₀‖ = ‖(p' - l) + (l - l₄) + (l₄ - w₀)‖ := by ring_nf
        _ ≤ _ := norm_add₃_le
        _ ≤ ϱ := by linarith)
    have : ‖r - p'‖ ≤ ‖r - l‖ + ‖p' - l‖ := by
      calc ‖r - p'‖ = ‖(r - l) - (p' - l)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have m1 := near hp hrp h1 (by rw [show l₁ - l₄ = -b by rw [hl4, hb]; ring, norm_neg, h23]; linarith)
  have m2 := near hq hrq h2 (by rw [show l₂ - l₄ = -a by rw [hl4, ha]; ring, norm_neg, h13]; linarith)
  -- the identity
  set x := r - v with hx
  have nx : ‖x‖ ≤ clipRadius + 6 * κ := by
    calc ‖x‖ = ‖(8 * κ : ℝ) • U - (w - r)‖ := by rw [hx, hw]; congr 1; module
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul, nU, Real.norm_of_nonneg (by positivity)]; nlinarith
  have q1 := norm_sub_sq_real x P1
  have q2 := norm_sub_sq_real x P2
  have q4 := norm_sub_sq_real x U
  rw [show x - P1 = r - l₁ by rw [hx, hP1]; ring, n1] at q1
  rw [show x - P2 = r - l₂ by rw [hx, hP2]; ring, n2] at q2
  rw [show x - U = r - l₄ by rw [hx, hU]; ring, n4, hU12, inner_neg_right, inner_add_right] at q4
  have m1' := pow_le_pow_left₀ (by linarith) m1 2
  have m2' := pow_le_pow_left₀ (by linarith) m2 2
  have nx' := pow_le_pow_left₀ (norm_nonneg _) nx 2
  refine ⟨r, hr, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  rw [mul_pow, Real.sq_sqrt hκ.le]
  nlinarith [mul_pos hκ hκ]

/-! ## Growth -/

/-- The triangle `m, m + (1,0), m + (0,1)`. -/
def TriN (P : Set ℂ) (η α : ℝ) (o : ℂ) (m : ℤ × ℤ) : Prop :=
  NearP P η (lp α o m) ∧ NearP P η (lp α o m + g1 α) ∧ NearP P η (lp α o m + g2 α)

theorem step {P : Set ℂ} {w₀ : ℂ} {ϱ κ κ' α : ℝ} (hκ : 0 < κ) (hκ' : 10 * √κ ≤ κ') (hκ1 : κ' ≤ 1 / 100)
    (hN : Net P w₀ ϱ κ) {o : ℂ} {m : ℤ × ℤ} (hϱ : ‖lp α o m - w₀‖ ≤ ϱ - 35 / 10) (h : TriN P κ α o m) :
    TriN P (10 * √κ') α o (m.1 + 1, m.2) ∧ TriN P (10 * √κ') α o (m.1 - 1, m.2) ∧
      TriN P (10 * √κ') α o (m.1, m.2 + 1) ∧ TriN P (10 * √κ') α o (m.1, m.2 - 1) := by
  have hs := spacing_bds
  obtain ⟨h0, h1, h2⟩ := h
  have hself : ∀ x : ℝ, 0 < x → x ≤ 1 / 100 → x ≤ 10 * √x := fun x hx hx1 => by
    have := Real.sq_sqrt hx.le
    have h0 := Real.sqrt_pos.2 hx
    have : √x ≤ 1 := by exact Real.sqrt_le_one.2 (by linarith)
    nlinarith
  have hκ0 : 0 < κ' := lt_of_lt_of_le (by positivity) hκ'
  have hκκ : κ ≤ κ' := by
    refine le_trans ?_ hκ'
    have h3 := Real.sqrt_pos.2 hκ
    have h4 := Real.sq_sqrt hκ.le
    by_contra hc
    push Not at hc
    have : 10 < √κ := by nlinarith
    linarith
  have hκ2 : κ ≤ 1 / 100 := hκκ.trans hκ1
  have hN' := hN.mono hκκ
  set z := lp α o m with hz
  have n1 := norm_g1 α
  have n2 := norm_g2 α
  have n12 := norm_g12 α
  have n21 : ‖g2 α - g1 α‖ = spacing := by rw [norm_sub_rev, n12]
  have hd : ∀ x : ℂ, ‖x‖ ≤ 22 / 10 → ‖z + x - w₀‖ ≤ ϱ - 13 / 10 := fun x hx => by
    calc ‖z + x - w₀‖ = ‖(z - w₀) + x‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have k1 := hself κ' hκ0 hκ1
  -- first flips
  have a11 : NearP P κ' (z + g1 α + g2 α) := by
    have := flip hκ hκ2 hN (l₁ := z + g1 α) (l₂ := z + g2 α) (l₃ := z) (by rw [← n12]; ring_nf) (by rw [← n1]; ring_nf)
      (by rw [← n2]; ring_nf) (by
        rw [show z + g1 α + (z + g2 α) - z - w₀ = z + (g1 α + g2 α) - w₀ by ring]
        exact hd _ ((norm_add_le _ _).trans (by linarith))) h1 h2
    rw [show z + g1 α + (z + g2 α) - z = z + g1 α + g2 α by ring] at this
    exact this.mono hκ'
  have am11 : NearP P κ' (z - g1 α + g2 α) := by
    have := flip hκ hκ2 hN (l₁ := z) (l₂ := z + g2 α) (l₃ := z + g1 α) (by rw [← n2, ← norm_neg]; ring_nf)
      (by rw [← n1, ← norm_neg]; ring_nf) (by rw [← n21]; ring_nf) (by
        rw [show z + (z + g2 α) - (z + g1 α) - w₀ = z + (g2 α - g1 α) - w₀ by ring]
        exact hd _ (by rw [n21]; linarith)) h0 h2
    rw [show z + (z + g2 α) - (z + g1 α) = z - g1 α + g2 α by ring] at this
    exact this.mono hκ'
  have a1m1 : NearP P κ' (z + g1 α - g2 α) := by
    have := flip hκ hκ2 hN (l₁ := z) (l₂ := z + g1 α) (l₃ := z + g2 α) (by rw [← n1, ← norm_neg]; ring_nf)
      (by rw [← n2, ← norm_neg]; ring_nf) (by rw [← n12]; ring_nf) (by
        rw [show z + (z + g1 α) - (z + g2 α) - w₀ = z + (g1 α - g2 α) - w₀ by ring]
        exact hd _ (by rw [n12]; linarith)) h0 h1
    rw [show z + (z + g1 α) - (z + g2 α) = z + g1 α - g2 α by ring] at this
    exact this.mono hκ'
  -- second flips
  have a20 : NearP P (10 * √κ') (z + g1 α + g1 α) := by
    have := flip hκ0 hκ1 hN' (l₁ := z + g1 α) (l₂ := z + g1 α + g2 α) (l₃ := z + g2 α) (by rw [← n2, ← norm_neg]; ring_nf)
      (by rw [← n12]; ring_nf) (by rw [← n1]; ring_nf) (by
        rw [show z + g1 α + (z + g1 α + g2 α) - (z + g2 α) - w₀ = z + (g1 α + g1 α) - w₀ by ring]
        exact hd _ ((norm_add_le _ _).trans (by linarith))) (h1.mono hκκ) a11
    rwa [show z + g1 α + (z + g1 α + g2 α) - (z + g2 α) = z + g1 α + g1 α by ring] at this
  have a02 : NearP P (10 * √κ') (z + g2 α + g2 α) := by
    have := flip hκ0 hκ1 hN' (l₁ := z + g2 α) (l₂ := z + g1 α + g2 α) (l₃ := z + g1 α) (by rw [← n1, ← norm_neg]; ring_nf)
      (by rw [← n21]; ring_nf) (by rw [← n2]; ring_nf) (by
        rw [show z + g2 α + (z + g1 α + g2 α) - (z + g1 α) - w₀ = z + (g2 α + g2 α) - w₀ by ring]
        exact hd _ ((norm_add_le _ _).trans (by linarith))) (h2.mono hκκ) a11
    rwa [show z + g2 α + (z + g1 α + g2 α) - (z + g1 α) = z + g2 α + g2 α by ring] at this
  have am10 : NearP P (10 * √κ') (z - g1 α) := by
    have := flip hκ0 hκ1 hN' (l₁ := z) (l₂ := z - g1 α + g2 α) (l₃ := z + g2 α) (by rw [← n12]; ring_nf)
      (by rw [← n2, ← norm_neg]; ring_nf) (by rw [← n1, ← norm_neg]; ring_nf) (by
        rw [show z + (z - g1 α + g2 α) - (z + g2 α) - w₀ = z + (-g1 α) - w₀ by ring]
        exact hd _ (by rw [norm_neg]; linarith)) (h0.mono hκκ) am11
    rwa [show z + (z - g1 α + g2 α) - (z + g2 α) = z - g1 α by ring] at this
  have a0m1 : NearP P (10 * √κ') (z - g2 α) := by
    have := flip hκ0 hκ1 hN' (l₁ := z) (l₂ := z + g1 α - g2 α) (l₃ := z + g1 α) (by rw [← n21]; ring_nf)
      (by rw [← n1, ← norm_neg]; ring_nf) (by rw [← n2, ← norm_neg]; ring_nf) (by
        rw [show z + (z + g1 α - g2 α) - (z + g1 α) - w₀ = z + (-g2 α) - w₀ by ring]
        exact hd _ (by rw [norm_neg]; linarith)) (h0.mono hκκ) a1m1
    rwa [show z + (z + g1 α - g2 α) - (z + g1 α) = z - g2 α by ring] at this
  have E1 : lp α o (m.1 + 1, m.2) = z + g1 α := by rw [hz, lp, lp]; push_cast; ring
  have E2 : lp α o (m.1 - 1, m.2) = z - g1 α := by rw [hz, lp, lp]; push_cast; ring
  have E3 : lp α o (m.1, m.2 + 1) = z + g2 α := by rw [hz, lp, lp]; push_cast; ring
  have E4 : lp α o (m.1, m.2 - 1) = z - g2 α := by rw [hz, lp, lp]; push_cast; ring
  unfold TriN
  rw [E1, E2, E3, E4]
  refine ⟨⟨(h1.mono hκκ).mono k1, a20, a11.mono k1⟩, ⟨am10, ?_, am11.mono k1⟩, ⟨(h2.mono hκκ).mono k1, ?_, a02⟩,
    ⟨a0m1, ?_, ?_⟩⟩
  · rw [sub_add_cancel]; exact (h0.mono hκκ).mono k1
  · rw [show z + g2 α + g1 α = z + g1 α + g2 α by ring]; exact a11.mono k1
  · rw [show z - g2 α + g1 α = z + g1 α - g2 α by ring]; exact a1m1.mono k1
  · rw [sub_add_cancel]; exact (h0.mono hκκ).mono k1

theorem sqrt_small {η : ℝ} (hη : 0 < η) : ∃ κ > 0, κ ≤ 1 / 100 ∧ κ ≤ η ∧ 10 * √κ ≤ η := by
  refine ⟨min (min (1 / 100) η) ((η / 10) ^ 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have : √(min (min (1 / 100) η) ((η / 10) ^ 2)) ≤ η / 10 := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  linarith

/-- The points `m` that are reached inside the disk. -/
def Reach (M : ℝ) (m : ℤ × ℤ) : Prop := ((m.1 ^ 2 : ℤ) : ℝ) ≤ M ∧ (Nq m : ℝ) ≤ M

theorem Reach.of {M : ℝ} {m m' : ℤ × ℤ} (h : Reach M m) (h1 : m'.1 ^ 2 ≤ m.1 ^ 2)
    (h2 : Nq m' ≤ Nq m ∨ Nq m' ≤ m.1 ^ 2) : Reach M m' := by
  refine ⟨le_trans (by exact_mod_cast h1) h.1, ?_⟩
  rcases h2 with h2 | h2
  · exact le_trans (by exact_mod_cast h2) h.2
  · exact le_trans (by exact_mod_cast h2) h.1

theorem grow (n : ℕ) : ∀ η > 0, ∃ κ > 0, ∀ (P : Set ℂ) (w₀ : ℂ) (ϱ α : ℝ) (o : ℂ) (M : ℝ), Net P w₀ ϱ κ →
    (∀ m, (Nq m : ℝ) ≤ M → ‖lp α o m - w₀‖ ≤ ϱ - 35 / 10) → TriN P κ α o (0, 0) →
    ∀ m : ℤ × ℤ, m.1.natAbs + m.2.natAbs ≤ n → Reach M m → TriN P η α o m := by
  induction n with
  | zero =>
    intro η hη
    refine ⟨η, hη, fun P w₀ ϱ α o M _ _ h m hm _ => ?_⟩
    have : m = (0, 0) := by ext <;> simp <;> omega
    rw [this]; exact h
  | succ n ih =>
    intro η hη
    obtain ⟨κ', hκ', a1, a2, a3⟩ := sqrt_small hη
    obtain ⟨κ, hκ, b1, b2, b3⟩ := sqrt_small hκ'
    obtain ⟨κ₀, hκ₀, hi⟩ := ih κ hκ
    refine ⟨min κ₀ κ, by positivity, fun P w₀ ϱ α o M hN hM h0 m hm hr => ?_⟩
    have hmin := min_le_left κ₀ κ
    have hmin' := min_le_right κ₀ κ
    have h0' : ∀ {x y : ℝ} {m}, x ≤ y → TriN P x α o m → TriN P y α o m := fun hxy h =>
      ⟨h.1.mono hxy, h.2.1.mono hxy, h.2.2.mono hxy⟩
    have ih' := hi P w₀ ϱ α o M (hN.mono hmin) hM (h0' hmin h0)
    have st : ∀ m', m'.1.natAbs + m'.2.natAbs ≤ n → Reach M m' →
        TriN P η α o (m'.1 + 1, m'.2) ∧ TriN P η α o (m'.1 - 1, m'.2) ∧ TriN P η α o (m'.1, m'.2 + 1) ∧
          TriN P η α o (m'.1, m'.2 - 1) := fun m' h1 h2 => by
      obtain ⟨c1, c2, c3, c4⟩ := step hκ b3 a1 (hN.mono hmin') (hM m' h2.2) (ih' m' h1 h2)
      exact ⟨h0' a3 c1, h0' a3 c2, h0' a3 c3, h0' a3 c4⟩
    obtain ⟨a, b⟩ := m
    by_cases hle : a.natAbs + b.natAbs ≤ n
    · exact h0' (b2.trans a2) (ih' _ hle hr)
    dsimp only at hm hle
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have := (st (a, b + 1) (by dsimp only; omega) (hr.of le_rfl (by
        unfold Nq; dsimp only
        by_cases hc : 0 ≤ -a - 2 * b - 1
        · left; nlinarith
        · right; nlinarith))).2.2.2
      simpa using this
    · subst hb
      rcases lt_trichotomy a 0 with ha | ha | ha
      · have := (st (a + 1, 0) (by dsimp only; omega) (hr.of (by dsimp only; nlinarith) (by
          left; unfold Nq; dsimp only; nlinarith))).2.1
        simpa using this
      · subst ha; simp at hle
      · have := (st (a - 1, 0) (by dsimp only; omega) (hr.of (by dsimp only; nlinarith) (by
          left; unfold Nq; dsimp only; nlinarith))).1
        simpa using this
    · have := (st (a, b - 1) (by dsimp only; omega) (hr.of le_rfl (by
        unfold Nq; dsimp only
        by_cases hc : 0 ≤ a + 2 * b - 1
        · left; nlinarith
        · right; nlinarith))).2.2.1
      simpa using this

/-- `P` is `η`-close to the lattice `(α, o)` on the disk of radius `R` (and a little further). -/
structure NearLat (P : Set ℂ) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (η : ℝ) : Prop where
  pts : ∀ m, ‖lp α o m - w₀‖ ≤ R + 49 / 10 → ∃ p ∈ P, ‖p - lp α o m‖ ≤ η
  lat : ∀ p ∈ P, ‖p - w₀‖ ≤ R + 4 → ∃ m, ‖p - lp α o m‖ ≤ η

theorem growth {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) : ∃ κ > 0, ∀ (P : Set ℂ) (w₀ p₀ q₀ : ℂ), Net P w₀ (3 * R + 9) κ →
    p₀ ∈ P → q₀ ∈ P → ‖p₀ - w₀‖ ≤ 64 / 100 → |‖q₀ - p₀‖ - spacing| ≤ κ → ∃ (α : ℝ) (o : ℂ), NearLat P w₀ R α o η := by
  have hs := spacing_bds
  set M : ℝ := 4 / 3 * ((R + 554 / 100) / spacing) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * √M)
  set η' := min η (1 / 100) with hη'
  have hη0 : 0 < η' := by positivity
  obtain ⟨κ, hκ, h⟩ := grow n η' hη0
  obtain ⟨κ₁, hκ₁, a1, a2, a3⟩ := sqrt_small hκ
  refine ⟨min κ₁ (1 / 100), by positivity, fun P w₀ p₀ q₀ hN hp hq h0 hpq => ?_⟩
  have hk1 := min_le_left κ₁ (1 / 100)
  have hk2 := min_le_right κ₁ (1 / 100)
  -- the frame
  set α := Complex.arg (q₀ - p₀) with hα
  have hq0 : q₀ - p₀ = ‖q₀ - p₀‖ * Complex.exp (α * Complex.I) := (Complex.norm_mul_exp_arg_mul_I _).symm
  have hN1 := hN.mono hk1
  have hN2 := hN1.mono a2
  have t0 : NearP P κ₁ p₀ := ⟨p₀, hp, by rw [sub_self, norm_zero]; exact hκ₁.le⟩
  have t1 : NearP P κ₁ (p₀ + g1 α) := by
    refine ⟨q₀, hq, ?_⟩
    have e : q₀ - (p₀ + g1 α) = ((‖q₀ - p₀‖ - spacing : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
      rw [← sub_sub, g1]; push_cast
      linear_combination hq0
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hpq.trans hk1
  have t2 : NearP P κ (p₀ + g2 α) := by
    have n1 := norm_g1 α
    have n2 := norm_g2 α
    have n12 := norm_g12 α
    have n21 : ‖g2 α - g1 α‖ = spacing := by rw [norm_sub_rev, n12]
    have := flip hκ₁ a1 hN1 (l₁ := p₀) (l₂ := p₀ + g1 α) (l₃ := p₀ + g1 α - g2 α) (by rw [← n1, ← norm_neg]; ring_nf)
      (by rw [← n21]; ring_nf) (by rw [← n2]; ring_nf) (by
        rw [show p₀ + (p₀ + g1 α) - (p₀ + g1 α - g2 α) - w₀ = (p₀ - w₀) + g2 α by ring]
        refine (norm_add_le _ _).trans ?_
        rw [n2]; linarith) t0 t1
    rw [show p₀ + (p₀ + g1 α) - (p₀ + g1 α - g2 α) = p₀ + g2 α by ring] at this
    exact this.mono a3
  have hl0 : lp α p₀ (0, 0) = p₀ := by simp [lp]
  have hT : TriN P κ α p₀ (0, 0) := by
    unfold TriN; rw [hl0]; exact ⟨t0.mono a2, t1.mono a2, t2⟩
  have hdist : ∀ m, ‖lp α p₀ m - p₀‖ ^ 2 = spacing ^ 2 * (Nq m : ℝ) := fun m => by
    have := norm_lp_sub α p₀ m (0, 0)
    rwa [hl0, show m - (0, 0) = m from sub_zero m] at this
  have hreg : ∀ m, (Nq m : ℝ) ≤ M → ‖lp α p₀ m - w₀‖ ≤ 3 * R + 9 - 35 / 10 := fun m hm => by
    have h1 : ‖lp α p₀ m - p₀‖ ≤ 1155 / 1000 * (R + 554 / 100) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hdist]
      calc spacing ^ 2 * (Nq m : ℝ) ≤ spacing ^ 2 * M := by gcongr
        _ = 4 / 3 * (R + 554 / 100) ^ 2 := by rw [hM]; have := spacing_pos.ne'; field_simp
        _ ≤ _ := by rw [mul_pow]; nlinarith [sq_nonneg (R + 554 / 100)]
    calc ‖lp α p₀ m - w₀‖ = ‖(lp α p₀ m - p₀) + (p₀ - w₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hall := h P w₀ (3 * R + 9) α p₀ M hN2 hreg hT
  have hpts : ∀ m, ‖lp α p₀ m - w₀‖ ≤ R + 49 / 10 → ∃ p ∈ P, ‖p - lp α p₀ m‖ ≤ η' := by
    intro m hm
    have h1 : ‖lp α p₀ m - p₀‖ ≤ R + 554 / 100 := by
      calc ‖lp α p₀ m - p₀‖ = ‖(lp α p₀ m - w₀) - (p₀ - w₀)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h2 : (Nq m : ℝ) ≤ ((R + 554 / 100) / spacing) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [hdist] at this
      rw [div_pow, le_div_iff₀ (by have := spacing_pos; positivity)]; linarith
    have hb1 : ((m.1 ^ 2 : ℤ) : ℝ) ≤ 4 / 3 * (Nq m : ℝ) := by
      unfold Nq; push_cast; nlinarith [sq_nonneg ((m.1 : ℝ) + 2 * m.2)]
    have hb2 : ((m.2 ^ 2 : ℤ) : ℝ) ≤ 4 / 3 * (Nq m : ℝ) := by
      unfold Nq; push_cast; nlinarith [sq_nonneg ((m.2 : ℝ) + 2 * m.1)]
    have hr : Reach M m := ⟨by rw [hM]; linarith, by
      rw [hM]; nlinarith [sq_nonneg ((R + 554 / 100) / spacing)]⟩
    have hN' : m.1.natAbs + m.2.natAbs ≤ n := by
      have key : ∀ x : ℤ, ((x ^ 2 : ℤ) : ℝ) ≤ M → (x.natAbs : ℝ) ≤ √M := fun x hx => by
        apply Real.le_sqrt_of_sq_le
        rw [Nat.cast_natAbs]; push_cast; rw [sq_abs]; exact_mod_cast hx
      have k1 := key m.1 hr.1
      have k2 := key m.2 (by rw [hM]; linarith)
      have := Real.sqrt_nonneg M
      have : ((m.1.natAbs + m.2.natAbs : ℕ) : ℝ) ≤ n := by push_cast at k1 k2 ⊢; linarith
      exact_mod_cast this
    exact (hall m hN' hr).1
  refine ⟨α, p₀, fun m hm => ?_, fun p hpP hpw => ?_⟩
  · obtain ⟨p, hp, h1⟩ := hpts m hm; exact ⟨p, hp, h1.trans (min_le_left _ _)⟩
  · obtain ⟨m, hm⟩ := exists_lp_near α p₀ p
    have h1 : ‖lp α p₀ m - w₀‖ ≤ R + 49 / 10 := by
      calc ‖lp α p₀ m - w₀‖ = ‖(p - w₀) - (p - lp α p₀ m)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    obtain ⟨p', hp', h2⟩ := hpts m h1
    have h2' := h2.trans (min_le_right η (1 / 100))
    refine ⟨m, ?_⟩
    by_cases he : p = p'
    · rw [he]; exact h2.trans (min_le_left _ _)
    · exfalso
      have h3 := hN.sep p hpP p' hp' he (by linarith) (by
        calc ‖p' - w₀‖ = ‖(p' - lp α p₀ m) + (lp α p₀ m - w₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by linarith)
      have : ‖p - p'‖ ≤ 87 / 100 + 1 / 100 := by
        calc ‖p - p'‖ = ‖(p - lp α p₀ m) - (p' - lp α p₀ m)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := by linarith
      linarith

end Paper3.SqrtLimit.X.ExcAux
