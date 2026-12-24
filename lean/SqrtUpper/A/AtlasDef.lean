import SqrtUpper.A.Interface
import SqrtUpper.A.Lens
import SqrtUpper.P1.Chart
import SqrtUpper.P1.Null

/-!
# Node A: the atlas (definitions) and the four remaining sub-props

**Constants** (`Consts`): the twist `C'`, the constant `K` of `WallHyps`, `C₃, C₄, θs` of `NodeW`, the
strain target `s₀ ≤ 1`. **`Setup c`**: `N` and `J` with `ε⁴ ≤ ρ < 16ε⁴`, `ε = 2^{−J}`, `ρ = rhoOf (4π/N)`,
and a `Wall` for every low edge (`θ_e = (C'/2)4^{−level} ≤ θs`); it is the output of `NodeW`.
A `Wall` has cores `0 = y 0 < … < y n ≤ len` and lenses `lens i` between `y i` and `y (i+1)`
(`i : Fin n`), glued to `Tm` on the left and to `Tp − lam i` on the right.

**Charts** (`Setup.ι = Sq J ⊕ LensIx`):
* grain `q`: `(frameOf C' J q).Ψ` on `grainW q` = the points of the box `|re|, |im| ≤ 2ε` whose image
  lies in the open square cone `sqo q` and in no lens middle `mid x`;
* lens `x = (e, i)`: `Lens.chart e.frame _ (conj ωe)` on `Lens.W (conj ωe)`.

**Defect set** `Z`: the full great circles of the face boundaries and of the crude grid lines, the
cores, and the end segments `y n ≤ t ≤ len` of the low walls. (Every vertex lies on it.)

**Sub-props**: `CompatProp`, `DefectProp`, `StrainProp`, `CoverProp`. `A/AssemblyA.lean` proves
`NodeA` from them and `WallHyps`. They use only this file, not each other.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A3

open SphericalLogEnergy A

/-! ## Constants and walls -/

/-- The constants; none depends on `N`. -/
structure Consts where
  C' : ℝ
  K : ℝ
  C₃ : ℝ
  C₄ : ℝ
  s₀ : ℝ
  θs : ℝ
  hK : 1 ≤ K
  hC' : 16 ≤ C'
  hC'K : 40 * K ≤ C'
  hC₃ : 1 ≤ C₃
  hC₄ : 1 ≤ C₄
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  θs_pos : 0 < θs
  θs_le : θs ≤ 1 / 100

/-- `ε = 2^{−J}`: half the side of a square in the face coordinates. -/
def eps (J : ℕ) : ℝ := (1 / 2) ^ J

/-- `θ_e = (C'/2) 4^{−level}`. -/
def th (c : Consts) {J : ℕ} (e : Edge J) : ℝ := c.C' / 2 * (1 / 4) ^ e.level

/-- Low-angle edges. -/
def Low (c : Consts) {J : ℕ} (e : Edge J) : Prop := th c e ≤ c.θs

/-- The output of `NodeW` for the edge `e` (indices shifted: lens `i` lies between the cores
`y i` and `y (i+1)`). -/
structure Wall (c : Consts) (A : ℝ) {J : ℕ} (e : Edge J) where
  n : ℕ
  y : ℕ → ℝ
  lam : Fin n → ℂ
  lens : Fin n → Lens (rhoOf A) (rhoOf A / th c e) c.C₃ c.C₄ (c.K * eps J ^ 2) c.K c.s₀
  y_zero : y 0 = 0
  y_n : y n ≤ e.len
  y_end : e.len - 16 * (rhoOf A / th c e) ≤ y n
  y₀_eq : ∀ i, (lens i).y₀ = y i
  y₁_eq : ∀ i, (lens i).y₁ = y (i + 1)
  gap_ge : ∀ i < n, 0.35 * (rhoOf A / th c e) ≤ y (i + 1) - y i
  gap_le : ∀ i < n, y (i + 1) - y i ≤ 16 * (rhoOf A / th c e)
  lam_lat : ∀ i, IsLat A (ωe c.C' e * lam i)
  glue_left : ∀ i, ∀ z ∈ (lens i).V, z.re ≤ -((lens i).w z) / 8 → (lens i).T z = Tm c.C' e z
  glue_right : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z / 8 ≤ z.re →
    (lens i).T z = Tp c.C' e z - lam i
  w_le : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z ≤ 2 * gapDist (y i) (y (i + 1)) z.im

/-- All the data for one `N`. -/
structure Setup (c : Consts) where
  J : ℕ
  N : ℕ
  hN : 0 < N
  hJ : 4 ≤ J
  lo : eps J ^ 4 ≤ rhoOf (cellArea N)
  hi : rhoOf (cellArea N) < 16 * eps J ^ 4
  wall : ∀ e : Edge J, Low c e → Wall c (cellArea N) e

/-! ## Elementary bounds -/

theorem eps_pos (J : ℕ) : 0 < eps J := by unfold eps; positivity

theorem eps_mul (J : ℕ) : eps J * 2 ^ J = 1 := by
  unfold eps; rw [← mul_pow]; norm_num

theorem eps_eq (J : ℕ) : eps J = 1 / 2 ^ J := by
  rw [eq_div_iff (by positivity)]; exact eps_mul J

theorem eps_sq (J : ℕ) : eps J ^ 2 = (1 / 4) ^ J := by
  unfold eps; rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem eps_anti {J J' : ℕ} (h : J ≤ J') : eps J' ≤ eps J :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem eps_le {J : ℕ} (hJ : 4 ≤ J) : eps J ≤ 1 / 16 := by
  refine (eps_anti hJ).trans ?_; norm_num [eps]

theorem level_le {J : ℕ} (e : Edge J) : e.level ≤ J := Nat.sub_le _ _

theorem one_le_level {J : ℕ} (e : Edge J) : 1 ≤ e.level := by
  have h1 : 2 ^ padicValNat 2 (e.m : ℕ) ≤ (e.m : ℕ) := Nat.le_of_dvd e.pos pow_padicValNat_dvd
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 e.m.isLt)
  unfold Edge.level; omega

theorem th_pos (c : Consts) {J : ℕ} (e : Edge J) : 0 < th c e := by
  have := c.hC'; unfold th; positivity

/-- `θ_e ≥ (C'/2) ε²`. -/
theorem th_ge (c : Consts) {J : ℕ} (e : Edge J) : c.C' / 2 * eps J ^ 2 ≤ th c e := by
  rw [eps_sq]
  have h : ((1 : ℝ) / 4) ^ J ≤ (1 / 4) ^ e.level :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (level_le e)
  have := c.hC'
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem cellArea_pos {N : ℕ} (hN : 0 < N) : 0 < cellArea N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cellArea]; positivity

/-- `D_e = ρ/θ_e ≤ 2ε²`. -/
theorem D_le (c : Consts) {J : ℕ} (e : Edge J) {ρ : ℝ} (h : ρ ≤ 16 * eps J ^ 4) :
    ρ / th c e ≤ 2 * eps J ^ 2 := by
  rw [div_le_iff₀ (th_pos c e)]
  have h1 := th_ge c e
  have h2 := eps_pos J
  have := c.hC'
  have h3 : 8 * eps J ^ 2 ≤ th c e := by nlinarith [sq_nonneg (eps J)]
  nlinarith [sq_nonneg (eps J)]

/-- The number of edges of level `j` is at most `12 · 2^{j+J}`. -/
theorem card_level (J j : ℕ) :
    ((Finset.univ.filter (fun e : Edge J => e.level = j)).card : ℝ) ≤ 12 * 2 ^ j * 2 ^ J := by
  classical
  have key : (Finset.univ.filter (fun e : Edge J => e.level = j)).card ≤
      ((Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
        (Finset.univ : Finset (Fin (2 ^ J))) ×ˢ Finset.range (2 ^ j)).card := by
    have hdvd : ∀ e : Edge J, e.level = j → 2 ^ (J - j) ∣ (e.m : ℕ) ∧ J = j + (J - j) := by
      intro e he
      have h0 := one_le_level e
      have h1 : padicValNat 2 (e.m : ℕ) = J - j := by unfold Edge.level at he h0; omega
      have h2 := level_le e
      exact ⟨h1 ▸ pow_padicValNat_dvd, by omega⟩
    refine Finset.card_le_card_of_injOn
      (fun e => (e.f, e.vert, e.k, (e.m : ℕ) / 2 ^ (J - j))) ?_ ?_
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      obtain ⟨-, hJ⟩ := hdvd e he'
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← hJ]
      exact e.m.isLt
    · intro e he e' he' h
      have h1 := hdvd e (Finset.mem_filter.mp he).2
      have h2 := hdvd e' (Finset.mem_filter.mp he').2
      simp only [Prod.mk.injEq] at h
      obtain ⟨hf, hv, hk, hm⟩ := h
      have hmm : (e.m : ℕ) = e'.m := by
        rw [← Nat.div_mul_cancel h1.1, ← Nat.div_mul_cancel h2.1]; exact congrArg (· * _) hm
      cases e; cases e'
      simp only at hf hv hk hmm
      subst hf hv hk
      congr
      exact Fin.ext hmm
  have : ((Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
        (Finset.univ : Finset (Fin (2 ^ J))) ×ˢ Finset.range (2 ^ j)).card =
      12 * 2 ^ j * 2 ^ J := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      Finset.card_range]
    ring
  rw [this] at key
  exact_mod_cast key

/-- `cos len = ⟨v₂, v₁⟩ ≥ 1 − 2ε²`. -/
theorem inner_v2_v1 {J : ℕ} (e : Edge J) : 1 - 2 * eps J ^ 2 ≤ ⟪e.v2, e.v1⟫_ℝ := by
  have hd : e.s1 = e.s0 + 2 * eps J := by rw [Edge.s1, eps_eq]; ring
  set a := 1 + e.c ^ 2 + e.s1 ^ 2
  set b := 1 + e.c ^ 2 + e.s0 ^ 2
  have ha : 1 ≤ a := by simp only [a]; nlinarith [sq_nonneg e.c, sq_nonneg e.s1]
  have hb : 1 ≤ b := by simp only [b]; nlinarith [sq_nonneg e.c, sq_nonneg e.s0]
  have hin : ⟪e.v2, e.v1⟫_ℝ = (√a)⁻¹ * (√b)⁻¹ * (1 + e.c ^ 2 + e.s1 * e.s0) := by
    unfold Edge.v2 Edge.v1 gnom
    rw [inner_gnomF, normSq_eq, normSq_eq]
    cases hv : e.vert
    · simp only [Edge.pt, hv, Bool.false_eq_true, if_false, a, b]
      rw [show 1 + (e.s1 ^ 2 + e.c ^ 2) = 1 + e.c ^ 2 + e.s1 ^ 2 by ring,
        show 1 + (e.s0 ^ 2 + e.c ^ 2) = 1 + e.c ^ 2 + e.s0 ^ 2 by ring]
      ring
    · simp only [Edge.pt, hv, if_true, a, b]
      rw [← add_assoc, ← add_assoc]; ring
  have h1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha
  have h2 : 1 ≤ √b := Real.one_le_sqrt.mpr hb
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ a)
  have h4 := Real.sq_sqrt (by linarith : 0 ≤ b)
  rw [hin, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have h5 : a + b = 2 * (1 + e.c ^ 2 + e.s1 * e.s0) + (2 * eps J) ^ 2 := by
    simp only [a, b, hd]; ring
  have h6 : 1 ≤ √a * √b := by nlinarith
  nlinarith [sq_nonneg (√a - √b), sq_nonneg (eps J)]

theorem len_nonneg {J : ℕ} (e : Edge J) : 0 ≤ e.len := Real.arccos_nonneg _

/-- `len ≤ 4ε` (the true bound is `2ε`). -/
theorem len_le {J : ℕ} (hJ : 4 ≤ J) (e : Edge J) : e.len ≤ 4 * eps J := by
  have h0 := eps_pos J
  have h1 := eps_le hJ
  have hπ := pi_gt_three
  have hcos : cos (4 * eps J) ≤ ⟪e.v2, e.v1⟫_ℝ := by
    refine le_trans ?_ (inner_v2_v1 e)
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := 4 * eps J) (by
      rw [abs_of_nonneg (by positivity)]; linarith)
    have h3 : (2 : ℝ) ≤ 2 / π ^ 2 * 16 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [pi_lt_four, pi_pos]
    nlinarith [sq_nonneg (eps J)]
  calc e.len ≤ arccos (cos (4 * eps J)) := Real.arccos_le_arccos hcos
    _ = 4 * eps J := Real.arccos_cos (by positivity) (by linarith)

/-! ## Finitely many lattice points in a bounded set -/

theorem finite_lat {A : ℝ} (hA : 0 < A) {W : Set ℂ} (hW : Bornology.IsBounded W) :
    {p : ℂ | IsLat A p ∧ hexAt A p ⊆ W}.Finite := by
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  have hρ := P1.rhoOf_pos hA
  set M : ℤ := ⌈2 * R / rhoOf A⌉
  refine ((Set.finite_Icc (-M) M).image2 (fun k l => P1.latPt A k l)
    (Set.finite_Icc (-M) M)).subset ?_
  rintro p ⟨⟨k, l, rfl⟩, hp⟩
  have h1 := hR _ (hp (P1.self_mem_hexAt A _))
  have h2 := P1.normSq_latPt A k l
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
  have h3 : ‖P1.latPt A k l‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hM := Int.le_ceil (2 * R / rhoOf A)
  have hX : (2 * R / rhoOf A) * rhoOf A = 2 * R := div_mul_cancel₀ _ hρ.ne'
  have key : ∀ t : ℤ, rhoOf A ^ 2 * (t : ℝ) ^ 2 ≤ 4 * R ^ 2 → t ∈ Icc (-M) M := by
    intro t ht
    have h4 : |rhoOf A * (t : ℝ)| ≤ 2 * R := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    rw [abs_mul, abs_of_pos hρ] at h4
    have h5 : |(t : ℝ)| ≤ 2 * R / rhoOf A := by rw [le_div_iff₀ hρ]; linarith
    have h6 := abs_le.mp (h5.trans hM)
    exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
  have hsq : 0 ≤ rhoOf A ^ 2 := sq_nonneg _
  refine ⟨k, key k ?_, l, key l ?_, rfl⟩
  · nlinarith [mul_nonneg hsq (sq_nonneg ((k : ℝ) + 2 * l)), mul_nonneg hsq (sq_nonneg (k : ℝ))]
  · nlinarith [mul_nonneg hsq (sq_nonneg (2 * (k : ℝ) + l)), mul_nonneg hsq (sq_nonneg (l : ℝ))]

/-! ## The squares on the sphere -/

/-- The open cone over the square `q`:
`⟨P,u⟩ > 0`, `|⟨P,v⟩ − c₁⟨P,u⟩| < ε⟨P,u⟩`, `|⟨P,w⟩ − c₂⟨P,u⟩| < ε⟨P,u⟩` in the frame of the face. -/
def sqo {J : ℕ} (q : Sq J) : Set Space :=
  {P | 0 < ⟪P, (face q.1).u⟫_ℝ ∧
    |⟪P, (face q.1).v⟫_ℝ - (centre q).re * ⟪P, (face q.1).u⟫_ℝ| < eps J * ⟪P, (face q.1).u⟫_ℝ ∧
    |⟪P, (face q.1).w⟫_ℝ - (centre q).im * ⟪P, (face q.1).u⟫_ℝ| < eps J * ⟪P, (face q.1).u⟫_ℝ}

namespace Setup

variable {c : Consts} (S : Setup c)

/-- The cell area. -/
abbrev A : ℝ := cellArea S.N

/-- The lattice spacing. -/
abbrev ρ : ℝ := rhoOf (cellArea S.N)

theorem A_pos : 0 < S.A := cellArea_pos S.hN

theorem ρ_pos : 0 < S.ρ := P1.rhoOf_pos S.A_pos

/-- The low-angle edges. -/
abbrev LowE := {e : Edge S.J // Low c e}

instance : Fintype S.LowE := by classical exact Subtype.fintype _

/-- The wall of a low edge. -/
abbrev W (e : S.LowE) : Wall c S.A e.1 := S.wall e.1 e.2

/-- The dislocation distance `D_e = ρ/θ_e` of a low edge. -/
abbrev D (e : S.LowE) : ℝ := S.ρ / th c e.1

theorem D_pos (e : S.LowE) : 0 < S.D e := div_pos S.ρ_pos (th_pos c e.1)

theorem D_le_eps (e : S.LowE) : S.D e ≤ 2 * eps S.J ^ 2 := D_le c e.1 S.hi.le

theorem params (e : S.LowE) :
    LensParams S.ρ (S.D e) c.C₃ c.C₄ (c.K * eps S.J ^ 2) c.K c.s₀ where
  ρ_pos := S.ρ_pos
  D_le := by
    have h1 := S.D_le_eps e
    have h2 := eps_le S.hJ
    have h3 := eps_pos S.J
    have h4 : S.D e ≤ 1 / 100 := by nlinarith
    exact h4
  C₃_ge := c.hC₃
  C₄_ge := c.hC₄
  δ_nonneg := by have := c.hK; positivity
  δ'_nonneg := by linarith [c.hK]
  s₀_pos := c.s₀_pos
  s₀_le := c.s₀_le

/-- The index type of the lenses. -/
abbrev LensIx := Σ e : S.LowE, Fin (S.W e).n

/-- The lens `x`. -/
abbrev L (x : S.LensIx) :
    Lens S.ρ (S.D x.1) c.C₃ c.C₄ (c.K * eps S.J ^ 2) c.K c.s₀ := (S.W x.1).lens x.2

/-- The middle `{z ∈ V_o : |re z| ≤ w/8}` of the lens `x`, on the sphere. -/
def mid (x : S.LensIx) : Set Space :=
  Ψe x.1.1 '' {z | z ∈ (S.L x).Vo ∧ |z.re| ≤ (S.L x).w z / 8}

/-! ## The charts -/

/-- The domain of the grain chart of `q`. -/
def grainW (q : Sq S.J) : Set ℂ :=
  {z | |z.re| ≤ 2 * eps S.J ∧ |z.im| ≤ 2 * eps S.J ∧ (frameOf c.C' S.J q).Ψ z ∈ sqo q ∧
    ∀ x, (frameOf c.C' S.J q).Ψ z ∉ S.mid x}

/-- The grain chart of `q`: Archimedes' chart of the frame of `q`, `s = 8ε²`, `o = 8ρε`. -/
def grainChart (q : Sq S.J) : ChartData S.A where
  Ψ := (frameOf c.C' S.J q).Ψ
  U := P1.chartU
  W := S.grainW q
  s := fun _ => 8 * eps S.J ^ 2
  o := fun _ => 8 * S.ρ * eps S.J
  isOpen_U := P1.isOpen_chartU
  contDiffOn := fun z hz =>
    ((frameOf c.C' S.J q).contDiffAt_Ψ (by linarith [hz.2])).contDiffWithinAt
  injOn := fun z hz z' hz' h => (frameOf c.C' S.J q).injective_Ψ (by linarith [hz.2])
    (by
      have := abs_sub (z.re) (z'.re)
      have := pi_gt_three
      linarith [hz.1, hz'.1]) h
  norm_eq_one := fun z hz => (frameOf c.C' S.J q).norm_Ψ (by linarith [hz.2])
  area_preserving := fun z hz => (frameOf c.C' S.J q).triple_Ψ (by linarith [hz.2])
  norm_fderiv_le := by
    intro z hz
    have hz1 : |z.im| < 1 := by linarith [hz.2]
    have hy : z.im ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im, hz.2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [(frameOf c.C' S.J q).fderiv_Ψ hz1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [(frameOf c.C' S.J q).norm_dΨ_sq hz1, mul_pow, normSq_eq v]
    have h1 : v.im ^ 2 / (1 - z.im ^ 2) ≤ 4 / 3 * v.im ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg v.im]
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, mul_nonneg (sq_nonneg z.im) (sq_nonneg v.re)]
  ball_subset := by
    intro z hz z' hz'
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hρ : S.ρ ≤ 1 / 1000 := by
      have := S.hi
      have h4 : eps S.J ^ 4 ≤ (1 / 16) ^ 4 := pow_le_pow_left₀ h0.le h1 4
      have : S.ρ < 16 * eps S.J ^ 4 := S.hi
      linarith
    rw [mem_ball, dist_eq_norm] at hz'
    have hz2 : ‖z' - z‖ < 2 * S.ρ := hz'
    have hre := (Complex.abs_re_le_norm (z' - z)).trans hz2.le
    have him := (Complex.abs_im_le_norm (z' - z)).trans hz2.le
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    have a1 := abs_sub_abs_le_abs_sub z'.re z.re
    have a2 := abs_sub_abs_le_abs_sub z'.im z.im
    have b1 := hz.1
    have b2 := hz.2.1
    exact ⟨by linarith, by linarith⟩
  s_nonneg := fun _ => by positivity
  o_nonneg := fun _ => by have := S.ρ_pos; have := eps_pos S.J; positivity
  strain := by
    intro p _ hW z hz v
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hy := (hW hz).2.1
    have hy2 : z.im ^ 2 ≤ (2 * eps S.J) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [(frameOf c.C' S.J q).fderiv_Ψ (by linarith)]
    refine ((frameOf c.C' S.J q).strain_Ψ (by nlinarith) v).trans ?_
    nlinarith [sq_nonneg ‖v‖]
  strain_lip := by
    intro p _ hW z hz z' hz' v
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hy := (hW hz).2.1
    have hy' := (hW hz').2.1
    have hρ := S.ρ_pos
    rw [(frameOf c.C' S.J q).fderiv_Ψ (by linarith), (frameOf c.C' S.J q).fderiv_Ψ (by linarith)]
    have h2 : z.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have h2' : z'.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z'.im]
    refine ((frameOf c.C' S.J q).strain_lip_Ψ h2 h2' v).trans ?_
    have e1 : |z.im - z'.im| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have e2 : |z.im + z'.im| ≤ 4 * eps S.J := (abs_add_le _ _).trans (by linarith)
    rw [show 8 * S.ρ * eps S.J / rhoOf S.A = 8 * eps S.J by
      show 8 * S.ρ * eps S.J / S.ρ = _; field_simp]
    calc 2 * |z.im - z'.im| * |z.im + z'.im| * ‖v‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (4 * eps S.J) * ‖v‖ ^ 2 := by gcongr
      _ = 8 * eps S.J * ‖z - z'‖ * ‖v‖ ^ 2 := by ring

/-- The rotation `a = conj ωe` of the lens charts of `e`. -/
def rot (e : S.LowE) : ℂ := conj (ωe c.C' e.1)

theorem norm_rot (e : S.LowE) : ‖S.rot e‖ = 1 := by
  rw [rot, Complex.norm_conj, norm_ωe]

theorem rot_ne (e : S.LowE) : S.rot e ≠ 0 := by
  intro h; have := S.norm_rot e; rw [h, norm_zero] at this; norm_num at this

/-- The chart of the lens `x`: `ζ ↦ Ψe (T⁻¹ (conj ωe · ζ))`. -/
def lensChart (x : S.LensIx) : ChartData S.A where
  Ψ := (S.L x).chart x.1.1.frame (S.params x.1) (S.rot x.1)
  U := (S.L x).U (S.rot x.1)
  W := (S.L x).W (S.rot x.1)
  s := (S.L x).sL (S.params x.1) (S.rot x.1)
  o := (S.L x).oL (S.params x.1) (S.rot x.1)
  isOpen_U := (S.L x).isOpen_U (S.params x.1) _
  contDiffOn := (S.L x).contDiffOn_chart _ (S.params x.1) _
  injOn := (S.L x).injOn_chart _ (S.params x.1) (S.rot_ne x.1)
  norm_eq_one := fun _ hz => (S.L x).norm_chart _ (S.params x.1) hz
  area_preserving := fun _ hz => (S.L x).area_chart _ (S.params x.1) (S.norm_rot x.1) hz
  norm_fderiv_le := fun _ hz => (S.L x).norm_fderiv_chart _ (S.params x.1) (S.norm_rot x.1) hz
  ball_subset := fun _ hz => (S.L x).ball_subset_U (S.params x.1) (S.norm_rot x.1) hz
  s_nonneg := (S.L x).sL_nonneg (S.params x.1) _
  o_nonneg := (S.L x).oL_nonneg (S.params x.1) _
  strain := fun _ _ hW _ hz v =>
    (S.L x).strain_chart _ (S.params x.1) S.A_pos rfl (S.norm_rot x.1) hW hz v
  strain_lip := fun _ _ hW _ hz _ hz' v =>
    (S.L x).strain_lip_chart _ (S.params x.1) S.A_pos rfl (S.norm_rot x.1) hW hz hz' v

/-- The index type of the charts. -/
abbrev ι := Sq S.J ⊕ S.LensIx

/-- The charts. -/
def chart : S.ι → ChartData S.A := Sum.elim S.grainChart S.lensChart

@[simp] theorem chart_inl (q : Sq S.J) : S.chart (Sum.inl q) = S.grainChart q := rfl

@[simp] theorem chart_inr (x : S.LensIx) : S.chart (Sum.inr x) = S.lensChart x := rfl

theorem bounded_W (κ : S.ι) : Bornology.IsBounded (S.chart κ).W := by
  rcases κ with q | x
  · refine (isBounded_iff_forall_norm_le).mpr ⟨4 * eps S.J, fun z hz => ?_⟩
    have h1 := hz.1
    have h2 := hz.2.1
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  · set hP := S.params x.1
    have hsub := (S.L x).Vo_sub_Vb hP
    rcases (S.L x).Vo.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · refine (isBounded_iff_forall_norm_le).mpr ⟨0, fun ζ hζ => ?_⟩
      obtain ⟨z, hz, -⟩ := hζ
      rw [h0] at hz; exact absurd hz (notMem_empty _)
    · refine (isBounded_iff_forall_norm_le).mpr
        ⟨11 / 10 * (24 * S.D x.1) + ‖(S.L x).T z₀‖, fun ζ hζ => ?_⟩
      obtain ⟨z, hz, hzζ⟩ := hζ
      have h1 := ((S.L x).nearId hP).dist_le (hsub hz) (hsub hz₀)
      have h2 : ‖z - z₀‖ ≤ 24 * S.D x.1 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.sub_im]
        have a1 := (hsub hz).1
        have a2 := (hsub hz₀).1
        have a3 := (S.L x).im_mem hP (hsub hz)
        have a4 := (S.L x).im_mem hP (hsub hz₀)
        have a5 := (S.L x).span
        have a6 := abs_sub (z.re) (z₀.re)
        have a7 : |z.im - z₀.im| ≤ 16 * S.D x.1 := by
          rw [abs_le]; constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
        linarith
      have h3 : ‖ζ‖ = ‖(S.L x).T z‖ := by rw [hzζ, norm_mul, S.norm_rot, one_mul]
      have h4 := norm_sub_norm_le ((S.L x).T z) ((S.L x).T z₀)
      rw [h3]; linarith

/-- The lattice points whose hexagon lies in the domain of the chart `κ`. -/
def pts (κ : S.ι) : Finset ℂ := (finite_lat S.A_pos (S.bounded_W κ)).toFinset

theorem mem_pts {κ : S.ι} {p : ℂ} : p ∈ S.pts κ ↔ IsLat S.A p ∧ hexAt S.A p ⊆ (S.chart κ).W := by
  simp [pts]

/-! ## The defect set -/

/-- The grid lines `m/2^J` that belong to the defect set: the face boundaries (`m = 0`, and
`m = 2^J`, whose `θ` is `C'/2 > θs`) and the crude lines. -/
def Crude (m : ℕ) : Prop := m = 0 ∨ c.θs < c.C' / 2 * (1 / 4) ^ (S.J - padicValNat 2 m)

/-- The full great circle of the grid line `u₁ = −1 + 2m/2^J` (`vert`) or `u₂ = −1 + 2m/2^J` of
the face `f`. -/
def circ (f : Fin 6) (vert : Bool) (m : ℕ) : Set Point :=
  {P | ⟪(P : Space), if vert then (face f).v else (face f).w⟫_ℝ =
    (-1 + 2 * (m : ℝ) / 2 ^ S.J) * ⟪(P : Space), (face f).u⟫_ℝ}

/-- The cores of the low edge `e`. -/
def cores (e : S.LowE) : Set Point :=
  {P | ∃ k ≤ (S.W e).n, (P : Space) = Ψe e.1 (Complex.I * ((S.W e).y k : ℂ))}

/-- The end segment of the low edge `e`. -/
def endSeg (e : S.LowE) : Set Point :=
  {P | ∃ t : ℝ, (S.W e).y (S.W e).n ≤ t ∧ t ≤ e.1.len ∧ (P : Space) = Ψe e.1 (Complex.I * (t : ℂ))}

/-- The defect set. -/
def Z : Set Point :=
  {P | ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ P ∈ S.circ f vert m} ∪
    ((⋃ e, S.cores e) ∪ ⋃ e, S.endSeg e)

/-- The number of lenses of a wall: `n ≤ len/(0.35 D)`. -/
theorem n_le (e : S.LowE) : 0.35 * S.D e * (S.W e).n ≤ e.1.len := by
  have h : ∀ k ≤ (S.W e).n, 0.35 * S.D e * k ≤ (S.W e).y k := by
    intro k hk
    induction k with
    | zero => simp [(S.W e).y_zero]
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : 0.35 * S.D e ≤ _ := (S.W e).gap_ge k (by omega)
      push_cast; linarith
  exact (h _ le_rfl).trans (S.W e).y_n

theorem y_mono (e : S.LowE) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ (S.W e).n) :
    (S.W e).y i ≤ (S.W e).y k := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have h2 : 0.35 * S.D e ≤ _ := (S.W e).gap_ge k (by omega)
    have := ih (by omega)
    have := S.D_pos e
    linarith

/-- Sums over the low edges, level by level (for (c) and (d)). -/
theorem sum_level_le {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ e : S.LowE, g e.1.level ≤
      ∑ j ∈ Finset.range (S.J + 1), 12 * 2 ^ j * 2 ^ S.J * g j := by
  classical
  have h1 : ∑ e : S.LowE, g e.1.level ≤ ∑ e : Edge S.J, g e.level := by
    rw [← Finset.sum_image (s := Finset.univ) (g := fun e : S.LowE => e.1)
      (f := fun e : Edge S.J => g e.level) (fun a _ b _ h => Subtype.ext h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hg _
  have h2 : ∑ e : Edge S.J, g e.level = ∑ j ∈ Finset.range (S.J + 1),
      ∑ e ∈ Finset.univ.filter (fun e : Edge S.J => e.level = j), g e.level :=
    (Finset.sum_fiberwise_of_maps_to
      (fun e _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (level_le e))) _).symm
  refine h1.trans (h2.trans_le (Finset.sum_le_sum fun j _ => ?_))
  rw [Finset.sum_congr rfl (g := fun _ => g j) fun e he => by rw [(Finset.mem_filter.mp he).2],
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_level _ _) (hg j)

/-- The strain sum, split into grains and lenses (for (c)). -/
theorem sum_split (f : S.ι → ℝ) :
    ∑ κ, f κ = ∑ q, f (Sum.inl q) + ∑ e, ∑ i, f (Sum.inr ⟨e, i⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]

end Setup

/-! ## The four sub-props -/

/-- **(a) Compatibility**: two charts differ by a lattice vector on
the overlap of their domains. -/
def CompatProp : Prop :=
  ∀ c : Consts, ∃ J₁ : ℕ, ∀ S : Setup c, J₁ ≤ S.J → ∀ κ κ' : S.ι, ∃ μ : ℂ, IsLat S.A μ ∧
    ∀ z ∈ (S.chart κ').W, (S.chart κ').Ψ z ∈ (S.chart κ).Ψ '' (S.chart κ).W →
      z + μ ∈ (S.chart κ).W ∧ (S.chart κ).Ψ (z + μ) = (S.chart κ').Ψ z

/-- **(b) The defect set**: away from `Z`, every `5ρ`-ball lies in a chart domain. -/
def DefectProp : Prop :=
  ∀ c : Consts, ∃ C₆ : ℝ, ∃ J₁ : ℕ, 0 ≤ C₆ ∧ ∀ S : Setup c, J₁ ≤ S.J → ∀ P : Point,
    (∀ Q ∈ S.Z, C₆ * S.ρ < dist P Q) →
    ∃ κ : S.ι, ∀ P' : Point, dist P' P < 5 * S.ρ → (P' : Space) ∈ (S.chart κ).Ψ '' (S.chart κ).W

/-- **(c) The strain sum.** -/
def StrainProp : Prop :=
  ∀ c : Consts, ∃ C : ℝ, ∃ J₁ : ℕ, 0 ≤ C ∧ ∀ S : Setup c, J₁ ≤ S.J →
    ∑ κ : S.ι, ∑ p ∈ S.pts κ, ((S.chart κ).s p ^ 2 + (S.chart κ).o p) ≤ C / S.ρ

/-- **(d) Covering numbers** of the `C₆ρ`-neighbourhood of `Z`. -/
def CoverProp : Prop :=
  ∀ c : Consts, ∀ C₆ : ℝ, 0 ≤ C₆ → ∃ C c₀ : ℝ, ∃ J₁ : ℕ, 0 ≤ C ∧ 1 ≤ c₀ ∧
    ∀ S : Setup c, J₁ ≤ S.J → ∀ i : ℕ, 2 ^ i * S.ρ ≤ 2 →
      CoveredBy {P : Point | ∃ Q ∈ S.Z, dist P Q ≤ C₆ * S.ρ} (c₀ * 2 ^ i * S.ρ)
        (C / (√2 ^ i * S.ρ))

end Paper3.SqrtUpper.A3
