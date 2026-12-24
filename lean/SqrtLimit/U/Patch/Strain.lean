import SqrtLimit.U.Patch.Def
import SqrtUpper.A.Strain
import SqrtUpper.A.Cover

/-!
# Node G (`PatchProp`), part 6: the strain sum

Adapted from `SqrtUpper/A/Strain.lean`. All grains together give `≤ 43200 t/ρ` (`grain_sum`); the lenses of a set `E` of
edges with at most `Q 2^l 2^J` edges of level `l` give `≤ Q (C (M+1) 2^{−M} + C 2^M t)/ρ` (`lenses_sum`).
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.A3.Strain (lat_sep card_rect sum_cover)

variable {c : Consts} (S : Setup c)

theorem ρ_le_eps : S.ρ ≤ eps S.J := by
  have h := S.ρ_le14
  have h2 := pow_le_pow_of_le_one S.t_pos.le (S.t_le.trans (by norm_num)) (show 4 ≤ 14 by norm_num)
  rw [S.eps_t]
  linarith [pow_pos S.t_pos 14]

/-- All grain charts together. -/
theorem grain_sum : ∑ q : Sq S.J, ∑ p ∈ S.pts (Sum.inl q),
    ((S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p) ≤ 43200 * S.t / S.ρ := by
  have hρ := S.ρ_pos
  have h0 := eps_pos S.J
  have h1 := eps_le S.hJ
  have hlo : eps S.J ^ 4 ≤ S.ρ := S.lo'
  have hle := ρ_le_eps S
  have h2J := eps_mul S.J
  have hcard : ∀ q : Sq S.J, ((S.pts (Sum.inl q)).card : ℝ) ≤ 100 * (eps S.J / S.ρ) ^ 2 := by
    intro q
    have h := card_rect hρ (S.pts (Sum.inl q)) id (a := -(2 * eps S.J)) (b := -(2 * eps S.J))
      (X := 4 * eps S.J) (Y := 4 * eps S.J) (by positivity) (by positivity)
      (fun p hp p' hp' hne => by
        have := lat_sep S.A_pos (S.mem_pts.mp hp).1 (S.mem_pts.mp hp').1 hne
        have h3 : S.ρ ≤ ‖p - p'‖ := this
        simp only [id]; linarith)
      (fun p hp => by
        have := ((S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p)).1
        rw [abs_le] at this
        exact ⟨this.1, by simp only [id]; linarith [this.2]⟩)
      (fun p hp => by
        have := ((S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p)).2.1
        rw [abs_le] at this
        exact ⟨this.1, by simp only [id]; linarith [this.2]⟩)
    refine h.trans ?_
    have h3 : 1 ≤ eps S.J / S.ρ := by rwa [le_div_iff₀ hρ, one_mul]
    rw [show 2 * (4 * eps S.J) / S.ρ = 8 * (eps S.J / S.ρ) by ring]
    nlinarith
  have hval : ∀ q p, (S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p ≤ 72 * S.t * S.ρ := by
    intro q p
    show (8 * eps S.J ^ 2) ^ 2 + 8 * S.ρ * eps S.J ≤ _
    have a1 : S.t ^ 15 ≤ S.ρ := S.lo
    have a2 := mul_le_mul_of_nonneg_left a1 S.t_pos.le
    have a3 : S.t ^ 4 ≤ S.t := pow_le_of_le_one S.t_pos.le (S.t_le.trans (by norm_num)) (by norm_num)
    have a4 := mul_le_mul_of_nonneg_left a3 hρ.le
    rw [S.eps_t, show (8 * (S.t ^ 4) ^ 2) ^ 2 = 64 * (S.t * S.t ^ 15) by ring]
    linarith
  have hq : ∀ q : Sq S.J, ∑ p ∈ S.pts (Sum.inl q),
      ((S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p) ≤ 7200 * eps S.J ^ 2 * S.t / S.ρ := by
    intro q
    refine (Finset.sum_le_card_nsmul _ _ (72 * S.t * S.ρ) fun p _ => hval q p).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hcard q) (by have := S.t_pos; positivity)).trans (le_of_eq ?_)
    field_simp; ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => hq q).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [show (6 : ℝ) * (2 ^ S.J * 2 ^ S.J) * (7200 * eps S.J ^ 2 * S.t / S.ρ) =
    43200 * (eps S.J * 2 ^ S.J) ^ 2 * S.t / S.ρ by ring, h2J]
  ring

/-! ## One lens -/

/-- The preimage `z_p = T⁻¹(a p)` of the lattice point `p`. -/
def zp (x : S.LensIx) (p : ℂ) : ℂ := ((S.L x).nearId (S.params x.1)).inv (S.rot x.1 * p)

/-- The distance of `z_p` to the nearest core. -/
def mp (x : S.LensIx) (p : ℂ) : ℝ := gapDist (S.L x).y₀ (S.L x).y₁ (zp S x p).im

theorem mem_W {x : S.LensIx} {p : ℂ} (hp : p ∈ S.pts (Sum.inr x)) :
    p ∈ (S.L x).W (S.rot x.1) := (S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p)

theorem zp_mem {x : S.LensIx} {p : ℂ} (hp : p ∈ S.pts (Sum.inr x)) : zp S x p ∈ (S.L x).Vo :=
  (S.L x).inv_mem_Vo (S.params x.1) (mem_W S hp)

theorem zp_sep {x : S.LensIx} {p q : ℂ} (hp : p ∈ S.pts (Sum.inr x)) (hq : q ∈ S.pts (Sum.inr x))
    (hne : p ≠ q) : S.ρ ≤ 11 / 10 * ‖zp S x p - zp S x q‖ := by
  have hP := S.params x.1
  have h1 : S.ρ ≤ ‖p - q‖ := lat_sep S.A_pos (S.mem_pts.mp hp).1 (S.mem_pts.mp hq).1 hne
  have hsub := (S.L x).Vo_sub_Vb hP
  have h2 := ((S.L x).nearId hP).dist_le (hsub (zp_mem S hp)) (hsub (zp_mem S hq))
  have e : ∀ p ∈ S.pts (Sum.inr x), (S.L x).T (zp S x p) = S.rot x.1 * p := fun p hp =>
    ((S.L x).nearId hP).apply_inv ((S.L x).W_sub_U hP _ (mem_W S hp))
  rw [e p hp, e q hq, ← mul_sub, norm_mul, S.norm_rot, one_mul] at h2
  exact h1.trans h2

/-- `D/ρ = 1/θ ≤ (2/C')·4^l`. -/
theorem D_div (e : S.LowE) : S.D e / S.ρ = 1 / S.θ e := by
  have hρ := S.ρ_pos
  have := (S.θ_pos e).ne'
  simp only [Setup.D]; field_simp

theorem D_div_le (e : S.LowE) : S.D e ≤ 4 ^ e.1.level / 8 * S.ρ := by
  rw [← div_le_iff₀ S.ρ_pos, D_div, div_le_iff₀ (S.θ_pos e)]
  have h1 := thl_ge c S.M e.1.level
  have h2 := c.hC'
  have h3 : (4 : ℝ) ^ e.1.level * (1 / 4) ^ e.1.level = 1 := by rw [← mul_pow]; norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 ^ e.1.level / 8)
  have h5 : (4 : ℝ) ^ e.1.level / 8 * (c.C' / 2 * (1 / 4) ^ e.1.level) = c.C' / 16 := by
    linear_combination c.C' / 16 * h3
  rw [h5] at h4
  exact le_trans (by linarith) h4

theorem ρ_le_D (e : S.LowE) : S.ρ ≤ S.D e := by
  have h1 : S.θ e ≤ c.θs := S.hθ _ e.2
  rw [Setup.D, le_div_iff₀ (S.θ_pos e)]
  nlinarith [S.ρ_pos, c.θs_le]

theorem mp_le (x : S.LensIx) (p : ℂ) : mp S x p ≤ 8 * S.D x.1 := by
  have h1 := (S.L x).gap_le (zp S x p).im
  have h2 := (S.L x).span
  unfold mp; linarith

/-- The number of lattice points of a lens. -/
theorem card_lens (x : S.LensIx) :
    ((S.pts (Sum.inr x)).card : ℝ) ≤ 400 * (S.D x.1 / S.ρ) ^ 2 := by
  have hρ := S.ρ_pos
  have hD := S.D_pos x.1
  have h := card_rect hρ (S.pts (Sum.inr x)) (zp S x) (a := -(2.4 * S.D x.1)) (b := (S.L x).y₀)
    (X := 4.8 * S.D x.1) (Y := 16 * S.D x.1) (by positivity) (by positivity)
    (fun p hp q hq hne => zp_sep S hp hq hne)
    (fun p hp => by
      have h1 := (zp_mem S hp).1
      have h2 : gapDist (S.L x).y₀ (S.L x).y₁ (zp S x p).im ≤ _ := mp_le S x p
      have h3 : |(zp S x p).re| ≤ 2.4 * S.D x.1 := by linarith
      rw [abs_le] at h3
      constructor <;> linarith [h3.1, h3.2])
    (fun p hp => by
      have h1 := (S.L x).im_mem (S.params x.1) ((S.L x).Vo_sub_Vb (S.params x.1) (zp_mem S hp))
      have h2 := (S.L x).span
      constructor <;> linarith [h1.1, h1.2])
  refine h.trans ?_
  have h3 : 1 ≤ S.D x.1 / S.ρ := by rw [le_div_iff₀ hρ, one_mul]; exact ρ_le_D S x.1
  rw [show 2 * (4.8 * S.D x.1) / S.ρ = 9.6 * (S.D x.1 / S.ρ) by ring,
    show 2 * (16 * S.D x.1) / S.ρ = 32 * (S.D x.1 / S.ρ) by ring]
  nlinarith

/-- The dyadic shell `2^i ρ ≤ m < 2^{i+1} ρ`. -/
def Shell (x : S.LensIx) (i : ℕ) (p : ℂ) : Prop :=
  2 ^ i * S.ρ ≤ mp S x p ∧ mp S x p < 2 * 2 ^ i * S.ρ

open Classical in
/-- The number of lattice points of a shell. -/
theorem card_shell (x : S.LensIx) (i : ℕ) :
    (((S.pts (Sum.inr x)).filter (Shell S x i)).card : ℝ) ≤ 36 * 4 ^ i := by
  have hρ := S.ρ_pos
  set M : ℝ := 2 ^ i with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM4 : (4 : ℝ) ^ i = M ^ 2 := by rw [hM, ← pow_mul, mul_comm, pow_mul]; norm_num
  set F := (S.pts (Sum.inr x)).filter (Shell S x i) with hF
  have half : ∀ (G : Finset ℂ) (b : ℝ), G ⊆ F →
      (∀ p ∈ G, b ≤ (zp S x p).im ∧ (zp S x p).im ≤ b + M * S.ρ) → (G.card : ℝ) ≤ 18 * M ^ 2 := by
    intro G b hG him
    have hG' : ∀ p ∈ G, p ∈ S.pts (Sum.inr x) ∧ Shell S x i p := fun p hp =>
      Finset.mem_filter.mp (hG hp)
    have h := card_rect hρ G (zp S x) (a := -(0.6 * (M * S.ρ))) (b := b)
      (X := 1.2 * (M * S.ρ)) (Y := M * S.ρ) (by positivity) (by positivity)
      (fun p hp q hq hne => zp_sep S (hG' p hp).1 (hG' q hq).1 hne)
      (fun p hp => by
        have h1 := (zp_mem S (hG' p hp).1).1
        have h2 : gapDist (S.L x).y₀ (S.L x).y₁ (zp S x p).im < _ := (hG' p hp).2.2
        have h3 : |(zp S x p).re| ≤ 0.6 * (M * S.ρ) := by linarith
        rw [abs_le] at h3
        constructor <;> linarith [h3.1, h3.2])
      him
    refine h.trans ?_
    have e1 : 2 * (1.2 * (M * S.ρ)) / S.ρ = 2.4 * M := by field_simp; norm_num
    have e2 : 2 * (M * S.ρ) / S.ρ = 2 * M := by field_simp
    rw [e1, e2]
    nlinarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
    (fun p => (zp S x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (zp S x p).im)
  have hsh : ∀ p ∈ F, Shell S x i p := fun p hp => (Finset.mem_filter.mp hp).2
  have h1 := half _ ((S.L x).y₀ + M * S.ρ) (Finset.filter_subset
    (fun p => (zp S x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (zp S x p).im) F) (fun p hp => by
      obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
      have hs := hsh p hpF
      rw [Shell, mp, gapDist, min_eq_left hle] at hs
      constructor <;> linarith [hs.1, hs.2])
  have h2 := half _ ((S.L x).y₁ - 2 * M * S.ρ) (Finset.filter_subset
    (fun p => ¬ ((zp S x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (zp S x p).im)) F) (fun p hp => by
      obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
      have hs := hsh p hpF
      rw [Shell, mp, gapDist, min_eq_right (not_le.mp hle).le] at hs
      constructor <;> linarith [hs.1, hs.2])
  rw [hM4, ← hsplit]
  push_cast
  linarith

/-- `ρ/w` at the lattice point `p`. -/
def uu (x : S.LensIx) (p : ℂ) : ℝ := S.ρ / |(S.L x).w (zp S x p)|

theorem uu_sq_le {x : S.LensIx} {p : ℂ} {i : ℕ} (hp : p ∈ S.pts (Sum.inr x))
    (hs : Shell S x i p) : uu S x p ^ 2 ≤ 9 / 4 ^ i := by
  have hρ := S.ρ_pos
  have hP := S.params x.1
  have hz := (S.L x).Vo_sub_Vb hP (zp_mem S hp)
  have hw := (S.L x).w_pos hP hz
  have h1 : mp S x p / 3 ≤ (S.L x).w (zp S x p) := (S.L x).wlo _ ((S.L x).sub hz)
  have h2 := hs.1
  have hM : (0 : ℝ) < 2 ^ i := by positivity
  have h3 : uu S x p ≤ 3 / 2 ^ i := by
    rw [uu, abs_of_pos hw, div_le_div_iff₀ hw hM]; linarith
  have h4 : 0 ≤ uu S x p := by unfold uu; positivity
  refine (pow_le_pow_left₀ h4 h3 2).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm i, pow_mul]; norm_num

/-- The main part of one lens: `Σ (ρ/w)² ≤ 324(2j + 1)`. -/
theorem uu_sum (x : S.LensIx) :
    ∑ p ∈ S.pts (Sum.inr x), uu S x p ^ 2 ≤ 324 * (2 * x.1.1.level + 1) := by
  classical
  have hρ := S.ρ_pos
  have hcov : ∀ p ∈ S.pts (Sum.inr x), ∃ i ∈ Finset.range (2 * x.1.1.level + 1),
      Shell S x i p := by
    intro p hp
    have h1 : (c.C₃ + 20) * S.ρ < mp S x p := (zp_mem S hp).2
    have h2 : 1 ≤ mp S x p / S.ρ := by
      rw [le_div_iff₀ hρ]; nlinarith [c.hC₃]
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h2 (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ hρ] at hi1
    rw [div_lt_iff₀ hρ, pow_succ] at hi2
    refine ⟨i, ?_, hi1, by linarith⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h3 := D_div_le S x.1
    have h5 : (0 : ℝ) < 4 ^ x.1.1.level * S.ρ := by positivity
    have h6 : 2 ^ i * S.ρ ≤ 4 ^ x.1.1.level * S.ρ := by
      refine hi1.trans ((mp_le S x p).trans ?_)
      linarith
    have h7 : (2 : ℝ) ^ i ≤ 2 ^ (2 * x.1.1.level) := by
      rw [pow_mul]; norm_num; exact le_of_mul_le_mul_right h6 hρ
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h7
  refine (sum_cover _ _ (Shell S x) _ (fun p _ => sq_nonneg _) hcov).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 324 fun i _ => ?_).trans (le_of_eq ?_)
  · refine (Finset.sum_le_card_nsmul _ _ (9 / 4 ^ i) fun p hp => ?_).trans ?_
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact uu_sq_le S hp1 hp2
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_shell S x i) (by positivity)).trans (le_of_eq ?_)
      have : (4 : ℝ) ^ i ≠ 0 := by positivity
      field_simp; norm_num
  · rw [nsmul_eq_mul, Finset.card_range]; push_cast; ring

/-- One term of a lens: `s² + o ≤ 55C₄²(ρ/w)² + 80000 C₄²K² ρ`. -/
theorem term_le (x : S.LensIx) (p : ℂ) :
    (S.chart (Sum.inr x)).s p ^ 2 + (S.chart (Sum.inr x)).o p ≤
      55 * c.C₄ ^ 2 * uu S x p ^ 2 + 80000 * (c.C₄ * c.K) ^ 2 * S.ρ := by
  have hρ := S.ρ_pos
  have h0 := eps_pos S.J
  have h1 := eps_le S.hJ
  have hlo : eps S.J ^ 4 ≤ S.ρ := S.lo'
  have hD0 := S.D_pos x.1
  have hD := S.D_le_eps x.1
  have h4 := c.hC₄
  have hK := c.hK
  set u := uu S x p with hu
  set D := S.D x.1
  set ε := eps S.J
  have e1 : (S.chart (Sum.inr x)).s p = 4 * c.C₄ * (u + c.K * ε ^ 2) + 40 * D ^ 2 := rfl
  have e2 : (S.chart (Sum.inr x)).o p = 23 * (S.ρ * D) + 7 * c.C₄ * u ^ 2 + 7 * (c.C₄ * c.K) * S.ρ := by
    have : (S.chart (Sum.inr x)).o p =
        S.ρ * (23 * D + 7 * c.C₄ * (S.ρ / |(S.L x).w (zp S x p)| ^ 2 + c.K)) := rfl
    rw [this, hu, uu, div_pow]; ring
  rw [e1, e2]
  have hD1 : D ≤ 1 := by nlinarith
  have hD4 : D ^ 4 ≤ 16 * S.ρ := by
    have a1 : D ^ 4 ≤ (2 * ε ^ 2) ^ 4 := pow_le_pow_left₀ hD0.le hD 4
    have a2 : ε ^ 4 ≤ 1 := pow_le_one₀ h0.le (by linarith)
    nlinarith [pow_pos h0 4]
  have hsq : ∀ a b d : ℝ, (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := fun a b d => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (a - d)]
  have b1 := hsq (4 * c.C₄ * u) (4 * (c.C₄ * c.K) * ε ^ 2) (40 * D ^ 2)
  have hCK : 1 ≤ c.C₄ * c.K := by nlinarith
  set Q := c.C₄ * c.K
  have hQ : Q ≤ Q ^ 2 := by nlinarith
  have hQ1 : 1 ≤ Q ^ 2 := by nlinarith
  have b2 : c.C₄ * u ^ 2 ≤ c.C₄ ^ 2 * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  have b3 : Q ^ 2 * ε ^ 4 ≤ Q ^ 2 * S.ρ := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
  have b4 : S.ρ * D ≤ S.ρ := by nlinarith
  have b5 : Q * S.ρ ≤ Q ^ 2 * S.ρ := mul_le_mul_of_nonneg_right hQ hρ.le
  have b6 : S.ρ ≤ Q ^ 2 * S.ρ := by nlinarith
  have e3 : 4 * c.C₄ * (u + c.K * ε ^ 2) + 40 * D ^ 2 =
      4 * c.C₄ * u + 4 * Q * ε ^ 2 + 40 * D ^ 2 := by simp only [Q]; ring
  rw [e3]
  nlinarith

/-- One lens. -/
theorem lens_sum (x : S.LensIx) :
    ∑ p ∈ S.pts (Sum.inr x), ((S.chart (Sum.inr x)).s p ^ 2 + (S.chart (Sum.inr x)).o p) ≤
      17820 * c.C₄ ^ 2 * (2 * x.1.1.level + 1) +
        32000000 * (c.C₄ * c.K) ^ 2 * S.ρ * (S.D x.1 / S.ρ) ^ 2 := by
  have hρ := S.ρ_pos
  refine (Finset.sum_le_sum fun p _ => term_le S x p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (uu_sum S x) (by positivity : 0 ≤ 55 * c.C₄ ^ 2)
  have h2 := mul_le_mul_of_nonneg_right (card_lens S x)
    (by positivity : 0 ≤ 80000 * (c.C₄ * c.K) ^ 2 * S.ρ)
  linarith

/-! ## All lenses -/

/-- `n_e ≤ 12 ε θ/ρ`. -/
theorem n_le' (e : S.LowE) : ((S.W e).n : ℝ) ≤ 12 * eps S.J * S.θ e / S.ρ := by
  have hρ := S.ρ_pos
  have hθ := S.θ_pos e
  have h1 := (S.n_le e).trans (len_le S.hJ e.1)
  have h0 := eps_pos S.J
  rw [le_div_iff₀ hρ]
  have h2 : S.D e * S.θ e = S.ρ := div_mul_cancel₀ _ hθ.ne'
  have h3 := mul_le_mul_of_nonneg_right h1 hθ.le
  have h4 : 0.35 * (S.ρ * (S.W e).n) ≤ 4 * eps S.J * S.θ e := by
    nth_rw 1 [← h2]; linarith
  have h5 : 0 < eps S.J * S.θ e := by positivity
  linarith

/-- The constant of the main part. -/
def G₁ (c : Consts) : ℝ := 213840 * c.C₄ ^ 2
/-- The constant of the remainder. -/
def G₂ (c : Consts) : ℝ := 384000000 * (c.C₄ * c.K) ^ 2

theorem G₁_nonneg (c : Consts) : 0 ≤ G₁ c := by unfold G₁; positivity
theorem G₂_nonneg (c : Consts) : 0 ≤ G₂ c := by unfold G₂; positivity

/-- The bound for all lenses of one edge of level `l`. -/
def g (l : ℕ) : ℝ :=
  G₁ c * eps S.J * thl c S.M l * (2 * l + 1) / S.ρ + G₂ c * eps S.J / thl c S.M l

theorem g_nonneg (l : ℕ) : 0 ≤ g S l := by
  have := G₁_nonneg c; have := G₂_nonneg c; have := S.ρ_pos; have := eps_pos S.J
  have := thl_pos c S.M l
  unfold g; positivity

theorem edge_sum (e : S.LowE) : ∑ i : Fin (S.W e).n, ∑ p ∈ S.pts (Sum.inr ⟨e, i⟩),
    ((S.chart (Sum.inr ⟨e, i⟩)).s p ^ 2 + (S.chart (Sum.inr ⟨e, i⟩)).o p) ≤ g S e.1.level := by
  have hρ := S.ρ_pos
  have hθ := S.θ_pos e
  refine (Finset.sum_le_card_nsmul _ _ (17820 * c.C₄ ^ 2 * (2 * e.1.level + 1) +
    32000000 * (c.C₄ * c.K) ^ 2 * S.ρ * (S.D e / S.ρ) ^ 2) fun i _ => lens_sum S ⟨e, i⟩).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (n_le' S e) (by positivity)).trans (le_of_eq ?_)
  rw [D_div S e, g, G₁, G₂]
  field_simp
  ring

/-- `Σ_{l > M} 2^l θ_l (2l+1) ≤ 14 C' (M+1) 2^{−M}`. -/
theorem sum_main (c : Consts) (M J : ℕ) : ∑ l ∈ Finset.Ioc M J, 2 ^ l * (thl c M l * (2 * l + 1)) ≤
    14 * c.C' * (M + 1) * (1 / 2) ^ M := by
  have hC := c.hC'
  have h : ∀ n : ℕ, ∑ l ∈ Finset.Ioc M (M + n), 2 ^ l * (thl c M l * (2 * l + 1)) =
      c.C' / 2 * (1 / 2) ^ M * (6 * M + 27 - (3 / 4) ^ n * (6 * n + 6 * M + 27)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, thl,
        show M + n + 1 - M = n + 1 by omega]
      have e1 : (2 : ℝ) ^ (M + n + 1) * (1 / 4) ^ (M + n + 1) * (3 / 2) ^ (n + 1) =
          (1 / 2) ^ M * (3 / 4) ^ (n + 1) := by
        rw [← mul_pow, add_assoc, pow_add, mul_assoc, ← mul_pow]; norm_num
      push_cast
      rw [pow_succ (3 / 4 : ℝ)] at e1 ⊢
      linear_combination c.C' / 2 * (2 * (M + n + 1) + 1) * e1
  have h2 : ∑ l ∈ Finset.Ioc M J, 2 ^ l * (thl c M l * (2 * l + 1)) ≤
      c.C' / 2 * (1 / 2) ^ M * (6 * M + 27) := by
    rcases le_total J M with hJ | hJ
    · rw [Finset.Ioc_eq_empty_of_le hJ, Finset.sum_empty]; positivity
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hJ
      rw [h]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ (3 / 4) ^ n * (6 * n + 6 * M + 27) by positivity]
  refine h2.trans ?_
  have h3 : (0 : ℝ) ≤ c.C' * (1 / 2) ^ M := by positivity
  have h4 : (0 : ℝ) ≤ M := by positivity
  nlinarith [mul_nonneg h3 h4]

theorem sum_two (M J : ℕ) : ∑ l ∈ Finset.Ioc M J, (2 : ℝ) ^ l ≤ 2 * 2 ^ J := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (J + 1)) ?_
    fun _ _ _ => by positivity).trans (Cover.sum_two_le J)
  intro l hl
  have := (Finset.mem_Ioc.mp hl).2
  exact Finset.mem_range.mpr (by omega)

/-- `Σ_l 2^l/θ_l ≤ 2^13 2^M t^5/ρ`. -/
theorem sum_rest : ∑ l ∈ Finset.Ioc S.M S.J, 2 ^ l * (1 / thl c S.M l) ≤ 2 ^ 13 * 2 ^ S.M * S.t ^ 5 / S.ρ := by
  have hρ := S.ρ_pos
  have ht := S.t_pos
  have h1 : ∀ l ∈ Finset.Ioc S.M S.J, (2 : ℝ) ^ l * (1 / thl c S.M l) ≤
      2 ^ S.M / (8 * S.t ^ 6) * 2 ^ l := by
    intro l hl
    have h := S.thl_ge6 (Finset.mem_Ioc.mp hl).1 (Finset.mem_Ioc.mp hl).2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (thl_pos _ _ _) (by positivity)]
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_two _ _) (by positivity)).trans ?_
  have h2 : (2 : ℝ) ^ S.J * S.t ^ 4 = 1 := by rw [← S.eps_t, mul_comm]; exact eps_mul S.J
  rw [le_div_iff₀ hρ]
  have h3 : S.ρ ≤ 2 ^ 15 * S.t ^ 15 := S.hi
  calc 2 ^ S.M / (8 * S.t ^ 6) * (2 * 2 ^ S.J) * S.ρ
      ≤ 2 ^ S.M / (8 * S.t ^ 6) * (2 * 2 ^ S.J) * (2 ^ 15 * S.t ^ 15) := by gcongr
    _ = 2 ^ 13 * 2 ^ S.M * S.t ^ 5 * (2 ^ S.J * S.t ^ 4) := by field_simp; ring
    _ = 2 ^ 13 * 2 ^ S.M * S.t ^ 5 := by rw [h2, mul_one]

/-- **The strain sum** of the lenses of the edges in `E`. -/
theorem lenses_sum {E : Finset (Edge S.J)} {Q : ℝ} (hQ : 0 ≤ Q)
    (hE : ∀ l, S.M < l → ((E.filter fun e => e.level = l).card : ℝ) ≤ Q * 2 ^ l * 2 ^ S.J) :
    ∑ e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E), ∑ i : Fin (S.W e).n,
      ∑ p ∈ S.pts (Sum.inr ⟨e, i⟩),
        ((S.chart (Sum.inr ⟨e, i⟩)).s p ^ 2 + (S.chart (Sum.inr ⟨e, i⟩)).o p) ≤
      Q * (14 * c.C' * G₁ c * (S.M + 1) * (1 / 2) ^ S.M + 2 ^ 13 * G₂ c * 2 ^ S.M * S.t) / S.ρ := by
  have hρ := S.ρ_pos
  have h2J := eps_mul S.J
  have hB1 := G₁_nonneg c
  have hB2 := G₂_nonneg c
  refine (Finset.sum_le_sum fun e _ => edge_sum S e).trans
    ((S.sum_level_le hE (g_nonneg S)).trans ?_)
  have e1 : ∀ l : ℕ, Q * 2 ^ l * 2 ^ S.J * g S l =
      Q * G₁ c / S.ρ * (2 ^ l * (thl c S.M l * (2 * l + 1))) + Q * G₂ c * (2 ^ l * (1 / thl c S.M l)) := by
    intro l
    unfold g
    linear_combination (Q * G₁ c / S.ρ * (2 ^ l * (thl c S.M l * (2 * l + 1))) +
      Q * G₂ c * (2 ^ l * (1 / thl c S.M l))) * h2J
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_main c S.M S.J) (by positivity : 0 ≤ Q * G₁ c / S.ρ)
  have h4 := mul_le_mul_of_nonneg_left (sum_rest S) (by positivity : 0 ≤ Q * G₂ c)
  have h5 : S.t ^ 5 ≤ S.t := pow_le_of_le_one S.t_pos.le (S.t_le.trans (by norm_num)) (by norm_num)
  have h6 : 2 ^ 13 * 2 ^ S.M * S.t ^ 5 / S.ρ ≤ 2 ^ 13 * 2 ^ S.M * S.t / S.ρ := by gcongr
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ Q * G₂ c)
  refine (add_le_add h3 (h4.trans h7)).trans (le_of_eq ?_)
  ring

end Paper3.SqrtLimit.U.Patch'
