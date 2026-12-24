import SqrtUpper.A.AtlasDef

/-!
# Node A, sub-prop (c): the strain sum

`Σ_κ Σ_p (s² + o) ≤ C/ρ` over all charts `κ` and lattice points `p` of the chart.

* **Packing** (`card_rect`): the points `f p` are `10ρ/11`-separated, so each square of side `ρ/2`
  contains at most one, and a rectangle `X × Y` at most `(2X/ρ + 2)(2Y/ρ + 2)`.
* **Grains** (`grain_sum`): `≤ 100ε²/ρ²` points with `s² + o ≤ 72ρ`, and `6·4^J` squares.
* **One lens** (`lens_sum`): the dyadic shell `2^i ρ ≤ m < 2^{i+1} ρ` has at most `36·4^i` points,
  each with `(ρ/w)² ≤ 9/4^i`; there are at most `2j + 1` shells for an edge of level `j`. The other
  terms are `≤ Cρ` for each of the `≤ 400(D/ρ)²` points.
* **All edges** (`lenses_sum`): `n_e ≤ 12εθ/ρ` and `Σ_j 2^{−j}(2j+1) ≤ 6`, `Σ_{j≤J} 8^j ≤ 2·8^J`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A3

open SphericalLogEnergy A

namespace Strain

/-! ## Packing -/

/-- Two different lattice points have distance at least `ρ`. -/
theorem lat_sep {A : ℝ} (hA : 0 < A) {p q : ℂ} (hp : IsLat A p) (hq : IsLat A q) (hne : p ≠ q) :
    rhoOf A ≤ ‖p - q‖ := by
  obtain ⟨k, l, rfl⟩ := hp
  obtain ⟨k', l', rfl⟩ := hq
  have hρ := P1.rhoOf_pos hA
  have e : P1.latPt A k l - P1.latPt A k' l' = P1.latPt A (k - k') (l - l') := by
    simp only [P1.latPt]; push_cast; ring
  rw [e]
  have h := P1.normSq_latPt A (k - k') (l - l')
  have hz : ¬ (k - k' = 0 ∧ l - l' = 0) := by
    rintro ⟨h1, h2⟩
    exact hne (by rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2])
  set a := k - k'
  set b := l - l'
  have h1 : 1 ≤ a ^ 2 + a * b + b ^ 2 := by
    by_contra hc
    have h0 : a ^ 2 + a * b + b ^ 2 ≤ 0 := by omega
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have ha : a = 0 := by
      have : a ^ 2 = 0 := by rw [hb] at h0; nlinarith [sq_nonneg a]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    exact hz ⟨ha, hb⟩
  have h2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 := by exact_mod_cast h1
  refine (pow_le_pow_iff_left₀ hρ.le (norm_nonneg _) two_ne_zero).mp ?_
  rw [h]
  nlinarith [pow_pos hρ 2]

/-- The number of integers between `⌊u⌋` and `⌊v⌋`. -/
theorem card_floor {u v : ℝ} (h : u ≤ v) :
    ((Finset.Icc ⌊u⌋ ⌊v⌋).card : ℝ) ≤ v - u + 2 := by
  have h0 := Int.floor_mono h
  rw [Int.card_Icc]
  have h1 : (((⌊v⌋ + 1 - ⌊u⌋).toNat : ℤ) : ℝ) = (⌊v⌋ : ℝ) + 1 - ⌊u⌋ := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [← Int.cast_natCast (R := ℝ), h1]
  linarith [Int.floor_le v, Int.lt_floor_add_one u]

/-- Equal floors at scale `h` give a difference below `h`. -/
theorem abs_sub_lt_of_floor {x y h : ℝ} (hh : 0 < h) (e : ⌊x / h⌋ = ⌊y / h⌋) : |x - y| < h := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
  rwa [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1

/-- **Packing**: a `10ρ/11`-separated family in a rectangle. -/
theorem card_rect {ρ : ℝ} (hρ : 0 < ρ) (F : Finset ℂ) (f : ℂ → ℂ) {a b X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ρ ≤ 11 / 10 * ‖f p - f q‖)
    (hre : ∀ p ∈ F, a ≤ (f p).re ∧ (f p).re ≤ a + X)
    (him : ∀ p ∈ F, b ≤ (f p).im ∧ (f p).im ≤ b + Y) :
    (F.card : ℝ) ≤ (2 * X / ρ + 2) * (2 * Y / ρ + 2) := by
  classical
  have hh : 0 < ρ / 2 := by positivity
  have key : F.card ≤ (Finset.Icc ⌊a / (ρ / 2)⌋ ⌊(a + X) / (ρ / 2)⌋ ×ˢ
      Finset.Icc ⌊b / (ρ / 2)⌋ ⌊(b + Y) / (ρ / 2)⌋).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (⌊(f p).re / (ρ / 2)⌋, ⌊(f p).im / (ρ / 2)⌋)) ?_ ?_
    · intro p hp
      have h1 := hre p hp
      have h2 := him p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply Int.floor_mono <;> gcongr
      exacts [h1.1, h1.2, h2.1, h2.2]
    · intro p hp q hq h
      by_contra hne
      simp only [Prod.mk.injEq] at h
      have h1 := abs_sub_lt_of_floor hh h.1
      have h2 := abs_sub_lt_of_floor hh h.2
      have h3 := hsep p hp q hq hne
      have h4 : ‖f p - f q‖ ^ 2 = ((f p).re - (f q).re) ^ 2 + ((f p).im - (f q).im) ^ 2 := by
        rw [normSq_eq, Complex.sub_re, Complex.sub_im]
      have h5 : ((f p).re - (f q).re) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
      have h6 : ((f p).im - (f q).im) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      have h7 : ρ ^ 2 ≤ (11 / 10 * ‖f p - f q‖) ^ 2 := pow_le_pow_left₀ hρ.le h3 2
      nlinarith [pow_pos hρ 2]
  have key' : (F.card : ℝ) ≤ ((Finset.Icc ⌊a / (ρ / 2)⌋ ⌊(a + X) / (ρ / 2)⌋).card : ℝ) *
      ((Finset.Icc ⌊b / (ρ / 2)⌋ ⌊(b + Y) / (ρ / 2)⌋).card : ℝ) := by
    rw [Finset.card_product] at key; exact_mod_cast key
  have e1 := card_floor (u := a / (ρ / 2)) (v := (a + X) / (ρ / 2)) (by gcongr; linarith)
  have e2 := card_floor (u := b / (ρ / 2)) (v := (b + Y) / (ρ / 2)) (by gcongr; linarith)
  have e3 : (a + X) / (ρ / 2) - a / (ρ / 2) + 2 = 2 * X / ρ + 2 := by field_simp; ring
  have e4 : (b + Y) / (ρ / 2) - b / (ρ / 2) + 2 = 2 * Y / ρ + 2 := by field_simp; ring
  rw [e3] at e1
  rw [e4] at e2
  exact key'.trans (mul_le_mul e1 e2 (by positivity) (by positivity))

/-- Sum over a finite cover by classes. -/
theorem sum_cover {α β : Type*} (F : Finset α) (I : Finset β) (P : β → α → Prop)
    [∀ i, DecidablePred (P i)] (g : α → ℝ) (hg : ∀ p ∈ F, 0 ≤ g p)
    (hP : ∀ p ∈ F, ∃ i ∈ I, P i p) :
    ∑ p ∈ F, g p ≤ ∑ i ∈ I, ∑ p ∈ F.filter (P i), g p := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨i, hi, hPi⟩ := hP p hp
  have h0 : ∀ k ∈ I, 0 ≤ if P k p then g p else 0 := fun k _ => by
    split_ifs
    exacts [hg p hp, le_rfl]
  have h := Finset.single_le_sum h0 hi
  rwa [if_pos hPi] at h

/-! ## Two sums over the levels -/

theorem sum_main (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j * (2 * j + 1) ≤ 6 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j * (2 * j + 1) =
      6 - (1 / 2) ^ n * (4 * n + 6) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ (J + 1) * (4 * (J + 1 : ℕ) + 6) := by positivity
  linarith

theorem sum_eight (J : ℕ) : ∑ j ∈ Finset.range (J + 1), (8 : ℝ) ^ j ≤ 2 * 8 ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) < 8 ^ J := by positivity
    linarith

/-! ## The charts -/

variable {c : Consts} (S : Setup c)

theorem ρ_le_eps : S.ρ ≤ eps S.J := by
  have h : S.ρ < 16 * eps S.J ^ 4 := S.hi
  have h0 := eps_pos S.J
  have h1 := eps_le S.hJ
  have h2 : eps S.J ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ h0.le h1 3
  nlinarith

/-- All grain charts together. -/
theorem grain_sum : ∑ q : Sq S.J, ∑ p ∈ S.pts (Sum.inl q),
    ((S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p) ≤ 43200 / S.ρ := by
  have hρ := S.ρ_pos
  have h0 := eps_pos S.J
  have h1 := eps_le S.hJ
  have hlo : eps S.J ^ 4 ≤ S.ρ := S.lo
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
  have hval : ∀ q p, (S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p ≤ 72 * S.ρ := by
    intro q p
    show (8 * eps S.J ^ 2) ^ 2 + 8 * S.ρ * eps S.J ≤ _
    nlinarith
  have hq : ∀ q : Sq S.J, ∑ p ∈ S.pts (Sum.inl q),
      ((S.chart (Sum.inl q)).s p ^ 2 + (S.chart (Sum.inl q)).o p) ≤ 7200 * eps S.J ^ 2 / S.ρ := by
    intro q
    refine (Finset.sum_le_card_nsmul _ _ (72 * S.ρ) fun p _ => hval q p).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hcard q) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => hq q).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [show (6 : ℝ) * (2 ^ S.J * 2 ^ S.J) * (7200 * eps S.J ^ 2 / S.ρ) =
    43200 * (eps S.J * 2 ^ S.J) ^ 2 / S.ρ by ring, h2J]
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

/-- `D/ρ = 1/θ = (2/C')·4^j`. -/
theorem D_div (e : S.LowE) : S.D e / S.ρ = 2 / c.C' * 4 ^ e.1.level := by
  have hρ := S.ρ_pos
  have hC := c.hC'
  have hC0 : c.C' ≠ 0 := by linarith
  have h : S.D e / S.ρ = 1 / th c e.1 := by
    have := (th_pos c e.1).ne'
    simp only [Setup.D]; field_simp
  rw [h, th, one_div_pow]
  field_simp

theorem ρ_le_D (e : S.LowE) : S.ρ ≤ S.D e := by
  have h1 : th c e.1 ≤ c.θs := e.2
  rw [Setup.D, le_div_iff₀ (th_pos c e.1)]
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
    have h3 := D_div S x.1
    rw [div_eq_iff hρ.ne'] at h3
    have h4 : 2 / c.C' ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith [c.hC']) (by norm_num)]; linarith [c.hC']
    have h5 : (0 : ℝ) < 4 ^ x.1.1.level * S.ρ := by positivity
    have h6 : 2 ^ i * S.ρ ≤ 4 ^ x.1.1.level * S.ρ := by
      refine hi1.trans ((mp_le S x p).trans ?_)
      rw [h3, mul_assoc]; nlinarith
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
  have hlo : eps S.J ^ 4 ≤ S.ρ := S.lo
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

/-- `n_e ≤ 12 ε θ/ρ = 6 C' ε 4^{−j}/ρ`. -/
theorem n_le' (e : S.LowE) : ((S.W e).n : ℝ) ≤ 6 * c.C' * eps S.J * (1 / 4) ^ e.1.level / S.ρ := by
  have hρ := S.ρ_pos
  have hθ := th_pos c e.1
  have h1 := (S.n_le e).trans (len_le S.hJ e.1)
  have h0 := eps_pos S.J
  rw [le_div_iff₀ hρ]
  have h2 : S.D e * th c e.1 = S.ρ := div_mul_cancel₀ _ hθ.ne'
  have h3 := mul_le_mul_of_nonneg_right h1 hθ.le
  have h4 : 0.35 * (S.ρ * (S.W e).n) ≤ 4 * eps S.J * th c e.1 := by
    rw [← h2]; linarith
  have h5 : 0 < eps S.J * th c e.1 := by positivity
  have h6 : 6 * c.C' * eps S.J * (1 / 4) ^ e.1.level = 12 * (eps S.J * th c e.1) := by
    rw [th]; ring
  rw [h6]; linarith

/-- The constant of the main part. -/
def B₁ (c : Consts) : ℝ := 106920 * c.C' * c.C₄ ^ 2
/-- The constant of the remainder. -/
def B₂ (c : Consts) : ℝ := 768000000 / c.C' * (c.C₄ * c.K) ^ 2

theorem B₁_nonneg (c : Consts) : 0 ≤ B₁ c := by have := c.hC'; unfold B₁; positivity
theorem B₂_nonneg (c : Consts) : 0 ≤ B₂ c := by have := c.hC'; unfold B₂; positivity

/-- The bound for all lenses of one edge of level `j`. -/
def g (j : ℕ) : ℝ :=
  B₁ c * eps S.J * (1 / 4) ^ j * (2 * j + 1) / S.ρ + B₂ c * eps S.J * 4 ^ j

theorem g_nonneg (j : ℕ) : 0 ≤ g S j := by
  have := B₁_nonneg c; have := B₂_nonneg c; have := S.ρ_pos; have := eps_pos S.J
  unfold g; positivity

theorem edge_sum (e : S.LowE) : ∑ i : Fin (S.W e).n, ∑ p ∈ S.pts (Sum.inr ⟨e, i⟩),
    ((S.chart (Sum.inr ⟨e, i⟩)).s p ^ 2 + (S.chart (Sum.inr ⟨e, i⟩)).o p) ≤ g S e.1.level := by
  have hρ := S.ρ_pos
  have hC : 0 < c.C' := by linarith [c.hC']
  refine (Finset.sum_le_card_nsmul _ _ (17820 * c.C₄ ^ 2 * (2 * e.1.level + 1) +
    32000000 * (c.C₄ * c.K) ^ 2 * S.ρ * (S.D e / S.ρ) ^ 2) fun i _ => lens_sum S ⟨e, i⟩).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (n_le' S e) (by positivity)).trans (le_of_eq ?_)
  rw [D_div S e, g, B₁, B₂, one_div_pow]
  field_simp
  ring

theorem lenses_sum : ∑ e : S.LowE, ∑ i : Fin (S.W e).n, ∑ p ∈ S.pts (Sum.inr ⟨e, i⟩),
    ((S.chart (Sum.inr ⟨e, i⟩)).s p ^ 2 + (S.chart (Sum.inr ⟨e, i⟩)).o p) ≤
      (72 * B₁ c + 24 * B₂ c) / S.ρ := by
  have hρ := S.ρ_pos
  have h0 := eps_pos S.J
  have h1 := eps_le S.hJ
  have hhi : S.ρ < 16 * eps S.J ^ 4 := S.hi
  have h2J := eps_mul S.J
  have hB1 := B₁_nonneg c
  have hB2 := B₂_nonneg c
  refine (Finset.sum_le_sum fun e _ => edge_sum S e).trans
    ((S.sum_level_le (g_nonneg S)).trans ?_)
  have e1 : ∀ j : ℕ, (12 : ℝ) * 2 ^ j * 2 ^ S.J * g S j =
      12 * B₁ c / S.ρ * ((1 / 2) ^ j * (2 * j + 1)) + 12 * B₂ c * 8 ^ j := by
    intro j
    have a1 : (2 : ℝ) ^ j * (1 / 4) ^ j = (1 / 2) ^ j := by rw [← mul_pow]; norm_num
    have a2 : (2 : ℝ) ^ j * 4 ^ j = 8 ^ j := by rw [← mul_pow]; norm_num
    calc (12 : ℝ) * 2 ^ j * 2 ^ S.J * g S j
        = 12 * (eps S.J * 2 ^ S.J) * (B₁ c / S.ρ * ((2 ^ j * (1 / 4) ^ j) * (2 * j + 1)) +
            B₂ c * (2 ^ j * 4 ^ j)) := by unfold g; ring
      _ = _ := by rw [h2J, a1, a2]; ring
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_main S.J) (by positivity : 0 ≤ 12 * B₁ c / S.ρ)
  have h8 : (8 : ℝ) ^ S.J ≤ 1 / S.ρ := by
    have a1 : eps S.J ^ 3 * 8 ^ S.J = 1 := by
      have : (8 : ℝ) ^ S.J = (2 ^ S.J) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, ← mul_pow, h2J, one_pow]
    rw [le_div_iff₀ hρ]
    have a2 : (0 : ℝ) < 8 ^ S.J := by positivity
    have a3 : 8 ^ S.J * S.ρ ≤ 8 ^ S.J * (16 * eps S.J ^ 4) :=
      mul_le_mul_of_nonneg_left hhi.le a2.le
    have a4 : (8 : ℝ) ^ S.J * (16 * eps S.J ^ 4) = 16 * eps S.J := by
      linear_combination 16 * eps S.J * a1
    linarith
  have h4 := mul_le_mul_of_nonneg_left ((sum_eight S.J).trans
    (mul_le_mul_of_nonneg_left h8 (by norm_num))) (by positivity : 0 ≤ 12 * B₂ c)
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  ring

end Strain

/-- **(c) The strain sum.** -/
theorem strainProp : StrainProp := by
  intro c
  refine ⟨43200 + (72 * Strain.B₁ c + 24 * Strain.B₂ c), 0, ?_, fun S _ => ?_⟩
  · have := Strain.B₁_nonneg c; have := Strain.B₂_nonneg c; positivity
  · rw [S.sum_split, add_div]
    exact add_le_add (Strain.grain_sum S) (Strain.lenses_sum S)

end Paper3.SqrtUpper.A3
