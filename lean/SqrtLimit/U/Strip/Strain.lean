import SqrtLimit.U.Strip.Cells
import SqrtUpper.A.Strain

/-!
# Strips, part 8: the strain sum of one side

Per segment: `≤ 4mℓ/ρ` lenses with `Σ (s² + o) ≤ C C₄² (1 + log (1/m)) + C r⁴/m²` each; the lattices of the segments and of `G`
have strain `O(r)`, which goes to `0`.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.A3.Strain (lat_sep card_rect sum_cover)
open Paper3.SqrtUpper.P1 (Frame rad)

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

/-- The summand. -/
def term (κ : S.ι) (p : ℂ) : ℝ := (S.chart κ).s p ^ 2 + (S.chart κ).o p

theorem ρ_le_r2 : S.ρ ≤ S.r ^ 2 := by
  have := S.W_le; have := S.W_pos; have := S.H_pos; have := S.ρ_pos; linarith

theorem H_div : S.H / S.ρ = 1 / S.m := by
  have := S.ρ_pos.ne'; have := S.m_pos.ne'
  rw [H]; field_simp

theorem inv_m_ge : 200 ≤ 1 / S.m := by
  rw [le_div_iff₀ S.m_pos]; linarith [S.m_le]

/-! ## The lattices of the segments and of `G` -/

theorem win_sum (i : S.GI) : ∑ p ∈ S.pts (Sum.inl i), S.term (Sum.inl i) p ≤ 576 * S.r ^ 4 / S.m * (S.ℓ / S.ρ) := by
  have hρ := S.ρ_pos
  have hr2 := S.ρ_le_r2
  have hr := S.r2_le
  have hH := S.H_ge
  have hℓ := S.ℓ_ge
  have hmem : ∀ p ∈ S.pts (Sum.inl i), S.o i.1 + S.a i.1 * p ∈ S.Dw i := by
    intro p hp
    obtain ⟨Z, hZ, hg⟩ := (S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p)
    have : S.o i.1 + S.a i.1 * p = Z := by
      rw [← hg]
      show S.o i.1 + S.a i.1 * (conj (S.a i.1) * (Z - S.o i.1)) = Z
      linear_combination (Z - S.o i.1) * S.unit_mul i.1
    rw [this]; exact hZ
  have hcard := card_rect hρ (S.pts (Sum.inl i)) (fun p => S.o i.1 + S.a i.1 * p) (a := S.Xr - 10 * S.ρ) (b := S.Yb i.1)
    (X := 11 * S.H) (Y := S.ℓ) (by linarith) (by linarith)
    (fun p hp q hq hne => by
      have := lat_sep S.hA (S.mem_pts.mp hp).1 (S.mem_pts.mp hq).1 hne
      have e : S.o i.1 + S.a i.1 * p - (S.o i.1 + S.a i.1 * q) = S.a i.1 * (p - q) := by ring
      have h3 : S.ρ ≤ ‖p - q‖ := this
      show S.ρ ≤ 11 / 10 * ‖S.o i.1 + S.a i.1 * p - (S.o i.1 + S.a i.1 * q)‖
      rw [e, norm_mul, S.norm_a, one_mul]; linarith)
    (fun p hp => by
      have := (hmem p hp).1
      have := S.Xw_facts.1
      constructor <;> linarith [(hmem p hp).1.1, (hmem p hp).1.2])
    (fun p hp => by constructor <;> linarith [(hmem p hp).2.1.1, (hmem p hp).2.1.2])
  have hval : ∀ p, S.term (Sum.inl i) p ≤ 8 * S.r ^ 4 := by
    intro p
    show (2 * S.r ^ 4) ^ 2 + 4 * S.r ^ 2 * S.ρ ≤ _
    have h4 : S.r ^ 4 ≤ 1 := by nlinarith [sq_nonneg S.r]
    nlinarith [sq_nonneg S.r, mul_le_mul_of_nonneg_left hr2 (sq_nonneg S.r), mul_nonneg (sq_nonneg (S.r ^ 2)) (sub_nonneg.mpr h4)]
  refine (Finset.sum_le_card_nsmul _ _ (8 * S.r ^ 4) fun p _ => hval p).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((S.pts (Sum.inl i)).card : ℝ) ≤ 72 * (1 / S.m) * (S.ℓ / S.ρ) := by
    refine hcard.trans ?_
    have h1 : 2 * (11 * S.H) / S.ρ + 2 ≤ 24 * (1 / S.m) := by
      rw [show 2 * (11 * S.H) / S.ρ = 22 * (S.H / S.ρ) by ring, S.H_div]
      linarith [S.inv_m_ge]
    have h2 : 14 ≤ S.ℓ / S.ρ := by rw [le_div_iff₀ hρ]; exact hℓ
    have h3 : 2 * S.ℓ / S.ρ + 2 ≤ 3 * (S.ℓ / S.ρ) := by
      rw [show 2 * S.ℓ / S.ρ = 2 * (S.ℓ / S.ρ) by ring]; linarith
    refine (mul_le_mul h1 h3 (by rw [show 2 * S.ℓ / S.ρ = 2 * (S.ℓ / S.ρ) by ring]; linarith) (by linarith [S.inv_m_ge])).trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

theorem G_sum : ∑ p ∈ S.pts (Sum.inr (Sum.inr ())), S.term (Sum.inr (Sum.inr ())) p ≤
    2352 * S.r ^ 3 * (S.W / S.ρ) * (2 * (S.T / S.ρ) + 42) := by
  classical
  have hρ := S.ρ_pos
  have hr2 := S.ρ_le_r2
  have hr := S.r2_le
  have hr0 := S.r_pos
  have hr1 := S.r_le
  have hH := S.H_ge
  have hW := S.W_pos
  have hT0 : 0 ≤ S.T := by linarith [S.Yb_ge 0, S.Yb_le (Nat.zero_le S.J)]
  have hex : ∀ p ∈ S.pts (Sum.inr (Sum.inr ())), ∃ Z ∈ S.DG, Tr.Tf S.F S.G Z = p := by
    intro p hp
    obtain ⟨Z, hZ, hg⟩ := (S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p)
    exact ⟨Z, hZ, hg⟩
  choose! f hfD hfT using hex
  have hbox : ∀ p ∈ S.pts (Sum.inr (Sum.inr ())), f p ∈ S.Box := fun p hp =>
    S.Dom_box (Sum.inr (Sum.inr ())) (hfD p hp)
  have hcard := card_rect hρ (S.pts (Sum.inr (Sum.inr ()))) f (a := S.Xw) (b := -(10 * S.ρ))
    (X := 3 * S.W) (Y := S.T + 20 * S.ρ) (by linarith) (by linarith)
    (fun p hp q hq hne => by
      have h1 : S.ρ ≤ ‖p - q‖ := lat_sep S.hA (S.mem_pts.mp hp).1 (S.mem_pts.mp hq).1 hne
      obtain ⟨b1, b2, b3⟩ := S.Tf_bounds (hbox p hp)
      obtain ⟨c1, c2, c3⟩ := S.Tf_bounds (hbox q hq)
      rw [hfT p hp] at b1 b2 b3
      rw [hfT q hq] at c1 c2 c3
      have e : ∀ w : ℂ, wallChart S.G (Complex.I * w) = S.G.Ψ w := fun w => by
        rw [wallChart, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      have h2 := wall_lower S.G (Z := Complex.I * p) (Z' := Complex.I * q)
        (by rw [Complex.I_mul_re, abs_neg]; linarith) (by rw [Complex.I_mul_re, abs_neg]; linarith)
        (by rw [Complex.I_mul_im, Complex.I_mul_im]; linarith [abs_sub p.re q.re])
      rw [e, e, b1, c1, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at h2
      have h3 := wall_upper S.F (Z := f p) (Z' := f q) (by linarith [(hbox p hp).1]) (by linarith [(hbox q hq).1])
      linarith [norm_nonneg (f p - f q)])
    (fun p hp => by
      have h1 := (hfD p hp).1
      have h2 := (abs_le.mp S.Xw_facts.2.2).1
      constructor <;> linarith [h1.1, h1.2])
    (fun p hp => by
      have h1 := (hfD p hp).2.1
      constructor <;> linarith [h1.1, h1.2])
  have hval : ∀ p, S.term (Sum.inr (Sum.inr ())) p ≤ 336 * S.r ^ 3 := by
    intro p
    show (18 * S.r ^ 2) ^ 2 + 12 * S.ρ * S.r ≤ _
    have h4 : S.r ^ 4 ≤ S.r ^ 3 := by nlinarith [pow_pos hr0 3]
    have h5 := mul_le_mul_of_nonneg_right hr2 hr0.le
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ (336 * S.r ^ 3) fun p _ => hval p).trans ?_
  rw [nsmul_eq_mul]
  have hw : 2 ≤ S.W / S.ρ := by rw [le_div_iff₀ hρ]; linarith
  have hc : ((S.pts (Sum.inr (Sum.inr ()))).card : ℝ) ≤ 7 * (S.W / S.ρ) * (2 * (S.T / S.ρ) + 42) := by
    refine hcard.trans ?_
    have h1 : 2 * (3 * S.W) / S.ρ + 2 ≤ 7 * (S.W / S.ρ) := by
      rw [show 2 * (3 * S.W) / S.ρ = 6 * (S.W / S.ρ) by ring]; linarith
    have h2 : 2 * (S.T + 20 * S.ρ) / S.ρ + 2 = 2 * (S.T / S.ρ) + 42 := by field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

/-! ## One lens -/

/-- The preimage `z_p = T⁻¹(a p)` of the lattice point `p`. -/
def zp (x : S.LensIx) (p : ℂ) : ℂ := ((S.L x).nearId S.params).inv (S.a x.1.1 * p)

/-- The distance of `z_p` to the nearest core. -/
def mp (x : S.LensIx) (p : ℂ) : ℝ := gapDist (S.L x).y₀ (S.L x).y₁ (S.zp x p).im

abbrev κl (x : S.LensIx) : S.ι := Sum.inr (Sum.inl x)

theorem mem_W {x : S.LensIx} {p : ℂ} (hp : p ∈ S.pts (S.κl x)) : p ∈ (S.L x).W (S.a x.1.1) :=
  S.lens_W x ((S.mem_pts.mp hp).2 (P1.self_mem_hexAt _ p))

theorem zp_mem {x : S.LensIx} {p : ℂ} (hp : p ∈ S.pts (S.κl x)) : S.zp x p ∈ (S.L x).Vo :=
  (S.L x).inv_mem_Vo S.params (S.mem_W hp)

theorem zp_sep {x : S.LensIx} {p q : ℂ} (hp : p ∈ S.pts (S.κl x)) (hq : q ∈ S.pts (S.κl x))
    (hne : p ≠ q) : S.ρ ≤ 11 / 10 * ‖S.zp x p - S.zp x q‖ := by
  have h1 : S.ρ ≤ ‖p - q‖ := lat_sep S.hA (S.mem_pts.mp hp).1 (S.mem_pts.mp hq).1 hne
  have hsub := (S.L x).Vo_sub_Vb S.params
  have h2 := ((S.L x).nearId S.params).dist_le (hsub (S.zp_mem hp)) (hsub (S.zp_mem hq))
  have e : ∀ p ∈ S.pts (S.κl x), (S.L x).T (S.zp x p) = S.a x.1.1 * p := fun p hp =>
    ((S.L x).nearId S.params).apply_inv ((S.L x).W_sub_U S.params _ (S.mem_W hp))
  rw [e p hp, e q hq, ← mul_sub, norm_mul, S.norm_a, one_mul] at h2
  exact h1.trans h2

theorem D_div : S.D / S.ρ = 5 / 7 * (1 / S.m) := by rw [S.D_eq, mul_div_assoc, S.H_div]

theorem mp_le (x : S.LensIx) (p : ℂ) : S.mp x p ≤ 8 * S.D := by
  have h1 := (S.L x).gap_le (S.zp x p).im
  have h2 := (S.L x).span
  unfold mp; linarith

/-- The number of lattice points of a lens. -/
theorem card_lens (x : S.LensIx) : ((S.pts (S.κl x)).card : ℝ) ≤ 205 * (1 / S.m) ^ 2 := by
  have hρ := S.ρ_pos
  have hD := S.D_pos
  have h := card_rect hρ (S.pts (S.κl x)) (S.zp x) (a := -(2.4 * S.D)) (b := (S.L x).y₀)
    (X := 4.8 * S.D) (Y := 16 * S.D) (by positivity) (by positivity)
    (fun p hp q hq hne => S.zp_sep hp hq hne)
    (fun p hp => by
      have h1 := (S.zp_mem hp).1
      have h2 : gapDist (S.L x).y₀ (S.L x).y₁ (S.zp x p).im ≤ _ := S.mp_le x p
      have h3 : |(S.zp x p).re| ≤ 2.4 * S.D := by linarith
      rw [abs_le] at h3
      constructor <;> linarith [h3.1, h3.2])
    (fun p hp => by
      have h1 := (S.L x).im_mem S.params ((S.L x).Vo_sub_Vb S.params (S.zp_mem hp))
      have h2 := (S.L x).span
      constructor <;> linarith [h1.1, h1.2])
  refine h.trans ?_
  have h3 := S.inv_m_ge
  rw [show 2 * (4.8 * S.D) / S.ρ = 9.6 * (S.D / S.ρ) by ring,
    show 2 * (16 * S.D) / S.ρ = 32 * (S.D / S.ρ) by ring, S.D_div]
  nlinarith

/-- The dyadic shell `2^i ρ ≤ m < 2^{i+1} ρ`. -/
def Shell (x : S.LensIx) (i : ℕ) (p : ℂ) : Prop :=
  2 ^ i * S.ρ ≤ S.mp x p ∧ S.mp x p < 2 * 2 ^ i * S.ρ

open Classical in
/-- The number of lattice points of a shell. -/
theorem card_shell (x : S.LensIx) (i : ℕ) :
    (((S.pts (S.κl x)).filter (S.Shell x i)).card : ℝ) ≤ 36 * 4 ^ i := by
  have hρ := S.ρ_pos
  set M : ℝ := 2 ^ i with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM4 : (4 : ℝ) ^ i = M ^ 2 := by rw [hM, ← pow_mul, mul_comm, pow_mul]; norm_num
  set F := (S.pts (S.κl x)).filter (S.Shell x i) with hF
  have half : ∀ (G : Finset ℂ) (b : ℝ), G ⊆ F →
      (∀ p ∈ G, b ≤ (S.zp x p).im ∧ (S.zp x p).im ≤ b + M * S.ρ) → (G.card : ℝ) ≤ 18 * M ^ 2 := by
    intro G b hG him
    have hG' : ∀ p ∈ G, p ∈ S.pts (S.κl x) ∧ S.Shell x i p := fun p hp =>
      Finset.mem_filter.mp (hG hp)
    have h := card_rect hρ G (S.zp x) (a := -(0.6 * (M * S.ρ))) (b := b)
      (X := 1.2 * (M * S.ρ)) (Y := M * S.ρ) (by positivity) (by positivity)
      (fun p hp q hq hne => S.zp_sep (hG' p hp).1 (hG' q hq).1 hne)
      (fun p hp => by
        have h1 := (S.zp_mem (hG' p hp).1).1
        have h2 : gapDist (S.L x).y₀ (S.L x).y₁ (S.zp x p).im < _ := (hG' p hp).2.2
        have h3 : |(S.zp x p).re| ≤ 0.6 * (M * S.ρ) := by linarith
        rw [abs_le] at h3
        constructor <;> linarith [h3.1, h3.2])
      him
    refine h.trans ?_
    have e1 : 2 * (1.2 * (M * S.ρ)) / S.ρ = 2.4 * M := by field_simp; norm_num
    have e2 : 2 * (M * S.ρ) / S.ρ = 2 * M := by field_simp
    rw [e1, e2]
    nlinarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
    (fun p => (S.zp x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (S.zp x p).im)
  have hsh : ∀ p ∈ F, S.Shell x i p := fun p hp => (Finset.mem_filter.mp hp).2
  have h1 := half _ ((S.L x).y₀ + M * S.ρ) (Finset.filter_subset
    (fun p => (S.zp x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (S.zp x p).im) F) (fun p hp => by
      obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
      have hs := hsh p hpF
      rw [Shell, mp, gapDist, min_eq_left hle] at hs
      constructor <;> linarith [hs.1, hs.2])
  have h2 := half _ ((S.L x).y₁ - 2 * M * S.ρ) (Finset.filter_subset
    (fun p => ¬ ((S.zp x p).im - (S.L x).y₀ ≤ (S.L x).y₁ - (S.zp x p).im)) F) (fun p hp => by
      obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
      have hs := hsh p hpF
      rw [Shell, mp, gapDist, min_eq_right (not_le.mp hle).le] at hs
      constructor <;> linarith [hs.1, hs.2])
  rw [hM4, ← hsplit]
  push_cast
  linarith

/-- `ρ/w` at the lattice point `p`. -/
def uu (x : S.LensIx) (p : ℂ) : ℝ := S.ρ / |(S.L x).w (S.zp x p)|

theorem uu_sq_le {x : S.LensIx} {p : ℂ} {i : ℕ} (hp : p ∈ S.pts (S.κl x))
    (hs : S.Shell x i p) : S.uu x p ^ 2 ≤ 9 / 4 ^ i := by
  have hρ := S.ρ_pos
  have hz := (S.L x).Vo_sub_Vb S.params (S.zp_mem hp)
  have hw := (S.L x).w_pos S.params hz
  have h1 : S.mp x p / 3 ≤ (S.L x).w (S.zp x p) := (S.L x).wlo _ ((S.L x).sub hz)
  have h2 := hs.1
  have hM : (0 : ℝ) < 2 ^ i := by positivity
  have h3 : S.uu x p ≤ 3 / 2 ^ i := by
    rw [uu, abs_of_pos hw, div_le_div_iff₀ hw hM]; linarith
  have h4 : 0 ≤ S.uu x p := by unfold uu; positivity
  refine (pow_le_pow_left₀ h4 h3 2).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm i, pow_mul]; norm_num

/-- `i ≤ 4 (1 + log(1/m)) − 1` as soon as `2^i ≤ 6/m`. -/
theorem shells_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {i : ℕ} (h : (2 : ℝ) ^ i ≤ 6 * (1 / m)) :
    (i : ℝ) + 1 ≤ 4 * (1 + log (1 / m)) := by
  have h1 := Real.log_le_log (by positivity) h
  have hi : 1 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h0 : 0 ≤ log (1 / m) := Real.log_nonneg hi
  have h6 : log 6 ≤ 3 * log 2 := by
    rw [show 3 * log 2 = log (2 ^ 3) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h3 : 0.69 * (i : ℝ) ≤ i * log 2 := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  nlinarith

/-- The main part of one lens. -/
theorem uu_sum (x : S.LensIx) :
    ∑ p ∈ S.pts (S.κl x), S.uu x p ^ 2 ≤ 1296 * (1 + log (1 / S.m)) := by
  classical
  have hρ := S.ρ_pos
  have hm := S.m_pos
  have hm1 : S.m ≤ 1 := by linarith [S.m_le]
  -- the number of shells
  set n := ⌊4 * (1 + log (1 / S.m))⌋₊ with hn
  have hL0 : 0 ≤ log (1 / S.m) := Real.log_nonneg (by linarith [S.inv_m_ge])
  have hcov : ∀ p ∈ S.pts (S.κl x), ∃ i ∈ Finset.range n, S.Shell x i p := by
    intro p hp
    have h1 : (C₃ + 20) * S.ρ < S.mp x p := (S.zp_mem hp).2
    have h2 : 1 ≤ S.mp x p / S.ρ := by
      rw [le_div_iff₀ hρ]; nlinarith [S.hC₃]
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h2 (by norm_num : (1 : ℝ) < 2)
    have hi3 : (2 : ℝ) ^ i ≤ 6 * (1 / S.m) := by
      refine hi1.trans ?_
      have h3 : S.mp x p / S.ρ ≤ 8 * S.D / S.ρ := div_le_div_of_nonneg_right (S.mp_le x p) hρ.le
      rw [mul_div_assoc, S.D_div] at h3
      have : 0 < 1 / S.m := by positivity
      linarith
    rw [le_div_iff₀ hρ] at hi1
    rw [div_lt_iff₀ hρ, pow_succ] at hi2
    refine ⟨i, ?_, hi1, by linarith⟩
    rw [Finset.mem_range, hn, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast
    exact shells_le hm hm1 hi3
  refine (sum_cover _ _ (S.Shell x) _ (fun p _ => sq_nonneg _) hcov).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 324 fun i _ => ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ (9 / 4 ^ i) fun p hp => ?_).trans ?_
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact S.uu_sq_le hp1 hp2
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (S.card_shell x i) (by positivity)).trans (le_of_eq ?_)
      have : (4 : ℝ) ^ i ≠ 0 := by positivity
      field_simp; norm_num
  · rw [nsmul_eq_mul, Finset.card_range]
    have := Nat.floor_le (by positivity : 0 ≤ 4 * (1 + log (1 / S.m)))
    rw [← hn] at this
    linarith

/-- One term of a lens. -/
theorem term_le (x : S.LensIx) (p : ℂ) :
    S.term (S.κl x) p ≤ 39 * C₄ ^ 2 * S.uu x p ^ 2 + 38 * S.r ^ 4 := by
  have hρ := S.ρ_pos
  have hr := S.r2_le
  have hr2 := S.ρ_le_r2
  have h4 := S.hC₄
  set u := S.uu x p with hu
  have e1 : (S.chart (S.κl x)).s p = 4 * C₄ * (u + 0) + 4 * (S.r ^ 2) ^ 2 := rfl
  have e2 : (S.chart (S.κl x)).o p = 6 * S.r ^ 2 * S.ρ + 7 * C₄ * u ^ 2 := by
    have : (S.chart (S.κl x)).o p =
        S.ρ * (6 * S.r ^ 2 + 7 * C₄ * (S.ρ / |(S.L x).w (S.zp x p)| ^ 2 + 0)) := rfl
    rw [this, hu, uu, div_pow]; ring
  rw [term, e1, e2, add_zero]
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
  have b1 := hsq (4 * C₄ * u) (4 * (S.r ^ 2) ^ 2)
  have b2 : C₄ * u ^ 2 ≤ C₄ ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  have h0 := sq_nonneg S.r
  have b3 : (S.r ^ 2) ^ 4 ≤ (S.r ^ 2) ^ 2 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
  have b4 : S.r ^ 2 * S.ρ ≤ S.r ^ 2 * S.r ^ 2 := mul_le_mul_of_nonneg_left hr2 h0
  nlinarith

/-- One lens. -/
theorem lens_sum (x : S.LensIx) :
    ∑ p ∈ S.pts (S.κl x), S.term (S.κl x) p ≤
      50544 * C₄ ^ 2 * (1 + log (1 / S.m)) + 7790 * S.r ^ 4 * (1 / S.m) ^ 2 := by
  refine (Finset.sum_le_sum fun p _ => S.term_le x p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (S.uu_sum x) (by positivity : 0 ≤ 39 * C₄ ^ 2)
  have h2 := mul_le_mul_of_nonneg_right (S.card_lens x) (by positivity : 0 ≤ 38 * S.r ^ 4)
  linarith

/-- The number of lenses of a segment: `n ≤ 4mℓ/ρ`. -/
theorem n_le (i : S.GI) : ((S.wl i).n : ℝ) ≤ 4 * S.m * (S.ℓ / S.ρ) := by
  have hρ := S.ρ_pos
  have hm := S.m_pos
  have h : 0.35 * S.D * (S.wl i).n ≤ S.ℓ - 10 * S.ρ := (S.wl i).n_le
  have h2 : 4 * S.m * S.D = 20 / 7 * S.ρ := by rw [S.D_eq, H]; field_simp; ring
  have h3 : S.ρ * (S.wl i).n ≤ 4 * S.m * S.ℓ := by
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * S.m)
    have e : 4 * S.m * (0.35 * S.D * (S.wl i).n) = 0.35 * (4 * S.m * S.D) * (S.wl i).n := by ring
    rw [e, h2] at this
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hρ]; linarith

/-- **The strain sum of one side.** -/
theorem strain_sum : ∑ κ, ∑ p ∈ S.pts κ, S.term κ p ≤
    S.T / S.ρ * (202176 * C₄ ^ 2 * hRS S.m + 31736 * S.r ^ 4 / S.m) +
      2352 * S.r ^ 3 * (S.W / S.ρ) * (2 * (S.T / S.ρ) + 42) := by
  classical
  have hρ := S.ρ_pos
  have hm := S.m_pos
  have hℓ : 0 < S.ℓ / S.ρ := div_pos (by linarith [S.ℓ_ge]) hρ
  have hL0 : 0 ≤ log (1 / S.m) := Real.log_nonneg (by linarith [S.inv_m_ge])
  have e : ∑ κ, ∑ p ∈ S.pts κ, S.term κ p =
      ∑ i : S.GI, (∑ p ∈ S.pts (Sum.inl i), S.term (Sum.inl i) p +
        ∑ k : Fin (S.wl i).n, ∑ p ∈ S.pts (S.κl ⟨i, k⟩), S.term (S.κl ⟨i, k⟩) p) +
      ∑ p ∈ S.pts (Sum.inr (Sum.inr ())), S.term (Sum.inr (Sum.inr ())) p := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_add_distrib, add_assoc]
    congr 2
    exact Fintype.sum_unique _
  rw [e]
  refine add_le_add ?_ S.G_sum
  have hseg : ∀ i : S.GI, (∑ p ∈ S.pts (Sum.inl i), S.term (Sum.inl i) p +
        ∑ k : Fin (S.wl i).n, ∑ p ∈ S.pts (S.κl ⟨i, k⟩), S.term (S.κl ⟨i, k⟩) p) ≤
      S.ℓ / S.ρ * (202176 * C₄ ^ 2 * hRS S.m + 31736 * S.r ^ 4 / S.m) := by
    intro i
    have h1 := S.win_sum i
    have h2 := Finset.sum_le_card_nsmul Finset.univ
      (fun k : Fin (S.wl i).n => ∑ p ∈ S.pts (S.κl ⟨i, k⟩), S.term (S.κl ⟨i, k⟩) p) _ fun k _ => S.lens_sum ⟨i, k⟩
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
    have h3 := mul_le_mul_of_nonneg_right (S.n_le i)
      (by positivity : 0 ≤ 50544 * C₄ ^ 2 * (1 + log (1 / S.m)) + 7790 * S.r ^ 4 * (1 / S.m) ^ 2)
    refine (add_le_add h1 (h2.trans h3)).trans (le_of_eq ?_)
    rw [hRS]; field_simp; ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hseg i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]
  have hcard : (Fintype.card S.GI : ℝ) ≤ S.J := by
    have := Fintype.card_subtype_le (fun i : Fin S.J => ¬ S.bad i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hJ : (S.J : ℝ) * (S.ℓ / S.ρ) ≤ S.T / S.ρ := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ]
    linarith [S.Y_end, S.Y0_ge]
  have hh : 0 ≤ 202176 * C₄ ^ 2 * hRS S.m + 31736 * S.r ^ 4 / S.m := by
    have : 0 ≤ hRS S.m := mul_nonneg hm.le (by linarith)
    positivity
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard hℓ.le).trans hJ) hh

end Side

end Paper3.SqrtLimit.U.StripAux
