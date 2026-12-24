import SqrtLimit.U.Strip.Blocks

/-!
# Strips, part 13: the joints of the copies, and the number of bad windows

Between the two sides the copies cover everything except the strips of height `4√A` at their two ends (`Block.S_core`).
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-- The third term of the tolerance. -/
def tl3 (b : Block) : ℝ := (b.bad.card * b.R + (b.xr - b.xl)) / (b.m * b.len)

/-- The points between the two sides that lie in no copy. -/
def Mid (b : Block) (A : ℝ) (F : Frame) (t₀ T : ℝ) (k : ℕ) : Set Point :=
  {P | ∃ Z : ℂ, (√A * b.xl + 2 * √A ≤ Z.re ∧ Z.re ≤ √A * b.xr - 2 * √A) ∧ (0 ≤ Z.im ∧ Z.im ≤ T) ∧
    (P : Space) = wallChart (shiftF F t₀) Z ∧ P ∉ Bl b F A t₀ k}

/-- `k copies` of bad windows. -/
theorem nbad_le (b : Block) (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i < k * b.win, f i < k * b.win)
    (hinj : ∀ i < k * b.win, ∀ i' < k * b.win, f i = f i' → i = i') :
    nbad (fun i => vw b (f i) ∈ b.bad) (k * b.win) ≤ k * b.bad.card := by
  classical
  unfold nbad
  have h : (Finset.univ.filter fun i : Fin (k * b.win) => vw b (f i) ∈ b.bad).card ≤
      (Finset.range k ×ˢ b.bad).card := by
    refine Finset.card_le_card_of_injOn (fun i => (f i / b.win, vw b (f i))) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hi'⟩)
      exact (Nat.div_lt_iff_lt_mul b.win_pos).mpr (hf i i.isLt)
    · intro i _ i' _ hii
      simp only [Prod.mk.injEq] at hii
      have h2 : f i % b.win = f i' % b.win := congrArg Fin.val hii.2
      have h3 : f i = f i' := by
        rw [← Nat.div_add_mod (f i) b.win, ← Nat.div_add_mod (f i') b.win, hii.1, h2]
      exact Fin.ext (hinj i i.isLt i' i'.isLt h3)
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((Finset.univ.filter fun i : Fin (k * b.win) => vw b (f i) ∈ b.bad).card : ℝ) ≤ ((k * b.bad.card : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  convert h' using 3
  ext i; simp

/-- The number of copies. -/
theorem k_len {b : Block} {A T : ℝ} {k : ℕ} (hA : 0 < A) (hk : Tau b A k ≤ T) : k * b.len ≤ 108 / 100 * (T / rhoOf A) := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  have hl : 0 < b.len := by linarith [len_ge b, b.R_ge]
  have h0 : (0 : ℝ) ≤ k * b.len := by positivity
  rw [mul_div_assoc', le_div_iff₀ hρ]
  have h1 := mul_le_mul_of_nonneg_left l2 h0
  unfold Tau at hk
  linarith [show (k : ℝ) * b.len * (108 / 100 * √A) = 108 / 100 * (k * (b.len * √A)) by ring]

/-- The joints. -/
theorem mid_sub {b : Block} {A : ℝ} {F : Frame} {t₀ T : ℝ} {k : ℕ} (hA : 0 < A) (hT : T ≤ 1 / 10)
    (hk : Tau b A k ≤ T) (hx : (|b.xl| + |b.xr|) * rhoOf A ≤ 1 / 100) {cY : ℝ} (hY : T - Tau b A k ≤ cY * rhoOf A) :
    Mid b A F t₀ T k ⊆ (⋃ c : Fin k, bx (shiftF F t₀) (√A * b.xl) (Tau b A c) ((b.xr - b.xl) * rhoOf A) (4 * rhoOf A) ∪
        bx (shiftF F t₀) (√A * b.xl) (Tau b A (c + 1) - 4 * √A) ((b.xr - b.xl) * rhoOf A) (4 * rhoOf A)) ∪
      (bx (shiftF F t₀) (√A * b.xl) 0 ((b.xr - b.xl) * rhoOf A) (10 * rhoOf A) ∪
        bx (shiftF F t₀) (√A * b.xl) (Tau b A k) ((b.xr - b.xl) * rhoOf A) (cY * rhoOf A)) := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  have hxx := b.xl_lt
  rintro P ⟨Z, ⟨h1, h2⟩, ⟨h3, h4⟩, hP, hPB⟩
  have hw := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ b.xr - b.xl)
  have hre : √A * b.xl ≤ Z.re ∧ Z.re ≤ √A * b.xl + (b.xr - b.xl) * rhoOf A := ⟨by linarith, by linarith⟩
  have hT0 : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
  by_cases c1 : Z.im ≤ 10 * rhoOf A
  · exact Or.inr (Or.inl ⟨Z, hre, ⟨h3, by linarith⟩, hP⟩)
  by_cases c2 : Tau b A k ≤ Z.im
  · exact Or.inr (Or.inr ⟨Z, hre, ⟨c2, by linarith⟩, hP⟩)
  push Not at c1 c2
  obtain ⟨c, hc, d1, d2⟩ := Defect.exists_step (Tau b A) k (by rw [hT0]; exact c1.le) c2
  left
  refine mem_iUnion.mpr ⟨⟨c, hc⟩, ?_⟩
  by_cases e1 : Z.im ≤ Tau b A c + 4 * √A
  · exact Or.inl ⟨Z, hre, ⟨d1, by show Z.im ≤ Tau b A c + 4 * rhoOf A; linarith⟩, hP⟩
  by_cases e2 : Tau b A (c + 1) - 4 * √A ≤ Z.im
  · exact Or.inr ⟨Z, hre, ⟨e2, by show Z.im ≤ Tau b A (c + 1) - 4 * √A + 4 * rhoOf A; linarith⟩, hP⟩
  push Not at e1 e2
  exfalso
  apply hPB
  have hsx : |Z.re| ≤ 1 / 50 := by
    have a1 : √A * |b.xl| ≤ |b.xl| * rhoOf A := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
    have a2 : √A * |b.xr| ≤ |b.xr| * rhoOf A := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left (neg_abs_le b.xl) l0.le
    have a4 := mul_le_mul_of_nonneg_left (le_abs_self b.xr) l0.le
    have a5 : 0 ≤ |b.xl| * rhoOf A := by positivity
    have a6 : 0 ≤ |b.xr| * rhoOf A := by positivity
    rw [abs_le]; constructor <;> linarith
  have hsy : |Z.im| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [mem_Bl hA hT hk hc hP hsx hsy (by linarith) (by linarith)]
  have f1 : ((Z - (Tau b A c : ℂ) * Complex.I) / (√A : ℂ)).im = (Z.im - Tau b A c) / √A := by
    rw [Complex.div_ofReal_im]; simp
  have f2 : ((Z - (Tau b A c : ℂ) * Complex.I) / (√A : ℂ)).re = Z.re / √A := by
    rw [Complex.div_ofReal_re]; simp
  rw [tau_succ hA, Block.len] at e2
  refine b.S_core _ ?_ ?_ ?_ ?_
  · rw [f2, le_div_iff₀ l0]; linarith
  · rw [f2, div_le_iff₀ l0]; linarith
  · rw [f1, le_div_iff₀ l0]; linarith
  · rw [f1, div_le_iff₀ l0]; linarith

/-- Collecting the covering numbers of the joints. -/
theorem mid_arith (b : Block) {k t cY L : ℝ} (ht0 : 0 ≤ t) (hkl : k * b.len ≤ 108 / 100 * t) (hcY : 0 ≤ cY)
    (hL : 0 ≤ L) :
    k * (20 * (b.xr - b.xl) + 40 * √b.len) + (t + 1) * (2 * (b.xr - b.xl) / b.len ^ 2 + 2 / b.len) +
        (2 * (b.xr - b.xl) + 1) * (4 * (1 + L)) +
      ((b.xr - b.xl + 1) * (10 + 1) * (4 * (1 + L)) + (b.xr - b.xl + 1) * (cY + 1) * (4 * (1 + L))) ≤
    t * (44 * (1 / (b.m ^ 4 * √b.R) + tl3 b)) +
      ((3 * (b.xr - b.xl) + 1) + (b.xr - b.xl + 1) * (cY + 12)) * 4 * (1 + L) := by
  have hxx := b.xl_lt
  have hR := b.R_ge
  have hl := len_ge b
  have hl0 : 0 < b.len := by linarith
  have hm := b.m_pos
  obtain ⟨v, hv⟩ : ∃ v, v = b.xr - b.xl := ⟨_, rfl⟩
  have hv4 : 4 ≤ v := by linarith
  have hsl : 0 < √b.len := sqrt_pos.mpr hl0
  have hsl2 : √b.len * √b.len = b.len := Real.mul_self_sqrt hl0.le
  have hsR : 0 < √b.R := sqrt_pos.mpr (by linarith)
  have hsRl : √b.R ≤ √b.len := Real.sqrt_le_sqrt hl
  have hm4 : (1 : ℝ) ≤ 1 / b.m ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hm.le b.m_le
  have q1 : 1 / √b.len ≤ 1 / (b.m ^ 4 * √b.R) := by
    have c1 : 1 / √b.len ≤ 1 / √b.R := one_div_le_one_div_of_le hsR hsRl
    have c2 : 1 / (b.m ^ 4 * √b.R) = 1 / b.m ^ 4 * (1 / √b.R) := by field_simp
    rw [c2]
    exact c1.trans (le_mul_of_one_le_left (by positivity) hm4)
  have q2 : v / b.len ≤ tl3 b := by
    unfold tl3
    rw [← hv]
    rw [div_le_div_iff₀ hl0 (by positivity)]
    have c1 : v * (b.m * b.len) ≤ v * b.len := by
      have : b.m * b.len ≤ b.len := mul_le_of_le_one_left hl0.le b.m_le
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have c2 : 0 ≤ (b.bad.card : ℝ) * b.R * b.len := by positivity
    linarith
  set q := 1 / (b.m ^ 4 * √b.R) with hq
  have hq0 : 0 ≤ q := by positivity
  have hv0 : 0 ≤ v / b.len := by positivity
  have r1 : (k : ℝ) * (20 * v + 40 * √b.len) ≤ t * (21.6 * tl3 b + 43.2 * q) := by
    have e : (k : ℝ) * (20 * v + 40 * √b.len) = (k * b.len) * (20 * (v / b.len) + 40 * (1 / √b.len)) := by
      have c1 : b.len * (1 / √b.len) = √b.len := by rw [mul_one_div, div_eq_iff hsl.ne', hsl2]
      have c2 : b.len * (v / b.len) = v := by field_simp
      linear_combination (-(20 : ℝ) * k) * c2 + (-(40 : ℝ) * k) * c1
    rw [e]
    calc (k * b.len) * (20 * (v / b.len) + 40 * (1 / √b.len)) ≤ (108 / 100 * t) * (20 * (v / b.len) + 40 * (1 / √b.len)) :=
          mul_le_mul_of_nonneg_right hkl (by positivity)
      _ ≤ (108 / 100 * t) * (20 * tl3 b + 40 * q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have r2 : 2 * v / b.len ^ 2 + 2 / b.len ≤ v / b.len := by
    have c1 : 2 * v / b.len ^ 2 = 2 * (v / b.len) * (1 / b.len) := by field_simp
    have c2 : 1 / b.len ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c3 : 2 / b.len ≤ 1 / 2 * (v / b.len) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hl0]; linarith
    rw [c1]
    have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 2 * (v / b.len))
    linarith
  have r4 : (2 : ℝ) * v / b.len ^ 2 + 2 / b.len ≤ v := by
    refine r2.trans ?_
    rw [div_le_iff₀ hl0]; nlinarith
  have hq3 : 0 ≤ tl3 b := hv0.trans q2
  have s1 : 0 ≤ t * tl3 b := by positivity
  have s2 : 0 ≤ t * q := by positivity
  have r5 := mul_le_mul_of_nonneg_left (r2.trans q2) ht0
  rw [← hv]
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * v / b.len ^ 2 + 2 / b.len := ⟨_, rfl⟩
  rw [← hu] at r4 r5 ⊢
  have s3 : 0 ≤ v * L := by positivity
  have s4 : 0 ≤ v * cY := by positivity
  clear_value q
  generalize tl3 b = w at *
  generalize √b.len = y at *
  have e1 : (t + 1) * u = t * u + u := by ring
  have e2 : t * (44 * (q + w)) = 44 * (t * q) + 44 * (t * w) := by ring
  have e3 : t * (21.6 * w + 43.2 * q) = 21.6 * (t * w) + 43.2 * (t * q) := by ring
  rw [e3] at r1
  rw [e1, e2]
  have e4 : (3 * v + 1 + (v + 1) * (cY + 12)) * 4 * (1 + L) = 4 * v + 4 * (v * L) +
      ((2 * v + 1) * (4 * (1 + L)) + ((v + 1) * (10 + 1) * (4 * (1 + L)) + (v + 1) * (cY + 1) * (4 * (1 + L)))) := by ring
  rw [e4]
  linarith

theorem mid_spread {b : Block} {A : ℝ} {F : Frame} {t₀ T K₀ : ℝ} {k : ℕ} (hA : 0 < A) (hρ1 : rhoOf A ≤ 1) (hT : T ≤ 1 / 10)
    (hk : Tau b A k ≤ T) (hx : (|b.xl| + |b.xr|) * rhoOf A ≤ 1 / 100) {cY : ℝ} (hcY : 0 ≤ cY)
    (hY : T - Tau b A k ≤ cY * rhoOf A) (hK : 1 ≤ K₀) :
    Spread (3 * K₀) (rhoOf A) (Mid b A F t₀ T k) (T / rhoOf A * (44 * (1 / (b.m ^ 4 * √b.R) + tl3 b)) +
      ((3 * (b.xr - b.xl) + 1) + (b.xr - b.xl + 1) * (cY + 12)) * 4 * (1 + log (1 / rhoOf A))) := by
  have hρ := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  have hxx := b.xl_lt
  have hR := b.R_ge
  have hl := len_ge b
  have hl0 : 0 < b.len := by linarith
  have hm := b.m_pos
  have hT00 : 0 ≤ T := by
    have := tau_mono (b := b) hA (Nat.zero_le k)
    have hT0 : Tau b A 0 = 10 * rhoOf A := by unfold Tau; simp
    linarith
  set v := b.xr - b.xl with hv
  set ρ := rhoOf A with hρdef
  have hv4 : 4 ≤ v := by linarith
  have a1 : √A * |b.xl| ≤ |b.xl| * ρ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
  have a3 := mul_le_mul_of_nonneg_left (neg_abs_le b.xl) l0.le
  have a4 := mul_le_mul_of_nonneg_left (le_abs_self b.xl) l0.le
  have a5 : 0 ≤ |b.xl| * ρ := by positivity
  have a6 : 0 ≤ |b.xr| * ρ := by positivity
  have x0 : -(1 / 20) ≤ √A * b.xl := by linarith
  have hvρ : v * ρ ≤ |b.xl| * ρ + |b.xr| * ρ := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_abs_le b.xl, le_abs_self b.xr]) hρ.le
  have x1 : √A * b.xl + v * ρ ≤ 1 / 20 := by linarith
  have hvd : v * ρ / ρ = v := by field_simp
  -- one joint at the level `l`
  have hone : ∀ (y₀ : ℝ) (l : ℕ), CoveredBy (bx (shiftF F t₀) (√A * b.xl) y₀ (v * ρ) (4 * ρ)) (3 * K₀ * 2 ^ l * ρ)
      ((v * (1 / 2) ^ l + 1) * 5) := by
    intro y₀ l
    have hp : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    have hd : 2 ^ l * ρ ≤ K₀ * 2 ^ l * ρ := by
      have : 0 < 2 ^ l * ρ := by positivity
      nlinarith
    have hd0 : 0 < 2 ^ l * ρ := by positivity
    refine cov_mono (cov_box (shiftF F t₀) (by positivity) (by positivity) (lt_of_lt_of_le hd0 hd) x0 x1) subset_rfl
      (le_of_eq (by ring)) ?_
    have e : ∀ t : ℝ, 0 ≤ t → t * ρ / (K₀ * 2 ^ l * ρ) ≤ t * (1 / 2) ^ l := by
      intro t ht
      refine (div_le_div_of_nonneg_left (by positivity) hd0 hd).trans (le_of_eq ?_)
      rw [half_pow]; field_simp
    have e1 := e v (by linarith); have e2 := e 4 (by norm_num)
    have e3 : ((1 : ℝ) / 2) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP1 := spread_periodic (shiftF F t₀) (x₀ := √A * b.xl) (y₀ := 0) (X := v * ρ) (Y := T + ρ) (K₀ := K₀) (Λ := b.len)
    (by positivity) (by positivity) hρ hρ1 hK x0 x1 (by linarith)
    (P := ⋃ c : Fin k, bx (shiftF F t₀) (√A * b.xl) (Tau b A c) (v * ρ) (4 * ρ) ∪
        bx (shiftF F t₀) (√A * b.xl) (Tau b A (c + 1) - 4 * √A) (v * ρ) (4 * ρ)) (iUnion_subset fun c => by
      have h5 := tau_mono (b := b) hA (show (c : ℕ) + 1 ≤ k from c.isLt)
      have h6 := tau_mono (b := b) hA (Nat.zero_le (c : ℕ))
      have hT0 : Tau b A 0 = 10 * ρ := by rw [hρdef]; unfold Tau; simp
      have h7 := tau_succ (b := b) hA (c : ℕ)
      have h8 : 14 * ρ ≤ b.len * √A := by
        have := mul_le_mul_of_nonneg_right (by linarith : 16 ≤ b.len) l0.le; linarith
      rintro P (⟨Z, g1, g2, g3⟩ | ⟨Z, g1, g2, g3⟩)
      · exact ⟨Z, g1, ⟨by linarith [g2.1], by linarith [g2.2]⟩, g3⟩
      · exact ⟨Z, g1, ⟨by linarith [g2.1], by linarith [g2.2]⟩, g3⟩)
    (fun c => bx (shiftF F t₀) (√A * b.xl) (Tau b A c) (v * ρ) (4 * ρ) ∪
        bx (shiftF F t₀) (√A * b.xl) (Tau b A (c + 1) - 4 * √A) (v * ρ) (4 * ρ)) subset_rfl
    (fun _ l => (v * (1 / 2) ^ l + 1) * 5 + (v * (1 / 2) ^ l + 1) * 5) (fun _ l => by positivity)
    (fun c l => cov_union (hone _ l) (hone _ l)) (fun _ => 20 * v + 40 * √b.len) (fun c n => by
      classical
      have b2 := sum_half ((Finset.range n).filter (fun i => ¬ b.len < 2 ^ i))
      have b3 := (card_head (by linarith : 1 ≤ b.len) n).trans
        (mul_le_mul_of_nonneg_left (log_le_sqrt (by linarith : 1 ≤ b.len)) (by norm_num))
      have e1 : ∑ l ∈ (Finset.range n).filter (fun i => ¬ b.len < 2 ^ i),
          ((v * (1 / 2 : ℝ) ^ l + 1) * 5 + (v * (1 / 2) ^ l + 1) * 5) =
          10 * v * ∑ l ∈ (Finset.range n).filter (fun i => ¬ b.len < 2 ^ i), (1 / 2 : ℝ) ^ l +
            10 * ((Finset.range n).filter (fun i => ¬ b.len < 2 ^ i)).card := by
        rw [Finset.mul_sum, ← nsmul_eq_mul' (10 : ℝ), ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 10 * v)
      linarith)
  have hP2 := spread_box (shiftF F t₀) (x₀ := √A * b.xl) (y₀ := 0) (X := v * ρ) (Y := 10 * ρ) (K₀ := K₀)
    (by positivity) (by positivity) hρ hρ1 hK x0 x1
  have hP3 := spread_box (shiftF F t₀) (x₀ := √A * b.xl) (y₀ := Tau b A k) (X := v * ρ) (Y := cY * ρ) (K₀ := K₀)
    (by positivity) (by positivity) hρ hρ1 hK x0 x1
  refine spread_mono (spread_union hP1 (spread_union hP2 hP3)) le_rfl hρ (mid_sub hA hT hk hx hY) ?_
  have hkl := k_len hA hk
  rw [← hρdef] at hkl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvd]
  have e2 : (T + ρ) / ρ = T / ρ + 1 := by field_simp
  have e3 : 10 * ρ / ρ = 10 := by field_simp
  have e4 : cY * ρ / ρ = cY := by field_simp
  rw [e2, e3, e4]
  have hL : 0 ≤ log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  exact mid_arith b (by positivity) hkl hcY hL

end Paper3.SqrtLimit.U.StripAux
