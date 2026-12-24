import SqrtLimit.S.Defs

/-!
# Node S, sub-node (W): the scales

`l_i ≈ A (i+1)(1 + log₂ (i+1))`, `m_i ≈ e^{−l_i}`: the windows are disjoint because `l_{i+1} − l_i ≥ A (1 + log₂) − 2`, and
`Σ 1/l_i` diverges (Cauchy condensation).
-/

noncomputable section

open Real Filter Topology

namespace Paper3.SqrtLimit.S

/-- `(i+1)(1 + ⌊log₂ (i+1)⌋)`. -/
def aa (i : ℕ) : ℕ := (i + 1) * (1 + Nat.log 2 (i + 1))

theorem aa_ge (i : ℕ) : i + 1 ≤ aa i := by unfold aa; nlinarith [Nat.zero_le (Nat.log 2 (i + 1))]

theorem aa_diff {i j : ℕ} (h : i < j) : aa i + (1 + Nat.log 2 (j + 1)) ≤ aa j := by
  have h1 : Nat.log 2 (i + 1) ≤ Nat.log 2 (j + 1) := Nat.log_mono_right (by omega)
  unfold aa
  have h2 : (i + 1) * (1 + Nat.log 2 (i + 1)) ≤ j * (1 + Nat.log 2 (j + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  linarith [h2, Nat.succ_mul j (1 + Nat.log 2 (j + 1))]

theorem not_summable_aa : ¬Summable fun i : ℕ => 1 / (aa i : ℝ) := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * (1 + Nat.log 2 n))
  have hf : (fun i : ℕ => 1 / (aa i : ℝ)) = fun i => f (i + 1) := by
    funext i; simp only [f, aa]; push_cast; rfl
  rw [hf, summable_nat_add_iff 1, ← summable_condensed_iff_of_nonneg]
  · have e : (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k)) = fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) := by
      funext k; simp only [f, Nat.log_pow (by norm_num : 1 < 2)]; push_cast; field_simp; ring
    rw [e, summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1]
    exact Real.not_summable_one_div_natCast
  · intro n; positivity
  · intro m n hm hmn
    have : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hmn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    simp only [f]; gcongr

theorem windowStatement : WindowStatement := by
  intro ε₀ B hε hε1
  set A : ℝ := 30000 / ε₀ ^ 3 with hA
  have he3 : ε₀ ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  have hAε : A * ε₀ ^ 3 = 30000 := by rw [hA]; field_simp
  have hA1 : 30000 ≤ A := by rw [hA, le_div_iff₀ (by positivity)]; nlinarith
  have hA0 : 0 < A := by linarith
  let M : ℕ → ℕ := fun i => ⌈exp (A * aa i)⌉₊
  let l : ℕ → ℝ := fun i => lg (mOf (M i))
  have hMe : ∀ i, exp (A * aa i) ≤ M i ∧ (M i : ℝ) ≤ 2 * exp (A * aa i) := by
    intro i
    have h1 : 1 ≤ exp (A * aa i) := Real.one_le_exp (by positivity)
    exact ⟨Nat.le_ceil _, by have := Nat.ceil_lt_add_one (exp_pos (A * aa i)).le; linarith⟩
  have hM0 : ∀ i, 0 < (M i : ℝ) := fun i => (exp_pos _).trans_le (hMe i).1
  have hm0 : ∀ i, 0 < mOf (M i) := fun i => by have := hM0 i; unfold mOf; positivity
  have hl : ∀ i, A * aa i ≤ l i ∧ l i ≤ A * aa i + 2 := by
    intro i
    have hp := pi_pos
    have e : (1 : ℝ) / mOf (M i) = 3 / π * M i := by unfold mOf; field_simp
    have hlog : log (1 / mOf (M i)) = log (3 / π) + log (M i) := by
      rw [e, Real.log_mul (by positivity) (hM0 i).ne']
    have h1 : A * aa i ≤ log (M i) := (Real.le_log_iff_exp_le (hM0 i)).2 (hMe i).1
    have h2 : log (M i) ≤ log 2 + A * aa i := by
      refine (Real.log_le_log (hM0 i) (hMe i).2).trans ?_
      rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
    have h3 : -1 ≤ log (3 / π) := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < 3 / π by positivity)
      have : (3 / π)⁻¹ ≤ 2 := by rw [inv_div]; linarith [pi_lt_four]
      linarith
    have h4 : log (3 / π) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hp]; exact pi_gt_three.le)
    have h5 := Real.log_two_lt_d9
    simp only [l, lg, hlog]
    constructor <;> linarith
  have hml : ∀ i, mOf (M i) = exp (1 - l i) := by
    intro i
    have : 1 - l i = log (mOf (M i)) := by
      simp only [l, lg, one_div, Real.log_inv]; ring
    rw [this, Real.exp_log (hm0 i)]
  have hai : ∀ i : ℕ, ((i : ℝ) + 1) ≤ aa i := fun i => by exact_mod_cast aa_ge i
  have hlA : ∀ i : ℕ, A * (i + 1) ≤ l i := fun i =>
    (mul_le_mul_of_nonneg_left (hai i) hA0.le).trans (hl i).1
  have hl1 : ∀ i : ℕ, 30000 ≤ l i := fun i => by
    have := hlA i; have h : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
  have hexp1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  -- the divergent sum
  have hdiv : Tendsto (fun I => ∑ i ∈ Finset.range I, 1 / (aa i : ℝ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => by positivity).1 not_summable_aa
  obtain ⟨I, hI⟩ := (hdiv.eventually_ge_atTop (2 * A * B)).exists
  refine ⟨I, M, fun i => ⌈l i * 2 ^ i / ε₀⌉₊ + 8, fun i _ => ⟨?_, ?_, Nat.le_add_left _ _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast hM0 i
  · rw [hml]
    have h1 : exp (1 - l i) ≤ exp (-1) := Real.exp_le_exp.2 (by linarith [hl1 i])
    have h2 : exp (-1) ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
    exact h1.trans h2
  · have h := Nat.le_ceil (l i * 2 ^ i / ε₀)
    rw [div_le_iff₀ hε] at h
    push_cast
    change l i * 2 ^ i ≤ _
    nlinarith
  · change ((⌈l i * 2 ^ i / ε₀⌉₊ + 8 : ℕ) : ℝ) ^ 2 * (mOf (M i) * l i) ≤ ε₀
    have hl0 : 0 < l i := by linarith [hl1 i]
    have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hx1 : 1 ≤ l i * 2 ^ i / ε₀ := by
      rw [le_div_iff₀ hε]; nlinarith [hl1 i]
    have hn : ((⌈l i * 2 ^ i / ε₀⌉₊ + 8 : ℕ) : ℝ) ≤ 10 * (l i * 2 ^ i / ε₀) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ l i * 2 ^ i / ε₀ by positivity)
      push_cast; linarith
    have hcube : l i ^ 3 ≤ 48 * exp (l i / 2) := by
      have := Real.pow_div_factorial_le_exp (l i / 2) (by positivity) 3
      norm_num [Nat.factorial] at this
      rw [div_pow] at this; linarith
    have h4 : (4 : ℝ) ^ i ≤ exp (A * i / 2) := by
      have h4e : (4 : ℝ) ≤ exp (A / 2) := by
        have := Real.add_one_le_exp (A / 2); linarith
      calc (4 : ℝ) ^ i ≤ exp (A / 2) ^ i := pow_le_pow_left₀ (by norm_num) h4e i
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hbig : 14400 * exp (A * i / 2) * exp (l i / 2) ≤ ε₀ ^ 3 * exp (l i) := by
      have h5 : exp (l i) = exp (l i / 2) * exp (l i / 2) := by rw [← Real.exp_add]; congr 1; ring
      have h6 : exp (A * i / 2) * exp (A / 2) ≤ exp (l i / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hlA i])
      have h7 : 14400 ≤ ε₀ ^ 3 * exp (A / 2) := by
        have := Real.add_one_le_exp (A / 2)
        have : ε₀ ^ 3 * (A / 2) ≤ ε₀ ^ 3 * exp (A / 2) := by gcongr; linarith
        linarith
      rw [h5]
      calc 14400 * exp (A * i / 2) * exp (l i / 2)
          ≤ ε₀ ^ 3 * exp (A / 2) * exp (A * i / 2) * exp (l i / 2) := by gcongr
        _ = ε₀ ^ 3 * ((exp (A * i / 2) * exp (A / 2)) * exp (l i / 2)) := by ring
        _ ≤ _ := by gcongr
    calc ((⌈l i * 2 ^ i / ε₀⌉₊ + 8 : ℕ) : ℝ) ^ 2 * (mOf (M i) * l i)
        ≤ (10 * (l i * 2 ^ i / ε₀)) ^ 2 * (mOf (M i) * l i) := by have := hm0 i; gcongr
      _ = 100 * (l i ^ 3 * 4 ^ i * mOf (M i)) / ε₀ ^ 2 := by
          rw [show (4 : ℝ) ^ i = (2 ^ i) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
      _ ≤ ε₀ := by
          rw [div_le_iff₀ (by positivity), hml, Real.exp_sub]
          have e0 := exp_pos (l i)
          rw [show 100 * (l i ^ 3 * 4 ^ i * (exp 1 / exp (l i))) = 100 * l i ^ 3 * 4 ^ i * exp 1 / exp (l i) by ring,
            div_le_iff₀ e0]
          calc 100 * l i ^ 3 * 4 ^ i * exp 1 ≤ 100 * (48 * exp (l i / 2)) * exp (A * i / 2) * 3 := by gcongr
            _ = 14400 * exp (A * i / 2) * exp (l i / 2) := by ring
            _ ≤ _ := hbig.trans (le_of_eq (by ring))
  · change √(mOf (M i)) * l i ≤ ε₀
    have hl0 : 0 < l i := by linarith [hl1 i]
    have e : √(mOf (M i)) = exp ((1 - l i) / 2) := by
      rw [hml, show exp (1 - l i) = exp ((1 - l i) / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      exact Real.sqrt_sq (exp_pos _).le
    have h1 : l i / 4 ≤ exp (l i / 4) := by linarith [Real.add_one_le_exp (l i / 4)]
    have h2 : exp ((1 - l i) / 2) * exp (l i / 4) = exp (1 / 2 - l i / 4) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : exp (1 / 2 - l i / 4) ≤ exp (1 - A / 4) := Real.exp_le_exp.2 (by
      have := hlA i; have h : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith)
    have h4 : exp (1 - A / 4) * (A / 4) ≤ 3 := by
      rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
      have := Real.add_one_le_exp (A / 4)
      have h0 := exp_pos (1 : ℝ)
      nlinarith
    have h5 : 12 ≤ A / 4 * ε₀ := by
      have : ε₀ ^ 3 ≤ ε₀ := by nlinarith [mul_nonneg hε.le hε.le]
      nlinarith
    rw [e]
    calc exp ((1 - l i) / 2) * l i ≤ exp ((1 - l i) / 2) * (4 * exp (l i / 4)) := by gcongr; linarith
      _ = 4 * exp (1 / 2 - l i / 4) := by rw [← h2]; ring
      _ ≤ 4 * exp (1 - A / 4) := by linarith
      _ ≤ ε₀ := by
          have h0 := exp_pos (1 - A / 4)
          by_contra hc; push Not at hc
          have : A / 4 * ε₀ < A / 4 * (4 * exp (1 - A / 4)) := by gcongr
          nlinarith
  · intro i j hij _
    change mOf (M j) * l j / ε₀ ≤ ε₀ ^ 2 * mOf (M i) / l i
    have hli : 0 < l i := by linarith [hl1 i]
    have hlj : 0 < l j := by linarith [hl1 j]
    set x : ℕ := 1 + Nat.log 2 (j + 1) with hx
    have hd : (aa i : ℝ) + x ≤ aa j := by exact_mod_cast aa_diff hij
    have hdl : A * x - 2 ≤ l j - l i := by
      have h1 := (hl i).2; have h2 := (hl j).1
      have := mul_le_mul_of_nonneg_left hd hA0.le
      rw [mul_add] at this; linarith
    have hx1 : (1 : ℝ) ≤ x := by rw [hx]; push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 (j + 1)) : (0 : ℝ) ≤ _)]
    have hli_lj : l i ≤ l j := by nlinarith
    have hj2 : ((j : ℝ) + 1) ≤ 2 ^ x := by
      have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (j + 1)).le
      rw [hx, add_comm 1]; exact_mod_cast this
    have hx2 : (x : ℝ) ≤ 2 ^ x := by exact_mod_cast (Nat.lt_two_pow_self (n := x)).le
    have hljb : l j ≤ 2 * A * 4 ^ x := by
      have h1 := (hl j).2
      have h2 : (aa j : ℝ) = (j + 1) * x := by rw [hx, aa]; push_cast; ring
      have h3 : ((j : ℝ) + 1) * x ≤ 2 ^ x * 2 ^ x := by gcongr
      rw [← mul_pow] at h3; norm_num at h3
      rw [h2] at h1
      have h4 : (1 : ℝ) ≤ 4 ^ x := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left h3 hA0.le
      nlinarith
    -- exponential beats everything
    have h16 : (16 : ℝ) ^ x ≤ exp (A * x / 2) := by
      have h4e : (16 : ℝ) ≤ exp (A / 2) := by
        have := Real.add_one_le_exp (A / 2); linarith
      calc (16 : ℝ) ^ x ≤ exp (A / 2) ^ x := pow_le_pow_left₀ (by norm_num) h4e x
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hA3 : 36 * A ^ 2 ≤ ε₀ ^ 3 * exp (A * x / 2) := by
      have h1 : exp (A / 2) ≤ exp (A * x / 2) := Real.exp_le_exp.2 (by nlinarith)
      have h2 := Real.pow_div_factorial_le_exp (A / 2) (by positivity) 3
      norm_num [Nat.factorial] at h2
      have h3 : 36 * A ^ 2 ≤ ε₀ ^ 3 * ((A / 2) ^ 3 / 6) := by
        have : ε₀ ^ 3 * ((A / 2) ^ 3 / 6) = (A * ε₀ ^ 3) * A ^ 2 / 48 := by ring
        rw [this, hAε]; nlinarith [sq_nonneg A]
      exact h3.trans (by gcongr; exact h2.trans h1)
    have hmain : l j * l i * exp 1 ^ 2 ≤ ε₀ ^ 3 * exp (A * x) := by
      have e2 : exp (A * x) = exp (A * x / 2) * exp (A * x / 2) := by rw [← Real.exp_add]; congr 1; ring
      calc l j * l i * exp 1 ^ 2 ≤ (2 * A * 4 ^ x) * (2 * A * 4 ^ x) * 3 ^ 2 := by
            have := hli_lj.trans hljb
            gcongr
        _ = 36 * A ^ 2 * 16 ^ x := by rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]; ring
        _ ≤ (ε₀ ^ 3 * exp (A * x / 2)) * exp (A * x / 2) := by gcongr
        _ = _ := by rw [e2]; ring
    rw [div_le_div_iff₀ hε hli, hml, hml]
    have e3 : exp (1 - l i) = exp (1 - l j) * exp (l j - l i) := by rw [← Real.exp_add]; congr 1; ring
    rw [e3]
    have e4 : exp (A * x) ≤ exp (l j - l i) * exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    have e5 : l j * l i ≤ ε₀ ^ 3 * exp (l j - l i) := by
      have h0 : 0 < exp 1 ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ h0
      calc l j * l i * exp 1 ^ 2 ≤ ε₀ ^ 3 * exp (A * x) := hmain
        _ ≤ ε₀ ^ 3 * (exp (l j - l i) * exp 1 ^ 2) := by gcongr
        _ = _ := by ring
    calc exp (1 - l j) * l j * l i = exp (1 - l j) * (l j * l i) := by ring
      _ ≤ exp (1 - l j) * (ε₀ ^ 3 * exp (l j - l i)) := by gcongr
      _ = _ := by ring
  · have h1 : ∀ i, 1 / (2 * A) * (1 / (aa i : ℝ)) ≤ 1 / l i := by
      intro i
      have h0 : (1 : ℝ) ≤ aa i := le_trans (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (hai i)
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by linarith [hl1 i]) ((hl i).2.trans ?_)
      nlinarith
    calc B = 1 / (2 * A) * (2 * A * B) := by field_simp
      _ ≤ 1 / (2 * A) * ∑ i ∈ Finset.range I, 1 / (aa i : ℝ) := by gcongr
      _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h1 i

end Paper3.SqrtLimit.S
