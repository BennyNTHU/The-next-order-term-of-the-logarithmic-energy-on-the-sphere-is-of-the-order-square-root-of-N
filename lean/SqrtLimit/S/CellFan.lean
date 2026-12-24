import SqrtLimit.S.Round

/-!
# Node S, assembly, part 1: the fan of one square

`cell_fan`: a square whose function `b` has a jump `G` with `G ≥ m l/ε₀` or `G ≤ ε₀² m/l` gets a fan for every offset `ω`; in
the mean over `ω` the cost of the chords is `≤ (1 + O(ε₀)) ·` (length × price of one block), and the crude cost of passing from
the fan to the rounded values of `b` on the boundary is `O(ε₀) G · small`.
-/

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq)
open Paper3.SqrtLimit.U.CubeMis (misor_nonneg misor_lt_one measurable_misor misor_le_add misor_le misor_exists misor_neg
  misor_le_abs misor_zero misor_add_period misor_sub_le misor_le_pi)

variable {J : ℕ}

/-- The body of `FanStatement` with its constant. -/
def FanBody (C : ℝ) : Prop :=
  ∀ (n : ℕ) (m μ : ℝ) (J : ℕ) (q : Sq J) (E : Frame) (τ g : ℝ) (k : ℕ),
    8 ≤ n → 0 < m → C * (n * m) ≤ 1 → 0 < μ → μ ≤ m → C * (1 / 4) ^ J ≤ μ → Deep n q E → |τ| ≤ 4 * m → 1 ≤ k →
    ((k : ℝ) - 1) * |g| ≤ m → (2 ≤ k → g ≠ 0) →
    (1 / 2) ^ J ≤ C * n * small q E ∧ ∃ (E' : ℕ → Frame) (c : ℕ → ℝ) (gap : ℝ), 0 < gap ∧ (∀ i, 0 < c i) ∧
      (∀ i, i + 1 < k → ∀ x ∈ cellS q, c (i + 1) * ⟪x, (E' (i + 1)).v⟫_ℝ + gap ≤ c i * ⟪x, (E' i).v⟫_ℝ) ∧
      (∀ i < k, misor (angleIn (frameQ q) (E' i).v - (angleIn (frameQ q) E.v + τ + i * g)) ≤ μ / 4) ∧
      (∀ i < k, arcLen (E' i) q ≤ (1 + C * (n * m)) * arcLen E q) ∧
      bdM q {x | ¬((⟪x, E.v⟫_ℝ < 0 → ∀ i < k, ⟪x, (E' i).v⟫_ℝ < 0) ∧
        (0 ≤ ⟪x, E.v⟫_ℝ → ∀ i < k, 0 ≤ ⟪x, (E' i).v⟫_ℝ))} ≤ C * (n * m) * (1 / 2) ^ J

/-- The boundary error of a fan against the rounded function `b`. -/
def bdErr {q : Sq J} (Φ : Fan q) (m ω : ℝ) (b : Bi) : ℝ :=
  bdI q fun x => hRS (misor (Φ.ang x - rnd m ω (b.ang x)))

theorem small_nonneg (q : Sq J) (E : Frame) : 0 ≤ small q E := le_min (bdM_nonneg _ _) (bdM_nonneg _ _)

theorem arcLen_nonneg (E : Frame) (q : Sq J) : 0 ≤ arcLen E q := measureReal_nonneg

theorem meas_neg (E : Frame) : MeasurableSet {x : Space | ⟪x, E.v⟫_ℝ < 0} :=
  measurableSet_lt (by fun_prop) measurable_const

theorem meas_pos (E : Frame) : MeasurableSet {x : Space | 0 ≤ ⟪x, E.v⟫_ℝ} :=
  measurableSet_le measurable_const (by fun_prop)

/-- The fan with `k` chords for the offset `ω`. `d` bounds the misfit on the small side. -/
theorem fan_round {C : ℝ} (hF : FanBody C) {n : ℕ} {m : ℝ} {q : Sq J} {b : Bi} {𝔟 : Block} {k : ℕ} {d A₁ A₂ K : ℝ}
    (hn : 8 ≤ n) (hm : 0 < m) (_ : 0 ≤ C) (hC : C * (n * m) ≤ 1) (hμ : 𝔟.m ≤ m / 3) (hJ : C * (1 / 4) ^ J ≤ 𝔟.m)
    (hD : Deep n q b.E) (hl : 𝔟.βl = b.αl - angleIn (frameQ q) b.E.v) (hr : 𝔟.βr = b.αr - angleIn (frameQ q) b.E.v)
    (hk : 1 ≤ k) (hkg : ((k : ℝ) - 1) * |b.αr - b.αl| ≤ m) (hg : 2 ≤ k → b.αr - b.αl ≠ 0) (ω : ℝ)
    (hd : |rnd m ω b.αr - rnd m ω b.αl - k * (b.αr - b.αl)| ≤ d)
    (hA₁ : ∀ t, |t| ≤ d → hRS (misor t) ≤ A₁) (hA₂ : ∀ t, |t| ≤ |b.αr - b.αl| + 4 * m → hRS (misor t) ≤ A₂) :
    ∃ Φ : Fan q, (∀ i, Φ.b i = 𝔟) ∧
      Φ.cost K ≤ k * ((1 + C * (n * m)) * (arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol))) ∧
      bdErr Φ m ω b ≤ A₁ * small q b.E + A₂ * (C * (n * m) * (1 / 2) ^ J) := by
  classical
  set g := b.αr - b.αl with hgd
  set rl := rnd m ω b.αl with hrl
  set rr := rnd m ω b.αr with hrr
  have l1 := rnd_le hm ω b.αl
  have l2 := lt_rnd hm ω b.αl
  have r1 := rnd_le hm ω b.αr
  have r2 := lt_rnd hm ω b.αr
  rw [← hrl] at l1 l2; rw [← hrr] at r1 r2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg0 := abs_nonneg g
  have hmb := 𝔟.m_pos
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have h00 : ∀ t : ℝ, 0 ≤ hRS (misor t) := fun t => (hRS_misor t).1
  have hA₁0 : 0 ≤ A₁ := (h00 0).trans (hA₁ 0 (by simpa using hd0))
  have hA₂0 : 0 ≤ A₂ := (h00 0).trans (hA₂ 0 (by simp; positivity))
  -- the side where the fan is exact
  obtain ⟨τ, S, hSm, hS, hτ, hneg, hpos, hany⟩ : ∃ (τ : ℝ) (S : Set Space), MeasurableSet S ∧ bdM q S = small q b.E ∧
      |τ| ≤ 2 * m ∧ (∀ x, ⟪x, b.E.v⟫_ℝ < 0 → (x ∈ S ∧ |b.αl + τ - rl| ≤ d) ∨ b.αl + τ - rl = 0) ∧
      (∀ x, 0 ≤ ⟪x, b.E.v⟫_ℝ → (x ∈ S ∧ |b.αl + τ + k * g - rr| ≤ d) ∨ b.αl + τ + k * g - rr = 0) ∧
      ∀ j : ℕ, j ≤ k → |b.αl + τ + j * g - rl| ≤ |g| + 4 * m ∧ |b.αl + τ + j * g - rr| ≤ |g| + 4 * m := by
    have hj1 : ∀ j : ℕ, j ≤ k → |(j : ℝ) * g| ≤ |g| + m := by
      intro j hj
      have : (j : ℝ) ≤ k := by exact_mod_cast hj
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]; nlinarith
    rcases le_total (bdM q {x | ⟪x, b.E.v⟫_ℝ < 0}) (bdM q {x | 0 ≤ ⟪x, b.E.v⟫_ℝ}) with h | h
    · -- the right side is exact
      refine ⟨rr - b.αl - k * g, {x | ⟪x, b.E.v⟫_ℝ < 0}, meas_neg _, (min_eq_left h).symm, ?_, ?_, ?_, ?_⟩
      · have e : rr - b.αl - k * g = (rr - b.αr) - ((k : ℝ) - 1) * g := by rw [hgd]; ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)]
        have : |rr - b.αr| ≤ m := by rw [abs_le]; constructor <;> linarith
        linarith
      · intro x hx
        refine Or.inl ⟨hx, le_trans (le_of_eq ?_) hd⟩
        congr 1; ring
      · intro x _; right; ring
      · intro j hj
        have h1 := hj1 (k - j) (Nat.sub_le _ _)
        rw [Nat.cast_sub hj] at h1
        have h1' := abs_le.1 h1
        have e2 : g = b.αr - b.αl := hgd
        constructor
        · have h2 : |((k : ℝ) - j) * g - g| ≤ max (|g|) m := by
            have e : ((k : ℝ) - j) * g - g = (((k - j : ℕ) : ℝ) - 1) * g := by rw [Nat.cast_sub hj]; ring
            rw [e, abs_mul]
            rcases Nat.eq_zero_or_pos (k - j) with h0 | h0
            · rw [h0]; simp
            · have a1 : (1 : ℝ) ≤ ((k - j : ℕ) : ℝ) := by exact_mod_cast h0
              have a2 : ((k - j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
              rw [abs_of_nonneg (by linarith)]
              refine le_trans ?_ (le_max_right _ _); nlinarith
          have h3 : max (|g|) m ≤ |g| + m := max_le (by linarith) (by linarith)
          have h4 := abs_le.1 (h2.trans h3)
          rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
        · rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2]
    · refine ⟨rl - b.αl, {x | 0 ≤ ⟪x, b.E.v⟫_ℝ}, meas_pos _, (min_eq_right h).symm, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · intro x _; right; ring
      · intro x hx
        refine Or.inl ⟨hx, le_trans (le_of_eq ?_) hd⟩
        rw [← abs_neg]; congr 1; ring
      · intro j hj
        have h1' := abs_le.1 (hj1 j hj)
        have e2 : g = b.αr - b.αl := hgd
        constructor
        · rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2]
        · have h2 : |(j : ℝ) * g - g| ≤ max (|g|) m := by
            have e : (j : ℝ) * g - g = ((j : ℝ) - 1) * g := by ring
            rw [e, abs_mul]
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · rw [h0]; simp
            · have a1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h0
              have a2 : (j : ℝ) ≤ k := by exact_mod_cast hj
              rw [abs_of_nonneg (by linarith)]
              refine le_trans ?_ (le_max_right _ _); nlinarith
          have h3 : max (|g|) m ≤ |g| + m := max_le (by linarith) (by linarith)
          have h4 := abs_le.1 (h2.trans h3)
          rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
  obtain ⟨-, E', c, gap, hgap, hc, hord, hang, hlen, hdis⟩ := hF n m 𝔟.m J q b.E (τ - 3 * 𝔟.m) g k hn hm hC hmb
    (by linarith) hJ hD (by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity : 0 < 3 * 𝔟.m)]; linarith) hk hkg hg
  let Φ : Fan q :=
    { k := k, E := E', b := fun _ => 𝔟, θ := fun i => b.αl + τ + i * g, c := c, gap := gap, c_pos := hc
      gap_pos := hgap, order := hord
      fit := fun i => by
        have h := hang i i.2
        rw [← misor_neg] at h
        have h2 : 𝔟.m / 4 ≤ 𝔟.m / 2 := by linarith
        constructor
        · refine le_trans (le_of_eq ?_) (h.trans h2)
          congr 1; rw [hr]; push_cast; rw [hgd]; ring
        · refine le_trans (le_of_eq ?_) (h.trans h2)
          congr 1; rw [hl]; ring }
  set D : Set Space := {x | ¬((⟪x, b.E.v⟫_ℝ < 0 → ∀ i < k, ⟪x, (E' i).v⟫_ℝ < 0) ∧
    (0 ≤ ⟪x, b.E.v⟫_ℝ → ∀ i < k, 0 ≤ ⟪x, (E' i).v⟫_ℝ))} with hDd
  have hDm : MeasurableSet D := by
    have h1 : MeasurableSet {x : Space | ∀ i < k, ⟪x, (E' i).v⟫_ℝ < 0} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => meas_neg _
    have h2 : MeasurableSet {x : Space | ∀ i < k, 0 ≤ ⟪x, (E' i).v⟫_ℝ} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => meas_pos _
    have e : D = (({x : Space | ⟪x, b.E.v⟫_ℝ < 0}ᶜ ∪ {x : Space | ∀ i < k, ⟪x, (E' i).v⟫_ℝ < 0}) ∩
        ({x : Space | 0 ≤ ⟪x, b.E.v⟫_ℝ}ᶜ ∪ {x : Space | ∀ i < k, 0 ≤ ⟪x, (E' i).v⟫_ℝ}))ᶜ := by
      ext x
      simp only [hDd, mem_setOf_eq, mem_compl_iff, mem_inter_iff, mem_union, imp_iff_not_or]
    rw [e]
    exact (((meas_neg _).compl.union h1).inter ((meas_pos _).compl.union h2)).compl
  refine ⟨Φ, fun _ => rfl, ?_, ?_⟩
  · change ∑ i : Fin k, arcLen (E' i) q * max 0 (𝔟.eLen + K * 𝔟.tol) ≤ _
    calc _ ≤ ∑ _i : Fin k, (1 + C * (n * m)) * arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlen i i.2) (le_max_left _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hpt : ∀ x, hRS (misor (Φ.ang x - rnd m ω (b.ang x))) ≤ A₁ * S.indicator 1 x + A₂ * D.indicator 1 x := by
      intro x
      have i1 : (0 : ℝ) ≤ S.indicator 1 x := indicator_nonneg (fun _ _ => zero_le_one) x
      have i2 : (0 : ℝ) ≤ D.indicator 1 x := indicator_nonneg (fun _ _ => zero_le_one) x
      have hidx : Φ.idx x ≤ k := (Finset.card_filter_le _ _).trans (by simp [Φ])
      have hθ : Φ.ang x = b.αl + τ + (Φ.idx x : ℕ) * g := rfl
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hA₁0 i1))
        apply hA₂
        rw [hθ, Bi.ang]
        split_ifs
        exacts [(hany _ hidx).1, (hany _ hidx).2]
      · simp only [hDd, mem_setOf_eq, not_not] at hx
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hA₂0 i2))
        rcases lt_or_ge ⟪x, b.E.v⟫_ℝ 0 with h | h
        · have hi : Φ.idx x = 0 := by
            unfold Fan.idx
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi; rw [Finset.mem_range] at hi
            exact not_le.2 (hx.1 h i hi)
          rw [hθ, hi, Bi.ang, if_pos h, ← hrl, Nat.cast_zero, zero_mul, add_zero]
          rcases hneg x h with ⟨h1, h2⟩ | h2
          · rw [indicator_of_mem h1, Pi.one_apply, mul_one]; exact hA₁ _ h2
          · rw [h2, misor_zero, hRS_zero]; exact mul_nonneg hA₁0 i1
        · have hi : Φ.idx x = k := by
            unfold Fan.idx
            rw [Finset.filter_true_of_mem, Finset.card_range]
            intro i hi; rw [Finset.mem_range] at hi
            exact hx.2 h i hi
          rw [hθ, hi, Bi.ang, if_neg (not_lt.2 h), ← hrr]
          rcases hpos x h with ⟨h1, h2⟩ | h2
          · rw [indicator_of_mem h1, Pi.one_apply, mul_one]; exact hA₁ _ h2
          · rw [h2, misor_zero, hRS_zero]; exact mul_nonneg hA₁0 i1
    have hrm : Measurable fun x => rnd m ω (b.ang x) :=
      (measurable_rnd m).comp (measurable_const.prodMk (measurable_ang b))
    have n1 := (nice_indicator hSm).mul hA₁0
    have n2 := (nice_indicator hDm).mul hA₂0
    refine (bdI_mono (nice_hRS ((measurable_fan Φ).sub hrm)) (n1.add n2) hpt).trans ?_
    rw [bdI_add n1 n2, bdI_mul, bdI_mul]
    change A₁ * bdM q S + A₂ * bdM q D ≤ _
    rw [hS]
    gcongr

/-- The fan without chords. -/
def constFan (q : Sq J) (E : Frame) (α : ℝ) : Fan q where
  k := 0
  E := fun _ => E
  b := fun i => i.elim0
  θ := fun _ => α
  c := fun _ => 1
  gap := 1
  c_pos := fun _ => one_pos
  gap_pos := one_pos
  order := fun _ h => absurd h (Nat.not_lt_zero _)
  fit := fun i => i.elim0

theorem constFan_cost (q : Sq J) (E : Frame) (α K : ℝ) : (constFan q E α).cost K = 0 := by
  simp [Fan.cost, constFan]

theorem constFan_err (q : Sq J) (E : Frame) (α m ω : ℝ) (b : Bi) (h : ∀ x, rnd m ω (b.ang x) = α) :
    bdErr (constFan q E α) m ω b = 0 := by
  have : (fun x => hRS (misor ((constFan q E α).ang x - rnd m ω (b.ang x)))) = fun _ => 0 := by
    funext x; rw [h]; simp [constFan, Fan.ang, hRS_zero]
  rw [bdErr, this, bdI_const]; ring

/-- `h(G) ≤ 4 ε₀ m` for `G ≤ ε₀² m/l(m)`. -/
theorem hRS_tiny {ε₀ m G : ℝ} (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hm : 0 < m) (hm1 : m ≤ 1 / 2) (hG0 : 0 ≤ G)
    (hG : G ≤ ε₀ ^ 2 * m / lg m) : hRS G ≤ 4 * ε₀ * m := by
  have hl := one_le_lg hm (by linarith)
  have hl0 : 0 < lg m := by linarith
  set y := ε₀ ^ 2 * m / lg m with hy
  have hy0 : 0 < y := by positivity
  have hym : y ≤ m := by
    rw [hy, div_le_iff₀ hl0]
    have : ε₀ ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    nlinarith
  refine (hRS_mono hG0 hG (by linarith)).trans ?_
  have e : 1 / y = lg m * ((1 / ε₀) * (1 / ε₀) * (1 / m)) := by rw [hy]; field_simp
  have h1 : log (1 / y) = log (lg m) + (log (1 / ε₀) + log (1 / ε₀) + log (1 / m)) := by
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h2 : log (lg m) ≤ lg m - 1 := Real.log_le_sub_one_of_pos hl0
  have h3 : log (1 / ε₀) ≤ 1 / ε₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : 1 + log (1 / y) ≤ 2 * lg m + 2 / ε₀ := by
    have : log (1 / m) = lg m - 1 := by unfold lg; ring
    have e2 : 2 / ε₀ = 1 / ε₀ + 1 / ε₀ := by ring
    linarith
  calc hRS y = y * (1 + log (1 / y)) := rfl
    _ ≤ y * (2 * lg m + 2 / ε₀) := by gcongr
    _ = 2 * ε₀ ^ 2 * m + 2 * ε₀ * m / lg m := by rw [hy]; field_simp
    _ ≤ 2 * ε₀ * m + 2 * ε₀ * m := by
        have a : 2 * ε₀ * m / lg m ≤ 2 * ε₀ * m := div_le_self (by positivity) hl
        have b : ε₀ ^ 2 ≤ ε₀ := by nlinarith
        have : 2 * ε₀ ^ 2 * m ≤ 2 * ε₀ * m := by gcongr
        linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The fan of a square with a wall.** -/
theorem cell_fan {C : ℝ} (hF : FanBody C) (hC1 : 1 ≤ C) {n : ℕ} {ε₀ m : ℝ} {q : Sq J} {b : Bi} {𝔟 : Block} {K K' : ℝ}
    (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hn : 8 ≤ n) (hm : 0 < m) (hm1 : m ≤ 1 / 2) (hC : C * ε₀ ≤ 1)
    (hnm : (n : ℝ) ^ 2 * (m * lg m) ≤ ε₀) (hμ : 𝔟.m ≤ m / 3) (hJ : C * (1 / 4) ^ J ≤ 𝔟.m)
    (hD : Deep n q b.E) (hl : 𝔟.βl = b.αl - angleIn (frameQ q) b.E.v) (hr : 𝔟.βr = b.αr - angleIn (frameQ q) b.E.v)
    (hK' : 0 ≤ K') (hG : m * lg m / ε₀ ≤ |b.αr - b.αl| ∨ |b.αr - b.αl| ≤ ε₀ ^ 2 * m / lg m) :
    ∃ p : ℝ → ℝ, IntervalIntegrable p volume 0 m ∧
      ∫ ω in (0 : ℝ)..m, p ω ≤ m * ((1 + C * ε₀) * (arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol)) +
        K' * (9 * C ^ 2 * ε₀ * (|b.αr - b.αl| * small q b.E))) ∧
      ∀ ω, ∃ Φ : Fan q, (∀ i, Φ.b i = 𝔟) ∧ Φ.cost K + K' * bdErr Φ m ω b ≤ p ω := by
  classical
  set G := |b.αr - b.αl| with hGd
  set A := arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol) with hA
  set s := small q b.E with hs
  have hL := one_le_lg hm (by linarith)
  have hG0 : 0 ≤ G := abs_nonneg _
  have hs0 : 0 ≤ s := small_nonneg _ _
  have hA0 : 0 ≤ A := mul_nonneg (arcLen_nonneg _ _) (le_max_left _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnm1 : (n : ℝ) * m ≤ ε₀ := by
    refine le_trans ?_ hnm
    have h1 : (n : ℝ) * 1 ≤ n * (n * lg m) := by gcongr; nlinarith
    calc (n : ℝ) * m = n * 1 * m := by ring
      _ ≤ n * (n * lg m) * m := by gcongr
      _ = _ := by ring
  have hC0 : 0 ≤ C := by linarith
  have hCnm : C * (n * m) ≤ C * ε₀ := by gcongr
  have hsmall : (1 / 2 : ℝ) ^ J ≤ C * n * s :=
    (hF n m 𝔟.m J q b.E 0 0 1 hn hm (hCnm.trans hC) 𝔟.m_pos (by linarith) hJ hD (by simp; positivity) le_rfl
      (by simpa using hm.le) (by omega)).1
  -- the displaced part
  have hdisp : ∀ x : ℝ, 0 ≤ x → x * lg m * (C * (n * m) * (1 / 2) ^ J) ≤ x * (C ^ 2 * ε₀ * s) := by
    intro x hx
    calc x * lg m * (C * (n * m) * (1 / 2) ^ J) ≤ x * lg m * (C * (n * m) * (C * n * s)) := by gcongr
      _ = x * (C ^ 2 * (n ^ 2 * (m * lg m)) * s) := by ring
      _ ≤ _ := by gcongr
  have hbase : ∀ k : ℕ, (k : ℝ) * ((1 + C * (n * m)) * A) ≤ k * ((1 + C * ε₀) * A) := fun k => by gcongr
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
  rcases hG with hG | hG
  · -- one chord
    have hGm : m ≤ G := by
      refine le_trans ?_ hG
      rw [le_div_iff₀ hε]; nlinarith
    have hml : m * lg m ≤ ε₀ * G := by rw [div_le_iff₀ hε] at hG; linarith
    refine ⟨fun _ => (1 + C * ε₀) * A + K' * (9 * C ^ 2 * ε₀ * (G * s)), by simp,
      by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero], fun ω => ?_⟩
    obtain ⟨Φ, h1, h2, h3⟩ := fan_round (K := K) (k := 1) (d := m) (A₁ := m * lg m) (A₂ := (G + 4 * m) * lg m) hF hn hm hC0
      (hCnm.trans hC) hμ hJ hD hl hr le_rfl (by simpa using hm.le) (by omega) ω
      (by
        have l1 := rnd_le hm ω b.αl
        have l2 := lt_rnd hm ω b.αl
        have r1 := rnd_le hm ω b.αr
        have r2 := lt_rnd hm ω b.αr
        rw [abs_le]; push_cast; constructor <;> linarith)
      (fun t ht => hRS_misor_le hm (by linarith) le_rfl ((misor_le_abs t).trans ht))
      (fun t ht => hRS_misor_le hm (by linarith) (by linarith) ((misor_le_abs t).trans ht))
    refine ⟨Φ, h1, add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hK')⟩
    · refine h2.trans ((hbase 1).trans (le_of_eq (by simp)))
    · refine h3.trans ?_
      have h4 := hdisp (G + 4 * m) (by positivity)
      have h5 : (G + 4 * m) * (C ^ 2 * ε₀ * s) ≤ 5 * G * (C ^ 2 * ε₀ * s) := by gcongr; linarith
      have h6 : m * lg m * s ≤ ε₀ * G * s := by gcongr
      have h7 : 1 * (ε₀ * G * s) ≤ C ^ 2 * (ε₀ * G * s) := by gcongr
      have h8 : 0 ≤ C ^ 2 * ε₀ * (G * s) := by positivity
      rw [← hs]
      nlinarith
  · -- a stack
    have hGm : G ≤ m := by
      refine hG.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : ε₀ ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith
    set k : ℕ := ⌊m / G⌋₊ with hk
    set B : ℝ := k * ((1 + C * ε₀) * A) + K' * (hRS G * s + 5 * m * (C ^ 2 * ε₀ * s)) with hB
    have hhG : hRS G ≤ 4 * ε₀ * m := hRS_tiny hε hε1 hm hm1 hG0 hG
    have hhG0 : 0 ≤ hRS G := hRS_nonneg hG0 (by linarith)
    have hB0 : 0 ≤ B := by positivity
    have hmi : ∀ c : ℝ, Measurable fun ω => rnd m ω c := fun c => measurable_rnd_left m c
    have hii : IntervalIntegrable (fun ω => if rnd m ω b.αl = rnd m ω b.αr then (0 : ℝ) else 1) volume 0 m := by
      refine ii_of_bounded (B := 1) (Measurable.ite (measurableSet_eq_fun (hmi _) (hmi _)) measurable_const
        measurable_const) (fun x => ?_) (fun x => ?_) 0 m <;> split_ifs <;> norm_num
    refine ⟨fun ω => B * (if rnd m ω b.αl = rnd m ω b.αr then (0 : ℝ) else 1), hii.const_mul B, ?_, fun ω => ?_⟩
    · rw [intervalIntegral.integral_const_mul]
      have h1 := prob_ne hm b.αl b.αr
      rw [abs_sub_comm, ← hGd] at h1
      refine (mul_le_mul_of_nonneg_left h1 hB0).trans ?_
      have hkG : (k : ℝ) * G ≤ m := by
        rcases hG0.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using hm.le
        · have := Nat.floor_le (div_nonneg hm.le hG0)
          rwa [le_div_iff₀ h0] at this
      have e : B * G = (k * G) * ((1 + C * ε₀) * A) + K' * (hRS G * (G * s) + 5 * m * (C ^ 2 * ε₀ * (G * s))) := by
        rw [hB]; ring
      rw [e]
      have h2 : (k * G) * ((1 + C * ε₀) * A) ≤ m * ((1 + C * ε₀) * A) := by gcongr
      have h3 : hRS G * (G * s) + 5 * m * (C ^ 2 * ε₀ * (G * s)) ≤ m * (9 * C ^ 2 * ε₀ * (G * s)) := by
        have h4 : hRS G * (G * s) ≤ 4 * ε₀ * m * (G * s) := by gcongr
        have h5 : 1 * (4 * ε₀ * m * (G * s)) ≤ C ^ 2 * (4 * ε₀ * m * (G * s)) := by gcongr
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hK'
      calc _ ≤ m * ((1 + C * ε₀) * A) + K' * (m * (9 * C ^ 2 * ε₀ * (G * s))) := add_le_add h2 h4
        _ = _ := by ring
    · dsimp only
      split_ifs with hc
      · -- no wall
        refine ⟨constFan q b.E (rnd m ω b.αl), fun i => i.elim0, ?_⟩
        rw [constFan_cost, constFan_err _ _ _ _ _ _ (fun x => ?_)]
        · simp
        · rw [Bi.ang]; split_ifs; exacts [rfl, hc.symm]
      · have hne : b.αr - b.αl ≠ 0 := by
          intro h0; apply hc; rw [show b.αr = b.αl by linarith]
        have hGpos : 0 < G := abs_pos.2 hne
        have hk1 : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hGpos]; linarith)
        have hkG : (k : ℝ) * G ≤ m := by
          have := Nat.floor_le (div_nonneg hm.le hG0)
          rwa [le_div_iff₀ hGpos] at this
        have hkG2 : m < (k + 1) * G := by
          have := Nat.lt_floor_add_one (m / G)
          rwa [div_lt_iff₀ hGpos] at this
        -- the rounded values differ by exactly `± m`
        have hdiff : |rnd m ω b.αr - rnd m ω b.αl - k * (b.αr - b.αl)| ≤ G := by
          have l1 := rnd_le hm ω b.αl
          have l2 := lt_rnd hm ω b.αl
          have r1 := rnd_le hm ω b.αr
          have r2 := lt_rnd hm ω b.αr
          obtain ⟨z, hz⟩ : ∃ z : ℤ, rnd m ω b.αr - rnd m ω b.αl = m * z :=
            ⟨⌊(b.αr - ω) / m⌋ - ⌊(b.αl - ω) / m⌋, by unfold rnd; push_cast; ring⟩
          have hz0 : z ≠ 0 := by
            rintro rfl; apply hc; push_cast at hz; linarith
          rcases abs_cases (b.αr - b.αl) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← hGd] at h1
          · have hlt : (z : ℝ) < 2 := by
              by_contra h; push Not at h; nlinarith
            have hgt : (-1 : ℝ) < z := by
              by_contra h; push Not at h; nlinarith
            have h3 : z < 2 := by exact_mod_cast hlt
            have h4 : -1 < z := by exact_mod_cast hgt
            have h5 : z = 1 := by omega
            rw [hz, h5, ← h1, abs_le]; push_cast; constructor <;> linarith
          · have hlt : (z : ℝ) < 1 := by
              by_contra h; push Not at h; nlinarith
            have hgt : (-2 : ℝ) < z := by
              by_contra h; push Not at h; nlinarith
            have h3 : z < 1 := by exact_mod_cast hlt
            have h4 : -2 < z := by exact_mod_cast hgt
            have h5 : z = -1 := by omega
            have h6 : b.αr - b.αl = -G := by linarith
            rw [hz, h5, h6, abs_le]; push_cast; constructor <;> linarith
        obtain ⟨Φ, h1, h2, h3⟩ := fan_round (K := K) (k := k) (d := G) (A₁ := hRS G) (A₂ := (G + 4 * m) * lg m) hF hn hm hC0
          (hCnm.trans hC) hμ hJ hD hl hr hk1 (by nlinarith) (fun _ => hne) ω hdiff
          (fun t ht => hRS_mono (misor_nonneg _) ((misor_le_abs t).trans ht) (by linarith))
          (fun t ht => hRS_misor_le hm (by linarith) (by linarith) ((misor_le_abs t).trans ht))
        refine ⟨Φ, h1, ?_⟩
        rw [mul_one, hB]
        refine add_le_add (h2.trans (hbase k)) (mul_le_mul_of_nonneg_left (h3.trans ?_) hK')
        have h4 := hdisp (G + 4 * m) (by positivity)
        have h5 : (G + 4 * m) * (C ^ 2 * ε₀ * s) ≤ 5 * m * (C ^ 2 * ε₀ * s) := by gcongr; linarith
        linarith

end Paper3.SqrtLimit.S
