import SqrtLimit.U.Patch.Strain
import SqrtLimit.U.Defs

/-!
# Node G (`PatchProp`), part 7: covering numbers of a part of the defect set

Adapted from `SqrtUpper/A/Cover.lean`, but the covering numbers are summed over the scales (`Spread`). With `R = 2^i ρ`:
* the crude lines: at most `120 (2^M+1)/R` points (`net_crude`), sum over `i`: `240 (2^M+1)/ρ`;
* the cores of an edge: `min(12εθ/ρ, 4ε/R) + 1`, sum over `i`: `12(2l+1)εθ/ρ` (`sum_min`) and `#i`;
* the end segments: `16D/R + 1`, sum over `i`: `32/θ` and `#i`; `#i ≤ 17/t` (`scales_le`).
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.A3.Cover

variable {c : Consts} (S : Setup c)

/-! ## Nets -/

theorem net_cores' (e : S.LowE) {R : ℝ} (hR : 0 < R) :
    Net (S.cores e) R (min (12 * eps S.J * S.θ e / S.ρ) (4 * eps S.J / R) + 1) := by
  classical
  have hlen := len_le S.hJ e.1
  rcases le_total (12 * eps S.J * S.θ e / S.ρ) (4 * eps S.J / R) with h | h
  · rw [min_eq_left h]
    refine ⟨(Finset.range ((S.W e).n + 1)).image fun k =>
      gc e.1.frame.u e.1.frame.v e.1.frame.uu e.1.frame.vv e.1.frame.uv ((S.W e).y k), ?_, ?_⟩
    · rintro P ⟨k, hk, hP⟩
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
      rw [show P = _ from Subtype.ext (hP.trans (Ψe_axis e.1 _)), dist_self]
      exact hR.le
    · refine (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range _))).trans ?_
      push_cast
      linarith [n_le' S e]
  · rw [min_eq_right h]
    refine (net_edge e.1 (len_nonneg e.1) hR).mono ?_ ?_
    · rintro P ⟨k, hk, hP⟩
      refine ⟨_, ?_, (S.y_mono e hk le_rfl).trans (S.W e).y_n, hP⟩
      rw [← (S.W e).y_zero]; exact S.y_mono e (Nat.zero_le _) hk
    · rw [sub_zero]; gcongr

theorem net_endSeg' (e : S.LowE) {R : ℝ} (hR : 0 < R) :
    Net (S.endSeg e) R (16 * S.D e / R + 1) := by
  refine (net_edge e.1 (S.W e).y_n hR).mono (fun P hP => hP) ?_
  have h3 : e.1.len - (S.W e).y (S.W e).n ≤ 16 * S.D e := by
    have : e.1.len - 16 * S.D e ≤ (S.W e).y (S.W e).n := (S.W e).y_end
    linarith
  gcongr

theorem crude_dvd' {m : ℕ} (h : S.Crude m) : 2 ^ (S.J - S.M) ∣ m := by
  rcases h with rfl | h
  · exact dvd_zero _
  · exact (pow_dvd_pow 2 (by omega)).trans pow_padicValNat_dvd

theorem net_circ' (f : Fin 6) (vert : Bool) (m : ℕ) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Net (S.circ f vert m) R (10 / R) := by
  set a : ℝ := -1 + 2 * (m : ℝ) / 2 ^ S.J with ha
  set x : Space := if vert then (face f).v else (face f).w with hx
  have hxu : ⟪x, (face f).u⟫_ℝ = 0 := by
    rw [hx]; split_ifs
    · rw [real_inner_comm]; exact (face f).uv
    · rw [real_inner_comm]; exact (face f).uw
  have hxx : ⟪x, x⟫_ℝ = 1 := by
    rw [hx]; split_ifs
    · exact (face f).vv
    · exact (face f).ww
  refine (net_circle (m := x - a • (face f).u) ?_ hR hR2).mono ?_ le_rfl
  · intro h0
    have := congrArg (fun p => ⟪x, p⟫_ℝ) h0
    simp only [inner_sub_right, inner_smul_right, hxu, hxx, inner_zero_right] at this
    norm_num at this
  · intro P hP
    have hP' : ⟪(P : Space), x⟫_ℝ = a * ⟪(P : Space), (face f).u⟫_ℝ := hP.2
    show ⟪(P : Space), x - a • (face f).u⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, hP', sub_self]

theorem net_crude' {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Net {P | ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ P ∈ S.circ f vert m} R (120 * (2 ^ S.M + 1) / R) := by
  refine (net_iUnion (α := Fin 6 × Bool × Fin (2 ^ S.M + 1))
    (P := fun x => S.circ x.1 x.2.1 (2 ^ (S.J - S.M) * x.2.2))
    (fun x => net_circ' S _ _ _ hR hR2)).mono ?_ ?_
  · rintro P ⟨f, vert, m, hm, hc, hP⟩
    obtain ⟨k, rfl⟩ := crude_dvd' S hc
    have hk : k ≤ 2 ^ S.M := by
      refine Nat.le_of_mul_le_mul_left (hm.trans_eq ?_) (by positivity : 0 < 2 ^ (S.J - S.M))
      rw [← pow_add]; congr 1; have := S.hM; omega
    exact mem_iUnion.mpr ⟨(f, vert, ⟨k, Nat.lt_succ_of_le hk⟩), hP⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)

/-! ## Sums over the scales -/

/-- `Σ_i 1/(2^i ρ) ≤ 2/ρ`. -/
theorem sum_scale {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x / (2 ^ i * ρ) ≤ 2 * x / ρ := by
  have h : ∀ i ∈ Finset.range n, x / (2 ^ i * ρ) = x / ρ * (1 / 2) ^ i := fun i _ => by
    rw [one_div_pow]; field_simp
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_half_le n) (by positivity)).trans (le_of_eq (by ring))

/-- `Σ_i min(a, x/(2^i ρ)) ≤ k a + 2x/(2^k ρ)`. -/
theorem sum_min {ρ a x : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hx : 0 ≤ x) (k n : ℕ) :
    ∑ i ∈ Finset.range n, min a (x / (2 ^ i * ρ)) ≤ k * a + 2 * (x / 2 ^ k) / ρ := by
  have h0 : ∀ i : ℕ, 0 ≤ min a (x / (2 ^ i * ρ)) := fun i => le_min ha (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n ≤ k + n by omega)) fun i _ _ => h0 i).trans ?_
  rw [Finset.sum_range_add]
  refine add_le_add ?_ ((Finset.sum_le_sum fun i _ => ?_).trans
    (sum_scale hρ (by positivity : 0 ≤ x / 2 ^ k) n))
  · refine (Finset.sum_le_card_nsmul _ _ a fun i _ => min_le_left _ _).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [pow_add]; field_simp

/-- The number of scales: `I + 1 ≤ 17/t` if `2^I ρ ≤ 2`. -/
theorem scales_le {I : ℕ} (hI : 2 ^ I * S.ρ ≤ 2) : ((I + 1 : ℕ) : ℝ) * S.t ≤ 17 := by
  have h1 : S.t ^ 15 ≤ S.ρ := S.lo
  have h2 : (2 : ℝ) ^ I * S.t ^ 15 ≤ 2 := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hI
  have h3 : I ≤ 15 * S.n + 1 := by
    by_contra h
    have h4 : (2 : ℝ) ^ (15 * S.n + 2) ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (15 * S.n + 2) * S.t ^ 15 = 4 := by
      rw [pow_add, Setup.t, ← pow_mul, mul_comm S.n 15, mul_right_comm, ← mul_pow]; norm_num
    have h6 := mul_le_mul_of_nonneg_right h4 (pow_pos S.t_pos 15).le
    linarith
  have h4 : (S.n : ℝ) * S.t ≤ 1 := by
    have h5 : S.n ≤ 2 ^ S.n := Nat.lt_two_pow_self.le
    have h6 : (S.n : ℝ) ≤ 2 ^ S.n := by exact_mod_cast h5
    refine (mul_le_mul_of_nonneg_right h6 S.t_pos.le).trans_eq ?_
    rw [Setup.t, ← mul_pow]; norm_num
  have h5 : ((I + 1 : ℕ) : ℝ) ≤ 15 * S.n + 2 := by exact_mod_cast (by omega : I + 1 ≤ 15 * S.n + 2)
  have h6 := mul_le_mul_of_nonneg_right h5 S.t_pos.le
  have h7 : S.t ≤ 1 := S.t_le.trans (by norm_num)
  linarith

/-! ## The covering numbers -/

/-- The covering numbers at the scale `R = 2^i ρ`; `χ = 1` if there are crude lines. -/
def num (E : Finset (Edge S.J)) (χ : ℝ) (i : ℕ) : ℝ :=
  χ * (120 * (2 ^ S.M + 1)) / (2 ^ i * S.ρ) +
    ∑ e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E),
      ((min (12 * eps S.J * S.θ e / S.ρ) (4 * eps S.J / (2 ^ i * S.ρ)) + 1) +
        (16 * S.D e / (2 ^ i * S.ρ) + 1))

theorem sum_num {E : Finset (Edge S.J)} {Q χ : ℝ} (hQ : 0 ≤ Q) (hχ : 0 ≤ χ)
    (hE : ∀ l, S.M < l → ((E.filter fun e => e.level = l).card : ℝ) ≤ Q * 2 ^ l * 2 ^ S.J)
    {I : ℕ} (hI : 2 ^ I * S.ρ ≤ 2) :
    ∑ i ∈ Finset.range (I + 1), num S E χ i ≤
      (χ * (240 * (2 ^ S.M + 1)) + Q * (168 * c.C' * (S.M + 1) * (1 / 2) ^ S.M +
        (2 ^ 18 * 2 ^ S.M + 2 ^ 22) * S.t)) / S.ρ := by
  have hρ := S.ρ_pos
  have ht := S.t_pos
  have hε := eps_pos S.J
  have h2J := eps_mul S.J
  have h2Jt : (2 : ℝ) ^ S.J * S.t ^ 4 = 1 := by rw [← S.eps_t, mul_comm]; exact h2J
  unfold num
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  -- one edge
  have hedge : ∀ e : S.LowE, ∑ i ∈ Finset.range (I + 1),
      ((min (12 * eps S.J * S.θ e / S.ρ) (4 * eps S.J / (2 ^ i * S.ρ)) + 1) +
        (16 * S.D e / (2 ^ i * S.ρ) + 1)) ≤
      12 * eps S.J / S.ρ * (thl c S.M e.1.level * (2 * e.1.level + 1)) + 32 * (1 / thl c S.M e.1.level) +
        2 * (I + 1 : ℕ) := by
    intro e
    have hθ := S.θ_pos e
    have h1 := sum_min hρ (by positivity : 0 ≤ 12 * eps S.J * S.θ e / S.ρ)
      (by positivity : 0 ≤ 4 * eps S.J) (2 * e.1.level) (I + 1)
    have h2 := sum_scale hρ (by have := S.D_pos e; positivity : 0 ≤ 16 * S.D e) (I + 1)
    have h3 : 2 * (4 * eps S.J / 2 ^ (2 * e.1.level)) / S.ρ ≤ 12 * eps S.J * S.θ e / S.ρ := by
      have a1 := thl_ge c S.M e.1.level
      have a2 := c.hC'
      have a3 : (0 : ℝ) < (1 / 4) ^ e.1.level := by positivity
      have a4 : 8 * (1 / 4 : ℝ) ^ e.1.level ≤ S.θ e := le_trans (by nlinarith) a1
      have a5 : 4 * eps S.J / 2 ^ (2 * e.1.level) = 4 * eps S.J * (1 / 4) ^ e.1.level := by
        rw [pow_mul, one_div_pow]; norm_num; rfl
      rw [a5]
      have a6 := mul_le_mul_of_nonneg_left a4 hε.le
      have a7 : 0 < eps S.J * S.θ e := by positivity
      refine div_le_div_of_nonneg_right ?_ hρ.le
      linarith
    have h4 : 2 * (16 * S.D e) / S.ρ = 32 * (1 / S.θ e) := by
      rw [← D_div]; ring
    rw [h4] at h2
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast at h1 ⊢
    have e1 : 12 * eps S.J / S.ρ * (thl c S.M e.1.level * (2 * e.1.level + 1)) =
        2 * e.1.level * (12 * eps S.J * S.θ e / S.ρ) + 12 * eps S.J * S.θ e / S.ρ := by
      simp only [Setup.θ]; ring
    rw [e1]
    linarith
  -- all edges
  have hall := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E)) =>
    hedge e).trans (S.sum_level_le hE (g := fun l =>
      12 * eps S.J / S.ρ * (thl c S.M l * (2 * l + 1)) + 32 * (1 / thl c S.M l) + 2 * (I + 1 : ℕ))
      fun l => by have := thl_pos c S.M l; positivity)
  have e1 : ∀ l : ℕ, Q * 2 ^ l * 2 ^ S.J * (12 * eps S.J / S.ρ * (thl c S.M l * (2 * l + 1)) +
      32 * (1 / thl c S.M l) + 2 * (I + 1 : ℕ)) =
      12 * Q / S.ρ * (2 ^ l * (thl c S.M l * (2 * l + 1))) +
        32 * Q * 2 ^ S.J * (2 ^ l * (1 / thl c S.M l)) + 2 * Q * 2 ^ S.J * (I + 1 : ℕ) * 2 ^ l := by
    intro l
    linear_combination (12 * Q / S.ρ * (2 ^ l * (thl c S.M l * (2 * l + 1)))) * h2J
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hall
  have h3 := mul_le_mul_of_nonneg_left (sum_main c S.M S.J) (by positivity : 0 ≤ 12 * Q / S.ρ)
  have h4 := mul_le_mul_of_nonneg_left (sum_rest S) (by positivity : 0 ≤ 32 * Q * 2 ^ S.J)
  have h5 := mul_le_mul_of_nonneg_left (sum_two S.M S.J)
    (by positivity : 0 ≤ 2 * Q * 2 ^ S.J * (I + 1 : ℕ))
  have h4' : 32 * Q * 2 ^ S.J * (2 ^ 13 * 2 ^ S.M * S.t ^ 5 / S.ρ) =
      Q * (2 ^ 18 * 2 ^ S.M * S.t) / S.ρ := by
    linear_combination (Q * (2 ^ 18 * 2 ^ S.M * S.t) / S.ρ) * h2Jt
  have h5' : 2 * Q * 2 ^ S.J * (I + 1 : ℕ) * (2 * 2 ^ S.J) ≤ Q * (2 ^ 22 * S.t) / S.ρ := by
    have a1 := scales_le S hI
    have a2 : S.ρ ≤ 2 ^ 15 * S.t ^ 15 := S.hi
    rw [le_div_iff₀ hρ]
    have a3 : S.t ^ 5 ≤ 1 := pow_le_one₀ ht.le (S.t_le.trans (by norm_num))
    calc 2 * Q * 2 ^ S.J * (I + 1 : ℕ) * (2 * 2 ^ S.J) * S.ρ
        ≤ 2 * Q * 2 ^ S.J * (I + 1 : ℕ) * (2 * 2 ^ S.J) * (2 ^ 15 * S.t ^ 15) := by gcongr
      _ = 2 ^ 17 * Q * ((I + 1 : ℕ) * S.t) * S.t ^ 5 * S.t * (2 ^ S.J * S.t ^ 4) ^ 2 := by ring
      _ ≤ 2 ^ 17 * Q * 17 * 1 * S.t * (2 ^ S.J * S.t ^ 4) ^ 2 := by gcongr
      _ = 2 ^ 17 * 17 * (Q * S.t) := by rw [h2Jt]; ring
      _ ≤ _ := by nlinarith [mul_nonneg hQ ht.le]
  have h6 := sum_scale hρ (by positivity : 0 ≤ χ * (120 * (2 ^ S.M + 1))) (I + 1)
  rw [h4'] at h4
  refine (add_le_add h6 (hall.trans (add_le_add (add_le_add h3 h4) (h5.trans h5')))).trans
    (le_of_eq ?_)
  ring

/-- **Spread** of a set near the crude lines (if `χ = 1`) and the cores and end segments of the edges in `E`. -/
theorem spread {E : Finset (Edge S.J)} {Q χ C₆ : ℝ} (hQ : 0 ≤ Q) (hχ : χ = 0 ∨ χ = 1) (hC₆ : 0 ≤ C₆)
    (hE : ∀ l, S.M < l → ((E.filter fun e => e.level = l).card : ℝ) ≤ Q * 2 ^ l * 2 ^ S.J)
    {P : Set Point} (hP : ∀ x ∈ P, ∃ y : Point, dist x y ≤ C₆ * S.ρ ∧
      ((χ = 1 ∧ ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ y ∈ S.circ f vert m) ∨
        ∃ e : S.LowE, e.1 ∈ E ∧ (y ∈ S.cores e ∨ y ∈ S.endSeg e))) :
    Spread (2 * (C₆ + 1)) S.ρ P
      ((χ * (240 * (2 ^ S.M + 1)) + Q * (168 * c.C' * (S.M + 1) * (1 / 2) ^ S.M +
        (2 ^ 18 * 2 ^ S.M + 2 ^ 22) * S.t)) / S.ρ) := by
  classical
  have hρ := S.ρ_pos
  have hχ0 : 0 ≤ χ := by rcases hχ with h | h <;> simp [h]
  have hε := eps_pos S.J
  refine ⟨num S E χ, fun i => ?_, fun i hi => ?_, fun I hI => sum_num S hQ hχ0 hE hI⟩
  · unfold num
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
    have := S.θ_pos e; have := S.D_pos e
    positivity
  · set R := 2 ^ i * S.ρ with hRdef
    have hR : 0 < R := by positivity
    have hρR : S.ρ ≤ R := le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
    have h1 : Net {y : Point | χ = 1 ∧ ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ y ∈ S.circ f vert m} R
        (χ * (120 * (2 ^ S.M + 1)) / R) := by
      rcases hχ with h | h
      · refine ⟨∅, fun y hy => ?_, by rw [h]; simp⟩
        have := hy.1; rw [h] at this; norm_num at this
      · rw [h, one_mul]; exact (net_crude' S hR hi).mono (fun y hy => hy.2) le_rfl
    have h2 : Net (⋃ e : S.LowE, if e.1 ∈ E then S.cores e ∪ S.endSeg e else ∅) R
        (∑ e : S.LowE, if e.1 ∈ E then
          ((min (12 * eps S.J * S.θ e / S.ρ) (4 * eps S.J / R) + 1) + (16 * S.D e / R + 1)) else 0) := by
      refine net_iUnion fun e => ?_
      split_ifs
      · exact (net_cores' S e hR).union (net_endSeg' S e hR)
      · exact ⟨∅, fun y hy => absurd hy (notMem_empty y), by simp⟩
    rw [← Finset.sum_filter] at h2
    obtain ⟨k, T, t1, t2, t3⟩ := (h1.union h2).coveredBy (δ := C₆ * S.ρ) hR.le (by positivity)
    refine ⟨k, T, fun x hx => t1 ?_, fun j => (t2 j).trans ?_, t3⟩
    · obtain ⟨y, hd, hy | ⟨e, he, hy⟩⟩ := hP x hx
      · exact ⟨y, Or.inl hy, hd⟩
      · exact ⟨y, Or.inr (mem_iUnion.mpr ⟨e, by rw [if_pos he]; exact hy⟩), hd⟩
    · have : C₆ * S.ρ ≤ C₆ * R := by gcongr
      rw [mul_assoc, ← hRdef]; linarith

end Paper3.SqrtLimit.U.Patch'
