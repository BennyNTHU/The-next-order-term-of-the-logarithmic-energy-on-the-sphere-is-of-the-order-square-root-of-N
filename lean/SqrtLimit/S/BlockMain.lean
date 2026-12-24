import SqrtLimit.S.BlockBox

/-!
# Node S, sub-node (B): the block of a square with a wall

`blockStatement : CutStatement → BlockStatement`.

The deep part of the chord has length `L ≥ (1 − ε) arcLen`. For `i < I₂` it carries boxes of length `l_i = c₀ h 9^{−i}` with
start points `(1 + ε) l_i` apart. The ratio `9` and the gaps make all shells, and for each `i` all boxes, *disjoint* (the
excess measure has atoms). One scale `i` has shells of total energy `≤ T₀ h / I₂`; the box that minimises
`energy + W · (energy of the shell)` satisfies the hypotheses of `CutStatement` (`pigeon`). The hypotheses on the angles hold for
every box, since `η₂` is chosen after the smallest length. The constants are chosen in the order
`ε, κ₄, T → a, ε₄, Λ₀ → W, I₂, c₁ → η₂, m₁ → N₀`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (Closed mem_cellS_iff mem_sqo_iff)

namespace Bk

variable {J : ℕ}

theorem enI_eq {N : ℕ} (X : Configuration N) (R : Frame) (q : Sq J) :
    enI X R q = rhoN N * (Excess.excessMeasure X).real (opQ R q) := rfl

theorem enI_le_enQ {N : ℕ} {X : Configuration N} [IsFiniteMeasure (Excess.excessMeasure X)] (hρ : 0 ≤ rhoN N) (R : Frame)
    (q : Sq J) : enI X R q ≤ enQ X R q := by
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hρ
  rintro p ⟨z, h1, h2, h3⟩
  change ‖(p : Space) - act R (frameQ q).u‖ ≤ _
  rw [← h3, ← act_sub, norm_act, norm_sub_rev]
  have h4 := U.CubeMis.dist_centre_sq (q := q) (x := gnom q.1 z) ⟨z, ⟨h1.le, h2.le⟩, rfl⟩
  have e : ((1 : ℝ) / 4) ^ J = ((1 / 2) ^ J) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e] at h4
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ J)]

/-- Disjoint pieces of the open square. -/
theorem sum_le_enI {N : ℕ} {X : Configuration N} [IsFiniteMeasure (Excess.excessMeasure X)] (hρ : 0 ≤ rhoN N) {R : Frame}
    {q : Sq J} {ι : Type*} (s : Finset ι) (B : ι → Set Point) (hm : ∀ i ∈ s, MeasurableSet (B i))
    (hd : (s : Set ι).PairwiseDisjoint B) (hs : ∀ i ∈ s, B i ⊆ opQ R q) :
    ∑ i ∈ s, rhoN N * (Excess.excessMeasure X).real (B i) ≤ enI X R q := by
  rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd hm, enI_eq]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion₂_subset hs)) hρ

/-- One box for both conditions. -/
theorem pigeon {M : ℕ} (hM : 0 < M) (E s : ℕ → ℝ) {W A B : ℝ} (hW : 0 ≤ W) (h1 : ∑ k ∈ Finset.range M, E k ≤ A)
    (h2 : ∑ k ∈ Finset.range M, s k ≤ B) : ∃ k < M, M * (E k + W * s k) ≤ A + W * B := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨k, hk, h⟩ := Finset.exists_le_of_sum_le (s := Finset.range M) (f := fun k => E k + W * s k)
    (g := fun _ => (A + W * B) / M) ⟨0, Finset.mem_range.2 hM⟩ (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hM0.ne']
      gcongr)
  refine ⟨k, Finset.mem_range.1 hk, ?_⟩
  rw [le_div_iff₀ hM0] at h; linarith

theorem measurableSet_rectC (x₀ x₁ l : ℝ) : MeasurableSet (rectC x₀ x₁ l) :=
  ((isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)))).measurableSet

theorem vol_le {S : Set ℂ} {l : ℝ} (hl : 0 < l) (h : ∀ z ∈ S, ‖z‖ ≤ 3 * l) : volume.real S ≤ 64 * l ^ 2 := by
  have h1 : S ⊆ ball (0 : ℂ) (4 * l) := fun z hz => by rw [mem_ball_zero_iff]; linarith [h z hz]
  refine (measureReal_mono h1 measure_ball_lt_top.ne).trans ?_
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  nlinarith [pi_lt_four, sq_nonneg l]

/-- The last estimate. -/
theorem price {ε κ Q L l A E e τ K h M κ₄ I : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hε : ε = κ / 40) (hl : 0 < l)
    (hK : 0 ≤ K) (hh : 0 < h) (hQ0 : 0 ≤ Q) (hQ : (1 - ε) * Q ≤ L) (hL : L ≤ 10 * h) (hM : (1 - ε) * L ≤ (1 + ε) * (M * l))
    (hE0 : 0 ≤ E) (hE : M * E ≤ A) (hA : A ≤ I + κ / 10 * h) (hI : 0 ≤ I) (he : l * e ≤ E + κ₄ * l)
    (hκ₄ : κ₄ * (1 + K) = κ / 200) (hκ40 : 0 < κ₄) (hτ : τ ≤ 2 * κ₄) :
    Q * max 0 (e + K * τ) ≤ (1 + κ) * I + κ * h := by
  have hκh : 0 < κ * h := by positivity
  rcases le_total (e + K * τ) 0 with h0 | h0
  · rw [max_eq_left h0, mul_zero]; positivity
  rw [max_eq_right h0]
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 40 := by rw [hε]; linarith
  have h1 : e + K * τ ≤ E / l + κ / 100 := by
    have h2 : e ≤ E / l + κ₄ := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hl]; linarith
    have h3 : K * τ ≤ K * (2 * κ₄) := by gcongr
    nlinarith
  have hQ2 : Q ≤ 12 * h := by nlinarith
  have hML : Q ≤ (1 + κ / 10) * (M * l) := by
    have h2 : (1 - ε) * ((1 - ε) * Q) ≤ (1 + ε) * (M * l) := le_trans (by gcongr; linarith) hM
    have h3 : 0 ≤ M * l := by
      have : 0 ≤ (1 - ε) * ((1 - ε) * Q) := by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      by_contra hc; push Not at hc
      nlinarith
    have h4 : 1 + ε ≤ (1 - ε) * (1 - ε) * (1 + κ / 10) := by
      rw [show κ / 10 = 4 * ε by rw [hε]; ring]; nlinarith [sq_nonneg ε, mul_pos hε0 (sq_pos_of_pos hε0)]
    have h5 : (1 - ε) * (1 - ε) * Q ≤ (1 - ε) * (1 - ε) * ((1 + κ / 10) * (M * l)) := by
      calc _ ≤ (1 + ε) * (M * l) := by linarith
        _ ≤ (1 - ε) * (1 - ε) * (1 + κ / 10) * (M * l) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (mul_pos (by linarith) (by linarith))
  have h6 : Q * (E / l) ≤ (1 + κ / 10) * (I + κ / 10 * h) := by
    calc Q * (E / l) ≤ (1 + κ / 10) * (M * l) * (E / l) := by gcongr
      _ = (1 + κ / 10) * (M * E) := by field_simp
      _ ≤ _ := by gcongr; exact hE.trans hA
  calc Q * (e + K * τ) ≤ Q * (E / l + κ / 100) := by gcongr
    _ = Q * (E / l) + Q * (κ / 100) := by ring
    _ ≤ (1 + κ / 10) * (I + κ / 10 * h) + 12 * h * (κ / 100) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hκ.le hI]

end Bk

open Bk

set_option maxHeartbeats 4000000 in
/-- **Node S, sub-node (B).** -/
theorem blockStatement : CutStatement → BlockStatement := by
  intro hcut K κ T₀ n hK hκ hκ1 hT₀ hn
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- the constants
  set ε : ℝ := κ / 40 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 40 := by rw [hε]; linarith
  set κ₄ : ℝ := κ / (200 * (1 + K)) with hκ₄
  have hκ40 : 0 < κ₄ := by positivity
  have hκ4e : κ₄ * (1 + K) = κ / 200 := by rw [hκ₄]; field_simp
  have hκ4κ : κ₄ ≤ κ / 200 := by nlinarith
  set T : ℝ := 8 * n * (T₀ + 1) with hT
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  obtain ⟨a, ε₄, Λ₀, N₁, ha0, haκ, hε₄, hcut⟩ := hcut κ₄ T hκ40 (by linarith) hT1
  have ha1 : a ≤ 1 := by linarith
  set W : ℝ := T / ε₄ with hW
  have hW0 : 0 < W := by positivity
  obtain ⟨I₂, hI₂⟩ := exists_nat_ge (10 * W * T₀ / κ)
  have hI0 : (0 : ℝ) < I₂ := lt_of_lt_of_le (by positivity) hI₂
  have hI0' : 0 < I₂ := by exact_mod_cast hI0
  rw [div_le_iff₀ hκ] at hI₂
  set c₀ : ℝ := ε / (200 * n) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set c₁ : ℝ := c₀ / 9 ^ I₂ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨m₁, hm₁, hm₁κ, hm₁h⟩ := exists_hRS hκ40 hκ
  refine ⟨m₁, ε₄ * c₁ ^ 2 / 512, ?_⟩
  obtain ⟨N₂, hN₂, hdir⟩ := box_dir
  set x : ℝ := min (min (1 / 100) (ε / 50)) (min (ε₄ / 10 ^ 9) (c₁ / (|Λ₀| + 1))) with hx
  have hx0 : 0 < x := by positivity
  obtain ⟨N₃, hN₃, hsm⟩ := rho_small hx0
  refine ⟨max N₁ (max N₂ N₃), hm₁, by positivity, fun N hN X hX R J hJ q b hD hen hdev => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hρ, hρ1, hp⟩ := hsm N hN3
  have h3N : 3 ≤ N := hN₃.trans hN3
  haveI := Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer h3N hX)
  set μ := Excess.excessMeasure X with hμ
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hhx : h ≤ x := hJ.2.trans (hp _ (by norm_num))
  have hx1 : x ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hx2 : x ≤ ε / 50 := (min_le_left _ _).trans (min_le_right _ _)
  have hx3 : x ≤ ε₄ / 10 ^ 9 := (min_le_right _ _).trans (min_le_left _ _)
  have hx4 : x ≤ c₁ / (|Λ₀| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hh1 : h ≤ 1 / 100 := hhx.trans hx1
  have hh2 : h ^ 2 ≤ x := by nlinarith
  have hρx : rhoN N ≤ x := by simpa using hp 1 (by norm_num)
  have hρh : rhoN N ≤ x * h := by
    calc rhoN N = rhoN N ^ (29 / 50 : ℝ) * rhoN N ^ (21 / 50 : ℝ) := by
          rw [← Real.rpow_add hρ]; norm_num
      _ ≤ x * h := by
          gcongr
          · exact hp _ (by norm_num)
          · exact hJ.1
  have hΛ : Λ₀ * rhoN N ≤ c₁ * h := by
    calc Λ₀ * rhoN N ≤ (|Λ₀| + 1) * (c₁ / (|Λ₀| + 1) * h) := by
          refine mul_le_mul (by linarith [le_abs_self Λ₀]) (hρh.trans (by gcongr)) hρ.le (by positivity)
      _ = c₁ * h := by field_simp
  have hI : enI X R q ≤ T₀ * h := (enI_le_enQ hρ.le R q).trans hen
  have hIn : 0 ≤ enI X R q := mul_nonneg hρ.le measureReal_nonneg
  -- the chord
  obtain ⟨s₁, L, hL1, hL2, hL3, hball⟩ := chord_int hn hD hε0 (by linarith) hh1 (by rw [← hh]; linarith)
  rw [← hh] at hL2 hL3 hball
  set d : ℝ := ε / 4 * (h / (6 * n)) with hd
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL2
  have hd2 : d ≤ 2 * h := by
    have : h / (6 * n) ≤ h := div_le_self h0.le (by linarith)
    rw [hd]; nlinarith
  -- the scales
  set l : ℕ → ℝ := fun i => c₀ * h / 9 ^ i with hl
  have hl0 : ∀ i, 0 < l i := fun i => by positivity
  have hl1 : ∀ i, l i ≤ c₀ * h := fun i => div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hl2 : ∀ i < I₂, c₁ * h ≤ l i := fun i hi => by
    simp only [hl, hc₁]
    rw [div_mul_eq_mul_div]
    gcongr
    norm_num
  have hdl : 3 * (c₀ * h) < d := by
    have e1 : 3 * (c₀ * h) = 3 / 200 * (ε * h / n) := by rw [hc₀]; field_simp
    have e2 : d = 1 / 24 * (ε * h / n) := by rw [hd]; field_simp; norm_num
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hbx : ∀ i, 2 * a * l i + l i ≤ 3 * l i := fun i => by nlinarith [hl0 i]
  have hbd : ∀ i, 2 * a * l i + l i < d := fun i => by linarith [hbx i, hl1 i]
  have hlL : ∀ i, l i ≤ ε / 50 * L := fun i => by
    refine (hl1 i).trans ?_
    calc c₀ * h = ε / 50 * (h / (4 * n)) := by rw [hc₀]; field_simp; norm_num
      _ ≤ _ := by gcongr
  set M : ℕ → ℕ := fun i => ⌊L / ((1 + ε) * l i)⌋₊ with hM
  have hM1 : ∀ i, (M i : ℝ) * ((1 + ε) * l i) ≤ L := fun i => by
    have := hl0 i
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hM2 : ∀ i, (1 - ε) * L ≤ (1 + ε) * (M i * l i) := fun i => by
    have h1 := hl0 i
    have h2 := Nat.lt_floor_add_one (L / ((1 + ε) * l i))
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : (1 + ε) * l i ≤ 2 * (ε / 50 * L) := by
      have := hlL i
      gcongr; linarith
    have h4 : 0 < ε * L := by positivity
    change L < ((M i : ℝ) + 1) * ((1 + ε) * l i) at h2
    nlinarith
  have hMl : ∀ i, h / (8 * n) ≤ M i * l i := fun i => by
    have h1 := hM2 i
    have h2 : 0 ≤ (M i : ℝ) * l i := mul_nonneg (Nat.cast_nonneg _) (hl0 i).le
    have e1 : h / (8 * n) = 1 / 2 * (h / (4 * n)) := by field_simp; norm_num
    rw [e1]; nlinarith
  have hMp : ∀ i, 0 < M i := fun i => by
    rcases Nat.eq_zero_or_pos (M i) with h1 | h1
    · have h2 := hMl i
      rw [h1, Nat.cast_zero, zero_mul] at h2
      have : 0 < h / (8 * n) := by positivity
      linarith
    · exact h1
  set ψ : ℕ → ℕ → ℝ := fun i k => s₁ + k * ((1 + ε) * l i) with hψ
  have hψm : ∀ i, ∀ k < M i, ψ i k ∈ Icc s₁ (s₁ + L) := fun i k hk => by
    have h1 := hl0 i
    have h2 : (k : ℝ) * ((1 + ε) * l i) ≤ M i * ((1 + ε) * l i) := by
      have : (k : ℝ) ≤ M i := by exact_mod_cast hk.le
      gcongr
    have h3 : 0 ≤ (k : ℝ) * ((1 + ε) * l i) := by positivity
    exact ⟨by simp only [hψ]; linarith, by simp only [hψ]; linarith [hM1 i]⟩
  set F : ℕ → ℕ → Frame := fun i k => bF R b.E (ψ i k) with hF
  have hcl : ∀ i, ∀ k < M i, ∀ e : Space, ‖e‖ ≤ d → Closed q (cp b.E (ψ i k) + e) := fun i k hk =>
    hball _ (hψm i k hk)
  have hdisj : ∀ i, ∀ k < M i, ∀ k' < M i, k < k' → ∀ x₀ x₁, Disjoint (boxS (F i k) x₀ x₁ (l i)) (boxS (F i k') x₀ x₁ (l i)) := by
    intro i k hk k' hk' hkk x₀ x₁
    have h1 := hl0 i
    have h2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk
    have h3 := (hψm i k hk).1
    have h4 := (hψm i k' hk').2
    refine disj_box ?_ h1.le (by linarith)
    simp only [hψ]
    have h5 : ((k : ℝ) + 1) * ((1 + ε) * l i) ≤ k' * ((1 + ε) * l i) := by gcongr
    nlinarith [mul_pos hε0 h1]
  -- energies
  set En : ℕ → ℕ → ℝ := fun i k => rhoN N * μ.real (boxS (F i k) 0 (2 * a * l i) (l i)) with hEn
  set Sh : ℕ → ℕ → ℝ := fun i k => rhoN N * μ.real (boxS (F i k) (a * l i / 4) (2 * a * l i) (l i)) with hSh
  have hEn1 : ∀ i, ∑ k ∈ Finset.range (M i), En i k ≤ enI X R q := by
    intro i
    refine sum_le_enI hρ.le _ (fun k => boxS (F i k) 0 (2 * a * l i) (l i)) (fun k _ => measurableSet_boxS _ _ _ _) ?_
      fun k hk => box_sub (hcl i k (Finset.mem_range.1 hk)) (hbd i)
    intro k hk k' hk' hne
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hdisj i k hk k' hk' h1 _ _
    · exact (hdisj i k' hk' k hk h1 _ _).symm
  have hSh1 : ∑ i ∈ Finset.range I₂, ∑ k ∈ Finset.range (M i), Sh i k ≤ enI X R q := by
    rw [Finset.sum_sigma']
    refine sum_le_enI hρ.le _ (fun p : (_ : ℕ) × ℕ => boxS (F p.1 p.2) (a * l p.1 / 4) (2 * a * l p.1) (l p.1))
      (fun p _ => measurableSet_boxS _ _ _ _) ?_ fun p hp => box_sub (hcl p.1 p.2 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).2)) (hbd p.1)
    have key : ∀ i i' k k', i < i' → Disjoint (boxS (F i k) (a * l i / 4) (2 * a * l i) (l i))
        (boxS (F i' k') (a * l i' / 4) (2 * a * l i') (l i')) := by
      intro i i' k k' hii
      have h1 := hl0 i
      refine disj_shell ?_ (by positivity) ?_
      · have h2 : l i' ≤ l i / 9 := by
          simp only [hl]
          rw [div_div, ← pow_succ]
          gcongr
          · norm_num
          · omega
        nlinarith
      · linarith [hbd i]
    rintro ⟨i, k⟩ hp ⟨i', k'⟩ hp' hne
    have hk := Finset.mem_range.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hp)).2
    have hk' := Finset.mem_range.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hp')).2
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact key i i' k k' h1
    · subst h1
      have h2 : k ≠ k' := fun h2 => hne (by rw [h2])
      rcases lt_or_gt_of_ne h2 with h1 | h1
      · exact hdisj i k hk k' hk' h1 _ _
      · exact (hdisj i k' hk' k hk h1 _ _).symm
    · exact (key i' i k' k h1).symm
  -- the scale
  obtain ⟨i, hi, hi1⟩ := Finset.exists_le_of_sum_le (s := Finset.range I₂) (f := fun i => ∑ k ∈ Finset.range (M i), Sh i k)
    (g := fun _ => enI X R q / I₂) ⟨0, Finset.mem_range.2 hI0'⟩ (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hI0.ne']; exact hSh1)
  have hi := Finset.mem_range.1 hi
  -- the box
  obtain ⟨k, hk, hk1⟩ := pigeon (hMp i) (En i) (Sh i) hW0.le (hEn1 i) hi1
  have hWS : W * (enI X R q / I₂) ≤ κ / 10 * h := by
    rw [mul_div_assoc', div_le_iff₀ hI0]
    calc W * enI X R q ≤ W * (T₀ * h) := by gcongr
      _ = (10 * W * T₀) * (h / 10) := by ring
      _ ≤ (I₂ * κ) * (h / 10) := by gcongr
      _ = _ := by ring
  have hl0i := hl0 i
  have hMi : (0 : ℝ) < M i := by exact_mod_cast hMp i
  have hE0 : 0 ≤ En i k := mul_nonneg hρ.le measureReal_nonneg
  have hS0 : 0 ≤ Sh i k := mul_nonneg hρ.le measureReal_nonneg
  have hT' : En i k + W * Sh i k ≤ T * l i := by
    have h1 : enI X R q + W * (enI X R q / I₂) ≤ (T₀ + 1) * h := by nlinarith
    have h2 : (T₀ + 1) * h = T * (h / (8 * n)) := by rw [hT]; field_simp
    have h3 : M i * (En i k + W * Sh i k) ≤ M i * (T * l i) := by
      calc _ ≤ T * (h / (8 * n)) := by rw [← h2]; exact hk1.trans h1
        _ ≤ T * (M i * l i) := by gcongr; exact hMl i
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hMi
  have hSε : Sh i k ≤ ε₄ * l i := by
    have h1 : W * Sh i k ≤ W * (ε₄ * l i) := by
      have : W * (ε₄ * l i) = T * l i := by rw [hW]; field_simp
      linarith
    exact le_of_mul_le_mul_left h1 hW0
  -- the angles
  have hdirS : ∀ (α : ℝ) (S : Set ℂ), MeasurableSet S → (∀ z ∈ S, ‖z‖ ≤ 3 * l i) →
      (∀ z ∈ S, b.ang (gnomF (tF b.E (ψ i k) 0) z) = α) →
      ∫ z in S, ‖dir6 X (F i k) (gnomF (F i k) z) - Complex.exp ((6 * (α - angleIn (frameQ q) b.E.v) : ℝ) * Complex.I)‖ ≤
        ε₄ * l i ^ 2 := by
    intro α S hS h1 h2
    refine (hdir N hN2 X hX R J q b (ψ i k) d α S (by linarith) hd2 (by positivity) (hcl i k hk) hS
      (fun z hz => by linarith [h1 z hz, hl1 i]) h2).trans ?_
    rw [← hh]
    have h3 := vol_le hl0i h1
    have h4 : 256 * dev X R q b ≤ ε₄ / 2 * l i ^ 2 := by
      calc 256 * dev X R q b ≤ 256 * (ε₄ * c₁ ^ 2 / 512 * h ^ 2) := by gcongr
        _ = ε₄ / 2 * (c₁ * h) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact hl2 i hi
    have h5 : 10 ^ 6 * (h ^ 2 + rhoN N) ≤ ε₄ / 200 := by linarith
    calc _ ≤ ε₄ / 2 * l i ^ 2 + ε₄ / 200 * (64 * l i ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hε₄ (pow_pos hl0i 2)]
  have hin : ∀ z : ℂ, ⟪gnomF (tF b.E (ψ i k) 0) z, b.E.v⟫_ℝ = (√(1 + ‖z‖ ^ 2))⁻¹ * z.re := fun z => by
    rw [← tF0_v b.E (ψ i k)]; exact inner_gnomF_v _ _
  obtain ⟨b₀, hb1, hb2, hb3, hb4, hb5⟩ := hcut N hN1 X hX (F i k) (l i) (b.αl - angleIn (frameQ q) b.E.v)
    (b.αr - angleIn (frameQ q) b.E.v) (hΛ.trans (hl2 i hi))
    ((hl1 i).trans (le_trans (by
      have : c₀ ≤ 1 := by
        rw [hc₀, div_le_one (by positivity)]; linarith
      nlinarith) hJ.2))
    (le_trans (le_add_of_nonneg_right (by positivity)) hT') hSε
    (hdirS b.αr _ (measurableSet_rectC _ _ _) (fun z hz => (norm_le_box (abs_le.2
        ⟨by have := hz.1; have : 0 < a * l i := by positivity
            linarith, hz.2.1⟩) hz.2.2.1 hz.2.2.2).trans (hbx i)) fun z hz => by
      have h1 : 0 ≤ z.re := le_trans (by positivity) hz.1
      rw [Bi.ang, hin, if_neg (not_lt.2 (mul_nonneg (fac_pos z).le h1))])
    (hdirS b.αl _ (measurableSet_rectC _ _ _) (fun z hz => (norm_le_box (abs_le.2
        ⟨hz.1, by have := hz.2.1; have : 0 < a * l i := by positivity
                  linarith⟩) hz.2.2.1 hz.2.2.2).trans (hbx i)) fun z hz => by
      have h1 : z.re < 0 := lt_of_le_of_lt hz.2.1 (by have : 0 < a * l i := by positivity
                                                      linarith)
      rw [Bi.ang, hin, if_pos (mul_neg_of_pos_of_neg (fac_pos z) h1)])
  -- raise `m`
  obtain ⟨𝔟, e1, e2, e3, e4, e5, e6⟩ : ∃ 𝔟 : Block, 𝔟.βl = b₀.βl ∧ 𝔟.βr = b₀.βr ∧ m₁ ≤ 𝔟.m ∧ 𝔟.m ≤ κ ∧
      𝔟.eLen = b₀.eLen ∧ 𝔟.tol ≤ 2 * κ₄ := by
    rcases le_total m₁ b₀.m with h1 | h1
    · exact ⟨b₀, rfl, rfl, h1, by linarith, rfl, by linarith⟩
    · obtain ⟨b', k1, k2, k3, k4, k5⟩ := raise b₀ h1 (by linarith)
      exact ⟨b', k1, k2, k3.ge, k3.le.trans hm₁κ, k4, by linarith⟩
  refine ⟨𝔟, e1.trans hb1, e2.trans hb2, e3, e4, ?_⟩
  have hQ0 : 0 ≤ arcLen b.E q := measureReal_nonneg
  refine price (A := enI X R q + W * (enI X R q / I₂)) (M := M i) hκ hκ1 hε hl0i hK h0 hQ0 hL1 hL3 (hM2 i) hE0 ?_ (by linarith) hIn
    (by rw [e5]; exact hb5) hκ4e hκ40 e6
  refine le_trans ?_ hk1
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end Paper3.SqrtLimit.S
