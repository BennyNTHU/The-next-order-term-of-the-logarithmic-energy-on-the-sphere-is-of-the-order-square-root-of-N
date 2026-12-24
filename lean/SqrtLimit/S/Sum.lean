import SqrtLimit.S.Cell

/-!
# Node S, assembly, part 3: the sum over the squares, and the choice of the offset `ω`
-/

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom centre)
open Paper3.SqrtLimit.U.CubeMis (misor_nonneg misor_lt_one measurable_misor misor_neg)

variable {J : ℕ}

theorem hRS_misor_add (s t : ℝ) : hRS (misor (s + t)) ≤ hRS (misor s) + hRS (misor t) := by
  have h1 := misor_add_le s t
  rcases le_or_gt (misor s + misor t) 1 with h | h
  · exact (hRS_mono (misor_nonneg _) h1 h).trans (hRS_add (misor_nonneg _) (misor_nonneg _))
  · linarith [(hRS_misor (s + t)).2, hRS_ge (misor_nonneg s) (misor_lt_one s).le,
      hRS_ge (misor_nonneg t) (misor_lt_one t).le]

/-- The body of the first part of `GridStatement` with its constant. -/
def GridBody (C : ℕ) : Prop :=
  1 ≤ C ∧ (∀ (J : ℕ) (q : Sq J), Nat.card {q' : Sq J // (cellS q ∩ cellS q').Nonempty} ≤ C) ∧
    ∀ (J : ℕ) (q q' : Sq J), q ≠ q' → ∀ f : Space → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      bdP q q' f ≤ C * bdI q' f

open Classical in
/-- Sums over pairs of neighbours. -/
theorem pairs_le {C : ℕ} (hG : GridBody C) {f : Sq J → Sq J → ℝ} {a : Sq J → ℝ} (ha : ∀ q, 0 ≤ a q)
    (h0 : ∀ q q', ¬(cellS q ∩ cellS q').Nonempty → f q q' ≤ 0) (h : ∀ q q', q ≠ q' → f q q' ≤ a q + a q') :
    ∑ q, ∑ q' ∈ Finset.univ.erase q, f q q' ≤ 2 * C * ∑ q, a q := by
  have hcard : ∀ q : Sq J, ∑ q' : Sq J, (if (cellS q ∩ cellS q').Nonempty then a q else 0) ≤ C * a q := by
    intro q
    have h1 := hG.2.1 J q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (ha q)
  calc ∑ q, ∑ q' ∈ Finset.univ.erase q, f q q'
      ≤ ∑ q, ∑ q', ((if (cellS q ∩ cellS q').Nonempty then a q else 0) +
          (if (cellS q' ∩ cellS q).Nonempty then a q' else 0)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hnn : ∀ q', 0 ≤ (if (cellS q ∩ cellS q').Nonempty then a q else 0) +
            (if (cellS q' ∩ cellS q).Nonempty then a q' else 0) := fun q' => by
          refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact ha _ | exact le_rfl
        refine le_trans (Finset.sum_le_sum fun q' hq' => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q Finset.univ) fun q' _ _ => hnn q')
        rw [inter_comm (cellS q') (cellS q)]
        split_ifs with hc
        · exact h q q' (Finset.ne_of_mem_erase hq').symm
        · simpa using h0 q q' hc
    _ = ∑ q, ∑ q', (if (cellS q ∩ cellS q').Nonempty then a q else 0) +
          ∑ q', ∑ q, (if (cellS q' ∩ cellS q).Nonempty then a q' else 0) := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun q q' => if (cellS q' ∩ cellS q).Nonempty then a q' else 0)]
    _ ≤ ∑ q, C * a q + ∑ q, C * a q := add_le_add (Finset.sum_le_sum fun q _ => hcard q)
          (Finset.sum_le_sum fun q _ => hcard q)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- A function of one square, integrated over the common side with a neighbour. -/
theorem bdP_one {C : ℕ} (hG : GridBody C) {q q' : Sq J} (hne : q ≠ q') {f : Space → ℝ} (hf : Measurable f)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : bdP q q' f ≤ C * bdI q f ∧ bdP q q' f ≤ C * bdI q' f := by
  refine ⟨?_, hG.2.2 J q q' hne f hf h⟩
  have h1 := bdP_le_bdI (q := q) (q' := q') ⟨hf, fun x => (h x).1, 1, fun x => (h x).2⟩
  have h2 : (1 : ℝ) ≤ C := by exact_mod_cast hG.1
  have h3 : 0 ≤ bdI q f := bdI_nonneg fun x => (h x).1
  nlinarith

/-- The body of `RoundStatement` for one `M`, on the sides of a square. -/
theorem round_bdP (Cr : ℝ) (M : ℕ)
    (hr : ∀ (a a' : ℝ → ℝ) (ψ : ℝ) (S : Set ℝ), Measurable a → Measurable a' → MeasurableSet S →
      IntervalIntegrable (fun ω => ∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) volume 0 (mOf M) ∧
      ∫ ω in (0 : ℝ)..mOf M, (∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) ≤
      mOf M * (Cr * (lg (mOf M) * (∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then misor (ψ + a t - a' t) else 0) +
        ∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then PhiM (mOf M) (misor ψ) else 0)))
    (q q' : Sq J) (b b' : Bi) (ψ : ℝ) :
    IntervalIntegrable (fun ω => bdP q q' fun x => hRS (misor (ψ + rnd (mOf M) ω (b.ang x) - rnd (mOf M) ω (b'.ang x))))
      volume 0 (mOf M) ∧
    ∫ ω in (0 : ℝ)..mOf M, bdP q q' (fun x => hRS (misor (ψ + rnd (mOf M) ω (b.ang x) - rnd (mOf M) ω (b'.ang x)))) ≤
      mOf M * (Cr * (lg (mOf M) * bdP q q' (fun x => misor (ψ + b.ang x - b'.ang x)) +
        bdP q q' (fun _ => PhiM (mOf M) (misor ψ)))) := by
  classical
  have hk := fun k : Fin 4 => hr (fun t => b.ang (sPt q k t)) (fun t => b'.ang (sPt q k t)) ψ
    {t | sPt q k t ∈ cellS q'} ((measurable_ang b).comp (continuous_sPt q k).measurable)
    ((measurable_ang b').comp (continuous_sPt q k).measurable)
    ((isClosed_cellS q').measurableSet.preimage (continuous_sPt q k).measurable)
  simp only [mem_setOf_eq] at hk
  unfold bdP
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := mOf M) Finset.univ
      fun (k : Fin 4) _ => (hk k).1.const_mul ((1 / 2 : ℝ) ^ J)
    refine this.congr_ae ?_
    refine Eventually.of_forall fun ω => ?_
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
  · rw [intervalIntegral.integral_finsetSum]
    swap
    · intro k _
      refine ((hk k).1.const_mul ((1 / 2 : ℝ) ^ J)).congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
    refine (mul_le_mul_of_nonneg_left (hk k).2 h0).trans (le_of_eq ?_)
    ring

theorem exists_offset {m B : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 m)
    (h : ∫ ω in (0 : ℝ)..m, f ω ≤ m * B) : ∃ ω, f ω ≤ B := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le] at hf
  have hv : volume.real (Ioc (0 : ℝ) m) = m := by simp [measureReal_def, hm.le]
  obtain ⟨ω, -, hω⟩ := exists_le_setAverage (by simp [hm]) (by simp) hf
  refine ⟨ω, hω.trans ?_⟩
  rw [setAverage_eq, hv, smul_eq_mul, ← intervalIntegral.integral_of_le hm.le, inv_mul_le_iff₀ hm]
  exact h

set_option maxHeartbeats 1000000 in
/-- **The sum over the squares.** -/
theorem macro_bound {Ca : ℕ} {Ct Cr Cf K m₀ m₁ δ : ℝ} {M : ℕ} (hG : GridBody Ca) (hCt : 0 ≤ Ct) (hCr : 0 ≤ Cr)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hM : 0 < mOf M) (hM1 : mOf M ≤ 1 / 2)
    (hr : ∀ (a a' : ℝ → ℝ) (ψ : ℝ) (S : Set ℝ), Measurable a → Measurable a' → MeasurableSet S →
      IntervalIntegrable (fun ω => ∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) volume 0 (mOf M) ∧
      ∫ ω in (0 : ℝ)..mOf M, (∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) ≤
      mOf M * (Cr * (lg (mOf M) * (∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then misor (ψ + a t - a' t) else 0) +
        ∫ t in (-1 : ℝ)..1, open Classical in if t ∈ S then PhiM (mOf M) (misor ψ) else 0)))
    (hfr : ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, bdP q q' (fun _ => PhiM (mOf M) (misor (turn q q'))) ≤ Cf)
    {bs bt : Sq J → Bi} {e g en B : Sq J → ℝ} {p : Sq J → ℝ → ℝ} (hen : ∀ q, 0 ≤ en q) (he : ∀ q, 0 ≤ e q)
    (hT : ∀ q q', q ≠ q' → bdP q q' (fun x => misor (turn q q' + (bs q).ang x - (bs q').ang x)) ≤
      Ct * (e q + e q' + δ * (en q + en q')))
    (hg : ∀ q, bdI q (fun x => misor ((bt q).ang x - (bs q).ang x)) ≤ g q)
    (hp1 : ∀ q, IntervalIntegrable (p q) volume 0 (mOf M)) (hp2 : ∀ q, ∫ ω in (0 : ℝ)..mOf M, p q ω ≤ mOf M * B q)
    (hp3 : ∀ q ω, ∃ Φ : Fan q, (∀ i, (Φ.b i).m ≤ m₀ ∧ m₁ ≤ (Φ.b i).m) ∧
      Φ.cost K + (2 * Ca ^ 2 * K) * bdErr Φ (mOf M) ω (bt q) ≤ p q ω) :
    ∃ Φ : (q : Sq J) → Fan q, (∀ q i, ((Φ q).b i).m ≤ m₀ ∧ m₁ ≤ ((Φ q).b i).m) ∧
      ∑ q, (Φ q).cost K + K * ∑ q, ∑ q' ∈ Finset.univ.erase q,
        bdP q q' (fun x => hRS (misor (turn q q' + (Φ q).ang x - (Φ q').ang x))) ≤
      ∑ q, B q + K * (Cr * (lg (mOf M) * (2 * Ca * ∑ q, (Ct * (e q + δ * en q) + Ca * g q)) + Cf)) := by
  set m := mOf M with hmd
  have hl := one_le_lg hM (by linarith)
  have hCa : (1 : ℝ) ≤ Ca := by exact_mod_cast hG.1
  have hg0 : ∀ q, 0 ≤ g q := fun q => (bdI_nonneg fun _ => misor_nonneg _).trans (hg q)
  let F : Sq J → Sq J → ℝ → ℝ := fun q q' ω =>
    bdP q q' fun x => hRS (misor (turn q q' + rnd m ω ((bt q).ang x) - rnd m ω ((bt q').ang x)))
  have hF := fun q q' => round_bdP Cr M hr q q' (bt q) (bt q') (turn q q')
  -- the traces
  have htr : ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, bdP q q' (fun x => misor (turn q q' + (bt q).ang x - (bt q').ang x)) ≤
      2 * Ca * ∑ q, (Ct * (e q + δ * en q) + Ca * g q) := by
    refine pairs_le hG (fun q => ?_) (fun q q' h => (bdP_eq_zero h _).le) fun q q' hne => ?_
    · have := hen q; have := he q; have := hg0 q; positivity
    have ma := fun q => measurable_ang (bs q)
    have mb := fun q => measurable_ang (bt q)
    have n1 : Nice fun x => misor (turn q q' + (bs q).ang x - (bs q').ang x) := nice_misor (((ma q).const_add (turn q q')).sub (ma q'))
    have n2 : Nice fun x => misor ((bt q).ang x - (bs q).ang x) := nice_misor ((mb q).sub (ma q))
    have n3 : Nice fun x => misor ((bt q').ang x - (bs q').ang x) := nice_misor ((mb q').sub (ma q'))
    have h1 : bdP q q' (fun x => misor (turn q q' + (bt q).ang x - (bt q').ang x)) ≤
        bdP q q' (fun x => (misor (turn q q' + (bs q).ang x - (bs q').ang x) + misor ((bt q).ang x - (bs q).ang x)) +
          misor ((bt q').ang x - (bs q').ang x)) := by
      refine bdP_mono (nice_misor (((mb q).const_add _).sub (mb q'))) ((n1.add n2).add n3) fun x => ?_
      have a1 := misor_add_le (turn q q' + (bs q).ang x - (bs q').ang x) ((bt q).ang x - (bs q).ang x)
      have a2 := misor_add_le (turn q q' + (bs q).ang x - (bs q').ang x + ((bt q).ang x - (bs q).ang x))
        (-((bt q').ang x - (bs q').ang x))
      rw [misor_neg] at a2
      refine le_trans (le_of_eq ?_) (a2.trans (add_le_add_left a1 _))
      congr 1; ring
    rw [bdP_add (n1.add n2) n3, bdP_add n1 n2] at h1
    have h2 := hT q q' hne
    have h3 := (bdP_one hG hne n2.1 fun x => ⟨misor_nonneg _, (misor_lt_one _).le⟩).1
    have h4 := (bdP_one hG hne n3.1 fun x => ⟨misor_nonneg _, (misor_lt_one _).le⟩).2
    have h5 := mul_le_mul_of_nonneg_left (hg q) (by linarith : (0 : ℝ) ≤ Ca)
    have h6 := mul_le_mul_of_nonneg_left (hg q') (by linarith : (0 : ℝ) ≤ Ca)
    nlinarith
  -- the offset
  have hsum1 : IntervalIntegrable (fun ω => ∑ q, p q ω) volume 0 m := by
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := m) Finset.univ fun q _ => hp1 q
    exact this.congr_ae (Eventually.of_forall fun ω => by rw [Finset.sum_apply])
  have hsum2' : ∀ q, IntervalIntegrable (fun ω => ∑ q' ∈ Finset.univ.erase q, F q q' ω) volume 0 m := fun q => by
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := m) (Finset.univ.erase q) fun q' _ => (hF q q').1
    exact this.congr_ae (Eventually.of_forall fun ω => by rw [Finset.sum_apply])
  have hsum2 : IntervalIntegrable (fun ω => ∑ q, ∑ q' ∈ Finset.univ.erase q, F q q' ω) volume 0 m := by
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := m) Finset.univ fun q _ => hsum2' q
    exact this.congr_ae (Eventually.of_forall fun ω => by rw [Finset.sum_apply])
  obtain ⟨ω, hω⟩ := exists_offset hM (hsum1.add (hsum2.const_mul K)) (B := ∑ q, B q +
      K * (Cr * (lg m * (2 * Ca * ∑ q, (Ct * (e q + δ * en q) + Ca * g q)) + Cf))) (by
    rw [intervalIntegral.integral_add hsum1 (hsum2.const_mul K), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun q _ => hp1 q, intervalIntegral.integral_finsetSum fun q _ => hsum2' q,
      mul_add]
    refine add_le_add ((Finset.sum_le_sum fun q _ => hp2 q).trans_eq (Finset.mul_sum _ _ _).symm) ?_
    have h1 : ∑ q : Sq J, ∫ ω in (0 : ℝ)..m, ∑ q' ∈ Finset.univ.erase q, F q q' ω ≤
        m * (Cr * (lg m * (2 * Ca * ∑ q, (Ct * (e q + δ * en q) + Ca * g q)) + Cf)) := by
      calc _ = ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, ∫ ω in (0 : ℝ)..m, F q q' ω :=
            Finset.sum_congr rfl fun q _ => intervalIntegral.integral_finsetSum fun q' _ => (hF q q').1
        _ ≤ ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, m * (Cr * (lg m *
              bdP q q' (fun x => misor (turn q q' + (bt q).ang x - (bt q').ang x)) +
              bdP q q' (fun _ => PhiM m (misor (turn q q'))))) :=
            Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => (hF q q').2
        _ = m * (Cr * (lg m * (∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q,
              bdP q q' (fun x => misor (turn q q' + (bt q).ang x - (bt q').ang x))) +
              ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, bdP q q' (fun _ => PhiM m (misor (turn q q'))))) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ _ := by gcongr
    calc _ ≤ K * (m * (Cr * (lg m * (2 * Ca * ∑ q, (Ct * (e q + δ * en q) + Ca * g q)) + Cf))) := by gcongr
      _ = _ := by ring)
  choose Φ hΦ1 hΦ2 using fun q => hp3 q ω
  refine ⟨Φ, hΦ1, le_trans ?_ hω⟩
  -- passing from the fans to the rounded functions
  have hrm : ∀ q, Measurable fun x => rnd m ω ((bt q).ang x) := fun q =>
    (measurable_rnd m).comp (measurable_const.prodMk (measurable_ang (bt q)))
  have herr0 : ∀ q, 0 ≤ bdErr (Φ q) m ω (bt q) := fun q => bdI_nonneg fun _ => (hRS_misor _).1
  have key : ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q,
      (bdP q q' (fun x => hRS (misor (turn q q' + (Φ q).ang x - (Φ q').ang x))) - F q q' ω) ≤
        2 * Ca * ∑ q, Ca * bdErr (Φ q) m ω (bt q) := by
    refine pairs_le hG (fun q => mul_nonneg (by linarith) (herr0 q)) (fun q q' h => ?_) fun q q' hne => ?_
    · simp only [F]; rw [bdP_eq_zero h, bdP_eq_zero h, sub_zero]
    have mf := fun q => measurable_fan (Φ q)
    have n1 : Nice fun x => hRS (misor (turn q q' + rnd m ω ((bt q).ang x) - rnd m ω ((bt q').ang x))) :=
      nice_hRS (((hrm q).const_add (turn q q')).sub (hrm q'))
    have n2 : Nice fun x => hRS (misor ((Φ q).ang x - rnd m ω ((bt q).ang x))) := nice_hRS ((mf q).sub (hrm q))
    have n3 : Nice fun x => hRS (misor ((Φ q').ang x - rnd m ω ((bt q').ang x))) := nice_hRS ((mf q').sub (hrm q'))
    have h1 : bdP q q' (fun x => hRS (misor (turn q q' + (Φ q).ang x - (Φ q').ang x))) ≤
        bdP q q' (fun x => (hRS (misor (turn q q' + rnd m ω ((bt q).ang x) - rnd m ω ((bt q').ang x))) +
          hRS (misor ((Φ q).ang x - rnd m ω ((bt q).ang x)))) + hRS (misor ((Φ q').ang x - rnd m ω ((bt q').ang x)))) := by
      refine bdP_mono (nice_hRS (((mf q).const_add _).sub (mf q'))) ((n1.add n2).add n3) fun x => ?_
      have a1 := hRS_misor_add (turn q q' + rnd m ω ((bt q).ang x) - rnd m ω ((bt q').ang x))
        ((Φ q).ang x - rnd m ω ((bt q).ang x))
      have a2 := hRS_misor_add (turn q q' + rnd m ω ((bt q).ang x) - rnd m ω ((bt q').ang x) +
        ((Φ q).ang x - rnd m ω ((bt q).ang x))) (-((Φ q').ang x - rnd m ω ((bt q').ang x)))
      rw [misor_neg] at a2
      refine le_trans (le_of_eq ?_) (a2.trans (add_le_add_left a1 _))
      congr 2; ring
    rw [bdP_add (n1.add n2) n3, bdP_add n1 n2] at h1
    have h3 := (bdP_one hG hne n2.1 fun x => hRS_misor _).1
    have h4 := (bdP_one hG hne n3.1 fun x => hRS_misor _).2
    simp only [F]
    unfold bdErr
    linarith
  simp only [Finset.sum_sub_distrib] at key
  have hk := mul_le_mul_of_nonneg_left key hK
  have hc := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hΦ2 q
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  rw [← Finset.mul_sum] at hk
  nlinarith

end Paper3.SqrtLimit.S
