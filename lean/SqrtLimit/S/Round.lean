import SqrtLimit.S.Basic

/-!
# Node S, sub-node (Ro): rounding with a random offset

`rnd m ω a ∈ (a − m, a]`; for `ω` uniform in `[0, m)` the rounded values of `a` and `a'` differ with probability
`≤ |a − a'|/m`; and `rnd` commutes with shifts by `π/3` since `m = π/(3M)`.
-/

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace Paper3.SqrtLimit.S

open Paper3.SqrtLimit.U.CubeMis (misor_nonneg misor_lt_one measurable_misor misor_le_add misor_le misor_exists misor_neg
  misor_le_abs misor_zero misor_add_period misor_sub_le misor_le_pi)

theorem rnd_le {m : ℝ} (hm : 0 < m) (ω a : ℝ) : rnd m ω a ≤ a := by
  have h := Int.floor_le ((a - ω) / m)
  rw [le_div_iff₀ hm] at h
  unfold rnd; linarith

theorem lt_rnd {m : ℝ} (hm : 0 < m) (ω a : ℝ) : a - m < rnd m ω a := by
  have h := Int.lt_floor_add_one ((a - ω) / m)
  rw [div_lt_iff₀ hm] at h
  unfold rnd; linarith

theorem rnd_add {m : ℝ} (hm : 0 < m) (ω a : ℝ) (k : ℤ) : rnd m ω (a + m * k) = rnd m ω a + m * k := by
  have : (a + m * k - ω) / m = (a - ω) / m + k := by field_simp; ring
  unfold rnd; rw [this, Int.floor_add_intCast]; push_cast; ring

theorem rnd_third {M : ℕ} (hM : 0 < M) (ω a : ℝ) (k : ℤ) :
    rnd (mOf M) ω (a + π / 3 * k) = rnd (mOf M) ω a + π / 3 * k := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : 0 < mOf M := by unfold mOf; positivity
  have e : π / 3 * k = mOf M * ((M * k : ℤ) : ℝ) := by unfold mOf; push_cast; field_simp
  rw [e, rnd_add hm]

theorem measurable_rnd (m : ℝ) : Measurable fun p : ℝ × ℝ => rnd m p.1 p.2 := by
  unfold rnd
  have h : Measurable fun p : ℝ × ℝ => ((⌊(p.2 - p.1) / m⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp ((measurable_snd.sub measurable_fst).div_const m))
  exact measurable_fst.add (h.const_mul m)

theorem measurable_rnd_left (m c : ℝ) : Measurable fun ω => rnd m ω c :=
  (measurable_rnd m).comp (measurable_id.prodMk measurable_const)

/-- `∫₀^m 1[rnd a ≠ rnd a'] dω ≤ |a − a'|`. -/
theorem prob_ne {m : ℝ} (hm : 0 < m) (a a' : ℝ) :
    ∫ ω in (0 : ℝ)..m, (if rnd m ω a = rnd m ω a' then (0 : ℝ) else 1) ≤ |a - a'| := by
  have hmeas : ∀ c : ℝ, Measurable fun ω => rnd m ω c := fun c => measurable_rnd_left m c
  -- `∫ (rnd c) = m (c − m/2)`
  have hint : ∀ c : ℝ, ∫ ω in (0 : ℝ)..m, (c - rnd m ω c) = m ^ 2 / 2 := by
    intro c
    have hp : Function.Periodic (fun x : ℝ => m * Int.fract (x / m)) m := by
      intro x; simp only; rw [add_div, div_self hm.ne', Int.fract_add_one]
    have e : ∀ ω, c - rnd m ω c = m * Int.fract ((c - ω) / m) := by
      intro ω; rw [Int.fract, rnd]; field_simp; ring
    simp_rw [e]
    rw [intervalIntegral.integral_comp_sub_left (fun x => m * Int.fract (x / m)) c, sub_zero]
    have h1 := hp.intervalIntegral_add_eq (c - m) 0
    rw [sub_add_cancel, zero_add] at h1
    rw [h1]
    have h2 : ∫ x in (0 : ℝ)..m, m * Int.fract (x / m) = ∫ x in (0 : ℝ)..m, x := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ x : ℝ, x ≠ m := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with x hx hx'
      rw [uIoc_of_le hm.le] at hx'
      have : Int.fract (x / m) = x / m := Int.fract_eq_self.2
        ⟨div_nonneg hx'.1.le hm.le, by rw [div_lt_one hm]; exact lt_of_le_of_ne hx'.2 hx⟩
      rw [this]; field_simp
    rw [h2, integral_id]; ring
  have key : ∀ a a' : ℝ, a' ≤ a → ∫ ω in (0 : ℝ)..m, (rnd m ω a - rnd m ω a') = m * (a - a') := by
    intro a a' _
    have ii' : ∀ c : ℝ, IntervalIntegrable (fun ω => c - rnd m ω c) volume 0 m := by
      intro c
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := m) (by simp)
        ((hmeas c).const_sub c).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [rnd_le hm x c, lt_rnd hm x c]
    have e : ∀ ω, rnd m ω a - rnd m ω a' = (a - a') + ((a' - rnd m ω a') - (a - rnd m ω a)) := fun ω => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (by simp) ((ii' a').sub (ii' a)), intervalIntegral.integral_sub (ii' a') (ii' a),
      hint, hint]
    simp; ring
  have main : ∀ a a' : ℝ, a' ≤ a → |a - a'| = a - a' →
      ∫ ω in (0 : ℝ)..m, (if rnd m ω a = rnd m ω a' then (0 : ℝ) else 1) ≤ a - a' := by
    intro a a' h _
    have h1 := key a a' h
    have h2 : ∫ ω in (0 : ℝ)..m, m * (if rnd m ω a = rnd m ω a' then (0 : ℝ) else 1) ≤ m * (a - a') := by
      rw [← h1]
      refine intervalIntegral.integral_mono hm.le ?_ ?_ fun ω => ?_
      · refine (ii_of_bounded (B := 1) (Measurable.ite (measurableSet_eq_fun (hmeas a) (hmeas a')) measurable_const
          measurable_const) (fun x => ?_) (fun x => ?_) 0 m).const_mul m <;> split_ifs <;> norm_num
      · rw [intervalIntegrable_iff]
        refine Measure.integrableOn_of_bounded (M := |a - a'| + m) (by simp)
          ((hmeas a).sub (hmeas a')).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        have := le_abs_self (a - a'); have := neg_abs_le (a - a')
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [rnd_le hm x a, lt_rnd hm x a, rnd_le hm x a', lt_rnd hm x a']
      · dsimp only
        have hk : rnd m ω a - rnd m ω a' = m * ((⌊(a - ω) / m⌋ - ⌊(a' - ω) / m⌋ : ℤ) : ℝ) := by
          unfold rnd; push_cast; ring
        have hmono : ⌊(a' - ω) / m⌋ ≤ ⌊(a - ω) / m⌋ := Int.floor_le_floor (by gcongr)
        split_ifs with hc
        · rw [hc]; simp
        · rw [hk]
          refine mul_le_mul_of_nonneg_left ?_ hm.le
          have : (⌊(a - ω) / m⌋ - ⌊(a' - ω) / m⌋ : ℤ) ≠ 0 := by
            intro h0; rw [h0] at hk; apply hc; push_cast at hk; linarith
          have : (1 : ℤ) ≤ ⌊(a - ω) / m⌋ - ⌊(a' - ω) / m⌋ := by omega
          exact_mod_cast this
    rw [intervalIntegral.integral_const_mul] at h2
    exact le_of_mul_le_mul_left h2 hm
  rcases le_total a' a with h | h
  · rw [abs_of_nonneg (by linarith)]; exact main a a' h (abs_of_nonneg (by linarith))
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simp_rw [eq_comm (a := rnd m _ a)]
    exact main a' a h (abs_of_nonneg (by linarith))

/-- The pointwise expected cost. -/
theorem round_point {M : ℕ} (hM : 0 < M) (hm1 : mOf M ≤ 1 / 2) (a a' ψ : ℝ) :
    ∫ ω in (0 : ℝ)..mOf M, hRS (misor (ψ + rnd (mOf M) ω a - rnd (mOf M) ω a')) ≤
      mOf M * (2 * (lg (mOf M) * misor (ψ + a - a') + PhiM (mOf M) (misor ψ))) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : 0 < mOf M := by unfold mOf; positivity
  set m := mOf M with hmdef
  have hl := one_le_lg hm (by linarith)
  set d := misor (ψ + a - a') with hd
  set p := misor ψ with hp
  have hd0 : 0 ≤ d := misor_nonneg _
  have hp0 : 0 ≤ p := misor_nonneg _
  have hhp : 0 ≤ hRS (min p m) := hRS_nonneg (le_min hp0 hm.le) ((min_le_right _ _).trans (by linarith))
  -- always: `misor ≤ d + m`
  have hall : ∀ ω, misor (ψ + rnd m ω a - rnd m ω a') ≤ d + m := by
    intro ω
    refine (misor_le_add _ (ψ + a - a')).trans ?_
    gcongr
    rw [abs_le]
    constructor <;> linarith [rnd_le hm ω a, lt_rnd hm ω a, rnd_le hm ω a', lt_rnd hm ω a']
  have hmeas : Measurable fun ω => hRS (misor (ψ + rnd m ω a - rnd m ω a')) := by
    have h : ∀ c : ℝ, Measurable fun ω => rnd m ω c := fun c => measurable_rnd_left m c
    exact measurable_hRS.comp (measurable_misor.comp (((h a).const_add ψ).sub (h a')))
  have hii := ii_of_bounded hmeas (fun _ => (hRS_misor _).1) (fun _ => (hRS_misor _).2) 0 m
  have hcost : ∀ ω, hRS (misor (ψ + rnd m ω a - rnd m ω a')) ≤ (d + m) * lg m := fun ω =>
    hRS_misor_le hm (by linarith) (by linarith) (hall ω)
  by_cases hbig : m ≤ d ∨ m ≤ p
  · have h1 : ∫ ω in (0 : ℝ)..m, hRS (misor (ψ + rnd m ω a - rnd m ω a')) ≤ m * ((d + m) * lg m) := by
      calc _ ≤ ∫ _ in (0 : ℝ)..m, (d + m) * lg m :=
            intervalIntegral.integral_mono hm.le hii (by simp) hcost
        _ = _ := by simp; ring
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    unfold PhiM
    have : m ≤ d + min p m := by
      rcases hbig with h | h
      · linarith [le_min hp0 hm.le]
      · rw [min_eq_right h]; linarith
    have h0 : 0 ≤ min p m := le_min hp0 hm.le
    nlinarith
  · push Not at hbig
    obtain ⟨h1, h2⟩ := hbig
    obtain ⟨k, hk⟩ := misor_exists ψ
    obtain ⟨k', hk'⟩ := misor_exists (ψ + a - a')
    rw [← hp] at hk; rw [← hd] at hk'
    -- shift `a'`
    set a'' := a' + π / 3 * ((k' - k : ℤ) : ℝ) with ha''
    have hr : ∀ ω, rnd m ω a'' = rnd m ω a' + π / 3 * ((k' - k : ℤ) : ℝ) := fun ω => rnd_third hM ω a' _
    have hdist : |a - a''| ≤ d + p := by
      have : a - a'' = (ψ + a - a' - π / 3 * k') - (ψ - π / 3 * k) := by rw [ha'']; push_cast; ring
      rw [this, hk, hk']; exact abs_sub _ _
    have hpt : ∀ ω, hRS (misor (ψ + rnd m ω a - rnd m ω a')) ≤
        hRS p + (2 * m * lg m) * (if rnd m ω a = rnd m ω a'' then (0 : ℝ) else 1) := by
      intro ω
      split_ifs with hc
      · have : ψ + rnd m ω a - rnd m ω a' = ψ + π / 3 * ((k' - k : ℤ) : ℝ) := by rw [hc, hr]; ring
        rw [this, misor_add_period]; simp [hp]
      · have h3 : 0 ≤ hRS p := (hRS_misor ψ).1
        have := hcost ω
        nlinarith
    have hmi : ∀ c : ℝ, Measurable fun ω => rnd m ω c := fun c => measurable_rnd_left m c
    have hii2 : IntervalIntegrable (fun ω => if rnd m ω a = rnd m ω a'' then (0 : ℝ) else 1) volume 0 m := by
      refine ii_of_bounded (B := 1) (Measurable.ite (measurableSet_eq_fun (hmi a) (hmi a'')) measurable_const
        measurable_const) (fun x => ?_) (fun x => ?_) 0 m <;> split_ifs <;> norm_num
    calc _ ≤ ∫ ω in (0 : ℝ)..m, (hRS p + (2 * m * lg m) * (if rnd m ω a = rnd m ω a'' then (0 : ℝ) else 1)) :=
          intervalIntegral.integral_mono hm.le hii ((by simp : IntervalIntegrable (fun _ => hRS p) volume 0 m).add
            (hii2.const_mul _)) hpt
      _ = m * hRS p + (2 * m * lg m) * ∫ ω in (0 : ℝ)..m, (if rnd m ω a = rnd m ω a'' then (0 : ℝ) else 1) := by
          rw [intervalIntegral.integral_add (by simp) (hii2.const_mul _), intervalIntegral.integral_const_mul]
          simp
      _ ≤ m * hRS p + (2 * m * lg m) * (d + p) := by
          have := (prob_ne hm a a'').trans hdist
          gcongr
      _ ≤ _ := by
          unfold PhiM; rw [min_eq_left h2.le]
          have h3 : 0 ≤ hRS p := (hRS_misor ψ).1
          have : m * hRS p ≤ m * (2 * hRS p) := by gcongr; linarith
          nlinarith

theorem roundStatement : RoundStatement := by
  classical
  refine ⟨2, by norm_num, fun M hM hm1 => ⟨fun a a' => ?_, fun a a' ψ S ha ha' hS => ?_⟩⟩
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    exact prob_ne (by unfold mOf; positivity) a a'
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : 0 < mOf M := by unfold mOf; positivity
  set m := mOf M with hmdef
  let F : ℝ → ℝ → ℝ := fun ω t => if t ∈ S then hRS (misor (ψ + rnd m ω (a t) - rnd m ω (a' t))) else 0
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.ite (hS.preimage measurable_snd) ?_ measurable_const
    have h : ∀ b : ℝ → ℝ, Measurable b → Measurable fun p : ℝ × ℝ => rnd m p.1 (b p.2) := fun b hb =>
      (measurable_rnd m).comp (measurable_fst.prodMk (hb.comp measurable_snd))
    exact measurable_hRS.comp (measurable_misor.comp (((h a ha).const_add ψ).sub (h a' ha')))
  have hF0 : ∀ ω t, 0 ≤ F ω t := fun ω t => by simp only [F]; split_ifs; exacts [(hRS_misor _).1, le_rfl]
  have hF1 : ∀ ω t, F ω t ≤ 1 := fun ω t => by simp only [F]; split_ifs; exacts [(hRS_misor _).2, zero_le_one]
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 m)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [hF0 p.1 p.2, show Function.uncurry F p = F p.1 p.2 from rfl],
      hF1 p.1 p.2⟩
  have e1 : ∀ ω, (∫ t in (-1 : ℝ)..1, F ω t) = ∫ t in Ioc (-1 : ℝ) 1, F ω t := fun ω =>
    intervalIntegral.integral_of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le]
    have := hprod.integral_prod_left
    exact this.congr (Eventually.of_forall fun ω => (e1 ω).symm)
  · change ∫ ω in (0 : ℝ)..m, (∫ t in (-1 : ℝ)..1, F ω t) ≤ _
    have e2 : ∫ ω in (0 : ℝ)..m, (∫ t in (-1 : ℝ)..1, F ω t) = ∫ t in (-1 : ℝ)..1, ∫ ω in (0 : ℝ)..m, F ω t := by
      simp_rw [e1]
      rw [intervalIntegral.integral_of_le hm.le, intervalIntegral.integral_of_le (by norm_num),
        integral_integral_swap hprod]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (intervalIntegral.integral_of_le hm.le).symm
    rw [e2]
    have hmis : Measurable fun t => misor (ψ + a t - a' t) := measurable_misor.comp ((ha.const_add ψ).sub ha')
    have i1 : IntervalIntegrable (fun t => if t ∈ S then misor (ψ + a t - a' t) else 0) volume (-1) 1 := by
      refine ii_of_bounded (B := 1) (Measurable.ite hS hmis measurable_const) (fun t => ?_) (fun t => ?_) _ _ <;>
        split_ifs
      exacts [misor_nonneg _, le_rfl, (misor_lt_one _).le, zero_le_one]
    have hPhi : 0 ≤ PhiM m (misor ψ) := by
      have h0 : 0 ≤ min (misor ψ) m := le_min (misor_nonneg _) hm.le
      have := one_le_lg hm (by linarith)
      exact add_nonneg (mul_nonneg (by linarith) h0) (hRS_nonneg h0 ((min_le_right _ _).trans (by linarith)))
    have i2 : IntervalIntegrable (fun t => if t ∈ S then PhiM m (misor ψ) else 0) volume (-1) 1 := by
      refine ii_of_bounded (B := PhiM m (misor ψ)) (Measurable.ite hS measurable_const measurable_const) (fun t => ?_)
        (fun t => ?_) _ _ <;> split_ifs
      exacts [hPhi, le_rfl, le_rfl, hPhi]
    have i3 : IntervalIntegrable (fun t => ∫ ω in (0 : ℝ)..m, F ω t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact hprod.integral_prod_right.congr (Eventually.of_forall fun t =>
        (intervalIntegral.integral_of_le hm.le).symm)
    calc _ ≤ ∫ t in (-1 : ℝ)..1, (m * (2 * lg m) * (if t ∈ S then misor (ψ + a t - a' t) else 0) +
          m * 2 * (if t ∈ S then PhiM m (misor ψ) else 0)) := by
          refine intervalIntegral.integral_mono (by norm_num) i3 ((i1.const_mul _).add (i2.const_mul _)) fun t => ?_
          simp only [F]
          split_ifs
          · refine (round_point hM hm1 (a t) (a' t) ψ).trans (le_of_eq ?_); ring
          · simp
      _ = _ := by
          rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
          ring

end Paper3.SqrtLimit.S
