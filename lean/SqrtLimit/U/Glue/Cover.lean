import SqrtLimit.U.Defs
import SqrtUpper.P1.Null

/-!
# `GlueProp`, part 3: calculus of `Spread`

Monotonicity, finite unions, balls of radius `O(ρ)` (`spread_ball`), neighbourhoods of subsets of curves
(`spread_curve`): a set `T` of parameters of measure `≤ λ` with finitely many ends costs `2 λ/ρ + O(#ends · log (1/ρ))`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ CoveredBy)
open Paper3.SqrtUpper.P1 (σ_ball coveredBy_of_thickening)

/-- The number of levels, up to a factor `2`. -/
def Lg (ρ : ℝ) : ℝ := 1 + log (1 / ρ)

theorem Lg_ge {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) : 1 ≤ Lg ρ := by
  have : 0 ≤ log (1 / ρ) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  unfold Lg; linarith

theorem levels {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {I : ℕ} (hI : 2 ^ I * ρ ≤ 2) : ((I : ℝ) + 1) ≤ 2 * Lg ρ := by
  have h2 : (2 : ℝ) ^ I ≤ 2 * (1 / ρ) := by rw [mul_one_div, le_div_iff₀ h0]; exact hI
  have h3 := log_le_log (by positivity) h2
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h3
  have h4 := log_two_gt_d9
  have h5 : 0 ≤ log (1 / ρ) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h6 : ((I : ℝ) - 1) * log 2 ≤ log (1 / ρ) := by linarith
  unfold Lg
  by_cases hI1 : (1 : ℝ) ≤ I
  · nlinarith
  · linarith

theorem coveredBy_finset {α : Type*} {P : Set Point} {r n : ℝ} (K : Finset α) (S : α → Set Point)
    (h : P ⊆ ⋃ a ∈ K, S a) (hd : ∀ a ∈ K, diam (S a) ≤ r) (hn : (K.card : ℝ) ≤ n) : CoveredBy P r n := by
  refine ⟨K.card, fun j => S (K.equivFin.symm j), fun y hy => ?_, fun j => hd _ (K.equivFin.symm j).2, hn⟩
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp (h hy)
  exact mem_iUnion.mpr ⟨K.equivFin ⟨a, ha⟩, by simpa using hya⟩

theorem coveredBy_union {P P' : Set Point} {r n n' : ℝ} (h : CoveredBy P r n) (h' : CoveredBy P' r n') :
    CoveredBy (P ∪ P') r (n + n') := by
  obtain ⟨k, S, hS, hd, hk⟩ := h
  obtain ⟨k', S', hS', hd', hk'⟩ := h'
  refine ⟨k + k', Fin.append S S', ?_, fun j => ?_, by push_cast; linarith⟩
  · rintro y (hy | hy)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hS hy)
      exact mem_iUnion.mpr ⟨Fin.castAdd k' j, by rwa [Fin.append_left]⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hS' hy)
      exact mem_iUnion.mpr ⟨Fin.natAdd k j, by rwa [Fin.append_right]⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]; exact hd j
    · rw [Fin.append_right]; exact hd' j

theorem spread_mono {c c' ρ : ℝ} {P P' : Set Point} {B B' : ℝ} (h : Spread c ρ P B) (hρ : 0 ≤ ρ) (hc : c ≤ c')
    (hP : P' ⊆ P) (hB : B ≤ B') : Spread c' ρ P' B' := by
  obtain ⟨n, h0, h1, h2⟩ := h
  refine ⟨n, h0, fun i hi => ?_, fun I hI => (h2 I hI).trans hB⟩
  obtain ⟨k, S, hS, hd, hk⟩ := h1 i hi
  exact ⟨k, S, hP.trans hS, fun j => (hd j).trans (by gcongr), hk⟩

theorem spread_empty (c ρ : ℝ) : Spread c ρ ∅ 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => ⟨0, fun _ => ∅, by simp, fun j => j.elim0, by simp⟩, by simp⟩

theorem spread_union {c ρ : ℝ} {P P' : Set Point} {B B' : ℝ} (h : Spread c ρ P B) (h' : Spread c ρ P' B') :
    Spread c ρ (P ∪ P') (B + B') := by
  obtain ⟨n, h0, h1, h2⟩ := h
  obtain ⟨n', h0', h1', h2'⟩ := h'
  exact ⟨fun i => n i + n' i, fun i => add_nonneg (h0 i) (h0' i),
    fun i hi => coveredBy_union (h1 i hi) (h1' i hi), fun I hI => by
      rw [Finset.sum_add_distrib]; exact add_le_add (h2 I hI) (h2' I hI)⟩

theorem spread_iUnion {ι : Type*} [Fintype ι] {c ρ : ℝ} (P : ι → Set Point) (B : ι → ℝ)
    (h : ∀ i, Spread c ρ (P i) (B i)) : Spread c ρ (⋃ i, P i) (∑ i, B i) := by
  classical
  have key : ∀ s : Finset ι, Spread c ρ (⋃ i ∈ s, P i) (∑ i ∈ s, B i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using spread_empty c ρ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      exact spread_union (h a) ih
  simpa using key Finset.univ

theorem σ_ball_le (x : Point) {r : ℝ} (hr : 0 < r) : σ.real (ball x r) ≤ π * r ^ 2 := by
  by_cases h : r ≤ 2
  · exact (σ_ball hr h).le
  · have h1 := σ_ball (x := x) (c := 2) (by norm_num) le_rfl
    have h2 : σ.real (ball x r) ≤ σ.real (univ : Set Point) := measureReal_mono (subset_univ _) (measure_ne_top _ _)
    rw [show σ.real (univ : Set Point) = 4 * π from sphereArea_total _] at h2
    have := pi_pos
    push Not at h
    have h3 : 4 ≤ r ^ 2 := by nlinarith
    nlinarith

/-- A ball of radius `R ρ`. -/
theorem spread_ball {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (x : Space) {R : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ = 1) :
    Spread 2 ρ {y : Point | ‖(y : Space) - x‖ ≤ R * ρ} (2 * Lg ρ * (2 * R + 1) ^ 2) := by
  refine ⟨fun _ => (2 * R + 1) ^ 2, fun _ => by positivity, fun i hi => ?_, fun I hI => ?_⟩
  · set c := 2 ^ i * ρ with hc
    have hc0 : 0 < c := by positivity
    have hρc : ρ ≤ c := by
      rw [hc]; have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num); nlinarith
    let X : Point := ⟨x, by simpa using hx⟩
    have hsub : thickening (c / 2) {y : Point | ‖(y : Space) - x‖ ≤ R * ρ} ⊆ ball X (R * ρ + c / 2) := by
      intro y hy
      obtain ⟨p, hp, hd⟩ := mem_thickening_iff.mp hy
      have h2 : dist p X ≤ R * ρ := by rw [Subtype.dist_eq, dist_eq_norm]; exact hp
      rw [mem_ball]
      have := dist_triangle y p X
      linarith
    have h3 := coveredBy_of_thickening (P := {y : Point | ‖(y : Space) - x‖ ≤ R * ρ}) hc0 hi
      ((measureReal_mono hsub (measure_ne_top _ _)).trans (σ_ball_le X (by positivity)))
    obtain ⟨k, S, hS, hd, hk⟩ := h3
    refine ⟨k, S, hS, fun j => (hd j).trans (by rw [hc]; linarith), hk.trans ?_⟩
    have hπ := pi_pos
    rw [div_le_iff₀ (by positivity)]
    have h4 : R * ρ + c / 2 ≤ (2 * R + 1) * (c / 2) := by nlinarith
    calc π * (R * ρ + c / 2) ^ 2 ≤ π * ((2 * R + 1) * (c / 2)) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := levels h0 h1 hI
    push_cast
    gcongr

/-- `E` contains the ends of `T`: an interval that meets `T` and is not contained in `T` meets `E`. -/
def Ends (T : Set ℝ) (E : Finset ℝ) : Prop :=
  ∀ p ∈ T, ∀ q ∉ T, ∃ e ∈ E, e ∈ uIcc p q

theorem ends_Icc (a b : ℝ) : Ends (Icc a b) {a, b} := by
  intro p hp q hq
  by_cases h : a ≤ q
  · refine ⟨b, by simp, ?_⟩
    have : b < q := by by_contra h'; exact hq ⟨h, not_lt.mp h'⟩
    rw [mem_uIcc]; exact Or.inl ⟨hp.2, this.le⟩
  · exact ⟨a, by simp, by rw [mem_uIcc]; exact Or.inr ⟨(not_le.mp h).le, hp.1⟩⟩

theorem ends_bad {ι : Type*} [Fintype ι] (a b : ℝ) (t₀ t₁ : ι → ℝ) (A : ι → Prop) :
    ∃ E : Finset ℝ, E.card ≤ 2 + 2 * Fintype.card ι ∧
      Ends {t | t ∈ Icc a b ∧ ∀ s, A s → t ∉ Icc (t₀ s) (t₁ s)} E := by
  classical
  refine ⟨{a, b} ∪ (Finset.univ.image t₀ ∪ Finset.univ.image t₁), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two ?_)
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := t₀)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := t₁)
    rw [Finset.card_univ] at h1 h2
    omega
  · rintro p ⟨hp, hp'⟩ q hq
    by_cases hqI : q ∈ Icc a b
    · have : ∃ s, A s ∧ q ∈ Icc (t₀ s) (t₁ s) := by
        by_contra h; push Not at h; exact hq ⟨hqI, h⟩
      obtain ⟨s, hs, hqs⟩ := this
      have hps := hp' s hs
      by_cases h : t₀ s ≤ p
      · have h2 : t₁ s < p := by by_contra h'; exact hps ⟨h, not_lt.mp h'⟩
        exact ⟨t₁ s, by simp, by rw [mem_uIcc]; exact Or.inr ⟨hqs.2, h2.le⟩⟩
      · exact ⟨t₀ s, by simp, by rw [mem_uIcc]; exact Or.inl ⟨(not_le.mp h).le, hqs.1⟩⟩
    · obtain ⟨e, he, h⟩ := ends_Icc a b p hp q hqI
      exact ⟨e, Finset.mem_union_left _ he, h⟩

/-- One scale: cells of length `h`. -/
theorem card_cells {T : Set ℝ} {E : Finset ℝ} (hE : Ends T E) {a b h lam : ℝ} (hT : T ⊆ Icc a b) (hh : 0 < h)
    (hlam : 0 ≤ lam) (hv : volume T ≤ ENNReal.ofReal lam) :
    ∃ K : Finset ℤ, (∀ t ∈ T, ⌊t / h⌋ ∈ K) ∧ (K.card : ℝ) ≤ lam / h + E.card := by
  classical
  set K := (Finset.Icc ⌊a / h⌋ ⌊b / h⌋).filter fun k => ∃ t ∈ T, ⌊t / h⌋ = k with hK
  have hcell : ∀ k : ℤ, ∀ t : ℝ, ⌊t / h⌋ = k ↔ t ∈ Ico (k * h) ((k + 1) * h) := by
    intro k t
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]; rfl
  refine ⟨K, fun t ht => ?_, ?_⟩
  · rw [hK, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩, t, ht, rfl⟩
    · exact div_le_div_of_nonneg_right (hT ht).1 hh.le
    · exact div_le_div_of_nonneg_right (hT ht).2 hh.le
  · set K₁ := K.filter fun k : ℤ => Ico (k * h) ((k + 1) * h) ⊆ T with hK1
    set K₂ := K.filter fun k : ℤ => ¬ Ico (k * h) ((k + 1) * h) ⊆ T with hK2
    have hc : K.card = K₁.card + K₂.card := (Finset.card_filter_add_card_filter_not _).symm
    have h1 : (K₁.card : ℝ) ≤ lam / h := by
      rw [le_div_iff₀ hh]
      have hd : (K₁ : Set ℤ).PairwiseDisjoint fun k : ℤ => Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
        intro k _ k' _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro t ht ht'
        exact hne (((hcell k t).mpr ht).symm.trans ((hcell k' t).mpr ht'))
      have hU := measure_biUnion_finset (μ := volume) hd fun k _ => measurableSet_Ico
      have hsub : (⋃ k ∈ K₁, Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) ⊆ T :=
        iUnion₂_subset fun k hk => (Finset.mem_filter.mp hk).2
      have h2 := (measure_mono hsub).trans hv
      rw [hU] at h2
      have h3 : ∑ k ∈ K₁, volume (Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) = ENNReal.ofReal (K₁.card * h) := by
        rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal h) fun k _ => by
          rw [Real.volume_Ico]; congr 1; ring]
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [h3] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hlam).mp h2
    have h2 : K₂.card ≤ E.card := by
      have : ∀ k ∈ K₂, ∃ e ∈ E, ⌊e / h⌋ = k := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨-, p, hp, hpk⟩ := Finset.mem_filter.mp hk1
        obtain ⟨q, hq, hqT⟩ := not_subset.mp hk2
        obtain ⟨e, he, hpq⟩ := hE p hp q hqT
        refine ⟨e, he, (hcell k e).mpr ?_⟩
        have := (ordConnected_Ico (a := (k : ℝ) * h) (b := ((k : ℝ) + 1) * h)).uIcc_subset ((hcell k p).mp hpk) hq
        exact this hpq
      choose! f hf hfk using this
      refine Finset.card_le_card_of_injOn f hf fun k hk k' hk' he => ?_
      rw [← hfk k hk, ← hfk k' hk', he]
    rw [hc]; push_cast
    have h2' : (K₂.card : ℝ) ≤ E.card := by exact_mod_cast h2
    linarith

/-- The `2ρ`-neighbourhood of `γ(T)`. -/
theorem spread_curve {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (γ : ℝ → Space)
    (hγ : ∀ t t', ‖γ t - γ t'‖ ≤ |t - t'|) {T : Set ℝ} {E : Finset ℝ} (hE : Ends T E) {a b lam : ℝ}
    (hT : T ⊆ Icc a b) (hlam : 0 ≤ lam) (hv : volume T ≤ ENNReal.ofReal lam) :
    Spread 5 ρ {y : Point | ∃ t ∈ T, ‖(y : Space) - γ t‖ ≤ 2 * ρ} (2 * lam / ρ + 2 * Lg ρ * E.card) := by
  refine ⟨fun i => lam / (2 ^ i * ρ) + E.card, fun i => by positivity, fun i hi => ?_, fun I hI => ?_⟩
  · set h := 2 ^ i * ρ with hh
    have hh0 : 0 < h := by positivity
    have hρh : ρ ≤ h := by
      rw [hh]; have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num); nlinarith
    obtain ⟨K, hK, hcard⟩ := card_cells hE hT hh0 hlam hv
    refine coveredBy_finset K (fun k => {y : Point | ∃ t ∈ T, ⌊t / h⌋ = k ∧ ‖(y : Space) - γ t‖ ≤ 2 * ρ}) ?_ ?_ hcard
    · rintro y ⟨t, ht, hy⟩
      exact mem_iUnion₂.mpr ⟨_, hK t ht, t, ht, rfl, hy⟩
    · intro k _
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro y ⟨t, _, htk, hy⟩ y' ⟨t', _, htk', hy'⟩
      have h2 : |t - t'| ≤ h := by
        have e := Int.abs_sub_lt_one_of_floor_eq_floor (htk.trans htk'.symm)
        rw [← sub_div, abs_div, abs_of_pos hh0, div_lt_one hh0] at e
        exact e.le
      rw [Subtype.dist_eq, dist_eq_norm]
      have e : (y : Space) - y' = (y - γ t) + (γ t - γ t') - (y' - γ t') := by abel
      rw [e]
      have h3 := norm_sub_le ((y : Space) - γ t + (γ t - γ t')) (y' - γ t')
      have h4 := norm_add_le ((y : Space) - γ t) (γ t - γ t')
      have h5 := hγ t t'
      have : 5 * 2 ^ i * ρ = 5 * h := by rw [hh]; ring
      linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 := levels h0 h1 hI
    have h3 : ∑ i ∈ Finset.range (I + 1), lam / (2 ^ i * ρ) ≤ 2 * lam / ρ := by
      have e : ∀ i ∈ Finset.range (I + 1), lam / (2 ^ i * ρ) = lam / ρ * (1 / 2) ^ i := by
        intro i _; rw [one_div, inv_pow]; field_simp
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have h4 : ∑ i ∈ Finset.range (I + 1), ((1 : ℝ) / 2) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) < (1 / 2) ^ (I + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      calc lam / ρ * ∑ i ∈ Finset.range (I + 1), ((1 : ℝ) / 2) ^ i ≤ lam / ρ * 2 := by gcongr
        _ = _ := by ring
    push_cast
    have h5 : ((I : ℝ) + 1) * E.card ≤ 2 * Lg ρ * E.card := by gcongr
    linarith

end Paper3.SqrtLimit.U.GlueAux
