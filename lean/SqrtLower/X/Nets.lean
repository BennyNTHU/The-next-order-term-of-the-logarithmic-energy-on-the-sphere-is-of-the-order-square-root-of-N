import SqrtLower.X.Bump

/-!
# Node X, part 3: separated sets, the nested nets `Y_k`, packing, the count `Σ #E_k ≤ 5 #Y`

`Y_k` is a maximal `s_k`-separated subset of `Y` containing `Y_{k−1}`;
`E_k = Y_k ∖ Y_{k−5}`; each `y ∈ Y` lies in `E_k` for at most five `k`. Here the nets are defined
for all `k` with `Y_0 = ∅`; only the levels `k ≥ k₀` are used.
-/

noncomputable section

open Metric Set Function MeasureTheory

namespace SphericalLogEnergy.Strain.SqrtLower.NodeXAux

/-- `s_k = 2^{−k}`. -/
def sc (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma sc_pos (k : ℕ) : 0 < sc k := by unfold sc; positivity

lemma sc_succ (k : ℕ) : sc (k + 1) = sc k / 2 := by unfold sc; rw [pow_succ]; ring

lemma sc_anti {j k : ℕ} (h : j ≤ k) : sc k ≤ sc j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma sc_add (k n : ℕ) : sc (k + n) = sc k / 2 ^ n := by
  simp only [sc, pow_add]; rw [div_eq_mul_inv]; congr 1; rw [one_mul, inv_pow]

/-- `S` is `s`-separated: distinct points have distance `≥ s`. -/
def IsSep (s : ℝ) (S : Finset E3) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s ≤ ‖a - b‖

lemma IsSep.mono {s s' : ℝ} {S : Finset E3} (h : IsSep s S) (hs : s' ≤ s) : IsSep s' S :=
  fun a ha b hb hab => hs.trans (h a ha b hb hab)

/-- Every separated `S ⊆ Y` extends to a maximal one, which is `s`-dense in `Y`. -/
lemma exists_maxSep (Y S : Finset E3) {s : ℝ} (hs : 0 < s) (hSY : S ⊆ Y) (hS : IsSep s S) :
    ∃ T : Finset E3, S ⊆ T ∧ T ⊆ Y ∧ IsSep s T ∧ ∀ y ∈ Y, ∃ t ∈ T, ‖y - t‖ < s := by
  classical
  set 𝒯 := Y.powerset.filter (fun T => S ⊆ T ∧ IsSep s T) with h𝒯
  have hne : 𝒯.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSY, le_rfl, hS⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card hne
  obtain ⟨hTY, hST, hTs⟩ := Finset.mem_filter.mp hT
  rw [Finset.mem_powerset] at hTY
  refine ⟨T, hST, hTY, hTs, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hyT : y ∉ T := fun h => by have := hcon y h; simp at this; linarith
  have hins : insert y T ∈ 𝒯 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hTY),
      hST.trans (Finset.subset_insert _ _), ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hcon b hb
    · rw [norm_sub_rev]; exact hcon a ha
    · exact hTs a ha b hb hab
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hyT] at this
  omega

open Classical in
/-- One extension step. -/
def netStep (Y S : Finset E3) (s : ℝ) : Finset E3 :=
  if h : ∃ T : Finset E3, S ⊆ T ∧ T ⊆ Y ∧ IsSep s T ∧ ∀ y ∈ Y, ∃ t ∈ T, ‖y - t‖ < s then
    h.choose else S

/-- The nets: `Y_0 = ∅`, `Y_{k+1}` a maximal `s_{k+1}`-separated subset of `Y` containing `Y_k`. -/
def net (Y : Finset E3) : ℕ → Finset E3
  | 0 => ∅
  | k + 1 => netStep Y (net Y k) (sc (k + 1))

lemma net_zero (Y : Finset E3) : net Y 0 = ∅ := rfl

lemma net_inv (Y : Finset E3) : ∀ k, net Y k ⊆ Y ∧ IsSep (sc k) (net Y k)
  | 0 => ⟨Finset.empty_subset _, fun a ha => by simp [net] at ha⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := net_inv Y k
    have hex := exists_maxSep Y (net Y k) (sc_pos (k + 1)) h1 (h2.mono (sc_anti (Nat.le_succ k)))
    have e : net Y (k + 1) = hex.choose := by simp only [net, netStep, dif_pos hex]
    rw [e]
    exact ⟨hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩

lemma net_succ_spec (Y : Finset E3) (k : ℕ) :
    net Y k ⊆ net Y (k + 1) ∧ ∀ y ∈ Y, ∃ t ∈ net Y (k + 1), ‖y - t‖ < sc (k + 1) := by
  obtain ⟨h1, h2⟩ := net_inv Y k
  have hex := exists_maxSep Y (net Y k) (sc_pos (k + 1)) h1 (h2.mono (sc_anti (Nat.le_succ k)))
  have e : net Y (k + 1) = hex.choose := by simp only [net, netStep, dif_pos hex]
  rw [e]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.2.2⟩

lemma net_subset (Y : Finset E3) (k : ℕ) : net Y k ⊆ Y := (net_inv Y k).1

lemma net_sep (Y : Finset E3) (k : ℕ) : IsSep (sc k) (net Y k) := (net_inv Y k).2

lemma net_cover (Y : Finset E3) {k : ℕ} (hk : 1 ≤ k) : ∀ y ∈ Y, ∃ t ∈ net Y k, ‖y - t‖ < sc k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (net_succ_spec Y j).2

lemma net_mono (Y : Finset E3) {j k : ℕ} (h : j ≤ k) : net Y j ⊆ net Y k :=
  (monotone_nat_of_le_succ fun n => (net_succ_spec Y n).1) h

/-- At a level finer than all distances of `Y`, the net is all of `Y`. -/
lemma net_eq_self (Y : Finset E3) {K : ℕ} (hK : 1 ≤ K)
    (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → sc K ≤ ‖y - y'‖) : net Y K = Y := by
  refine (net_subset Y K).antisymm fun y hy => ?_
  obtain ⟨t, ht, hd⟩ := net_cover Y hK y hy
  by_contra hyn
  have hne : y ≠ t := fun h => hyn (h ▸ ht)
  have := hsep y hy t (net_subset Y K ht) hne
  linarith

/-! ## Packing -/

/-- **Packing.** An `s`-separated set within distance `R` of `x` has at most `((2R + s)/s)³`
points. -/
lemma card_le_of_sep {s R : ℝ} (hs : 0 < s) (hR0 : 0 ≤ R) {S : Finset E3} (hS : IsSep s S) (x : E3)
    (hR : ∀ p ∈ S, ‖p - x‖ ≤ R) : (S.card : ℝ) ≤ ((2 * R + s) / s) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp; positivity
  set μ : Measure E3 := volume
  have hd : (Module.finrank ℝ E3) = 3 := finrank_euclideanSpace_fin
  have hdisj : PairwiseDisjoint (S : Set E3) fun p => ball p (s / 2) := by
    intro a ha b hb hab
    refine Set.disjoint_left.mpr fun q hqa hqb => ?_
    rw [mem_ball, dist_eq_norm] at hqa hqb
    have h1 := hS a ha b hb hab
    have : ‖a - b‖ < s := by
      calc ‖a - b‖ = ‖(q - b) - (q - a)‖ := by congr 1; abel
        _ ≤ ‖q - b‖ + ‖q - a‖ := norm_sub_le _ _
        _ < s / 2 + s / 2 := add_lt_add hqb hqa
        _ = s := by ring
    linarith
  have hsub : (⋃ p ∈ S, ball p (s / 2)) ⊆ ball x (R + s / 2) := by
    intro q hq
    simp only [mem_iUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rw [mem_ball, dist_eq_norm] at hq ⊢
    calc ‖q - x‖ = ‖(q - p) + (p - x)‖ := by congr 1; abel
      _ ≤ ‖q - p‖ + ‖p - x‖ := norm_add_le _ _
      _ < s / 2 + R := add_lt_add_of_lt_of_le hq (hR p hp)
      _ = R + s / 2 := add_comm _ _
  have hmeas := measure_biUnion_finset (μ := μ) hdisj (fun p _ => measurableSet_ball)
  have hle := (measure_mono (μ := μ) hsub)
  rw [hmeas] at hle
  simp only [Measure.addHaar_ball_of_pos μ _ (by positivity : (0 : ℝ) < s / 2),
    Measure.addHaar_ball_of_pos μ _ (by positivity : (0 : ℝ) < R + s / 2), hd,
    Finset.sum_const, nsmul_eq_mul] at hle
  have hV0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hV0 hVt] at hle
  rw [show ((S.card : ENNReal)) = ENNReal.ofReal (S.card : ℝ) by simp, ← ENNReal.ofReal_mul
    (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have e : ((2 * R + s) / s) ^ 3 = (R + s / 2) ^ 3 / (s / 2) ^ 3 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact hle

/-! ## The count `Σ_k #(Y_k ∖ Y_{k−5}) ≤ 5 #Y` -/

lemma sum_card_sdiff_le (Y : Finset E3) (k₀ K : ℕ) :
    (∑ k ∈ Finset.Icc k₀ K, (net Y k \ net Y (k - 5)).card) ≤ 5 * Y.card := by
  classical
  have h1 : ∀ k, (net Y k \ net Y (k - 5)).card =
      ∑ y ∈ Y, if y ∈ net Y k \ net Y (k - 5) then 1 else 0 := by
    intro k
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨net_subset Y k h, h, h'⟩
    · rintro ⟨-, h, h'⟩; exact ⟨h, h'⟩
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.card_filter]
  set T := (Finset.Icc k₀ K).filter fun k => y ∈ net Y k \ net Y (k - 5)
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  set m := T.min' h
  have hsub : T ⊆ Finset.Icc m (m + 4) := by
    intro k hk
    have hmk : m ≤ k := T.min'_le k hk
    rw [Finset.mem_Icc]
    refine ⟨hmk, ?_⟩
    by_contra hlt
    have hmT := Finset.mem_sdiff.mp (Finset.mem_filter.mp (T.min'_mem h)).2
    have hk' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).2
    exact hk'.2 (net_mono Y (by omega : m ≤ k - 5) hmT.1)
  calc T.card ≤ (Finset.Icc m (m + 4)).card := Finset.card_le_card hsub
    _ = 5 := by rw [Nat.card_Icc]; omega

end SphericalLogEnergy.Strain.SqrtLower.NodeXAux
