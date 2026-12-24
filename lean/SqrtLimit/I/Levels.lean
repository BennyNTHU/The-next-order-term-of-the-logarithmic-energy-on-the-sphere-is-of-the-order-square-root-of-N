import SqrtLimit.I.Nets
import SqrtLimit.I.Jet

/-!
# Node I, part 5: the list of steps, the level of a point, the fold bounds

Adapted from `SqrtLower/X/Levels.lean` and `SqrtLower/X/Main.lean`. The steps `(k, z)`,
`k₀ ≤ k ≤ K`, `z ∈ Y_k`, are run with `k` increasing, starting from the base function `φ`; both `k₀` and `K` are
prescribed. `interpF` is the result. Three bounds of its 2-jet at a point `x`:
`free_bound` (no step acts at `x`), `base_bound` (only steps of level `k₀` act), `tail_bound` (a step `(k', z')` makes
the function constant near `x`, and all steps that act later have level `k'` or `k' + 1`).
-/

noncomputable section

open Metric Set Function Filter Topology

namespace Paper3.SqrtLimit.I

/-- The steps `(k, z)`, `k = k₀, …, K`, `z ∈ Y_k`, level by level. -/
def stepList (Y : Finset ℂ) (k₀ K : ℕ) : List (ℕ × ℂ) :=
  (List.range' k₀ (K + 1 - k₀)).flatMap fun j => (net Y j).toList.map fun z => (j, z)

lemma mem_stepList {Y : Finset ℂ} {k₀ K : ℕ} {p : ℕ × ℂ} :
    p ∈ stepList Y k₀ K ↔ k₀ ≤ p.1 ∧ p.1 ≤ K ∧ p.2 ∈ net Y p.1 := by
  obtain ⟨j, z⟩ := p
  simp only [stepList, List.mem_flatMap, List.mem_range'_1, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, b, hb, rfl, rfl⟩; exact ⟨h1, by omega, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨j, ⟨h1, by omega⟩, z, h3, rfl, rfl⟩

lemma stepList_pairwise (Y : Finset ℂ) (k₀ K : ℕ) :
    (stepList Y k₀ K).Pairwise fun a b => a.1 ≤ b.1 := by
  rw [stepList, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall fun _ _ => trivial)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range' 1)
    intro a b hab p hp q hq
    simp only [List.mem_map] at hp hq
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, rfl⟩ := hq
    exact hab.le

lemma stepList_nodup (Y : Finset ℂ) (k₀ K : ℕ) : (stepList Y k₀ K).Nodup := by
  rw [stepList, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · exact (Finset.nodup_toList _).map fun a b h => (Prod.mk.inj h).2
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range' 1)
    intro a b hab p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hq
    exact hab.ne (Prod.mk.inj h).1.symm

/-- Splitting the list at a step. -/
lemma stepList_split {Y : Finset ℂ} {k₀ K : ℕ} {p : ℕ × ℂ} (hp : p ∈ stepList Y k₀ K) :
    ∃ l₁ l₂, stepList Y k₀ K = l₁ ++ p :: l₂ ∧ (∀ b ∈ l₂, b ∈ stepList Y k₀ K) ∧
      (∀ b ∈ l₂, p.1 ≤ b.1) ∧ l₂.Nodup := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
  have hpw := stepList_pairwise Y k₀ K
  have hnd := stepList_nodup Y k₀ K
  rw [hl, List.pairwise_append, List.pairwise_cons] at hpw
  rw [hl, List.nodup_append, List.nodup_cons] at hnd
  refine ⟨l₁, l₂, hl, fun b hb => ?_, hpw.2.1.1, hnd.2.1.2⟩
  rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)

/-- The largest level `k ∈ [k₀, K]` with `|x − z| ≤ 4 s_k` for some `z ∈ Y_k`. -/
lemma exists_level {Y : Finset ℂ} {k₀ K : ℕ} {x : ℂ}
    (h : ∃ j, k₀ ≤ j ∧ j ≤ K ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j) :
    ∃ k, k₀ ≤ k ∧ k ≤ K ∧ (∃ z ∈ net Y k, ‖x - z‖ ≤ 4 * sc k) ∧
      ∀ j, k < j → j ≤ K → ∀ z ∈ net Y j, 4 * sc j < ‖x - z‖ := by
  classical
  obtain ⟨j₀, h1, h2, h3⟩ := h
  set P := fun j => k₀ ≤ j ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j with hP
  have hs := Nat.findGreatest_spec (P := P) h2 ⟨h1, h3⟩
  refine ⟨Nat.findGreatest P K, hs.1, Nat.findGreatest_le K, hs.2, fun j hj hjK z hz => ?_⟩
  have hn := Nat.findGreatest_is_greatest (P := P) hj hjK
  by_contra hc
  exact hn ⟨hs.1.trans hj.le, z, hz, not_lt.mp hc⟩

/-- A centre of the previous level. -/
lemma exists_prev {Y : Finset ℂ} {j : ℕ} (hj : 1 ≤ j) {x : ℂ}
    (h : ∃ z ∈ net Y (j + 1), ‖x - z‖ ≤ 4 * sc (j + 1)) : ∃ z' ∈ net Y j, ‖x - z'‖ < 3 * sc j := by
  obtain ⟨z, hz, hzd⟩ := h
  obtain ⟨z', hz', hd'⟩ := net_cover Y hj z (net_subset Y _ hz)
  refine ⟨z', hz', ?_⟩
  rw [sc_succ] at hzd
  calc ‖x - z'‖ = ‖(x - z) + (z - z')‖ := by congr 1; abel
    _ ≤ ‖x - z‖ + ‖z - z'‖ := norm_add_le _ _
    _ < 4 * (sc j / 2) + sc j := by linarith
    _ = 3 * sc j := by ring

/-- The bump of a step. -/
def zet (p : ℕ × ℂ) : ℂ → ℝ := zeta (sc p.1) p.2

/-- The step acts at `x`. -/
def act (x : ℂ) (b : ℕ × ℂ) : Bool := decide (‖x - b.2‖ < 4 * sc b.1)

lemma act_iff {x : ℂ} {b : ℕ × ℂ} : act x b = true ↔ ‖x - b.2‖ < 4 * sc b.1 := by simp [act]

lemma zet_contDiff (p : ℕ × ℂ) : ContDiff ℝ 2 (zet p) := zeta_contDiff _ _

lemma zet_mem (p : ℕ × ℂ) (x : ℂ) : 0 ≤ zet p x ∧ zet p x ≤ 1 := ⟨zeta_nonneg _ _ _, zeta_le_one _ _ _⟩

lemma zet_of_not_act {x : ℂ} {b : ℕ × ℂ} (h : act x b = false) : zet b =ᶠ[𝓝 x] 0 := by
  simp only [act, decide_eq_false_iff_not, not_lt] at h
  filter_upwards [zeta_eventually_zero (sc_pos b.1) h] with y hy
  simpa [zet] using hy

/-- The number of steps of two consecutive levels that act at `x`. -/
def m₀ : ℕ := 2 * 17 ^ 2

lemma countP_act_le {Y : Finset ℂ} {k' k : ℕ} (hk : k' ≤ k) (hk1 : k ≤ k' + 1) {x : ℂ} {l : List (ℕ × ℂ)}
    (hnd : l.Nodup) (h : ∀ b ∈ l, act x b = true → k' ≤ b.1 ∧ b.1 ≤ k ∧ b.2 ∈ net Y b.1) :
    l.countP (act x) ≤ m₀ := by
  classical
  have hs := sc_pos k
  have hsk' : sc k' ≤ 2 * sc k := by
    have := sc_anti hk1; rw [sc_succ] at this; linarith
  set T := (Finset.Icc k' k) ×ˢ ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * sc k) with hT
  have hsub : (l.filter (act x)).toFinset ⊆ T := by
    intro b hbT
    rw [List.mem_toFinset, List.mem_filter] at hbT
    obtain ⟨hbl, ha⟩ := hbT
    obtain ⟨h1, h2, h3⟩ := h b hbl ha
    rw [act_iff] at ha
    rw [hT, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨⟨h1, h2⟩, net_mono Y h2 h3, ?_⟩
    rw [norm_sub_rev]
    have := sc_anti h1
    linarith
  have hc1 : (Finset.Icc k' k).card ≤ 2 := by rw [Nat.card_Icc]; omega
  have hc2 : ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * sc k).card ≤ 17 ^ 2 := by
    have hsep : IsSep (sc k) ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * sc k) := fun a ha b hb' hab =>
      net_sep Y k a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb').1 hab
    have h := card_le_of_sep hs (by positivity) hsep x fun p hp => (Finset.mem_filter.mp hp).2
    have e : (2 * (8 * sc k) + sc k) / sc k = 17 := by field_simp; ring
    rw [e] at h
    exact_mod_cast h
  calc l.countP (act x) = (l.filter (act x)).length := List.countP_eq_length_filter
    _ = (l.filter (act x)).toFinset.card := (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ = (Finset.Icc k' k).card * ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * sc k).card :=
      Finset.card_product _ _
    _ ≤ 2 * 17 ^ 2 := Nat.mul_le_mul hc1 hc2

/-- `B` bounds the bumps (the conclusion of `exists_bump_bound`). -/
def BumpBound (B : ℝ) : Prop := 1 ≤ B ∧ ∀ (s : ℝ), 0 < s → ∀ (z y : ℂ) (n : ℕ), n ≤ 2 →
    ‖iteratedFDeriv ℝ n (zeta s z) y‖ ≤ B * s⁻¹ ^ n

lemma BumpBound.zet_le {B : ℝ} (hB : BumpBound B) {b : ℕ × ℂ} {k : ℕ} (hk : b.1 ≤ k) (x : ℂ) :
    ‖iteratedFDeriv ℝ 1 (zet b) x‖ ≤ B * (sc k)⁻¹ ∧ ‖iteratedFDeriv ℝ 2 (zet b) x‖ ≤ B * (sc k)⁻¹ ^ 2 := by
  have hB1 := hB.1
  have hinv : (sc b.1)⁻¹ ≤ (sc k)⁻¹ := inv_anti₀ (sc_pos k) (sc_anti hk)
  refine ⟨?_, ?_⟩
  · refine (hB.2 (sc b.1) (sc_pos _) b.2 x 1 (by norm_num)).trans ?_
    rw [pow_one]; exact mul_le_mul_of_nonneg_left hinv (by linarith)
  · refine (hB.2 (sc b.1) (sc_pos _) b.2 x 2 le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr (sc_pos _)).le hinv 2) (by linarith)

/-- The interpolant: overwrite `φ` with the values `f z` at the steps `(k, z)`. -/
def interpF (φ f : ℂ → ℝ) (Y : Finset ℂ) (k₀ K : ℕ) : ℂ → ℝ :=
  foldSteps zet (fun p => f p.2) φ (stepList Y k₀ K)

variable {φ f : ℂ → ℝ} {Y : Finset ℂ} {k₀ K : ℕ}

lemma interpF_contDiff (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 2 (interpF φ f Y k₀ K) :=
  foldSteps_contDiff _ _ zet_contDiff _ _ hφ

lemma interpF_betw {V : Set ℝ} {x : ℂ} (h0 : φ x ∈ V)
    (hV : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → f b.2 ∈ V) : Betw V (interpF φ f Y k₀ K x) := by
  refine foldSteps_betw _ _ _ _ ⟨_, h0, _, h0, le_rfl, le_rfl⟩ (fun b _ => zet_mem b x) fun b hb hne => ?_
  refine hV b hb ?_
  by_contra hc
  exact hne (zeta_eq_zero (sc_pos _) (not_lt.mp hc))

/-- No step acts at `x`. -/
lemma free_bound (hφ : ContDiff ℝ 2 φ) {x : ℂ} (h1 : ‖fderiv ℝ φ x‖ ≤ 1)
    (h2 : ‖iteratedFDeriv ℝ 2 φ x‖ ≤ 1)
    (h : ∀ b ∈ stepList Y k₀ K, ¬ ‖x - b.2‖ < 4 * sc b.1) : Qj 1 (φ x) (interpF φ f Y k₀ K) x ≤ 2 := by
  have hna : ∀ b ∈ stepList Y k₀ K, act x b = false := fun b hb => by simpa [act] using h b hb
  have hQ := foldSteps_Qj_le zet (fun p => f p.2) (s := 1) (B := 1) (M := 0) (c' := φ x) one_pos le_rfl le_rfl
    (x := x) (act x) zet_contDiff (stepList Y k₀ K) φ hφ (fun b _ => zet_mem b x)
    (fun b _ hb => zet_of_not_act hb) (fun b hb ha => by rw [hna b hb] at ha; simp at ha)
  have hc : (stepList Y k₀ K).countP (act x) = 0 :=
    List.countP_eq_zero.mpr fun b hb => by simp [hna b hb]
  rw [hc] at hQ
  refine hQ.trans ?_
  simp only [Qj, sub_self, abs_zero, norm_iteratedFDeriv_one]
  norm_num
  linarith

/-- Only steps of the coarsest level act at `x`. -/
lemma base_bound {B M : ℝ} (hB : BumpBound B) (hM : 0 ≤ M) (hφ : ContDiff ℝ 2 φ) {x : ℂ}
    (h1 : ‖fderiv ℝ φ x‖ ≤ 1) (h2 : ‖iteratedFDeriv ℝ 2 φ x‖ ≤ 1)
    (hlev : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → b.1 ≤ k₀)
    (hval : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → |f b.2 - φ x| ≤ M * sc k₀) :
    Qj (sc k₀) (φ x) (interpF φ f Y k₀ K) x ≤ (4 * B) ^ m₀ * (2 + M * m₀) := by
  have hB1 := hB.1
  have hs := sc_pos k₀
  have hs1 : sc k₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ := foldSteps_Qj_le zet (fun p => f p.2) (c' := φ x) hs hB1 hM (x := x) (act x) zet_contDiff
    (stepList Y k₀ K) φ hφ (fun b _ => zet_mem b x) (fun b _ hb => zet_of_not_act hb) (fun b hb ha => by
      rw [act_iff] at ha
      exact ⟨(hB.zet_le (hlev b hb ha) x).1, (hB.zet_le (hlev b hb ha) x).2, hval b hb ha⟩)
  have hn : (stepList Y k₀ K).countP (act x) ≤ m₀ :=
    countP_act_le (Y := Y) (le_refl k₀) (by omega) (stepList_nodup Y k₀ K) fun b hb ha =>
      ⟨(mem_stepList.mp hb).1, hlev b hb (act_iff.mp ha), (mem_stepList.mp hb).2.2⟩
  have hmc : (stepList Y k₀ K).countP (fun a => act x a && decide (f a.2 ≠ φ x)) ≤ m₀ :=
    (List.countP_mono_left fun a _ h => by simp only [Bool.and_eq_true] at h; exact h.1).trans hn
  refine hQ.trans ?_
  have h4 : 1 ≤ 4 * B := by linarith
  have hQ0 : Qj (sc k₀) (φ x) φ x ≤ 2 := by
    simp only [Qj, sub_self, abs_zero, norm_iteratedFDeriv_one, zero_div]
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 φ x)]
  have hmc' : ((stepList Y k₀ K).countP (fun a => act x a && decide (f a.2 ≠ φ x)) : ℝ) ≤ m₀ := by
    exact_mod_cast hmc
  have := Qj_nonneg hs (φ x) φ x
  exact mul_le_mul (pow_le_pow_right₀ h4 hn) (by gcongr) (by positivity) (by positivity)

/-- The step `(k', z')` makes the function constant near `x`; the later steps that act at `x` have level `k'` or
`k' + 1`. -/
lemma tail_bound {B M : ℝ} (hB : BumpBound B) (hM : 0 ≤ M) (hφ : ContDiff ℝ 2 φ) {x z' : ℂ} {k' k : ℕ}
    (hk : k' ≤ k) (hk1 : k ≤ k' + 1) (hp : (k', z') ∈ stepList Y k₀ K) (hx : ‖x - z'‖ < 3 * sc k')
    (hlev : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → b.1 ≤ k)
    (hval : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → k' ≤ b.1 → |f b.2 - f z'| ≤ M * sc k) :
    Qj (sc k) (f z') (interpF φ f Y k₀ K) x ≤ (4 * B) ^ m₀ * (2 + M * m₀) ∧
    (Qj (sc k) (f z') (interpF φ f Y k₀ K) x ≠ 0 →
      ∃ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 ∧ k' ≤ b.1 ∧ f b.2 ≠ f z') := by
  have hB1 := hB.1
  have hs := sc_pos k
  have h4 : 1 ≤ 4 * B := by linarith
  obtain ⟨l₁, l₂, hl, hl₂, hge, hnd⟩ := stepList_split hp
  set val : ℕ × ℂ → ℝ := fun p => f p.2 with hvaldef
  set G₁ := stepF (zet (k', z')) (val (k', z')) (foldSteps zet val φ l₁) with hG₁
  have hFeq : interpF φ f Y k₀ K = foldSteps zet val G₁ l₂ := by
    rw [interpF, hl, foldSteps_append, foldSteps_cons]
  have hG₁ev : G₁ =ᶠ[𝓝 x] fun _ => f z' :=
    stepF_eventuallyEq_const _ (zeta_eventually_one (sc_pos k') (by linarith [sc_pos k']))
  have hG₁C : ContDiff ℝ 2 G₁ :=
    stepF_contDiff _ (zet_contDiff _) (foldSteps_contDiff zet val zet_contDiff l₁ _ hφ)
  have hQ₁ : Qj (sc k) (f z') G₁ x = 0 := by rw [Qj_congr hG₁ev, Qj_const]
  have hQ := foldSteps_Qj_le zet val (c' := f z') hs hB1 hM (x := x) (act x) zet_contDiff
    l₂ G₁ hG₁C (fun b _ => zet_mem b x) (fun b _ hb => zet_of_not_act hb) (fun b hb ha => by
      rw [act_iff] at ha
      have h1 := hB.zet_le (hlev b (hl₂ b hb) ha) x
      exact ⟨h1.1, h1.2, hval b (hl₂ b hb) ha (hge b hb)⟩)
  rw [hQ₁, zero_add, ← hFeq] at hQ
  have hn : l₂.countP (act x) ≤ m₀ := countP_act_le (Y := Y) hk hk1 hnd fun b hb ha =>
      ⟨hge b hb, hlev b (hl₂ b hb) (act_iff.mp ha), (mem_stepList.mp (hl₂ b hb)).2.2⟩
  set mc := l₂.countP (fun a => act x a && decide (val a ≠ f z')) with hmcdef
  have hmc : mc ≤ m₀ :=
    (List.countP_mono_left fun a _ h => by simp only [Bool.and_eq_true] at h; exact h.1).trans hn
  have hmc' : (mc : ℝ) ≤ m₀ := by exact_mod_cast hmc
  refine ⟨hQ.trans ?_, fun hne => ?_⟩
  · refine mul_le_mul (pow_le_pow_right₀ h4 hn) ?_ (by positivity) (by positivity)
    have : M * mc ≤ M * m₀ := by gcongr
    linarith
  · have hpos : 0 < mc := by
      by_contra h0
      have h0' : mc = 0 := by omega
      rw [h0', Nat.cast_zero, mul_zero, mul_zero] at hQ
      exact hne (le_antisymm hQ (Qj_nonneg hs _ _ _))
    obtain ⟨b, hbl, hbt⟩ := List.countP_pos_iff.mp hpos
    simp only [Bool.and_eq_true, act_iff, decide_eq_true_eq] at hbt
    exact ⟨b, hl₂ b hbl, hbt.1, hge b hbl, hbt.2⟩

end Paper3.SqrtLimit.I
