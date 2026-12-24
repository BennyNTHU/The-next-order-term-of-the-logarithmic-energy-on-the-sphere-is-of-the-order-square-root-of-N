import Mathlib

/-!
# Node G, part 4: the bad points (Step 2)

`comb`: the points `x` of `B_{4L}` with `e(B_{8τ}(x)) > k` lie near few points `q ∈ Q` (all dyadic annuli around `q`
carry `κ²`), or in the disks `B(p, 1.1 ϱ_p)`, `p ∈ P`, whose annuli `ϱ_p < |x - p| < 8ϱ_p` carry `≤ κ²`; the disks
`B(p, 2ϱ_p)` are disjoint. The selection is the Vitali covering lemma with enlargement factor `1.1`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

/-- The annulus `ϱ < |x - p| < 8ϱ`. -/
def ann (p : ℂ) (ϱ : ℝ) : Set ℂ := {x | ϱ < dist x p ∧ dist x p < 8 * ϱ}

lemma measurableSet_ann (p : ℂ) (ϱ : ℝ) : MeasurableSet (ann p ϱ) :=
  ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).measurableSet

lemma finite_of_disjoint (e : Measure ℂ) [IsFiniteMeasure e] {u S : Set ℂ} {B : ℂ → Set ℂ}
    (hd : u.PairwiseDisjoint B) (hm : ∀ x, MeasurableSet (B x)) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ u, B x ⊆ S ∧ c ≤ e.real (B x)) : ∃ F : Finset ℂ, (F : Set ℂ) = u ∧ F.card * c ≤ e.real S := by
  have key : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ u → F.card * c ≤ e.real S := fun F hF => by
    calc (F.card : ℝ) * c = ∑ x ∈ F, c := by simp
      _ ≤ ∑ x ∈ F, e.real (B x) := Finset.sum_le_sum fun x hx => (hB x (hF hx)).2
      _ = e.real (⋃ x ∈ F, B x) := (measureReal_biUnion_finset (hd.subset hF) fun x _ => hm x).symm
      _ ≤ e.real S := measureReal_mono (iUnion₂_subset fun x hx => (hB x (hF hx)).1)
  have hfin : u.Finite := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt (e.real S / c)
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq h n
    have := key F hF
    rw [div_lt_iff₀ hc] at hn
    rw [hcard] at this; linarith
  exact ⟨hfin.toFinset, by simp, key _ (by simp)⟩

lemma sum_ann (e : Measure ℂ) [IsFiniteMeasure e] (p : ℂ) {a c : ℝ} (ha : 0 < a) (m : ℕ)
    (h : ∀ j < m, c ≤ e.real (ann p (8 ^ j * a))) : m * c ≤ e.real (ball p (8 ^ m * a)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h m (by omega)
    have hd : Disjoint (ball p (8 ^ m * a)) (ann p (8 ^ m * a)) :=
      disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 (mem_ball.1 hx).le)
    have hp : 0 < 8 ^ m * a := by positivity
    have hsub : ball p (8 ^ m * a) ∪ ann p (8 ^ m * a) ⊆ ball p (8 ^ (m + 1) * a) := by
      rintro x (hx | hx)
      · exact ball_subset_ball (by rw [pow_succ]; linarith) hx
      · rw [mem_ball, pow_succ]; linarith [hx.2]
    have h3 := measureReal_union (μ := e) hd (measurableSet_ann _ _)
    have h4 := measureReal_mono (μ := e) hsub
    push_cast; linarith

theorem comb (e : Measure ℂ) [IsFiniteMeasure e] {τ k κ L : ℝ} {m : ℕ} (hτ : 1 ≤ τ) (hκ : 0 < κ) (hκk : κ ^ 2 ≤ k)
    (hm : 1 ≤ m) (hL : 8 ^ m * (100 * τ) ≤ L) :
    ∃ (Q P : Finset ℂ) (ϱ : ℂ → ℝ), (∀ q ∈ Q, q ∈ ball (0 : ℂ) (4 * L)) ∧ (∀ p ∈ P, p ∈ ball (0 : ℂ) (4 * L)) ∧
      Q.card * (m * κ ^ 2) ≤ e.real (ball 0 (16 * L)) ∧ P.card * k ≤ e.real (ball 0 (16 * L)) ∧
      (∀ p ∈ P, 100 * τ ≤ ϱ p ∧ 8 * ϱ p ≤ 8 ^ m * (100 * τ) ∧ e.real (ann p (ϱ p)) ≤ κ ^ 2) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Disjoint (ball p (2 * ϱ p)) (ball p' (2 * ϱ p'))) ∧
      ∀ x ∈ ball (0 : ℂ) (4 * L), k < e.real (ball x (8 * τ)) →
        (∃ q ∈ Q, dist x q < 2 * (8 ^ m * (100 * τ))) ∨ ∃ p ∈ P, dist x p ≤ 11 / 10 * ϱ p := by
  classical
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hκk
  have h8 : (1 : ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
  set d : ℝ := 8 ^ m * (100 * τ) with hd
  have hd100 : 100 * τ ≤ d := by rw [hd]; nlinarith
  let vis : ℂ → Prop := fun x => ∃ j < m, e.real (ann x (8 ^ j * (100 * τ))) ≤ κ ^ 2
  let ϱ : ℂ → ℝ := fun x => if h : vis x then 8 ^ h.choose * (100 * τ) else 100 * τ
  have hϱ : ∀ x, vis x → 100 * τ ≤ ϱ x ∧ 8 * ϱ x ≤ d ∧ e.real (ann x (ϱ x)) ≤ κ ^ 2 := fun x h => by
    have e1 : ϱ x = 8 ^ h.choose * (100 * τ) := by simp only [ϱ]; rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e1]
    refine ⟨?_, ?_, h2⟩
    · have : (1 : ℝ) ≤ 8 ^ h.choose := one_le_pow₀ (by norm_num)
      nlinarith
    · have : (8 : ℝ) ^ (h.choose + 1) ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) h1
      rw [pow_succ] at this
      rw [hd]; nlinarith
  have hin : ∀ x ∈ ball (0 : ℂ) (4 * L), ∀ s ≤ d, ball x s ⊆ ball 0 (16 * L) := fun x hx s hs =>
    ball_subset_ball' (by rw [mem_ball] at hx; linarith)
  -- the points with a light annulus
  obtain ⟨u, hut, hud, huc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x : ℂ => ball x (2 * ϱ x)) {x | x ∈ ball (0 : ℂ) (4 * L) ∧ k < e.real (ball x (8 * τ)) ∧ vis x} ϱ (11 / 10)
    (by norm_num) (fun x hx => by linarith [(hϱ x hx.2.2).1]) d (fun x hx => by linarith [(hϱ x hx.2.2).1, (hϱ x hx.2.2).2.1])
    (fun x hx => nonempty_ball.2 (by linarith [(hϱ x hx.2.2).1]))
  obtain ⟨P, hP, hPc⟩ := finite_of_disjoint e hud (fun x => measurableSet_ball) hk (S := ball 0 (16 * L))
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hut hx
      obtain ⟨h4, h5, -⟩ := hϱ x h3
      exact ⟨hin x h1 _ (by linarith), h2.le.trans (measureReal_mono (ball_subset_ball (by linarith)))⟩)
  -- the points with heavy annuli
  obtain ⟨v, hvt, hvd, hvc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x : ℂ => ball x d) {x | x ∈ ball (0 : ℂ) (4 * L) ∧ ¬ vis x} (fun _ => 1) 2
    (by norm_num) (fun _ _ => zero_le_one) 1 (fun _ _ => le_rfl) (fun x _ => nonempty_ball.2 (by linarith))
  obtain ⟨Q, hQ, hQc⟩ := finite_of_disjoint e hvd (fun x => measurableSet_ball) (S := ball 0 (16 * L))
    (c := m * κ ^ 2) (by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                         positivity)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hvt hx
      refine ⟨hin x h1 _ le_rfl, sum_ann e x (by linarith) m fun j hj => ?_⟩
      by_contra h
      exact h2 ⟨j, hj, (not_le.1 h).le⟩)
  have hPu : ∀ p, p ∈ P ↔ p ∈ u := fun p => by rw [← hP]; simp
  have hQv : ∀ p, p ∈ Q ↔ p ∈ v := fun p => by rw [← hQ]; simp
  refine ⟨Q, P, ϱ, fun q hq => (hvt ((hQv q).1 hq)).1, fun p hp => (hut ((hPu p).1 hp)).1, hQc, hPc,
    fun p hp => hϱ p (hut ((hPu p).1 hp)).2.2, fun p hp p' hp' hne => hud ((hPu p).1 hp) ((hPu p').1 hp') hne, ?_⟩
  intro x hx hbad
  by_cases hv : vis x
  · right
    obtain ⟨p, hp, ⟨y, hy1, hy2⟩, hle⟩ := huc x ⟨hx, hbad, hv⟩
    refine ⟨p, (hPu p).2 hp, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hϱ p (hut hp).2.2
    obtain ⟨h1', -, -⟩ := hϱ x hv
    simp only [mem_ball] at hy1 hy2
    have h4 : dist x p < 2 * ϱ x + 2 * ϱ p := by linarith [dist_triangle_left x p y]
    by_contra h
    rw [not_le] at h
    have hsub : ball x (8 * τ) ⊆ ann p (ϱ p) := fun w hw => by
      rw [mem_ball] at hw
      constructor
      · linarith [dist_triangle_left x p w]
      · linarith [dist_triangle w x p]
    linarith [measureReal_mono (μ := e) hsub]
  · left
    obtain ⟨q, hq, ⟨y, hy1, hy2⟩, -⟩ := hvc x ⟨hx, hv⟩
    refine ⟨q, (hQv q).2 hq, ?_⟩
    simp only [mem_ball] at hy1 hy2
    linarith [dist_triangle_left x q y]

end Paper3.SqrtLimit.G
