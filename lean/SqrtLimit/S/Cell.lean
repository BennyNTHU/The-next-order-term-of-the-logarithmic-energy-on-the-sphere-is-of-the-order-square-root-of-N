import SqrtLimit.S.CellFan

/-!
# Node S, assembly, part 2: the data of one square

`Par`: the constants for one square and one scale `m`, with the inequalities between them. `cell`: every square gets a function
`bs` for the traces, a function `bt` for the orientation (they differ only in the window), and for every offset `ω` a fan.
-/

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom centre)
open Paper3.SqrtLimit.U.CubeMis (misor_nonneg misor_lt_one measurable_misor misor_le_abs misor_zero)

variable {N J : ℕ}

theorem inner_preconnected (n : ℕ) (q : Sq J) : IsPreconnected (inner n q) := by
  have h : Convex ℝ (inner n q) := by
    intro z hz w hw a b ha hb hab
    have key : ∀ (c r x y : ℝ), |x - c| ≤ r → |y - c| ≤ r → |a * x + b * y - c| ≤ r := by
      intro c r x y h1 h2
      have e : a * x + b * y - c = a * (x - c) + b * (y - c) := by
        have : c = (a + b) * c := by rw [hab, one_mul]
        linear_combination (-1 : ℝ) * this
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      calc a * |x - c| + b * |y - c| ≤ a * r + b * r := by gcongr
        _ = r := by rw [← add_mul, hab, one_mul]
    constructor
    · simpa using key _ _ _ _ hz.1 hw.1
    · simpa using key _ _ _ _ hz.2 hw.2
  exact h.isPreconnected

/-- If the circle of `b` misses `(1 − 1/n) q`, then `b` is constant there. -/
theorem shallow_const {n : ℕ} {q : Sq J} {b : Bi} (h : ¬Deep n q b.E) :
    ∃ α, ∀ z ∈ inner n q, b.ang (gnom q.1 z) = α := by
  classical
  by_cases h1 : ∃ z ∈ inner n q, ⟪gnom q.1 z, b.E.v⟫_ℝ < 0
  · obtain ⟨z₁, hz₁, hn⟩ := h1
    refine ⟨b.αl, fun z hz => ?_⟩
    rw [Bi.ang, if_pos]
    by_contra hc
    push Not at hc
    have hcont : ContinuousOn (fun z => ⟪gnom q.1 z, b.E.v⟫_ℝ) (inner n q) :=
      ((continuous_gnom _).inner continuous_const).continuousOn
    obtain ⟨w, hw, e⟩ := (inner_preconnected n q).intermediate_value hz₁ hz hcont ⟨hn.le, hc⟩
    exact h ⟨w, hw, e⟩
  · push Not at h1
    exact ⟨b.αr, fun z hz => by rw [Bi.ang, if_neg (not_lt.2 (h1 z hz))]⟩

/-- The jump of `b`. -/
def Bi.G (b : Bi) : ℝ := |b.αr - b.αl|

/-- The constant function. -/
def cBi (E : Frame) (α : ℝ) : Bi := ⟨E, α, α⟩

theorem cBi_ang (E : Frame) (α : ℝ) (x : Space) : (cBi E α).ang x = α := by simp [cBi, Bi.ang]

theorem bdI_misor_self (q : Sq J) (b : Bi) : bdI q (fun x => misor (b.ang x - b.ang x)) = 0 := by
  have : (fun x => misor (b.ang x - b.ang x)) = fun _ => 0 := by funext x; simp
  rw [this, bdI_const]; ring

/-- Replacing `b` by its value on the larger side costs `G · small`. -/
theorem exists_big (q : Sq J) (b : Bi) :
    ∃ α, bdI q (fun x => misor ((cBi b.E α).ang x - b.ang x)) ≤ b.G * small q b.E := by
  have hG0 : 0 ≤ b.G := abs_nonneg _
  have key : ∀ (α : ℝ) (S : Set Space), MeasurableSet S → bdM q S = small q b.E →
      (∀ x, x ∉ S → α = b.ang x) → (∀ x, |α - b.ang x| ≤ b.G) →
      bdI q (fun x => misor ((cBi b.E α).ang x - b.ang x)) ≤ b.G * small q b.E := by
    intro α S hS e h1 h2
    rw [← e, bdM, ← bdI_mul]
    refine bdI_mono (nice_misor ((measurable_ang _).sub (measurable_ang _))) ((nice_indicator hS).mul hG0) fun x => ?_
    rw [cBi_ang]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]; exact (misor_le_abs _).trans (h2 x)
    · rw [indicator_of_notMem hx, h1 x hx, sub_self, misor_zero, mul_zero]
  rcases le_total (bdM q {x | ⟪x, b.E.v⟫_ℝ < 0}) (bdM q {x | 0 ≤ ⟪x, b.E.v⟫_ℝ}) with h | h
  · refine ⟨b.αr, key _ _ (meas_neg _) (min_eq_left h).symm (fun x hx => ?_) fun x => ?_⟩
    · rw [Bi.ang, if_neg (show ¬⟪x, b.E.v⟫_ℝ < 0 from hx)]
    · rw [Bi.ang]; split_ifs
      · exact le_rfl
      · rw [sub_self, abs_zero]; exact hG0
  · refine ⟨b.αl, key _ _ (meas_pos _) (min_eq_right h).symm (fun x hx => ?_) fun x => ?_⟩
    · rw [Bi.ang, if_pos (show ⟪x, b.E.v⟫_ℝ < 0 from not_le.1 hx)]
    · rw [Bi.ang]; split_ifs
      · rw [sub_self, abs_zero]; exact hG0
      · rw [abs_sub_comm]; exact le_rfl

/-- The window of `m`. -/
def Win (ε₀ m G : ℝ) : Prop := ε₀ ^ 2 * m / lg m < G ∧ G < m * lg m / ε₀

/-- The constants. `Cn`, `Ct`: constants of `FanStatement`, `TraceStatement`; `κ` bounds the tolerances of the blocks. -/
structure Par (Cn Ct ε₀ ε₁ T₀ t η δ η₂ κ m₀ m K K' : ℝ) (n n' : ℕ) : Prop where
  ε₀_pos : 0 < ε₀
  ε₀_le : ε₀ ≤ 1
  ε₁_pos : 0 < ε₁
  ε₁_le : ε₁ ≤ 1
  Cn_ge : 1 ≤ Cn
  Ct_ge : 1 ≤ Ct
  Cnε : Cn * ε₀ ≤ 1
  t_pos : 0 < t
  δ_pos : 0 < δ
  η₂_pos : 0 < η₂
  hT₀ : 1 ≤ ε₁ * T₀
  hη : n * η ≤ ε₁
  hδ : n * δ ≤ ε₁
  hδ' : δ ≤ ε₁
  hη₂ : n * η₂ ≤ ε₁ * t
  hη₂' : n' * η₂ ≤ ε₁ * t
  hn' : (n : ℝ) / n' ≤ ε₁ * t
  hn : 8 ≤ n
  m_pos : 0 < m
  m_le : m ≤ 1 / 2
  hnm : (n : ℝ) ^ 2 * (m * lg m) ≤ ε₀
  κ_pos : 0 < κ
  hκ : κ ≤ ε₀ * t
  hκ₀ : κ ≤ ε₀
  hκm : κ ≤ m / 3
  hκm₀ : κ ≤ m₀
  K'_nonneg : 0 ≤ K'

theorem enQ_nonneg (X : Configuration N) (R : Frame) (q : Sq J) (hρ : 0 ≤ rhoN N) : 0 ≤ enQ X R q :=
  mul_nonneg hρ measureReal_nonneg

theorem enI_nonneg (X : Configuration N) (R : Frame) (q : Sq J) (hρ : 0 ≤ rhoN N) : 0 ≤ enI X R q :=
  mul_nonneg hρ measureReal_nonneg

theorem coll_nonneg (X : Configuration N) (R : Frame) (n : ℕ) (q : Sq J) (hρ : 0 ≤ rhoN N) : 0 ≤ coll X R n q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg hρ measureReal_nonneg

theorem dev_nonneg (X : Configuration N) (R : Frame) (q : Sq J) (b : Bi) : 0 ≤ dev X R q b :=
  integral_nonneg fun _ => norm_nonneg _

/-- The jump of a deep square with a good `b`. -/
theorem jump_le {Cn Ct ε₀ ε₁ T₀ t η δ η₂ κ m₀ m K K' : ℝ} {n n' : ℕ}
    (P : Par Cn Ct ε₀ ε₁ T₀ t η δ η₂ κ m₀ m K K' n n') {X : Configuration N} {R : Frame} {q : Sq J} {b : Bi} (hρ : 0 ≤ rhoN N)
    (hen : t * (1 / 2) ^ J < enQ X R q) (hdev : dev X R q b ≤ η₂ * ((1 / 2) ^ J) ^ 2)
    (hJ : b.G * small q b.E ≤ Ct * (enQ X R q + n' / (1 / 2) ^ J * dev X R q b + n / n' * (1 / 2) ^ J +
      δ * ((1 / 2) ^ J) ^ 2)) :
    b.G * small q b.E ≤ 3 * Ct * (enQ X R q + ((1 / 2) ^ J) ^ 2) := by
  refine hJ.trans ?_
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  set h : ℝ := (1 / 2) ^ J with hh
  have hCt := P.Ct_ge
  have he := enQ_nonneg X R q hρ
  have hε := P.ε₁_pos
  have hε1 := P.ε₁_le
  have hη0 := P.η₂_pos.le
  have a1 : (n' : ℝ) / h * dev X R q b ≤ ε₁ * enQ X R q := by
    calc (n' : ℝ) / h * dev X R q b ≤ n' / h * (η₂ * h ^ 2) := by gcongr
      _ = (n' * η₂) * h := by field_simp
      _ ≤ (ε₁ * t) * h := mul_le_mul_of_nonneg_right P.hη₂' h0.le
      _ = ε₁ * (t * h) := by ring
      _ ≤ _ := by gcongr
  have a2 : (n : ℝ) / n' * h ≤ ε₁ * enQ X R q := by
    calc (n : ℝ) / n' * h ≤ (ε₁ * t) * h := by gcongr; exact P.hn'
      _ = ε₁ * (t * h) := by ring
      _ ≤ _ := by gcongr
  have a3 : δ * h ^ 2 ≤ h ^ 2 := by
    have := P.hδ'
    have h2 : 0 ≤ h ^ 2 := by positivity
    nlinarith
  have a4 : ε₁ * enQ X R q ≤ enQ X R q := by nlinarith
  have : enQ X R q + n' / h * dev X R q b + n / n' * h + δ * h ^ 2 ≤ 3 * (enQ X R q + h ^ 2) := by nlinarith [sq_nonneg h]
  calc _ ≤ Ct * (3 * (enQ X R q + h ^ 2)) := by gcongr
    _ = _ := by ring

open Classical in
/-- The part of the window in the square `q` (`β` the function of `q`). -/
def winMass (X : Configuration N) (R : Frame) (𝒳 : Finset (Sq J)) (T₀ t ε₀ m : ℝ) (n : ℕ) (q : Sq J) (β : Bi) : ℝ :=
  if q ∉ 𝒳 ∧ t * (1 / 2) ^ J < enQ X R q ∧ enQ X R q ≤ T₀ * (1 / 2) ^ J ∧ Deep n q β.E ∧ Win ε₀ m β.G then
    β.G * small q β.E else 0

theorem winMass_nonneg (X : Configuration N) (R : Frame) (𝒳 : Finset (Sq J)) (T₀ t ε₀ m : ℝ) (n : ℕ) (q : Sq J)
    (β : Bi) : 0 ≤ winMass X R 𝒳 T₀ t ε₀ m n q β := by
  unfold winMass; split_ifs
  exacts [mul_nonneg (abs_nonneg _) (small_nonneg _ _), le_rfl]

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The data of one square.** -/
theorem cell {Cn Ct ε₀ ε₁ T₀ t η δ η₂ κ m₀ m m₁ K K' : ℝ} {n n' : ℕ}
    (P : Par Cn Ct ε₀ ε₁ T₀ t η δ η₂ κ m₀ m K K' n n') (hF : FanBody Cn) {X : Configuration N} {R : Frame} {q : Sq J}
    {𝒳 : Finset (Sq J)} {β : Bi} (hρ : 0 ≤ rhoN N) (hJ : Cn * (1 / 4) ^ J ≤ m₁)
    (hL : enQ X R q ≤ t * (1 / 2) ^ J → ∃ b : Bi, b.αl = b.αr ∧
      dev X R q b ≤ (1 / 2) ^ J * (η * enQ X R q + δ * ((1 / 2) ^ J) ^ 2))
    (hβ : q ∉ 𝒳 → enQ X R q ≤ T₀ * (1 / 2) ^ J → dev X R q β ≤ η₂ * ((1 / 2) ^ J) ^ 2)
    (hB : Deep n q β.E → enQ X R q ≤ T₀ * (1 / 2) ^ J → dev X R q β ≤ η₂ * ((1 / 2) ^ J) ^ 2 →
      ∃ 𝔟 : Block, 𝔟.βl = β.αl - angleIn (frameQ q) β.E.v ∧ 𝔟.βr = β.αr - angleIn (frameQ q) β.E.v ∧
        m₁ ≤ 𝔟.m ∧ 𝔟.m ≤ κ ∧
        arcLen β.E q * max 0 (𝔟.eLen + K * 𝔟.tol) ≤ (1 + κ) * enI X R q + κ * (1 / 2) ^ J)
    (hT : Deep n q β.E → β.G * small q β.E ≤ Ct * (enQ X R q + n' / (1 / 2) ^ J * dev X R q β +
      n / n' * (1 / 2) ^ J + δ * ((1 / 2) ^ J) ^ 2)) :
    ∃ (bs bt : Bi) (e : ℝ) (p : ℝ → ℝ), TrB X R n n' q bs e ∧
      e ≤ coll X R n q + coll X R n' q + 2 * ε₁ * (enQ X R q + ((1 / 2) ^ J) ^ 2) +
        (if q ∈ 𝒳 then (1 / 2) ^ J else 0) ∧
      bdI q (fun x => misor (bt.ang x - bs.ang x)) ≤ winMass X R 𝒳 T₀ t ε₀ m n q β ∧
      IntervalIntegrable p volume 0 m ∧
      ∫ ω in (0 : ℝ)..m, p ω ≤ m * ((1 + 3 * Cn * ε₀) * enI X R q +
        (2 + 27 * Cn ^ 2 * Ct * K') * ε₀ * (enQ X R q + ((1 / 2) ^ J) ^ 2)) ∧
      ∀ ω, ∃ Φ : Fan q, (∀ i, (Φ.b i).m ≤ m₀ ∧ m₁ ≤ (Φ.b i).m) ∧ Φ.cost K + K' * bdErr Φ m ω bt ≤ p ω := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  set h : ℝ := (1 / 2) ^ J with hh
  have he := enQ_nonneg X R q hρ
  have hi := enI_nonneg X R q hρ
  have hc := coll_nonneg X R n q hρ
  have hc' := coll_nonneg X R n' q hρ
  have hε₁ := P.ε₁_pos
  have hε₀ := P.ε₀_pos
  have hCn := P.Cn_ge
  have hCt := P.Ct_ge
  have hm := P.m_pos
  have hK' := P.K'_nonneg
  have hη0 := P.η₂_pos.le
  have hh2 : 0 ≤ h ^ 2 := by positivity
  have hw := winMass_nonneg X R 𝒳 T₀ t ε₀ m n q β
  have hx : (0 : ℝ) ≤ if q ∈ 𝒳 then h else 0 := by split_ifs; exacts [h0.le, le_rfl]
  -- squares without a wall
  have hconst : ∀ (E : Frame) (α : ℝ), IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 m ∧
      ∫ _ in (0 : ℝ)..m, (0 : ℝ) ≤ m * ((1 + 3 * Cn * ε₀) * enI X R q +
        (2 + 27 * Cn ^ 2 * Ct * K') * ε₀ * (enQ X R q + h ^ 2)) ∧
      ∀ ω : ℝ, ∃ Φ : Fan q, (∀ i, (Φ.b i).m ≤ m₀ ∧ m₁ ≤ (Φ.b i).m) ∧ Φ.cost K + K' * bdErr Φ m ω (cBi E α) ≤ 0 := by
    intro E α
    refine ⟨by simp, ?_, fun ω => ⟨constFan q E (rnd m ω α), fun i => i.elim0, ?_⟩⟩
    · rw [intervalIntegral.integral_zero]; positivity
    · rw [constFan_cost, constFan_err _ _ _ _ _ _ (fun x => by rw [cBi_ang])]; simp
  by_cases hheavy : enQ X R q ≤ T₀ * h
  swap
  · -- heavy
    push Not at hheavy
    obtain ⟨p1, p2, p3⟩ := hconst β.E 0
    refine ⟨cBi β.E 0, cBi β.E 0, h, _, Or.inl le_rfl, ?_, by rw [bdI_misor_self]; exact hw, p1, p2, p3⟩
    have : h ≤ ε₁ * enQ X R q := by
      have h1 : ε₁ * (T₀ * h) ≤ ε₁ * enQ X R q := by gcongr
      have h2 : 1 * h ≤ ε₁ * T₀ * h := by gcongr; exact P.hT₀
      linarith
    nlinarith [mul_nonneg hε₁.le hh2, mul_nonneg hε₁.le he]
  by_cases hlight : enQ X R q ≤ t * h
  · -- light
    obtain ⟨b, hb, hd⟩ := hL hlight
    have hbe : b = cBi b.E b.αr := by
      cases b; simp only [cBi] at hb ⊢; rw [hb]
    obtain ⟨p1, p2, p3⟩ := hconst b.E b.αr
    refine ⟨b, b, coll X R n q + n / h * dev X R q b, _, Or.inr (Or.inl ⟨hb, b, fun z _ => ?_, le_rfl⟩), ?_,
      by rw [bdI_misor_self]; exact hw, p1, p2, fun ω => ?_⟩
    · rw [Bi.ang]; split_ifs; exacts [hb, rfl]
    · have h1 : (n : ℝ) / h * dev X R q b ≤ ε₁ * (enQ X R q + h ^ 2) := by
        calc (n : ℝ) / h * dev X R q b ≤ n / h * (h * (η * enQ X R q + δ * h ^ 2)) := by gcongr
          _ = (n * η) * enQ X R q + (n * δ) * h ^ 2 := by field_simp
          _ ≤ ε₁ * enQ X R q + ε₁ * h ^ 2 := by gcongr; exacts [P.hη, P.hδ]
          _ = _ := by ring
      nlinarith [mul_nonneg hε₁.le (add_nonneg he hh2)]
    · have := p3 ω
      rwa [← hbe] at this
  push Not at hlight
  by_cases hX : q ∈ 𝒳
  · obtain ⟨p1, p2, p3⟩ := hconst β.E 0
    refine ⟨cBi β.E 0, cBi β.E 0, h, _, Or.inl le_rfl, ?_, by rw [bdI_misor_self]; exact hw, p1, p2, p3⟩
    rw [if_pos hX]
    nlinarith [mul_nonneg hε₁.le (add_nonneg he hh2)]
  have hd := hβ hX hheavy
  -- `h ≤ en/t`
  have small1 : ∀ x : ℝ, x ≤ ε₁ * t → x * h ≤ ε₁ * enQ X R q := by
    intro x hx
    calc x * h ≤ ε₁ * t * h := by gcongr
      _ = ε₁ * (t * h) := by ring
      _ ≤ _ := by gcongr
  have hdn : ∀ k : ℕ, (k : ℝ) * η₂ ≤ ε₁ * t → (k : ℝ) / h * dev X R q β ≤ ε₁ * enQ X R q := by
    intro k hk
    calc (k : ℝ) / h * dev X R q β ≤ k / h * (η₂ * h ^ 2) := by gcongr
      _ = (k * η₂) * h := by field_simp
      _ ≤ _ := small1 _ hk
  by_cases hdeep : Deep n q β.E
  swap
  · -- shallow
    obtain ⟨α, hα⟩ := shallow_const hdeep
    obtain ⟨p1, p2, p3⟩ := hconst β.E α
    refine ⟨cBi β.E α, cBi β.E α, coll X R n q + n / h * dev X R q β, _, Or.inr (Or.inl ⟨rfl, β, hα, le_rfl⟩), ?_,
      by rw [bdI_misor_self]; exact hw, p1, p2, p3⟩
    have := hdn n P.hη₂
    nlinarith [mul_nonneg hε₁.le he, mul_nonneg hε₁.le hh2]
  have htr : TrB X R n n' q β (coll X R n' q + n' / h * dev X R q β + n / n' * h) := Or.inr (Or.inr ⟨hdeep, le_rfl⟩)
  have hebd : coll X R n' q + n' / h * dev X R q β + n / n' * h ≤
      coll X R n q + coll X R n' q + 2 * ε₁ * (enQ X R q + h ^ 2) + (if q ∈ 𝒳 then h else 0) := by
    have h1 := hdn n' P.hη₂'
    have h2 := small1 _ P.hn'
    nlinarith [mul_nonneg hε₁.le hh2]
  by_cases hwin : Win ε₀ m β.G
  · -- in the window
    obtain ⟨α, hα⟩ := exists_big q β
    obtain ⟨p1, p2, p3⟩ := hconst β.E α
    refine ⟨β, cBi β.E α, _, _, htr, hebd, ?_, p1, p2, p3⟩
    rw [winMass, if_pos ⟨hX, hlight, hheavy, hdeep, hwin⟩]
    exact hα
  · -- a fan
    obtain ⟨𝔟, b1, b2, b3, b4, b5⟩ := hB hdeep hheavy hd
    have hG : m * lg m / ε₀ ≤ |β.αr - β.αl| ∨ |β.αr - β.αl| ≤ ε₀ ^ 2 * m / lg m := by
      by_contra hcon
      push Not at hcon
      exact hwin ⟨hcon.2, hcon.1⟩
    obtain ⟨p, p1, p2, p3⟩ := cell_fan (K := K) hF hCn hε₀ P.ε₀_le P.hn hm P.m_le P.Cnε P.hnm (b4.trans P.hκm)
      (hJ.trans b3) hdeep b1 b2 hK' hG
    refine ⟨β, β, _, p, htr, hebd, by rw [bdI_misor_self]; exact hw, p1, p2.trans ?_, fun ω => ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ hm.le
      have hj := jump_le P hρ hlight hd (hT hdeep)
      rw [← hh, Bi.G] at hj
      have h1 : arcLen β.E q * max 0 (𝔟.eLen + K * 𝔟.tol) ≤ (1 + ε₀) * enI X R q + ε₀ * enQ X R q := by
        refine b5.trans (add_le_add (by gcongr; exact P.hκ₀) ?_)
        calc κ * h ≤ ε₀ * t * h := by gcongr; exact P.hκ
          _ = ε₀ * (t * h) := by ring
          _ ≤ _ := by gcongr
      have hCε := P.Cnε
      have h2 : (1 + Cn * ε₀) * (arcLen β.E q * max 0 (𝔟.eLen + K * 𝔟.tol)) ≤
          (1 + 3 * Cn * ε₀) * enI X R q + 2 * ε₀ * enQ X R q := by
        have h3 : ε₀ ≤ Cn * ε₀ := by nlinarith
        calc _ ≤ (1 + Cn * ε₀) * ((1 + ε₀) * enI X R q + ε₀ * enQ X R q) := by gcongr
          _ = ((1 + Cn * ε₀) * (1 + ε₀)) * enI X R q + (1 + Cn * ε₀) * (ε₀ * enQ X R q) := by ring
          _ ≤ (1 + 3 * Cn * ε₀) * enI X R q + 2 * (ε₀ * enQ X R q) := by
              gcongr
              · have := P.ε₀_le
                nlinarith
              · linarith
          _ = _ := by ring
      have h4 : K' * (9 * Cn ^ 2 * ε₀ * (|β.αr - β.αl| * small q β.E)) ≤
          K' * (9 * Cn ^ 2 * ε₀ * (3 * Ct * (enQ X R q + h ^ 2))) := by gcongr
      have h5 : 0 ≤ ε₀ * h ^ 2 := by positivity
      nlinarith
    · obtain ⟨Φ, h1, h2⟩ := p3 ω
      exact ⟨Φ, fun i => by rw [h1]; exact ⟨b4.trans P.hκm₀, b3⟩, h2⟩

end Paper3.SqrtLimit.S
