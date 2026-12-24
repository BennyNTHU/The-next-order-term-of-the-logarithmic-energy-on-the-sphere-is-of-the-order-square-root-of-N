import SqrtLower.X.Bump

/-!
# Node X, part 2: one overwriting step and the fold, at a fixed point

A step replaces `F` by `F + ζ (c − F)`. At a fixed point `x`
and a fixed scale `s` we measure `F` by `Q = |F(x) − c'|/s + |DF(x)| + s|D²F(x)|`. An acting step
(`|Dⁿζ| ≤ B s⁻ⁿ`) gives `Q' ≤ 4B (Q + |c − c'|/s)`; a step with `ζ = 0` near `x` does not change `Q`.
-/

noncomputable section

open Metric Set Function Filter Topology

namespace SphericalLogEnergy.Strain.SqrtLower.NodeXAux

/-- One overwriting step `F ↦ F + ζ (c − F)`. -/
def stepF (ζ : E3 → ℝ) (c : ℝ) (F : E3 → ℝ) : E3 → ℝ := fun y => F y + ζ y * (c - F y)

/-- The size of the 2-jet of `F` at `x` relative to the value `c'`, at scale `s`. -/
def Qj (s c' : ℝ) (F : E3 → ℝ) (x : E3) : ℝ :=
  |F x - c'| / s + ‖iteratedFDeriv ℝ 1 F x‖ + s * ‖iteratedFDeriv ℝ 2 F x‖

lemma Qj_nonneg {s : ℝ} (hs : 0 < s) (c' : ℝ) (F : E3 → ℝ) (x : E3) : 0 ≤ Qj s c' F x := by
  unfold Qj; positivity

lemma stepF_contDiff {ζ F : E3 → ℝ} (c : ℝ) (hζ : ContDiff ℝ 2 ζ) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (stepF ζ c F) :=
  hF.add (hζ.mul (contDiff_const.sub hF))

lemma Qj_congr {s c' : ℝ} {F G : E3 → ℝ} {x : E3} (h : F =ᶠ[𝓝 x] G) : Qj s c' F x = Qj s c' G x := by
  unfold Qj
  rw [h.self_of_nhds, (h.iteratedFDeriv ℝ 1).self_of_nhds, (h.iteratedFDeriv ℝ 2).self_of_nhds]

lemma Qj_const (s c' : ℝ) (x : E3) : Qj s c' (fun _ => c') x = 0 := by
  unfold Qj
  rw [iteratedFDeriv_const_of_ne (by norm_num), iteratedFDeriv_const_of_ne (by norm_num)]
  simp

lemma norm_iteratedFDeriv_const_sub {F : E3 → ℝ} (hF : ContDiff ℝ 2 F) (c : ℝ) (x : E3) {m : ℕ}
    (hm : 1 ≤ m) (hm2 : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (fun y => c - F y) x‖ = ‖iteratedFDeriv ℝ m F x‖ := by
  have hFm : ContDiffAt ℝ m F x := (hF.of_le (by exact_mod_cast hm2)).contDiffAt
  rw [fun_iteratedFDeriv_sub_apply contDiffAt_const hFm, iteratedFDeriv_const_of_ne (by omega),
    Pi.zero_apply, zero_sub, norm_neg]

/-- **One acting step.** -/
lemma Qj_step_le {s B c c' : ℝ} (hs : 0 < s) (hB : 1 ≤ B) {F ζ : E3 → ℝ} (hF : ContDiff ℝ 2 F)
    (hζ : ContDiff ℝ 2 ζ) {x : E3} (h0 : 0 ≤ ζ x) (h1 : ζ x ≤ 1)
    (hD1 : ‖iteratedFDeriv ℝ 1 ζ x‖ ≤ B * s⁻¹) (hD2 : ‖iteratedFDeriv ℝ 2 ζ x‖ ≤ B * s⁻¹ ^ 2) :
    Qj s c' (stepF ζ c F) x ≤ 4 * B * (Qj s c' F x + |c - c'| / s) := by
  set u : E3 → ℝ := fun y => c - F y with hu
  have huc : ContDiff ℝ 2 u := contDiff_const.sub hF
  set a := |F x - c'|
  set b := ‖iteratedFDeriv ℝ 1 F x‖
  set d := ‖iteratedFDeriv ℝ 2 F x‖
  set e := |c - c'|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have he : 0 ≤ e := abs_nonneg _
  have hz0 : ‖iteratedFDeriv ℝ 0 ζ x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hu0 : ‖iteratedFDeriv ℝ 0 u x‖ ≤ a + e := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hu]
    calc |c - F x| = |(c - c') - (F x - c')| := by ring_nf
      _ ≤ e + a := abs_sub _ _
      _ = a + e := add_comm _ _
  have hu1 : ‖iteratedFDeriv ℝ 1 u x‖ = b := norm_iteratedFDeriv_const_sub hF c x le_rfl (by norm_num)
  have hu2 : ‖iteratedFDeriv ℝ 2 u x‖ = d :=
    norm_iteratedFDeriv_const_sub hF c x (by norm_num) le_rfl
  have hst : stepF ζ c F = F + fun y => ζ y * u y := by funext y; simp [stepF, hu]
  have hprod : ContDiff ℝ 2 (fun y => ζ y * u y) := hζ.mul huc
  -- value
  have hV : |stepF ζ c F x - c'| ≤ a + e := by
    have : stepF ζ c F x - c' = (1 - ζ x) * (F x - c') + ζ x * (c - c') := by
      simp only [stepF]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ζ x), abs_of_nonneg h0]
    nlinarith
  -- first derivative
  have hD1' : ‖iteratedFDeriv ℝ 1 (stepF ζ c F) x‖ ≤ 2 * b + B * s⁻¹ * (a + e) := by
    rw [hst, iteratedFDeriv_add_apply (hF.of_le (by norm_num)).contDiffAt
      (hprod.of_le (by norm_num)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have hL := norm_iteratedFDeriv_mul_le hζ huc x (n := 1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, zero_add, Nat.sub_zero] at hL
    rw [hu1] at hL
    have e1 : ‖iteratedFDeriv ℝ 0 ζ x‖ * b ≤ b := by nlinarith [norm_nonneg (iteratedFDeriv ℝ 0 ζ x)]
    have e2 : ‖iteratedFDeriv ℝ 1 ζ x‖ * ‖iteratedFDeriv ℝ 0 u x‖ ≤ B * s⁻¹ * (a + e) :=
      mul_le_mul hD1 hu0 (norm_nonneg _) (by positivity)
    linarith
  -- second derivative
  have hD2' : ‖iteratedFDeriv ℝ 2 (stepF ζ c F) x‖ ≤
      2 * d + 2 * (B * s⁻¹) * b + B * s⁻¹ ^ 2 * (a + e) := by
    rw [hst, iteratedFDeriv_add_apply hF.contDiffAt hprod.contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have hL0 := norm_iteratedFDeriv_mul_le hζ huc x (n := 2) le_rfl
    have hL : ‖iteratedFDeriv ℝ 2 (fun y => ζ y * u y) x‖ ≤
        1 * ‖iteratedFDeriv ℝ 0 ζ x‖ * ‖iteratedFDeriv ℝ 2 u x‖ +
        2 * ‖iteratedFDeriv ℝ 1 ζ x‖ * ‖iteratedFDeriv ℝ 1 u x‖ +
        1 * ‖iteratedFDeriv ℝ 2 ζ x‖ * ‖iteratedFDeriv ℝ 0 u x‖ := by
      refine hL0.trans (le_of_eq ?_)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_self, Nat.sub_zero, Nat.cast_one, show Nat.choose 2 1 = 2 from rfl]
      push_cast; ring
    rw [hu1, hu2] at hL
    have e1 : ‖iteratedFDeriv ℝ 0 ζ x‖ * d ≤ d := by nlinarith [norm_nonneg (iteratedFDeriv ℝ 0 ζ x)]
    have e2 : ‖iteratedFDeriv ℝ 1 ζ x‖ * b ≤ B * s⁻¹ * b := mul_le_mul_of_nonneg_right hD1 hb
    have e3 : ‖iteratedFDeriv ℝ 2 ζ x‖ * ‖iteratedFDeriv ℝ 0 u x‖ ≤ B * s⁻¹ ^ 2 * (a + e) :=
      mul_le_mul hD2 hu0 (norm_nonneg _) (by positivity)
    linarith
  -- combine
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hsD2 : s * ‖iteratedFDeriv ℝ 2 (stepF ζ c F) x‖ ≤ 2 * (s * d) + 2 * B * b + B * (s⁻¹ * (a + e)) := by
    have := mul_le_mul_of_nonneg_left hD2' hs.le
    have e : s * (2 * d + 2 * (B * s⁻¹) * b + B * s⁻¹ ^ 2 * (a + e)) =
        2 * (s * d) + 2 * B * b * (s * s⁻¹) + B * (s⁻¹ * (a + e)) * (s * s⁻¹) := by ring
    rw [e, hsi] at this; linarith
  have hV' : |stepF ζ c F x - c'| / s ≤ s⁻¹ * (a + e) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hQ : Qj s c' F x + |c - c'| / s = s⁻¹ * (a + e) + b + s * d := by
    unfold Qj; rw [div_eq_inv_mul, div_eq_inv_mul]; ring
  rw [hQ]
  unfold Qj
  have hX : 0 ≤ s⁻¹ * (a + e) := by positivity
  have hY : 0 ≤ s * d := by positivity
  nlinarith

/-- A step with `ζ = 0` near `x` does not change the germ at `x`. -/
lemma stepF_eventuallyEq {ζ F : E3 → ℝ} (c : ℝ) {x : E3} (h : ζ =ᶠ[𝓝 x] 0) :
    stepF ζ c F =ᶠ[𝓝 x] F := by
  filter_upwards [h] with y hy
  simp [stepF, hy]

/-- A step with `ζ = 1` near `x` makes `F` the constant `c` near `x`. -/
lemma stepF_eventuallyEq_const {ζ F : E3 → ℝ} (c : ℝ) {x : E3} (h : ∀ᶠ y in 𝓝 x, ζ y = 1) :
    stepF ζ c F =ᶠ[𝓝 x] fun _ => c := by
  filter_upwards [h] with y hy
  simp [stepF, hy]

/-! ## The fold -/

variable {α : Type*} (zet : α → E3 → ℝ) (val : α → ℝ)

/-- Run the overwriting steps of the list `l` in order, starting from `F`. -/
def foldSteps (F : E3 → ℝ) (l : List α) : E3 → ℝ :=
  l.foldl (fun G a => stepF (zet a) (val a) G) F

@[simp] lemma foldSteps_nil (F : E3 → ℝ) : foldSteps zet val F [] = F := rfl

@[simp] lemma foldSteps_cons (F : E3 → ℝ) (a : α) (l : List α) :
    foldSteps zet val F (a :: l) = foldSteps zet val (stepF (zet a) (val a) F) l := rfl

lemma foldSteps_append (F : E3 → ℝ) (l₁ l₂ : List α) :
    foldSteps zet val F (l₁ ++ l₂) = foldSteps zet val (foldSteps zet val F l₁) l₂ := by
  simp [foldSteps, List.foldl_append]

lemma foldSteps_contDiff (hz : ∀ a, ContDiff ℝ 2 (zet a)) :
    ∀ (l : List α) (F : E3 → ℝ), ContDiff ℝ 2 F → ContDiff ℝ 2 (foldSteps zet val F l)
  | [], _, hF => hF
  | a :: l, F, hF => by
    rw [foldSteps_cons]
    exact foldSteps_contDiff hz l _ (stepF_contDiff _ (hz a) hF)

/-- Steps with `ζ(y) = 0` do not change the value at `y`. -/
lemma foldSteps_apply_of_zero {y : E3} :
    ∀ (l : List α) (F : E3 → ℝ), (∀ a ∈ l, zet a y = 0) → foldSteps zet val F l y = F y
  | [], _, _ => rfl
  | a :: l, F, h => by
    rw [foldSteps_cons, foldSteps_apply_of_zero l _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [stepF, h a List.mem_cons_self]

/-- `v` lies between two elements of `V`. -/
def Betw (V : Set ℝ) (v : ℝ) : Prop := ∃ u₁ ∈ V, ∃ u₂ ∈ V, u₁ ≤ v ∧ v ≤ u₂

lemma betw_step {V : Set ℝ} {v c t : ℝ} (hv : Betw V v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : t ≠ 0 → c ∈ V) : Betw V (v + t * (c - v)) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, h1, h2⟩ := hv
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using ⟨u₁, hu₁, u₂, hu₂, h1, h2⟩
  have hcV := hc ht
  have hlo : min u₁ c ≤ v + t * (c - v) := by
    rcases le_total u₁ c with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hhi : v + t * (c - v) ≤ max u₂ c := by
    rcases le_total u₂ c with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  refine ⟨min u₁ c, ?_, max u₂ c, ?_, hlo, hhi⟩
  · rcases min_choice u₁ c with h | h <;> rw [h]; exacts [hu₁, hcV]
  · rcases max_choice u₂ c with h | h <;> rw [h]; exacts [hu₂, hcV]

/-- **The value is a convex combination**: it stays between two elements of `V`. -/
lemma foldSteps_betw {V : Set ℝ} {x : E3} :
    ∀ (l : List α) (F : E3 → ℝ), Betw V (F x) → (∀ a ∈ l, 0 ≤ zet a x ∧ zet a x ≤ 1) →
      (∀ a ∈ l, zet a x ≠ 0 → val a ∈ V) → Betw V (foldSteps zet val F l x)
  | [], _, h, _, _ => h
  | a :: l, F, h, h01, hV => by
    rw [foldSteps_cons]
    refine foldSteps_betw l _ ?_ (fun b hb => h01 b (List.mem_cons_of_mem _ hb))
      (fun b hb => hV b (List.mem_cons_of_mem _ hb))
    exact betw_step h (h01 a List.mem_cons_self).1 (h01 a List.mem_cons_self).2
      (hV a List.mem_cons_self)

/-- **The fold bound.** With `A = 4B`, `Q(fold) ≤ A^{#acting} (Q(F) + M · #(acting with c ≠ c'))`. -/
lemma foldSteps_Qj_le {s B M c' : ℝ} (hs : 0 < s) (hB : 1 ≤ B) (hM : 0 ≤ M) {x : E3}
    (act : α → Bool) (hz : ∀ a, ContDiff ℝ 2 (zet a)) :
    ∀ (l : List α) (F : E3 → ℝ), ContDiff ℝ 2 F →
      (∀ a ∈ l, 0 ≤ zet a x ∧ zet a x ≤ 1) →
      (∀ a ∈ l, act a = false → zet a =ᶠ[𝓝 x] 0) →
      (∀ a ∈ l, act a = true → ‖iteratedFDeriv ℝ 1 (zet a) x‖ ≤ B * s⁻¹ ∧
        ‖iteratedFDeriv ℝ 2 (zet a) x‖ ≤ B * s⁻¹ ^ 2 ∧ |val a - c'| ≤ M * s) →
      Qj s c' (foldSteps zet val F l) x ≤
        (4 * B) ^ (l.countP act) *
          (Qj s c' F x + M * (l.countP fun a => act a && decide (val a ≠ c')))
  | [], F, _, _, _, _ => by simp
  | a :: l, F, hF, h01, hna, hact => by
    rw [foldSteps_cons]
    have hA : 1 ≤ 4 * B := by linarith
    have ih := foldSteps_Qj_le hs hB hM act hz l _ (stepF_contDiff (val a) (hz a) hF)
      (fun b hb => h01 b (List.mem_cons_of_mem _ hb)) (fun b hb => hna b (List.mem_cons_of_mem _ hb))
      (fun b hb => hact b (List.mem_cons_of_mem _ hb))
    refine ih.trans ?_
    set n := l.countP act
    set m := l.countP fun a => act a && decide (val a ≠ c')
    have hQ0 := Qj_nonneg hs c' F x
    have hpow : 1 ≤ (4 * B) ^ n := one_le_pow₀ hA
    cases ha : act a
    · -- not acting
      rw [Qj_congr (stepF_eventuallyEq _ (hna a List.mem_cons_self ha)),
        List.countP_cons_of_neg (by simp [ha]), List.countP_cons_of_neg (by simp [ha])]
    · -- acting
      obtain ⟨h1, h2, h3⟩ := hact a List.mem_cons_self ha
      have hstep := Qj_step_le (c := val a) (c' := c') hs hB hF (hz a)
        (h01 a List.mem_cons_self).1 (h01 a List.mem_cons_self).2 h1 h2
      rw [List.countP_cons_of_pos (by simp [ha])]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      by_cases hv : val a = c'
      · rw [List.countP_cons_of_neg (by simp [hv])]
        have he0 : |val a - c'| / s = 0 := by rw [hv]; simp
        rw [he0, add_zero] at hstep
        calc (4 * B) ^ n * (Qj s c' (stepF (zet a) (val a) F) x + M * m)
            ≤ (4 * B) ^ n * (4 * B * Qj s c' F x + M * m) := by gcongr
          _ ≤ (4 * B) ^ (n + 1) * (Qj s c' F x + M * m) := by
            rw [pow_succ]
            have h4 : 0 ≤ M * m := by positivity
            have h5 : 0 ≤ (4 * B) ^ n := by positivity
            nlinarith [mul_nonneg (mul_nonneg h5 (by linarith : (0:ℝ) ≤ 4 * B - 1)) h4]
      · rw [List.countP_cons_of_pos (by simp [ha, hv])]
        have he : |val a - c'| / s ≤ M := by rw [div_le_iff₀ hs]; exact h3
        push_cast
        calc (4 * B) ^ n * (Qj s c' (stepF (zet a) (val a) F) x + M * m)
            ≤ (4 * B) ^ n * (4 * B * (Qj s c' F x + M) + M * m) := by
              gcongr; exact hstep.trans (by gcongr)
          _ ≤ (4 * B) ^ (n + 1) * (Qj s c' F x + M * (m + 1)) := by
            rw [pow_succ]
            have h4 : 0 ≤ M * m := by positivity
            have h5 : 0 ≤ (4 * B) ^ n := by positivity
            nlinarith [mul_nonneg (mul_nonneg h5 (by linarith : (0:ℝ) ≤ 4 * B - 1)) h4]

end SphericalLogEnergy.Strain.SqrtLower.NodeXAux
