import SqrtLimit.StatementsPlane
import SqrtLimit.I.Levels
import SqrtLimit.I.Collapse

/-!
# Node I, part 6: the interpolation theorem

`pointwise` is the analysis at a point; `integral_bound` integrates `|D²F|²` over the disks
`B(z, 8 s_k)`, `z ∈ P_k`; `interp_main` chooses the levels (`s_{k₀} ∈ [η/16, η/8)`, `s_K ∈ [r, 2r)`) and the values
`f = ψ ∘ φ` with the collapse `ψ` of radius `12 r`.
-/

noncomputable section

open Metric Set Function Filter Topology MeasureTheory

namespace Paper3.SqrtLimit.I

/-- The constant of the fold bounds. -/
def cst (B : ℝ) : ℝ := (4 * B) ^ m₀ * (2 + 20 * m₀)

lemma two_le_cst {B : ℝ} (hB : 1 ≤ B) : 2 ≤ cst B := by
  have h1 : 1 ≤ (4 * B) ^ m₀ := one_le_pow₀ (by linarith)
  have h2 : (0 : ℝ) ≤ 20 * m₀ := by positivity
  unfold cst
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (4 * B) ^ m₀ - 1) (by linarith : (0 : ℝ) ≤ 2 + 20 * m₀)]

/-- The centres that carry the second derivative at level `k`. -/
def piece (Y : Finset ℂ) (k₀ k : ℕ) : Finset ℂ := if k = k₀ then net Y k₀ else net Y k \ net Y (k - 5)

lemma sum_piece_le (Y : Finset ℂ) (k₀ K : ℕ) : ∑ k ∈ Finset.Icc k₀ K, (piece Y k₀ k).card ≤ 6 * Y.card := by
  have h : ∀ k, (piece Y k₀ k).card ≤ (net Y k \ net Y (k - 5)).card + if k = k₀ then Y.card else 0 := by
    intro k
    unfold piece
    split_ifs with hk
    · exact (Finset.card_le_card (net_subset Y k₀)).trans (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have := sum_card_sdiff_le Y k₀ K
  split_ifs <;> omega

lemma Qj_fderiv_le {s c' C : ℝ} (hs : 0 < s) {F : ℂ → ℝ} {x : ℂ} (h : Qj s c' F x ≤ C) : ‖fderiv ℝ F x‖ ≤ C := by
  unfold Qj at h
  rw [norm_iteratedFDeriv_one] at h
  have h1 : 0 ≤ |F x - c'| / s := by positivity
  have h2 : 0 ≤ s * ‖iteratedFDeriv ℝ 2 F x‖ := by positivity
  linarith

lemma Qj_hess_le {s c' C : ℝ} (hs : 0 < s) {F : ℂ → ℝ} {x : ℂ} (h : Qj s c' F x ≤ C) :
    ‖iteratedFDeriv ℝ 2 F x‖ ≤ C / s := by
  unfold Qj at h
  have h1 : 0 ≤ |F x - c'| / s := by positivity
  have h2 : 0 ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by positivity
  rw [le_div_iff₀ hs, mul_comm]; linarith

variable {φ f : ℂ → ℝ} {Y : Finset ℂ} {k₀ K : ℕ}

/-- **The analysis at a point.** -/
lemma pointwise {B : ℝ} (hB : BumpBound B) (hφ : ContDiff ℝ 2 φ) (h1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1)
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ 1) (hφL : ∀ a b, |φ a - φ b| ≤ ‖a - b‖)
    (hfL : ∀ a b, |f a - f b| ≤ ‖a - b‖) (hfφ : ∀ z, |f z - φ z| ≤ 16 * sc k₀) (hk₀ : 1 ≤ k₀) (x : ℂ) :
    ‖fderiv ℝ (interpF φ f Y k₀ K) x‖ ≤ cst B ∧
    (‖iteratedFDeriv ℝ 2 (interpF φ f Y k₀ K) x‖ ≤ 2 ∨
      ∃ k ∈ Finset.Icc k₀ K, ∃ z ∈ piece Y k₀ k, ‖x - z‖ ≤ 8 * sc k ∧
        ‖iteratedFDeriv ℝ 2 (interpF φ f Y k₀ K) x‖ ≤ cst B / sc k) := by
  have hC2 := two_le_cst hB.1
  by_cases hex : ∃ j, k₀ ≤ j ∧ j ≤ K ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j
  swap
  · have hQ := free_bound (f := f) (Y := Y) (k₀ := k₀) (K := K) hφ (h1 x) (h2 x) fun b hb hlt => by
      obtain ⟨hb1, hb2, hb3⟩ := mem_stepList.mp hb
      exact hex ⟨b.1, hb1, hb2, b.2, hb3, hlt.le⟩
    refine ⟨(Qj_fderiv_le one_pos hQ).trans hC2, Or.inl ?_⟩
    simpa using Qj_hess_le one_pos hQ
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_level hex
  have hs := sc_pos k
  have hlev : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → b.1 ≤ k := by
    intro b hb h
    obtain ⟨-, hb2, hb3⟩ := mem_stepList.mp hb
    by_contra hc
    have := hk4 b.1 (not_le.mp hc) hb2 b.2 hb3
    linarith
  rcases hk1.eq_or_lt with rfl | hlt
  · -- the coarsest level
    have hQ : Qj (sc k₀) (φ x) (interpF φ f Y k₀ K) x ≤ cst B :=
      base_bound hB (by norm_num : (0 : ℝ) ≤ 20) hφ (h1 x) (h2 x) hlev fun b hb hbx => by
        have e : b.1 = k₀ := le_antisymm (hlev b hb hbx) (mem_stepList.mp hb).1
        rw [e] at hbx
        have a1 := hfφ b.2
        have a2 := hφL b.2 x
        rw [norm_sub_rev] at a2
        have := abs_sub_le (f b.2) (φ b.2) (φ x)
        linarith
    refine ⟨Qj_fderiv_le hs hQ, Or.inr ⟨k₀, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩, ?_⟩⟩
    obtain ⟨z, hz, hzx⟩ := hk3
    exact ⟨z, by simpa [piece] using hz, by linarith, Qj_hess_le hs hQ⟩
  · -- a finer level
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', hz', hz'd⟩ := exists_prev (by omega) hk3
    have hsj : sc j = 2 * sc (j + 1) := by rw [sc_succ]; ring
    have hp : (j, z') ∈ stepList Y k₀ K := mem_stepList.mpr ⟨by omega, by omega, hz'⟩
    have hdist : ∀ b : ℕ × ℂ, ‖x - b.2‖ < 4 * sc b.1 → j ≤ b.1 → ‖b.2 - z'‖ < 14 * sc (j + 1) := by
      intro b hbx hjb
      have := sc_anti hjb
      calc ‖b.2 - z'‖ = ‖(x - z') - (x - b.2)‖ := by congr 1; abel
        _ ≤ ‖x - z'‖ + ‖x - b.2‖ := norm_sub_le _ _
        _ < 14 * sc (j + 1) := by linarith
    obtain ⟨hQ, hne⟩ := tail_bound (f := f) hB (by norm_num : (0 : ℝ) ≤ 20) hφ (Nat.le_succ j) le_rfl hp hz'd hlev
      fun b _ hbx hjb => (hfL _ _).trans (by have := hdist b hbx hjb; linarith)
    refine ⟨Qj_fderiv_le hs hQ, ?_⟩
    by_cases h0 : iteratedFDeriv ℝ 2 (interpF φ f Y k₀ K) x = 0
    · left; rw [h0]; simp
    right
    have hQ0 : Qj (sc (j + 1)) (f z') (interpF φ f Y k₀ K) x ≠ 0 := by
      intro hz
      have := Qj_hess_le hs hz.le
      rw [zero_div] at this
      exact h0 (norm_le_zero_iff.mp this)
    obtain ⟨b, hb, hbx, hjb, hbf⟩ := hne hQ0
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hk2⟩, ?_⟩
    have hpc : piece Y k₀ (j + 1) = net Y (j + 1) \ net Y (j + 1 - 5) := by
      rw [piece, if_neg (by omega)]
    rw [hpc]
    have hbz : b.2 ≠ z' := fun h => hbf (by rw [h])
    have hb2k : b.2 ∈ net Y (j + 1) := net_mono Y (hlev b hb hbx) (mem_stepList.mp hb).2.2
    have hxb : ‖x - b.2‖ ≤ 8 * sc (j + 1) := by have := sc_anti hjb; linarith
    have hxz : ‖x - z'‖ ≤ 8 * sc (j + 1) := by linarith
    have hD := Qj_hess_le hs hQ
    by_cases hb5 : b.2 ∈ net Y (j + 1 - 5)
    · by_cases hz5 : z' ∈ net Y (j + 1 - 5)
      · exfalso
        rcases Nat.lt_or_ge (j + 1) 5 with hk5 | hk5
        · rw [show j + 1 - 5 = 0 by omega, net_zero] at hb5; simp at hb5
        · have hsep := net_sep Y (j + 1 - 5) b.2 hb5 z' hz5 hbz
          have e : sc (j + 1) = sc (j + 1 - 5) / 2 ^ 5 := by rw [← sc_add]; congr 1; omega
          have hd := hdist b hbx hjb
          rw [e] at hd
          have := sc_pos (j + 1 - 5)
          linarith
      · exact ⟨z', Finset.mem_sdiff.mpr ⟨net_mono Y (Nat.le_succ j) hz', hz5⟩, hxz, hD⟩
    · exact ⟨b.2, Finset.mem_sdiff.mpr ⟨hb2k, hb5⟩, hxb, hD⟩

/-- **The integral of `|D²F|²`.** -/
lemma integral_bound {F : ℂ → ℝ} {C : ℝ} (hC : 2 ≤ C) (hsupp : tsupport F ⊆ ball 0 3)
    (hF : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ 2 ∨ ∃ k ∈ Finset.Icc k₀ K, ∃ z ∈ piece Y k₀ k, ‖x - z‖ ≤ 8 * sc k ∧
      ‖iteratedFDeriv ℝ 2 F x‖ ≤ C / sc k) :
    ∫ x, ‖iteratedFDeriv ℝ 2 F x‖ ^ 2 ≤ 1536 * C ^ 2 * (Y.card + 1) := by
  classical
  set T := (Finset.Icc k₀ K).sigma fun k => piece Y k₀ k with hT
  set g : (Σ _ : ℕ, ℂ) → ℂ → ℝ := fun p => (closedBall p.2 (8 * sc p.1)).indicator fun _ => (C / sc p.1) ^ 2
  set g₀ : ℂ → ℝ := (ball (0 : ℂ) 3).indicator fun _ => 4
  have hg0 : ∀ p x, 0 ≤ g p x := fun p x => indicator_nonneg (fun _ _ => by positivity) x
  have hgi : ∀ p, Integrable (g p) := fun p =>
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne) (by simp))
  have hg₀i : Integrable g₀ := (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (measure_ball_lt_top.ne) (by simp))
  have hg₀0 : ∀ x, 0 ≤ g₀ x := fun x => indicator_nonneg (fun _ _ => by norm_num) x
  have hle : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ^ 2 ≤ g₀ x + ∑ p ∈ T, g p x := by
    intro x
    have hS : 0 ≤ ∑ p ∈ T, g p x := Finset.sum_nonneg fun p _ => hg0 p x
    by_cases hx : x ∈ ball (0 : ℂ) 3
    swap
    · have : iteratedFDeriv ℝ 2 F x = 0 := by
        by_contra hne
        exact hx (hsupp (support_iteratedFDeriv_subset 2 hne))
      rw [this, norm_zero]
      have := hg₀0 x
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith
    rcases hF x with h | ⟨k, hk, z, hz, hxz, h⟩
    · have e : g₀ x = 4 := indicator_of_mem hx _
      rw [e]
      nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 F x)]
    · have hm : (⟨k, z⟩ : Σ _ : ℕ, ℂ) ∈ T := Finset.mem_sigma.mpr ⟨hk, hz⟩
      have h1 := Finset.single_le_sum (f := fun p => g p x) (fun p _ => hg0 p x) hm
      have e : g ⟨k, z⟩ x = (C / sc k) ^ 2 :=
        indicator_of_mem (by rw [mem_closedBall, dist_eq_norm]; exact hxz) _
      simp only [e] at h1
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h 2
      have := hg₀0 x
      linarith
  have hI : ∀ p, ∫ x, g p x = 64 * Real.pi * C ^ 2 := by
    intro p
    have hs := sc_pos p.1
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, measureReal_def, Complex.volume_closedBall]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * sc p.1),
      ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
    field_simp
    ring
  have hI₀ : ∫ x, g₀ x = 36 * Real.pi := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, measureReal_def, Complex.volume_ball]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
    ring
  have hcard : (T.card : ℝ) ≤ 6 * Y.card := by
    rw [hT, Finset.card_sigma]; exact_mod_cast sum_piece_le Y k₀ K
  calc ∫ x, ‖iteratedFDeriv ℝ 2 F x‖ ^ 2 ≤ ∫ x, (g₀ x + ∑ p ∈ T, g p x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          (hg₀i.add (integrable_finsetSum _ fun p _ => hgi p)) (Eventually.of_forall hle)
    _ = 36 * Real.pi + T.card * (64 * Real.pi * C ^ 2) := by
        rw [integral_add hg₀i (integrable_finsetSum _ fun p _ => hgi p),
          integral_finsetSum _ fun p _ => hgi p, hI₀]
        simp only [hI, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1536 * C ^ 2 * (Y.card + 1) := by
        have hpi := Real.pi_le_four
        have hpi0 := Real.pi_pos
        have hC4 : 4 ≤ C ^ 2 := by nlinarith
        have e1 : (T.card : ℝ) * (64 * Real.pi * C ^ 2) ≤ 6 * Y.card * (64 * 4 * C ^ 2) := by gcongr
        nlinarith

/-- **The interpolation theorem.** -/
theorem interp_main : NodeI := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, BumpBound B := exists_bump_bound
  have hC2 := two_le_cst hB.1
  set C := cst B with hCdef
  have hC₁ : 6144 ≤ 1536 * C ^ 2 := by nlinarith
  have hCC : C ≤ 1536 * C ^ 2 := by nlinarith
  refine ⟨1536 * C ^ 2, by linarith, ?_⟩
  set C₁ := 1536 * C ^ 2 with hC₁def
  intro φ hφ hsupp h1 h2 Y r η hY hr hη hsmall
  have hcY : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  have hr1 : 6144 * r ≤ η := by
    refine le_trans ?_ hsmall
    have : 6144 * 1 ≤ C₁ * (Y.card + 1) := mul_le_mul hC₁ (by linarith) (by norm_num) (by linarith)
    nlinarith
  have hrY : 24 * r * Y.card ≤ η := by
    refine le_trans ?_ hsmall
    have : 24 * (Y.card : ℝ) ≤ C₁ * (Y.card + 1) := mul_le_mul (by linarith) (by linarith) hcY (by linarith)
    nlinarith
  have hη0 : 0 < η := by linarith
  -- the levels
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := η / 8) (y := (1 / 2 : ℝ)) (by linarith)
    (by linarith) (by norm_num) (by norm_num)
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near_of_lt_one (x := r) (y := (1 / 2 : ℝ)) hr
    (by linarith) (by norm_num) (by norm_num)
  change sc (n + 1) < η / 8 at hn1
  change η / 8 ≤ sc n at hn2
  change sc (K + 1) < r at hK1
  change r ≤ sc K at hK2
  set k₀ := n + 1 with hk₀
  have hsk₀ : η / 16 ≤ sc k₀ := by rw [hk₀, sc_succ]; linarith
  rw [sc_succ] at hK1
  have hkK : k₀ ≤ K := by
    by_contra hc
    have := sc_anti (not_le.mp hc).le
    linarith
  -- the collapse
  obtain ⟨ψ, hψ0, hψL, hψJ, hψc⟩ := exists_collapse (Y.image φ) (ρ := 12 * r) (by linarith)
  set f : ℂ → ℝ := fun z => ψ (φ z) with hf
  have hφL : ∀ a b, |φ a - φ b| ≤ ‖a - b‖ := by
    intro a b
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := 1)
      (fun x _ => (hφ.differentiable (by norm_num)) x) (fun x _ => h1 x) (mem_univ b) (mem_univ a)
    simpa using this
  have hfL : ∀ a b, |f a - f b| ≤ ‖a - b‖ := fun a b => (hψL _ _).trans (hφL a b)
  have hfη : ∀ z, |f z - φ z| ≤ η := fun z => by
    refine (hψJ _).trans (le_trans ?_ hrY)
    have : ((Y.image φ).card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_image_le
    calc 2 * (12 * r) * ((Y.image φ).card : ℝ) ≤ 2 * (12 * r) * Y.card := by gcongr
      _ = 24 * r * Y.card := by ring
  have hfφ : ∀ z, |f z - φ z| ≤ 16 * sc k₀ := fun z => (hfη z).trans (by linarith)
  have hφ0 : ∀ z : ℂ, 2 ≤ ‖z‖ → φ z = 0 := fun z hz => by
    by_contra hne
    have := hsupp (subset_tsupport φ hne)
    rw [mem_ball, dist_zero_right] at this
    linarith
  have hstep : ∀ b ∈ stepList Y k₀ K, sc b.1 ≤ sc k₀ := fun b hb => sc_anti (mem_stepList.mp hb).1
  have hpt := pointwise (Y := Y) (K := K) hB hφ h1 h2 hφL hfL hfφ (by omega : 1 ≤ k₀)
  set F := interpF φ f Y k₀ K with hF
  have hFsupp : tsupport F ⊆ ball 0 3 := by
    have h : tsupport F ⊆ closedBall 0 (5 / 2) := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [mem_closedBall, dist_zero_right]
      by_contra hc
      rw [not_le] at hc
      have hb := interpF_betw (f := f) (Y := Y) (k₀ := k₀) (K := K) (V := {0}) (x := x)
        (hφ0 x (by linarith)) fun b hb hbx => by
          have h3 := hstep b hb
          have h4 : ‖x‖ ≤ ‖x - b.2‖ + ‖b.2‖ := by simpa using norm_add_le (x - b.2) b.2
          have h5 : φ b.2 = 0 := hφ0 b.2 (by linarith)
          simp [hf, h5, hψ0]
      obtain ⟨u₁, hu₁, u₂, hu₂, h3, h4⟩ := hb
      rw [mem_singleton_iff] at hu₁ hu₂
      subst hu₁ hu₂
      exact hx (le_antisymm h4 h3)
    refine h.trans (closedBall_subset_ball (by norm_num))
  refine ⟨F, interpF_contDiff hφ, hFsupp, fun z => ?_, fun z => (hpt z).1.trans hCC, fun z => ?_,
    integral_bound hC2 hFsupp fun x => (hpt x).2, fun y hy x hx => ?_⟩
  · -- `|F − φ| ≤ C₁ η`
    have hb := interpF_betw (φ := φ) (f := f) (Y := Y) (k₀ := k₀) (K := K) (x := z)
      (V := {v | |v - φ z| ≤ 2 * η}) (by simp only [mem_setOf_eq, sub_self, abs_zero]; linarith)
      fun b hb hbx => by
        have h3 := hstep b hb
        have h4 := hfη b.2
        have h5 := hφL b.2 z
        rw [norm_sub_rev] at h5
        have := abs_sub_le (f b.2) (φ b.2) (φ z)
        simp only [mem_setOf_eq]
        linarith
    obtain ⟨u₁, hu₁, u₂, hu₂, h3, h4⟩ := hb
    simp only [mem_setOf_eq] at hu₁ hu₂
    have h5 : |F z - φ z| ≤ 2 * η :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hu₁).1], by linarith [(abs_le.mp hu₂).2]⟩
    refine h5.trans ?_
    gcongr
    linarith
  · -- `|D²F| ≤ C₁ / r`
    rcases (hpt z).2 with h | ⟨k, hk, _, _, _, h⟩
    · refine h.trans ?_
      rw [le_div_iff₀ hr]; linarith
    · refine h.trans ?_
      have h3 : r ≤ sc k := hK2.trans (sc_anti (Finset.mem_Icc.mp hk).2)
      gcongr
  · -- `F` is constant near the points of `Y`
    rw [mem_ball, dist_eq_norm] at hx
    obtain ⟨t, ht, hyt⟩ := net_cover Y (by omega : 1 ≤ K) y hy
    have hxt : ‖x - t‖ < 2 * sc K := by
      calc ‖x - t‖ = ‖(x - y) + (y - t)‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y - t‖ := norm_add_le _ _
        _ < 2 * sc K := by linarith
    have hsK := sc_pos K
    have hcol : ∀ b ∈ stepList Y k₀ K, ‖x - b.2‖ < 4 * sc b.1 → K ≤ b.1 → f b.2 = f t := by
      intro b hb hbx hbK
      have e : b.1 = K := le_antisymm (mem_stepList.mp hb).2.1 hbK
      rw [e] at hbx
      refine hψc (φ t) (Finset.mem_image_of_mem φ (net_subset Y K ht)) _ ((hφL _ _).trans ?_)
      calc ‖b.2 - t‖ = ‖(x - t) - (x - b.2)‖ := by congr 1; abel
        _ ≤ ‖x - t‖ + ‖x - b.2‖ := norm_sub_le _ _
        _ ≤ 12 * r := by linarith
    obtain ⟨-, hne⟩ := tail_bound (φ := φ) (f := f) hB (le_refl (0 : ℝ)) hφ (le_refl K) (Nat.le_succ K)
      (mem_stepList.mpr ⟨hkK, le_rfl, ht⟩) (by linarith : ‖x - t‖ < 3 * sc K)
      (fun b hb _ => (mem_stepList.mp hb).2.1) fun b hb hbx hbK => by rw [hcol b hb hbx hbK]; simp
    have hQ0 : Qj (sc K) (f t) F x = 0 := by
      by_contra h
      obtain ⟨b, hb, hbx, hbK, hbf⟩ := hne h
      exact hbf (hcol b hb hbx hbK)
    exact norm_le_zero_iff.mp (Qj_fderiv_le hsK hQ0.le)

end Paper3.SqrtLimit.I
