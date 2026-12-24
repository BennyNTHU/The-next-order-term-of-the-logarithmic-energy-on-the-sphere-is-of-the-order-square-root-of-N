import Mathlib

/-!
# Node O, part 12: from small disks to a large one

`cover`: if `W` is `L²`-close to a constant on every disk of radius `L` with centre within `12 L` of `x`, then it is close
to one constant on the disk of radius `61/10 · L`: the constants of overlapping disks agree, and a grid of `13²` disks
covers. Used for Node P, whose conclusion lives on `ball y L` and needs `ball y (8 L)`.
-/

noncomputable section

open Finset Real MeasureTheory Metric

namespace Paper3.SqrtLimit.O

theorem vol_ball (y : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball y r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr,
    ENNReal.toReal_ofReal (by positivity)]
  simp [mul_comm]

theorem sq_int {W : ℂ → ℂ} (hW : Measurable W) {B : ℝ} (hB : ∀ z, ‖W z‖ ≤ B) (c : ℂ) (y : ℂ) (r : ℝ) :
    IntegrableOn (fun z => ‖W z - c‖ ^ 2) (ball y r) := by
  refine Measure.integrableOn_of_bounded (M := (B + ‖c‖) ^ 2) measure_ball_lt_top.ne
    ((hW.sub_const c).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr; exact hB z)

theorem integral_biUnion_le' {ι : Type*} (I : Finset ι) (s : ι → Set ℂ) (hs : ∀ i, MeasurableSet (s i)) {f : ℂ → ℝ}
    (h0 : ∀ z, 0 ≤ f z) (hf : ∀ i, IntegrableOn f (s i)) :
    ∫ z in ⋃ i ∈ I, s i, f z ≤ ∑ i ∈ I, ∫ z in s i, f z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have h1 : IntegrableOn f (⋃ i ∈ I, s i) := integrableOn_finset_iUnion.mpr fun i _ => hf i
    have hm : MeasurableSet (⋃ i ∈ I, s i) := I.measurableSet_biUnion fun i _ => hs i
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← Set.union_sdiff_self,
      setIntegral_union Set.disjoint_sdiff_right (hm.diff (hs i)) (hf i) (h1.mono_set Set.sdiff_subset)]
    gcongr
    exact (setIntegral_mono_set h1 (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall Set.sdiff_subset)).trans ih

theorem cover {W : ℂ → ℂ} (hW : Measurable W) {B : ℝ} (hB : ∀ z, ‖W z‖ ≤ B) {x : ℂ} {L D : ℝ} (hL : 0 < L)
    (hD : 0 ≤ D) (h : ∀ y, ‖y - x‖ ≤ 12 * L → ∃ c : ℂ, ∫ z in ball y L, ‖W z - c‖ ^ 2 ≤ D) :
    ∃ c : ℂ, ∫ z in ball x (61 / 10 * L), ‖W z - c‖ ^ 2 ≤ 10 ^ 7 * D := by
  choose! c hc using h
  have tri : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  set g := √(6 * D) / L with hg
  have hg0 : 0 ≤ g := by positivity
  have hg2 : g ^ 2 * L ^ 2 = 6 * D := by
    rw [hg, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  -- overlapping disks
  have adj : ∀ y y', ‖y - x‖ ≤ 12 * L → ‖y' - x‖ ≤ 12 * L → ‖y - y'‖ ≤ L / 2 → ‖c y - c y'‖ ≤ g := by
    intro y y' hy hy' hd
    have s1 : ball y (L / 2) ⊆ ball y L := ball_subset_ball (by linarith)
    have s2 : ball y (L / 2) ⊆ ball y' L := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
    have i1 := (sq_int hW hB (c y) y L).mono_set s1
    have i2 := (sq_int hW hB (c y') y' L).mono_set s2
    have j1 : ∫ z in ball y (L / 2), ‖W z - c y‖ ^ 2 ≤ D :=
      (setIntegral_mono_set (sq_int hW hB (c y) y L) (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall s1)).trans (hc y hy)
    have j2 : ∫ z in ball y (L / 2), ‖W z - c y'‖ ^ 2 ≤ D :=
      (setIntegral_mono_set (sq_int hW hB (c y') y' L) (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall s2)).trans (hc y' hy')
    have j3 : ∫ _z in ball y (L / 2), ‖c y - c y'‖ ^ 2 ≤
        ∫ z in ball y (L / 2), (2 * ‖W z - c y'‖ ^ 2 + 2 * ‖W z - c y‖ ^ 2) := by
      refine integral_mono (integrableOn_const measure_ball_lt_top.ne) ((i2.const_mul 2).add (i1.const_mul 2))
        fun z => ?_
      have := tri (W z - c y') (-(W z - c y))
      rw [norm_neg] at this
      refine le_trans (le_of_eq ?_) this
      congr 2; ring
    rw [integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul, setIntegral_const,
      smul_eq_mul, vol_ball y (by positivity)] at j3
    have j4 : ‖c y - c y'‖ ^ 2 * L ^ 2 ≤ g ^ 2 * L ^ 2 := by
      rw [hg2]
      have : 3 * (L / 2) ^ 2 * ‖c y - c y'‖ ^ 2 ≤ π * (L / 2) ^ 2 * ‖c y - c y'‖ ^ 2 := by
        gcongr; exact pi_gt_three.le
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hg0 two_ne_zero).mp
      (le_of_mul_le_mul_right j4 (by positivity))
  -- chains
  have chain : ∀ n : ℕ, ∀ y, ‖y - x‖ ≤ n * (L / 2) → ‖y - x‖ ≤ 12 * L → ‖c y - c x‖ ≤ n * g := by
    intro n
    induction n with
    | zero =>
      intro y hy _
      have : y = x := by
        rw [Nat.cast_zero, zero_mul] at hy
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hy)
      rw [this]; simp
    | succ n ih =>
      intro y hy hy12
      have hn : (0 : ℝ) < n + 1 := by positivity
      set u : ℝ := n / (n + 1) with hu
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by rw [hu, div_le_one hn]; linarith
      have e1 : (x + u * (y - x)) - x = u * (y - x) := by ring
      have e2 : y - (x + u * (y - x)) = ((1 - u : ℝ) : ℂ) * (y - x) := by push_cast; ring
      have n1 : ‖(x + u * (y - x)) - x‖ = u * ‖y - x‖ := by
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      have n2 : ‖y - (x + u * (y - x))‖ = (1 - u) * ‖y - x‖ := by
        rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hy' : ‖y - x‖ ≤ (n + 1) * (L / 2) := by push_cast at hy; exact hy
      have a1 : u * ‖y - x‖ ≤ n * (L / 2) := by
        calc u * ‖y - x‖ ≤ u * ((n + 1) * (L / 2)) := by gcongr
          _ = n * (L / 2) := by rw [hu]; field_simp
      have a2 : (1 - u) * ‖y - x‖ ≤ L / 2 := by
        have : 0 ≤ 1 - u := by linarith
        calc (1 - u) * ‖y - x‖ ≤ (1 - u) * ((n + 1) * (L / 2)) := by gcongr
          _ = L / 2 := by rw [hu]; field_simp; ring
      have a3 : u * ‖y - x‖ ≤ 12 * L := (mul_le_of_le_one_left (norm_nonneg _) hu1).trans hy12
      have b1 := ih (x + u * (y - x)) (by rw [n1]; exact a1) (by rw [n1]; exact a3)
      have b2 := adj y (x + u * (y - x)) hy12 (by rw [n1]; exact a3) (by rw [n2]; exact a2)
      calc ‖c y - c x‖ ≤ ‖c y - c (x + u * (y - x))‖ + ‖c (x + u * (y - x)) - c x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ g + n * g := add_le_add b2 b1
        _ = _ := by push_cast; ring
  -- the grid
  set I : Finset (ℤ × ℤ) := Finset.Icc (-6) 6 ×ˢ Finset.Icc (-6) 6 with hI
  set y : ℤ × ℤ → ℂ := fun p => x + (L : ℂ) * ⟨p.1, p.2⟩ with hy
  have hyn : ∀ p ∈ I, ‖y p - x‖ ≤ 17 / 2 * L := by
    intro p hp
    simp only [hI, mem_product, mem_Icc] at hp
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
    have a1' : (-6 : ℝ) ≤ p.1 := by exact_mod_cast a1
    have a2' : (p.1 : ℝ) ≤ 6 := by exact_mod_cast a2
    have b1' : (-6 : ℝ) ≤ p.2 := by exact_mod_cast b1
    have b2' : (p.2 : ℝ) ≤ 6 := by exact_mod_cast b2
    have e : y p - x = (L : ℂ) * ⟨p.1, p.2⟩ := by simp only [hy]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, mul_comm]
    gcongr
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith
  have hcov : ball x (61 / 10 * L) ⊆ ⋃ p ∈ I, ball (y p) L := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    set v := (z - x) / (L : ℂ) with hv
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hv1 : ‖v‖ < 61 / 10 := by
      rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL]; exact hz
    have r1 := abs_sub_round v.re
    have r2 := abs_sub_round v.im
    have v1 := (Complex.abs_re_le_norm v).trans hv1.le
    have v2 := (Complex.abs_im_le_norm v).trans hv1.le
    have bd : ∀ t : ℝ, |t - round t| ≤ 1 / 2 → |t| ≤ 61 / 10 → round t ∈ Finset.Icc (-6 : ℤ) 6 := by
      intro t h1 h2
      obtain ⟨a, b⟩ := abs_le.mp h1
      obtain ⟨a', b'⟩ := abs_le.mp h2
      rw [mem_Icc]
      constructor
      · have : (-7 : ℝ) < round t := by linarith
        have : (-7 : ℤ) < round t := by exact_mod_cast this
        omega
      · have : (round t : ℝ) < 7 := by linarith
        have : round t < (7 : ℤ) := by exact_mod_cast this
        omega
    refine Set.mem_iUnion₂.mpr ⟨(round v.re, round v.im), mem_product.mpr ⟨bd _ r1 v1, bd _ r2 v2⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have e : z - y (round v.re, round v.im) = (L : ℂ) * (v - ⟨round v.re, round v.im⟩) := by
      simp only [hy, hv]; field_simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have : ‖v - ⟨round v.re, round v.im⟩‖ < 1 := by
      have h2 : ‖v - ⟨round v.re, round v.im⟩‖ ^ 2 ≤ 1 / 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have q1 := pow_le_pow_left₀ (abs_nonneg _) r1 2
        have q2 := pow_le_pow_left₀ (abs_nonneg _) r2 2
        rw [sq_abs] at q1 q2
        nlinarith
      nlinarith [norm_nonneg (v - ⟨round v.re, round v.im⟩)]
    nlinarith
  refine ⟨c x, ?_⟩
  have one : ∀ p ∈ I, ∫ z in ball (y p) L, ‖W z - c x‖ ^ 2 ≤ 2 * D + 2 * (4 * L ^ 2 * (17 * g) ^ 2) := by
    intro p hp
    have h1 := hyn p hp
    have h2 := hc (y p) (h1.trans (by nlinarith))
    have h3 := chain 17 (y p) (by push_cast; linarith) (h1.trans (by nlinarith))
    push_cast at h3
    have i1 := sq_int hW hB (c (y p)) (y p) L
    calc _ ≤ ∫ z in ball (y p) L, (2 * ‖W z - c (y p)‖ ^ 2 + 2 * ‖c (y p) - c x‖ ^ 2) := by
          refine integral_mono (sq_int hW hB (c x) (y p) L)
            ((i1.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) fun z => ?_
          have := tri (W z - c (y p)) (c (y p) - c x)
          rwa [sub_add_sub_cancel] at this
      _ = 2 * (∫ z in ball (y p) L, ‖W z - c (y p)‖ ^ 2) + π * L ^ 2 * (2 * ‖c (y p) - c x‖ ^ 2) := by
          rw [integral_add (i1.const_mul 2) (integrableOn_const measure_ball_lt_top.ne), integral_const_mul,
            setIntegral_const, smul_eq_mul, vol_ball _ hL.le]
      _ ≤ 2 * D + 4 * L ^ 2 * (2 * (17 * g) ^ 2) := by
          gcongr
          exact pi_le_four
      _ = _ := by ring
  have hUi : IntegrableOn (fun z => ‖W z - c x‖ ^ 2) (⋃ p ∈ I, ball (y p) L) :=
    (integrableOn_finset_iUnion).mpr fun p _ => sq_int hW hB (c x) (y p) L
  calc ∫ z in ball x (61 / 10 * L), ‖W z - c x‖ ^ 2
      ≤ ∫ z in ⋃ p ∈ I, ball (y p) L, ‖W z - c x‖ ^ 2 :=
        setIntegral_mono_set hUi (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall hcov)
    _ ≤ ∑ p ∈ I, ∫ z in ball (y p) L, ‖W z - c x‖ ^ 2 :=
        integral_biUnion_le' I _ (fun _ => measurableSet_ball) (fun _ => by positivity)
          fun p => sq_int hW hB (c x) (y p) L
    _ ≤ ∑ _p ∈ I, (2 * D + 2 * (4 * L ^ 2 * (17 * g) ^ 2)) := Finset.sum_le_sum one
    _ = 169 * (2 * D + 8 * 289 * (g ^ 2 * L ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : I.card = 169 := by rw [hI]; rfl
        rw [this]; push_cast; ring
    _ ≤ _ := by rw [hg2]; nlinarith

end Paper3.SqrtLimit.O
