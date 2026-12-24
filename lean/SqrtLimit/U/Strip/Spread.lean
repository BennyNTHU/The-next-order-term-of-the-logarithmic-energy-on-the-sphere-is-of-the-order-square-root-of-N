import SqrtLimit.U.Strip.Plane
import SqrtUpper.A.Cover

/-!
# Strips, part 9: covering numbers

`Spread` is monotone and additive. `spread_box`: a box of bounded size costs `O(1 + log (1/ρ))`. `spread_periodic`: a set in a
long box `ωρ × T` that is a union of `J` pieces is counted piece by piece up to the scale `Λρ` and collectively above it.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)

/-! ## `CoveredBy` -/

theorem cov_mono {P P' : Set Point} {r r' n n' : ℝ} (h : CoveredBy P r n) (hP : P' ⊆ P) (hr : r ≤ r') (hn : n ≤ n') :
    CoveredBy P' r' n' := by
  obtain ⟨k, S, h1, h2, h3⟩ := h
  exact ⟨k, S, hP.trans h1, fun j => (h2 j).trans hr, h3.trans hn⟩

theorem cov_fintype {P : Set Point} {r n : ℝ} {β : Type*} [Fintype β] (S : β → Set Point) (h1 : P ⊆ ⋃ b, S b)
    (h2 : ∀ b, diam (S b) ≤ r) (h3 : (Fintype.card β : ℝ) ≤ n) : CoveredBy P r n := by
  refine ⟨Fintype.card β, fun j => S ((Fintype.equivFin β).symm j), fun x hx => ?_, fun j => h2 _, h3⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp (h1 hx)
  exact mem_iUnion.mpr ⟨Fintype.equivFin β b, by rwa [Equiv.symm_apply_apply]⟩

theorem cov_iUnion {α : Type*} [Fintype α] {P : α → Set Point} {r : ℝ} {n : α → ℝ}
    (h : ∀ a, CoveredBy (P a) r (n a)) : CoveredBy (⋃ a, P a) r (∑ a, n a) := by
  choose k S h1 h2 h3 using h
  refine cov_fintype (β := Σ a, Fin (k a)) (fun x => S x.1 x.2) ?_ (fun x => h2 _ _) ?_
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h1 a ha)
    exact mem_iUnion.mpr ⟨⟨a, j⟩, hj⟩
  · rw [Fintype.card_sigma]; push_cast
    simp only [Fintype.card_fin]
    exact Finset.sum_le_sum fun a _ => h3 a

theorem cov_union {P Q : Set Point} {r n m : ℝ} (h : CoveredBy P r n) (h' : CoveredBy Q r m) :
    CoveredBy (P ∪ Q) r (n + m) := by
  have := cov_iUnion (α := Bool) (P := fun b => bif b then P else Q) (r := r) (n := fun b => bif b then n else m)
    (fun b => by cases b <;> simpa)
  refine cov_mono this ?_ le_rfl (by simp)
  rintro x (hx | hx)
  · exact mem_iUnion.mpr ⟨true, hx⟩
  · exact mem_iUnion.mpr ⟨false, hx⟩

/-! ## `Spread` -/

theorem spread_mono {c c' ρ B B' : ℝ} {P P' : Set Point} (h : Spread c ρ P B) (hc : c ≤ c') (hρ : 0 < ρ) (hP : P' ⊆ P)
    (hB : B ≤ B') : Spread c' ρ P' B' := by
  obtain ⟨n, h0, h1, h2⟩ := h
  exact ⟨n, h0, fun i hi => cov_mono (h1 i hi) hP (by gcongr) le_rfl, fun I hI => (h2 I hI).trans hB⟩

theorem spread_union {c ρ B B' : ℝ} {P P' : Set Point} (h : Spread c ρ P B) (h' : Spread c ρ P' B') :
    Spread c ρ (P ∪ P') (B + B') := by
  obtain ⟨n, h0, h1, h2⟩ := h
  obtain ⟨n', h0', h1', h2'⟩ := h'
  refine ⟨fun i => n i + n' i, fun i => add_nonneg (h0 i) (h0' i), fun i hi => cov_union (h1 i hi) (h1' i hi),
    fun I hI => ?_⟩
  rw [Finset.sum_add_distrib]; exact add_le_add (h2 I hI) (h2' I hI)

/-! ## Boxes -/

/-- The image of the box `[x₀, x₀ + X] × [y₀, y₀ + Y]`. -/
def bx (F : Frame) (x₀ y₀ X Y : ℝ) : Set Point :=
  {P | ∃ Z : ℂ, (x₀ ≤ Z.re ∧ Z.re ≤ x₀ + X) ∧ (y₀ ≤ Z.im ∧ Z.im ≤ y₀ + Y) ∧ (P : Space) = wallChart F Z}

theorem cov_box (F : Frame) {x₀ y₀ X Y d : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hd : 0 < d) (h0 : -(1 / 20) ≤ x₀)
    (h1 : x₀ + X ≤ 1 / 20) : CoveredBy (bx F x₀ y₀ X Y) (3 * d) ((X / d + 1) * (Y / d + 1)) := by
  set a := ⌊X / d⌋₊ with ha
  set b := ⌊Y / d⌋₊ with hb
  have ha' := Nat.floor_le (div_nonneg hX hd.le)
  have hb' := Nat.floor_le (div_nonneg hY hd.le)
  refine cov_fintype (β := Fin (a + 1) × Fin (b + 1)) (fun c => {P | ∃ Z : ℂ, (x₀ ≤ Z.re ∧ Z.re ≤ x₀ + X) ∧
    (c.1 * d ≤ Z.re - x₀ ∧ Z.re - x₀ ≤ (c.1 + 1) * d) ∧ (c.2 * d ≤ Z.im - y₀ ∧ Z.im - y₀ ≤ (c.2 + 1) * d) ∧
    (P : Space) = wallChart F Z}) ?_ ?_ ?_
  · rintro P ⟨Z, ⟨h2, h3⟩, ⟨h4, h5⟩, hP⟩
    have key : ∀ t T : ℝ, 0 ≤ t → t ≤ T → ∃ k : Fin (⌊T / d⌋₊ + 1), (k : ℝ) * d ≤ t ∧ t ≤ ((k : ℝ) + 1) * d := by
      intro t T ht htT
      refine ⟨⟨⌊t / d⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr))⟩, ?_, ?_⟩
      · rw [← le_div_iff₀ hd]; exact Nat.floor_le (by positivity)
      · rw [← div_le_iff₀ hd]; exact (Nat.lt_floor_add_one _).le
    obtain ⟨k, hk⟩ := key (Z.re - x₀) X (by linarith) (by linarith)
    obtain ⟨l, hl⟩ := key (Z.im - y₀) Y (by linarith) (by linarith)
    exact mem_iUnion.mpr ⟨(k, l), Z, ⟨h2, h3⟩, hk, hl, hP⟩
  · rintro ⟨k, l⟩
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro P ⟨Z, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, hP⟩ P' ⟨Z', ⟨h2', h3'⟩, ⟨h4', h5'⟩, ⟨h6', h7'⟩, hP'⟩
    rw [Defect.dist_pt, hP, hP']
    refine (wall_upper F (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
    have h8 := Complex.norm_le_abs_re_add_abs_im (Z - Z')
    rw [Complex.sub_re, Complex.sub_im] at h8
    have h9 : |Z.re - Z'.re| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    have h10 : |Z.im - Z'.im| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    gcongr

/-! ## Sums over the scales -/

theorem half_pow (i : ℕ) : ((1 : ℝ) / 2) ^ i = 1 / 2 ^ i := by rw [one_div_pow]

open Classical in
theorem sum_tail {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    ∑ i ∈ (Finset.range n).filter (fun i => Λ < 2 ^ i), ((1 : ℝ) / 2) ^ i ≤ 2 / Λ := by
  have key : ∑ i ∈ (Finset.range n).filter (fun i => Λ < 2 ^ i), ((1 : ℝ) / 2) ^ i ≤
      max 0 (2 / Λ - 2 * (1 / 2) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have hs : 2 * ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n := by rw [pow_succ]; ring
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.sum_insert (by simp)]
        have h1 : ((1 : ℝ) / 2) ^ n < 1 / Λ := by
          rw [half_pow]; exact one_div_lt_one_div_of_lt hΛ h
        have h2 : 2 / Λ = 2 * (1 / Λ) := by ring
        rw [max_eq_right (by rw [h2]; linarith)] at ih
        rw [hs]
        exact le_max_of_le_right (by linarith)
      · have h1 : 1 / Λ ≤ ((1 : ℝ) / 2) ^ n := by
          rw [half_pow]; exact one_div_le_one_div_of_le hp (not_lt.mp h)
        have h2 : 2 / Λ = 2 * (1 / Λ) := by ring
        rw [max_eq_left (by rw [h2]; linarith)] at ih
        exact ih.trans (le_max_left _ _)
  refine key.trans (max_le (by positivity) ?_)
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

theorem log_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) {i : ℕ} (h : (2 : ℝ) ^ i ≤ Λ) : (i : ℝ) + 1 ≤ 2 * (1 + log Λ) := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_gt_d9
  have h0 := Real.log_nonneg hΛ
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

open Classical in
theorem card_head {Λ : ℝ} (hΛ : 1 ≤ Λ) (n : ℕ) :
    (((Finset.range n).filter (fun i => ¬ Λ < 2 ^ i)).card : ℝ) ≤ 2 * (1 + log Λ) := by
  set k := ⌊2 * (1 + log Λ)⌋₊ with hk
  have h0 := Real.log_nonneg hΛ
  have hsub : (Finset.range n).filter (fun i => ¬ Λ < 2 ^ i) ⊆ Finset.range k := by
    intro i hi
    have := log_bound hΛ (not_lt.mp (Finset.mem_filter.mp hi).2)
    rw [Finset.mem_range, hk, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast; exact this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  exact (by exact_mod_cast h1 : (((Finset.range n).filter (fun i => ¬ Λ < 2 ^ i)).card : ℝ) ≤ k).trans
    (Nat.floor_le (by positivity))

theorem log_le_sqrt {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 + log Λ ≤ 2 * √Λ := by
  have h0 : 0 < √Λ := sqrt_pos.mpr (by linarith)
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 : log Λ = 2 * log √Λ := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ Λ), Real.log_pow]
    norm_num
  linarith

/-- `Σ min(m, 2^{-i}) ≤ 4 h(m)`. -/
theorem sum_min {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, min m ((1 / 2 : ℝ) ^ i) ≤ 4 * hRS m := by
  classical
  have h1 : 1 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have h0 := Real.log_nonneg h1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => 1 / m < 2 ^ i)]
  have a1 : ∑ i ∈ (Finset.range n).filter (fun i => 1 / m < 2 ^ i), min m ((1 / 2 : ℝ) ^ i) ≤ 2 / (1 / m) :=
    (Finset.sum_le_sum fun i _ => min_le_right _ _).trans (sum_tail (by positivity) n)
  have a2 : ∑ i ∈ (Finset.range n).filter (fun i => ¬ 1 / m < 2 ^ i), min m ((1 / 2 : ℝ) ^ i) ≤
      2 * (1 + log (1 / m)) * m := by
    refine (Finset.sum_le_card_nsmul _ _ m fun i _ => min_le_left _ _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_head h1 n) hm.le
  rw [show 2 / (1 / m) = 2 * m by field_simp] at a1
  unfold hRS
  nlinarith

theorem sum_half (s : Finset ℕ) : ∑ i ∈ s, ((1 : ℝ) / 2) ^ i ≤ 2 := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity).trans (A3.Cover.sum_half_le n)

/-- The number of scales. -/
theorem scales_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {I : ℕ} (h : 2 ^ I * ρ ≤ 2) :
    (I : ℝ) + 1 ≤ 4 * (1 + log (1 / ρ)) := by
  have h1 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have h2 : (2 : ℝ) ^ I ≤ 2 * (1 / ρ) := by rw [mul_one_div, le_div_iff₀ hρ]; exact h
  have h3 := log_bound (by linarith) h2
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have := Real.log_two_lt_d9
  have := Real.log_nonneg h1
  linarith

/-! ## Spread of boxes -/

theorem spread_box (F : Frame) {x₀ y₀ X Y K₀ ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K₀)
    (h0 : -(1 / 20) ≤ x₀) (h1 : x₀ + X ≤ 1 / 20) :
    Spread (3 * K₀) ρ (bx F x₀ y₀ X Y) ((X / ρ + 1) * (Y / ρ + 1) * (4 * (1 + log (1 / ρ)))) := by
  have hc : 0 ≤ (X / ρ + 1) * (Y / ρ + 1) := by positivity
  refine ⟨fun _ => (X / ρ + 1) * (Y / ρ + 1), fun _ => hc, fun i _ => ?_, fun I hI => ?_⟩
  · have hp : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hd : ρ ≤ K₀ * 2 ^ i * ρ := by
      have : 1 ≤ K₀ * 2 ^ i := one_le_mul_of_one_le_of_one_le hK hp
      nlinarith
    refine cov_mono (cov_box F hX hY (lt_of_lt_of_le hρ hd) h0 h1) le_rfl (le_of_eq (by ring)) ?_
    have := div_le_div_of_nonneg_left hX hρ hd
    have := div_le_div_of_nonneg_left hY hρ hd
    have hd0 := lt_of_lt_of_le hρ hd
    show _ ≤ (X / ρ + 1) * (Y / ρ + 1)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left (scales_le hρ hρ1 hI) hc

/-- **Pieces and scales.** -/
theorem spread_periodic (F : Frame) {x₀ y₀ X Y K₀ ρ Λ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hK : 1 ≤ K₀) (h0 : -(1 / 20) ≤ x₀) (h1 : x₀ + X ≤ 1 / 20) (hΛ : 1 ≤ Λ) {P : Set Point} (hP : P ⊆ bx F x₀ y₀ X Y)
    {J : ℕ} (Q : Fin J → Set Point) (hQ : P ⊆ ⋃ j, Q j) (f : Fin J → ℕ → ℝ) (hf0 : ∀ j i, 0 ≤ f j i)
    (hf : ∀ j i, CoveredBy (Q j) (3 * K₀ * 2 ^ i * ρ) (f j i)) (s : Fin J → ℝ)
    (hs : ∀ j n, ∑ i ∈ (Finset.range n).filter (fun i => ¬ Λ < 2 ^ i), f j i ≤ s j) :
    Spread (3 * K₀) ρ P (∑ j, s j + Y / ρ * (2 * (X / ρ) / Λ ^ 2 + 2 / Λ) +
      (2 * (X / ρ) + 1) * (4 * (1 + log (1 / ρ)))) := by
  classical
  have hXρ : 0 ≤ X / ρ := by positivity
  have hYρ : 0 ≤ Y / ρ := by positivity
  set u := X / ρ with hu
  set v := Y / ρ with hv
  have hL1 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hL := Real.log_nonneg hL1
  refine ⟨fun i => if Λ < 2 ^ i then (u * (1 / 2) ^ i + 1) * (v * (1 / 2) ^ i + 1) else ∑ j, f j i,
    fun i => ?_, fun i _ => ?_, fun I hI => ?_⟩
  · dsimp only; split_ifs
    · positivity
    · exact Finset.sum_nonneg fun j _ => hf0 j i
  · dsimp only; split_ifs with h
    · have hp : (0 : ℝ) < 2 ^ i := by positivity
      have hd : 2 ^ i * ρ ≤ K₀ * 2 ^ i * ρ := by
        have : 0 < 2 ^ i * ρ := by positivity
        nlinarith
      have hd0 : 0 < 2 ^ i * ρ := by positivity
      refine cov_mono (cov_box F hX hY (lt_of_lt_of_le hd0 hd) h0 h1) hP (le_of_eq (by ring)) ?_
      have e : ∀ t : ℝ, 0 ≤ t → t / (K₀ * 2 ^ i * ρ) ≤ t / ρ * (1 / 2) ^ i := by
        intro t ht
        refine (div_le_div_of_nonneg_left ht hd0 hd).trans (le_of_eq ?_)
        rw [half_pow]; field_simp
      have := e X hX; have := e Y hY
      gcongr
    · exact cov_mono (cov_iUnion fun j => hf j i) hQ le_rfl le_rfl
  · dsimp only
    rw [Finset.sum_ite, add_comm]
    have a1 : ∑ i ∈ (Finset.range (I + 1)).filter (fun i => ¬ Λ < 2 ^ i), ∑ j, f j i ≤ ∑ j, s j := by
      rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ => hs j _
    have a2 : ∑ i ∈ (Finset.range (I + 1)).filter (fun i => Λ < 2 ^ i),
        (u * (1 / 2) ^ i + 1) * (v * (1 / 2) ^ i + 1) ≤
        v * (2 * u / Λ ^ 2 + 2 / Λ) + (2 * u + 1) * (4 * (1 + log (1 / ρ))) := by
      have b1 := sum_tail (lt_of_lt_of_le one_pos hΛ) (I + 1)
      have b2 := sum_half ((Finset.range (I + 1)).filter (fun i => Λ < 2 ^ i))
      have b3 : (((Finset.range (I + 1)).filter (fun i => Λ < 2 ^ i)).card : ℝ) ≤ 4 * (1 + log (1 / ρ)) := by
        have h2 := Finset.card_filter_le (Finset.range (I + 1)) (fun i => Λ < 2 ^ i)
        rw [Finset.card_range] at h2
        have h3 : (((Finset.range (I + 1)).filter (fun i => Λ < 2 ^ i)).card : ℝ) ≤ (I : ℝ) + 1 := by exact_mod_cast h2
        exact h3.trans (scales_le hρ hρ1 hI)
      have b4 : ∀ i ∈ (Finset.range (I + 1)).filter (fun i => Λ < 2 ^ i),
          (u * (1 / 2) ^ i + 1) * (v * (1 / 2) ^ i + 1) ≤
            (u * v / Λ + v + u) * ((1 : ℝ) / 2) ^ i + 1 := by
        intro i hi
        have h2 : ((1 : ℝ) / 2) ^ i ≤ 1 / Λ := by
          rw [half_pow]
          exact one_div_le_one_div_of_le (by linarith) (Finset.mem_filter.mp hi).2.le
        have h3 : (0 : ℝ) < (1 / 2) ^ i := by positivity
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ u * v * ((1 : ℝ) / 2) ^ i)
        have h5 : u * v * ((1 : ℝ) / 2) ^ i * (1 / Λ) = u * v / Λ * (1 / 2) ^ i := by ring
        rw [h5] at h4
        nlinarith
      refine (Finset.sum_le_sum b4).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ u * v / Λ + v)
      have c2 := mul_le_mul_of_nonneg_left b2 hXρ
      have c3 : (u * v / Λ + v) * (2 / Λ) = v * (2 * u / Λ ^ 2 + 2 / Λ) := by field_simp
      nlinarith [mul_nonneg hXρ hL]
    linarith

end Paper3.SqrtLimit.U.StripAux
