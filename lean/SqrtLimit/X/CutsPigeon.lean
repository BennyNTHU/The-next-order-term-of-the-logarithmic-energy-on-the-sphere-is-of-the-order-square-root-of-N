import SqrtLimit.X.CutsTurn
import SqrtLimit.X.CutsChart

/-!
# Node X4: the three pigeonhole arguments

* `exists_column`: a column with little excess and little orientation defect;
* `exists_windows`: along such a column every window is close to a lattice (X3), and few of the angles are far from `β`;
* `exists_row`: a height at which both horizontal cuts cost no more than on average.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X.CutsAux

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)

/-! ## Finite sums -/

/-- One index is good for two sums at the same time. -/
theorem pigeon {n : ℕ} (hn : 0 < n) {f g : ℕ → ℝ} {F G : ℝ} (hF : 0 < F) (hG : 0 < G) (hf0 : ∀ k, 0 ≤ f k)
    (hg0 : ∀ k, 0 ≤ g k) (hf : ∑ k ∈ Finset.range n, f k ≤ F) (hg : ∑ k ∈ Finset.range n, g k ≤ G) :
    ∃ k < n, f k ≤ 2 * F / n ∧ g k ≤ 2 * G / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ k ∈ Finset.range n, (f k / F + g k / G) ≤ ∑ _k ∈ Finset.range n, 2 / (n : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
    have := (div_le_one hF).2 hf
    have := (div_le_one hG).2 hg
    linarith
  obtain ⟨k, hk, h2⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hn.ne') h1
  have h3 : 0 ≤ f k / F := div_nonneg (hf0 k) hF.le
  have h4 : 0 ≤ g k / G := div_nonneg (hg0 k) hG.le
  have h5 : f k / F ≤ 2 / n := by linarith
  have h6 : g k / G ≤ 2 / n := by linarith
  rw [div_le_iff₀ hF] at h5
  rw [div_le_iff₀ hG] at h6
  exact ⟨k, Finset.mem_range.1 hk, by rw [mul_div_right_comm]; exact h5, by rw [mul_div_right_comm]; exact h6⟩

theorem sum_measure_le {ι : Type*} (μ : Measure ℂ) [IsFiniteMeasure μ] (I : Finset ι) {C : ι → Set ℂ} {S : Set ℂ}
    (hm : ∀ k, MeasurableSet (C k)) (hd : ∀ j k, j ≠ k → Disjoint (C j) (C k)) (hS : ∀ k ∈ I, C k ⊆ S) :
    ∑ k ∈ I, μ.real (C k) ≤ μ.real S := by
  rw [← measureReal_biUnion_finset (fun j _ k _ h => hd j k h) fun k _ => hm k]
  exact measureReal_mono (iUnion₂_subset hS)

theorem sum_integral_le {ι : Type*} (I : Finset ι) {C : ι → Set ℂ} {S : Set ℂ} {d : ℂ → ℝ} (hd0 : ∀ w, 0 ≤ d w)
    (hd : IntegrableOn d S) (hm : ∀ k, MeasurableSet (C k)) (hdis : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (C j) (C k))
    (hS : ∀ k ∈ I, C k ⊆ S) : ∑ k ∈ I, ∫ w in C k, d w ≤ ∫ w in S, d w := by
  rw [← integral_biUnion_finset I (fun k _ => hm k) (fun j hj k hk h => hdis j hj k hk h)
    fun k hk => hd.mono_set (hS k hk)]
  exact setIntegral_mono_set hd (Eventually.of_forall hd0) (iUnion₂_subset hS).eventuallyLE

/-- A number of steps: `n ≈ x`, for `x ≥ 2`. -/
theorem exists_steps {x : ℝ} (hx : 2 ≤ x) : ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ x ∧ x / 2 ≤ n := by
  refine ⟨⌊x⌋₊, Nat.floor_pos.2 (by linarith), Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one x
  linarith

/-! ## Columns -/

/-- The column with axis `x` and half-width `W`. -/
def col (x W L : ℝ) : Set ℂ := recC (x - W) (x + W) 0 L

/-- **Choice of a column** on the side `s = ±1`, with axis at distance between `B/2` and `B` from the middle. -/
theorem exists_column (μ : Measure ℂ) [IsFiniteMeasure μ] {d : ℂ → ℝ} (hd0 : ∀ w, 0 ≤ d w) {S : Set ℂ}
    (hd : IntegrableOn d S) {s W B L E G : ℝ} (hs : s = 1 ∨ s = -1) (hW : 0 < W) (hBW : 12 * W ≤ B) (hE : 0 < E)
    (hG : 0 < G) (hμ : μ.real S ≤ E) (hdG : ∫ w in S, d w ≤ G)
    (hS : ∀ x, B / 2 ≤ x → x ≤ B → col (s * x) W L ⊆ S) :
    ∃ x, B / 2 ≤ x ∧ x ≤ B ∧ μ.real (col (s * x) W L) ≤ 24 * W * E / B ∧
      ∫ w in col (s * x) W L, d w ≤ 24 * W * G / B := by
  have hB : 0 < B := by linarith
  obtain ⟨n, hn, hn1, hn2⟩ := exists_steps (x := B / (6 * W)) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)] at hn1
  have hn3 : B ≤ 12 * W * n := by
    rw [div_div, div_le_iff₀ (by positivity)] at hn2; linarith
  let x : ℕ → ℝ := fun k => B / 2 + 3 * W * k
  let C : ℕ → Set ℂ := fun k => col (s * x k) W L
  have hx (k : ℕ) (hk : k < n) : B / 2 ≤ x k ∧ x k ≤ B := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    have : 3 * W * k ≤ 3 * W * n := by gcongr
    have h0 : 0 ≤ 3 * W * k := by positivity
    exact ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  have hsub : ∀ k ∈ Finset.range n, C k ⊆ S := fun k hk =>
    hS _ (hx k (Finset.mem_range.1 hk)).1 (hx k (Finset.mem_range.1 hk)).2
  have hm : ∀ k, MeasurableSet (C k) := fun k => measurableSet_recC _ _ _ _
  have hdis : ∀ j k, j ≠ k → Disjoint (C j) (C k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro w ⟨h1, h2, -, -⟩ ⟨h3, h4, -, -⟩
    have h5 : 1 ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h6 : |s * x j - s * x k| = 3 * W * |(j : ℝ) - k| := by
      have e : s * x j - s * x k = s * (3 * W * ((j : ℝ) - k)) := by simp only [x]; ring
      rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * W)]
      rcases hs with rfl | rfl <;> simp
    have h7 : |s * x j - s * x k| ≤ 2 * W := abs_le.2 ⟨by linarith, by linarith⟩
    have h8 : 3 * W * 1 ≤ 3 * W * |(j : ℝ) - k| := by gcongr
    linarith
  obtain ⟨k, hk, h1, h2⟩ := pigeon hn hE hG (fun k => measureReal_nonneg)
    (fun k => setIntegral_nonneg (hm k) fun w _ => hd0 w)
    ((sum_measure_le μ (Finset.range n) hm hdis hsub).trans hμ)
    ((sum_integral_le (Finset.range n) hd0 hd hm (fun j _ k _ => hdis j k) hsub).trans hdG)
  have key {z : ℝ} (hz : 0 < z) : 2 * z / n ≤ 24 * W * z / B := by
    rw [div_le_div_iff₀ hn' hB]
    calc 2 * z * B ≤ 2 * z * (12 * W * n) := by gcongr
      _ = _ := by ring
  exact ⟨x k, (hx k hk).1, (hx k hk).2, h1.trans (key hE), h2.trans (key hG)⟩

/-! ## Windows -/

variable {N : ℕ}

/-- A ball lies in the square around it. -/
theorem abs_of_mem_ball {w w₀ : ℂ} {r : ℝ} (h : w ∈ ball w₀ r) : |w.re - w₀.re| < r ∧ |w.im - w₀.im| < r := by
  rw [mem_ball, Complex.dist_eq] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - w₀)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - w₀)) h⟩

/-- **The windows of a column.** `hX3` is `ExcellentStatement` for the piece `D` and the radius `2R`. -/
theorem exists_windows {C₀ δ A L : ℝ} (D : Piece C₀ δ A L) (X : Configuration N) (F : Frame) {l R Y m η₃ ε₃ W β x y₀ : ℝ}
    {win : ℕ} (ht : 0 < tN N) (hl3 : 4 * l ^ 3 ≤ tN N) (hlL : tN N * L ≤ l) (hAL : A ≤ L) (hR : 16 ≤ R)
    (hY0 : 0 ≤ Y) (hY : 4 * Y ≤ R) (hm : 0 < m) (hηm : η₃ ≤ m) (hW : 6 * R + 10 ≤ W) (hxA : |x| + W + 2 ≤ A)
    (hy0 : 8 * R ≤ y₀) (hy1 : y₀ + win * R ≤ L - 8 * R)
    (hX3 : ∀ w₀ : ℂ, ball w₀ (3 * (2 * R) + 10) ⊆ inner A L → D.e.real (ball w₀ (3 * (2 * R) + 10)) ≤ ε₃ →
      ∃ (α : ℝ) (o : ℂ), D.Close w₀ (2 * R) α o η₃ ∧ ∀ w z : ℂ, ‖w - w₀‖ < 2 * R → gnomF F z = sph F N w →
        ‖dir6 X F (gnomF F z) - Complex.exp ((6 * α : ℝ) * Complex.I)‖ ≤ η₃)
    (he : D.e.real (col x W L) ≤ ε₃) :
    ∃ (α : Fin win → ℝ) (o : Fin win → ℂ) (bad : Finset (Fin win)),
      (∀ i : Fin win, D.Close ⟨x, y₀ - Y + ((i : ℝ) + 1 / 2) * R⟩ (2 * R) (α i) (o i) η₃) ∧
      (∀ i, i ∉ bad → |α i - β| ≤ m) ∧ bad.card * (m * R ^ 2) ≤ ∫ w in col x W L, dirDefect X F β w := by
  haveI := D.finite_e
  have hR0 : 0 < R := by linarith
  let c : Fin win → ℂ := fun i => ⟨x, y₀ - Y + ((i : ℝ) + 1 / 2) * R⟩
  have hc (i : Fin win) : 8 * R + R / 4 ≤ (c i).im ∧ (c i).im ≤ L - 8 * R - R / 2 := by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ win := by exact_mod_cast i.2
    have h2 : (((i : ℕ) : ℝ) + 1) * R ≤ win * R := by gcongr
    have h3 : 0 ≤ ((i : ℕ) : ℝ) * R := by positivity
    simp only [c]
    constructor <;> nlinarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 (le_refl |x|)
  have hbc (i : Fin win) : ball (c i) (6 * R + 10) ⊆ col x W L := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_of_mem_ball hw
    obtain ⟨h3, h4⟩ := hc i
    rw [abs_lt] at h1 h2
    have e : (c i).re = x := rfl
    rw [e] at h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbi (i : Fin win) : ball (c i) (6 * R + 10) ⊆ inner A L := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_of_mem_ball hw
    obtain ⟨h3, h4⟩ := hc i
    rw [abs_lt] at h1 h2
    have e : (c i).re = x := rfl
    rw [e] at h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h6 : 3 * (2 * R) + 10 = 6 * R + 10 := by ring
  rw [h6] at hX3
  -- X3 in every window, the angle turned next to `β`
  have hex (i : Fin win) : ∃ (α : ℝ) (o : ℂ), D.Close (c i) (2 * R) α o η₃ ∧ |α - β| ≤ π / 6 ∧
      ∀ w z : ℂ, ‖w - c i‖ < 2 * R → gnomF F z = sph F N w →
        ‖dir6 X F (gnomF F z) - Complex.exp ((6 * α : ℝ) * Complex.I)‖ ≤ η₃ := by
    obtain ⟨α, o, h1, h2⟩ := hX3 (c i) (hbi i) ((measureReal_mono (hbc i)).trans he)
    obtain ⟨k, hk⟩ := exists_near α β
    exact ⟨α + k * (π / 3), o, (close_turn D _ _ _ _ _ k).2 h1, hk, by rwa [exp_six_turn]⟩
  choose α o h1 h2 h3 using hex
  refine ⟨α, o, Finset.univ.filter fun i => m < |α i - β|, h1, fun i hi => ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
  set bad : Finset (Fin win) := Finset.univ.filter fun i => m < |α i - β|
  have hint : IntegrableOn (dirDefect X F β) (col x W L) :=
    integrableOn_dirDefect X F β (isBounded_recC _ _ _ _).measure_lt_top.ne
  have hsub (i : Fin win) : ball (c i) (R / 2) ⊆ col x W L := (ball_subset_ball (by linarith)).trans (hbc i)
  -- a bad window costs at least `m R²`
  have hlow (i : Fin win) (hi : i ∈ bad) : m * R ^ 2 ≤ ∫ w in ball (c i) (R / 2), dirDefect X F β w := by
    have hfar := exp_six_far (Finset.mem_filter.1 hi).2 (h2 i)
    have hpt : ∀ w ∈ ball (c i) (R / 2), 2 * m ≤ dirDefect X F β w := by
      intro w hw
      have hwi := hbi i (ball_subset_ball (by linarith) hw)
      have hA0 : 0 ≤ A := by linarith [abs_nonneg x]
      have b1 : |tN N * w.re| ≤ l := by
        rw [abs_mul, abs_of_pos ht]
        refine le_trans ?_ hlL
        gcongr
        exact abs_le.2 ⟨by linarith [hwi.1], by linarith [hwi.2.1]⟩
      have b2 : |tN N * w.im| ≤ l := by
        rw [abs_mul, abs_of_pos ht]
        refine le_trans ?_ hlL
        gcongr
        exact abs_le.2 ⟨by linarith [hwi.2.2.1], by linarith [hwi.2.2.2]⟩
      obtain ⟨w', hw', hsph⟩ := exists_sph_near F ht hl3 b1 b2
      have hn : ‖w' - c i‖ < 2 * R := by
        have : ‖w - c i‖ < R / 2 := by rwa [mem_ball, Complex.dist_eq] at hw
        calc ‖w' - c i‖ = ‖(w' - w) + (w - c i)‖ := by congr 1; ring
          _ ≤ ‖w' - w‖ + ‖w - c i‖ := norm_add_le _ _
          _ < _ := by linarith
      have h4 := h3 i w' _ hn hsph
      have h5 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp ((6 * α i : ℝ) * Complex.I))
        (dir6 X F (gnomF F ((tN N : ℂ) * w))) (Complex.exp ((6 * β : ℝ) * Complex.I))
      rw [norm_sub_rev (Complex.exp ((6 * α i : ℝ) * Complex.I)) (dir6 X F _)] at h5
      unfold dirDefect
      linarith
    have hv : volume.real (ball (c i) (R / 2)) = π * (R / 2) ^ 2 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    have h7 := setIntegral_mono_on (μ := volume) (f := fun _ => 2 * m) (integrableOn_const measure_ball_lt_top.ne)
      (hint.mono_set (hsub i)) measurableSet_ball hpt
    rw [setIntegral_const, hv, smul_eq_mul] at h7
    refine le_trans ?_ h7
    have h8 : 0 ≤ m * R ^ 2 := by positivity
    nlinarith [pi_gt_three]
  have hdis : ∀ i ∈ bad, ∀ j ∈ bad, i ≠ j → Disjoint (ball (c i) (R / 2)) (ball (c j) (R / 2)) := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    have h5 : 1 ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| := Int.one_le_abs (by have := Fin.val_ne_of_ne hij; omega)
      exact_mod_cast this
    rw [Complex.dist_eq]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have e : (c i - c j).im = (((i : ℕ) : ℝ) - (j : ℕ)) * R := by simp only [c, Complex.sub_im]; ring
    rw [e, abs_mul, abs_of_pos hR0]
    nlinarith
  calc (bad.card : ℝ) * (m * R ^ 2) = ∑ _i ∈ bad, m * R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, ∫ w in ball (c i) (R / 2), dirDefect X F β w := Finset.sum_le_sum hlow
    _ ≤ _ := sum_integral_le bad (dirDefect_nonneg X F β) hint (fun _ => measurableSet_ball) hdis fun i _ => hsub i

/-! ## Rows -/

/-- **Choice of the two rows** `y₀` and `y₀ + H`: `r` is the function of X2, `Q` its bound. -/
theorem exists_row (μ : Measure ℂ) [IsFiniteMeasure μ] {r : ℝ → ℝ} (hr0 : ∀ y, 0 ≤ r y) {A L κ Y b H E Q : ℝ}
    (hκL : 40 * Y ≤ κ * L) (hY : 1 ≤ Y) (hE : 0 < E) (hQ : 0 < Q) (hμ : μ.real (recC (-A) A 0 L) ≤ E)
    (hr : ∀ I : Finset ℝ, (∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → 1 ≤ |y - y'|) → (∀ y ∈ I, b ≤ y ∧ y ≤ L - b) →
      ∑ y ∈ I, r y ≤ Q)
    (hb : b ≤ κ * L / 8) (hH : 0 ≤ H) (hbY : 2 * Y ≤ b) (hHL : 3 * (κ * L) / 8 + H ≤ L - b) :
    ∃ y₀, κ * L / 8 ≤ y₀ ∧ y₀ ≤ 3 * (κ * L) / 8 ∧
      μ.real (recC (-A) A (y₀ - 2 * Y) (y₀ + 2 * Y)) + μ.real (recC (-A) A (y₀ + H - 2 * Y) (y₀ + H + 2 * Y)) ≤
        160 * Y * E / (κ * L) ∧
      r y₀ + r (y₀ + H) ≤ 160 * Y * Q / (κ * L) := by
  have hY0 : 0 < Y := by linarith
  have hκL0 : 0 < κ * L := by linarith
  obtain ⟨n, hn, hn1, hn2⟩ := exists_steps (x := κ * L / (20 * Y)) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)] at hn1
  have hn3 : κ * L ≤ 40 * Y * n := by
    rw [div_div, div_le_iff₀ (by positivity)] at hn2; linarith
  let y : ℕ → ℝ := fun k => κ * L / 8 + 5 * Y * k
  have hy (k : ℕ) (hk : k < n) : κ * L / 8 ≤ y k ∧ y k ≤ 3 * (κ * L) / 8 := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    have : 5 * Y * k ≤ 5 * Y * n := by gcongr
    have h0 : 0 ≤ 5 * Y * k := by positivity
    exact ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  have hsep : ∀ j k : ℕ, j ≠ k → 5 * Y ≤ |y j - y k| := by
    intro j k hjk
    have h5 : 1 ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have e : y j - y k = 5 * Y * ((j : ℝ) - k) := by simp only [y]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 5 * Y)]
    nlinarith
  -- one of the two rows, shifted by `v ∈ {0, H}`
  have hstrip (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ H) :
      ∑ k ∈ Finset.range n, μ.real (recC (-A) A (y k + v - 2 * Y) (y k + v + 2 * Y)) ≤ E := by
    refine (sum_measure_le μ (Finset.range n) (fun k => measurableSet_recC _ _ _ _) ?_ ?_).trans hμ
    · intro j k hjk
      rw [Set.disjoint_left]
      rintro w ⟨-, -, h1, h2⟩ ⟨-, -, h3, h4⟩
      have h5 : |y j - y k| ≤ 4 * Y := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [hsep j k hjk]
    · rintro k hk w ⟨h1, h2, h3, h4⟩
      obtain ⟨h5, h6⟩ := hy k (Finset.mem_range.1 hk)
      exact ⟨h1, h2, by linarith, by linarith⟩
  have hrow (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ H) : ∑ k ∈ Finset.range n, r (y k + v) ≤ Q := by
    have hinj : ∀ j k : ℕ, y j + v = y k + v → j = k := by
      intro j k h
      by_contra hjk
      have := hsep j k hjk
      rw [show y j - y k = 0 by linarith, abs_zero] at this
      linarith
    rw [← Finset.sum_image (s := Finset.range n) (g := fun k => y k + v) (f := r) fun j _ k _ h => hinj j k h]
    refine hr _ ?_ ?_
    · intro z hz z' hz' hne
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz'
      have := hsep j k fun h => hne (by rw [h])
      rw [add_sub_add_right_eq_sub]
      linarith
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h5, h6⟩ := hy k (Finset.mem_range.1 hk)
      exact ⟨by linarith, by linarith⟩
  have a1 := hstrip 0 le_rfl hH
  have a2 := hstrip H hH le_rfl
  have a3 := hrow 0 le_rfl hH
  have a4 := hrow H hH le_rfl
  simp only [add_zero] at a1 a3
  obtain ⟨k, hk, h1, h2⟩ := pigeon hn (F := 2 * E) (G := 2 * Q) (by positivity) (by positivity)
    (f := fun k => μ.real (recC (-A) A (y k - 2 * Y) (y k + 2 * Y)) +
      μ.real (recC (-A) A (y k + H - 2 * Y) (y k + H + 2 * Y)))
    (g := fun k => r (y k) + r (y k + H)) (fun k => add_nonneg measureReal_nonneg measureReal_nonneg)
    (fun k => add_nonneg (hr0 _) (hr0 _)) (by rw [Finset.sum_add_distrib]; linarith)
    (by rw [Finset.sum_add_distrib]; linarith)
  have key {z : ℝ} (hz : 0 < z) : 2 * (2 * z) / n ≤ 160 * Y * z / (κ * L) := by
    rw [div_le_div_iff₀ hn' hκL0]
    calc 2 * (2 * z) * (κ * L) ≤ 2 * (2 * z) * (40 * Y * n) := by gcongr
      _ = _ := by ring
  exact ⟨y k, (hy k hk).1, (hy k hk).2, h1.trans (key hE), h2.trans (key hQ)⟩

end Paper3.SqrtLimit.X.CutsAux
