import SqrtUpper.Statements
import LowerBound.S3Caps
import SphericalCellArea

/-!
# Tools for the atlas: measure-theoretic tools on `S²`

* a Lipschitz curve in `S²` is `σ`-null (`null_curve`);
* a set whose `c/2`-thickening has area `≤ M` is covered by `M/(π(c/2)²)` sets of diameter
  `≤ 2c` (maximal separated family).
-/

noncomputable section

open Real MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy

theorem σ_ball {x : Point} {c : ℝ} (hc0 : 0 < c) (hc2 : c ≤ 2) : σ.real (ball x c) = π * c ^ 2 :=
  SphericalLogEnergy.Strain.sphereArea_ball pole x hc0 hc2

/-! ## Null curves -/

/-- The image of a Lipschitz map `[−R, R] → S²` is `σ`-null. -/
theorem null_curve (g : ℝ → Space) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hS : ∀ t ∈ Icc (-R) R, ‖g t‖ = 1)
    (hg : ∀ t ∈ Icc (-R) R, ∀ t' ∈ Icc (-R) R, ‖g t - g t'‖ ≤ L * |t - t'|) :
    σ {y : Point | ∃ t ∈ Icc (-R) R, g t = y} = 0 := by
  classical
  set T := {y : Point | ∃ t ∈ Icc (-R) R, g t = y}
  set K := (L + 1) * (R + 1)
  have hK : 0 < K := by positivity
  -- the bound at step `n`
  have hstep : ∀ n : ℕ, K ≤ n → σ.real T ≤ 3 * π * K ^ 2 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hK hn
    set h := (R + 1) / n with hh
    have hh0 : 0 < h := by positivity
    set r := (L + 1) * h with hr
    have hr0 : 0 < r := by positivity
    have hr2 : r ≤ 2 := by
      rw [hr, hh, ← mul_div_assoc, div_le_iff₀ hn0]; linarith
    let tj : ℕ → ℝ := fun j => -R + j * h
    let cj : ℕ → Point := fun j =>
      if hj : tj j ∈ Icc (-R) R then ⟨g (tj j), by simpa using hS _ hj⟩ else pole
    have hcov : T ⊆ ⋃ j ∈ Finset.range (2 * n + 1), ball (cj j) r := by
      rintro y ⟨t, ht, hty⟩
      set j := ⌊(t + R) / h⌋₊
      have hj1 : (j : ℝ) ≤ (t + R) / h := Nat.floor_le (div_nonneg (by linarith [ht.1]) hh0.le)
      have hj2 : (t + R) / h < j + 1 := Nat.lt_floor_add_one _
      have htj : tj j ∈ Icc (-R) R := by
        constructor
        · simp only [tj]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        · simp only [tj]
          have := (le_div_iff₀ hh0).mp hj1
          linarith [ht.2]
      have hjr : j < 2 * n + 1 := by
        have h1 : (t + R) / h ≤ 2 * R / h := div_le_div_of_nonneg_right (by linarith [ht.2]) hh0.le
        have h2 : 2 * R / h < 2 * n := by
          rw [hh, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        have : (j : ℝ) < 2 * n + 1 := by linarith
        exact_mod_cast this
      refine Set.mem_biUnion (Finset.mem_range.mpr hjr) ?_
      rw [mem_ball, Subtype.dist_eq]
      simp only [cj, dif_pos htj]
      rw [dist_eq_norm, ← hty]
      have hd : |t - tj j| < h := by
        rw [abs_lt]; simp only [tj]
        have a1 := (le_div_iff₀ hh0).mp hj1
        have a2 := (div_lt_iff₀ hh0).mp hj2
        constructor <;> nlinarith
      calc ‖g t - g (tj j)‖ ≤ L * |t - tj j| := hg t ht _ htj
        _ ≤ L * h := mul_le_mul_of_nonneg_left hd.le hL
        _ < r := by rw [hr]; nlinarith
    calc σ.real T ≤ σ.real (⋃ j ∈ Finset.range (2 * n + 1), ball (cj j) r) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.range (2 * n + 1), σ.real (ball (cj j) r) :=
          measureReal_biUnion_finset_le _ _
      _ = (2 * n + 1) * (π * r ^ 2) := by
          rw [Finset.sum_congr rfl fun j _ => σ_ball hr0 hr2]; simp
      _ ≤ 3 * π * K ^ 2 / n := by
          rw [le_div_iff₀ hn0, hr, hh]
          have hn1 : (1 : ℝ) ≤ n := le_trans (by nlinarith) hn
          field_simp
          have hπ := pi_pos
          nlinarith [mul_pos hπ (sq_pos_of_pos hK)]
  have hlim : Tendsto (fun n : ℕ => 3 * π * K ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h0 : σ.real T ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨⌈K⌉₊, fun n hn => hstep n
      ((Nat.le_ceil K).trans (by exact_mod_cast hn))⟩)
  have := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp this

/-! ## Bands -/

theorem norm_point (x : Point) : ‖(x : Space)‖ = 1 := by simp

/-! ## Covering numbers from areas -/

/-- If the `c/2`-thickening of `P` has area at most `M`, then `P` is covered by at most
`M/(π(c/2)²)` sets of diameter `≤ 2c` (balls around a maximal `c`-separated subset). -/
theorem coveredBy_of_thickening {P : Set Point} {c M : ℝ} (hc0 : 0 < c) (hc2 : c ≤ 2)
    (hM : σ.real (thickening (c / 2) P) ≤ M) : CoveredBy P (2 * c) (M / (π * (c / 2) ^ 2)) := by
  classical
  have hπc : 0 < π * (c / 2) ^ 2 := by positivity
  -- packing bound
  have hpack : ∀ Y : Finset Point, (Y : Set Point) ⊆ P → Strain.ChordSep c Y →
      (Y.card : ℝ) * (π * (c / 2) ^ 2) ≤ M := by
    intro Y hYP hY
    have hd : (Y : Set Point).PairwiseDisjoint (fun y => ball y (c / 2)) := by
      intro y hy y' hy' hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz hz'
      have h1 := hY y hy y' hy' hne
      have h2 := dist_triangle y z y'
      rw [mem_ball] at hz hz'
      rw [dist_comm] at hz
      linarith
    have h := measureReal_biUnion_finset (μ := σ) hd (fun y _ => measurableSet_ball)
    have hsub : (⋃ y ∈ Y, ball y (c / 2)) ⊆ thickening (c / 2) P :=
      iUnion₂_subset fun y hy => ball_subset_thickening (hYP hy) _
    have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans hM
    rw [h, Finset.sum_congr rfl (fun y _ => σ_ball (x := y) (by positivity) (by linarith))] at hle
    simpa [Finset.sum_const] using hle
  set B : ℕ := ⌊M / (π * (c / 2) ^ 2)⌋₊
  have hB : ∀ Y : Finset Point, (Y : Set Point) ⊆ P → Strain.ChordSep c Y → Y.card ≤ B := by
    intro Y hYP hY
    apply Nat.le_floor
    rw [le_div_iff₀ hπc]
    exact hpack Y hYP hY
  let Q : ℕ → Prop := fun n => ∃ Y : Finset Point, (Y : Set Point) ⊆ P ∧ Strain.ChordSep c Y ∧
    Y.card = n
  have hQ0 : Q 0 := ⟨∅, by simp, fun y hy => by simp at hy, rfl⟩
  obtain ⟨Y, hYP, hY, hcard⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le B) hQ0
  have hmax : ∀ x ∈ P, ∃ y ∈ Y, dist x y < c := by
    intro x hxP
    by_contra hx
    simp only [not_exists, not_and, not_lt] at hx
    have hxY : x ∉ Y := fun hm => by
      have := hx x hm; rw [dist_self] at this; linarith
    have hY' : Strain.ChordSep c (insert x Y) := by
      intro y hy y' hy' hne
      rw [Finset.mem_insert] at hy hy'
      rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
      · exact absurd rfl hne
      · exact hx y' hy'
      · rw [dist_comm]; exact hx y hy
      · exact hY y hy y' hy' hne
    have hYP' : ((insert x Y : Finset Point) : Set Point) ⊆ P := by
      rw [Finset.coe_insert]; exact insert_subset hxP hYP
    have h1 : (insert x Y).card = Y.card + 1 := Finset.card_insert_of_notMem hxY
    have h2 : Y.card + 1 ≤ Nat.findGreatest Q B :=
      Nat.le_findGreatest (h1 ▸ hB _ hYP' hY') ⟨_, hYP', hY', h1⟩
    omega
  refine ⟨Y.card, fun j => ball (Y.equivFin.symm j : Point) c, ?_, fun j => diam_ball hc0.le, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hd⟩ := hmax x hx
    refine mem_iUnion.mpr ⟨Y.equivFin ⟨y, hy⟩, ?_⟩
    simp [hd]
  · rw [le_div_iff₀ hπc]; exact hpack Y hYP hY

end Paper3.SqrtUpper.P1
