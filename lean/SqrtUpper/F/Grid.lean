/-
Node F, step 4: the dyadic grids `𝒢_j` (cubes of side `2^j ρ`) and the sweep function.

* `cube ρ j y = (⌊y_c / (2^j ρ)⌋)_c` is the cube of `𝒢_j` containing `y`; cubes are nested
  (`cube_eq_of_le`), have diameter `≤ 2 · 2^j ρ` (`dist_le_of_cube_eq`), and a set of diameter
  `≤ c₀ 2^j ρ` meets at most `(2M + 1)³` of them, `M = ⌈c₀⌉ + 1` (`exists_cubes_of_coveredBy`).
* `sweep ρ I y = 3 · key(y) + height(y)`, where `key` lists the cubes of `y` at the levels
  `I, I−1, …, 0` as base-`R` digits, most significant first. Every cube of `𝒢_j`, `j ≤ I`, is
  convex for the order of `sweep` (`cube_eq_of_sweep_between`).
-/
import SqrtUpper.F.Sphere
import SqrtUpper.F.Order

noncomputable section
open MeasureTheory Set Metric Real Finset

namespace Paper3.SqrtUpper.F

open SphericalLogEnergy

/-- The cube of `𝒢_j` (side `2^j ρ`) containing `y`, as an integer vector. -/
def cube (ρ : ℝ) (j : ℕ) (y : Point) : Fin 3 → ℤ := fun c => ⌊(y : Space) c / (2 ^ j * ρ)⌋

/-- A bound for the integer coordinates of the cubes meeting `S²`. -/
def bnd (ρ : ℝ) : ℤ := ⌈1 / ρ⌉

/-- The `k`-th digit: coordinate `k % 3` of the cube of level `k / 3`, shifted to be `≥ 0`. -/
def digit (ρ : ℝ) (y : Point) (k : ℕ) : ℤ :=
  cube ρ (k / 3) y ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩ + bnd ρ

/-- The key: digits of the levels `0, …, I` in base `2 bnd + 1` (coarse levels significant). -/
def key (ρ : ℝ) (I : ℕ) (y : Point) : ℤ :=
  ∑ k ∈ range (3 * (I + 1)), (2 * bnd ρ + 1) ^ k * digit ρ y k

/-- The sweep function: the key, with ties broken by the height. -/
def sweep (ρ : ℝ) (I : ℕ) (y : Point) : ℝ := 3 * (key ρ I y : ℝ) + height y

variable {ρ : ℝ}

theorem cube_bound (hρ : 0 < ρ) (j : ℕ) (y : Point) (c : Fin 3) :
    -bnd ρ ≤ cube ρ j y c ∧ cube ρ j y c ≤ bnd ρ := by
  have hs : ρ ≤ 2 ^ j * ρ := le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
  have hspos : 0 < 2 ^ j * ρ := by positivity
  have hy := abs_coord_le y c
  have hu : |(y : Space) c / (2 ^ j * ρ)| ≤ 1 / ρ := by
    rw [abs_div, abs_of_pos hspos]
    calc |(y : Space) c| / (2 ^ j * ρ) ≤ 1 / (2 ^ j * ρ) :=
          div_le_div_of_nonneg_right hy hspos.le
      _ ≤ 1 / ρ := one_div_le_one_div_of_le hρ hs
  have hB : 1 / ρ ≤ (bnd ρ : ℝ) := Int.le_ceil _
  rw [abs_le] at hu
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · have := Int.floor_le ((y : Space) c / (2 ^ j * ρ))
    have h2 : ((cube ρ j y c : ℤ) : ℝ) ≤ ((bnd ρ : ℤ) : ℝ) := by unfold cube; linarith
    exact_mod_cast h2

theorem digit_bound (hρ : 0 < ρ) (y : Point) (k : ℕ) :
    0 ≤ digit ρ y k ∧ digit ρ y k < 2 * bnd ρ + 1 := by
  have := cube_bound hρ (k / 3) y ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩
  unfold digit
  constructor <;> linarith [this.1, this.2]

theorem key_nonneg (hρ : 0 < ρ) (I : ℕ) (y : Point) : 0 ≤ key ρ I y :=
  sum_nonneg fun k _ => mul_nonneg (pow_nonneg (by linarith [(digit_bound hρ y 0).1,
    (digit_bound hρ y 0).2]) _) (digit_bound hρ y k).1

theorem key_lt (hρ : 0 < ρ) (I : ℕ) (y : Point) :
    key ρ I y < (2 * bnd ρ + 1) ^ (3 * (I + 1)) := by
  have hR : 0 < 2 * bnd ρ + 1 := by linarith [(digit_bound hρ y 0).1, (digit_bound hρ y 0).2]
  have : key ρ I y ≤ (2 * bnd ρ + 1) ^ (3 * (I + 1)) - 1 := by
    rw [← geom_sum_mul, sum_mul]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR.le _)
    linarith [(digit_bound hρ y k).2]
  linarith

/-- Cubes are nested: `cube (j + d) = cube j / 2^d`. -/
theorem cube_add (j d : ℕ) (y : Point) (c : Fin 3) :
    cube ρ (j + d) y c = cube ρ j y c / (2 ^ d : ℕ) := by
  unfold cube
  rw [← Int.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem cube_eq_of_le {j i : ℕ} (hji : j ≤ i) {x y : Point}
    (h : cube ρ j x = cube ρ j y) : cube ρ i x = cube ρ i y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  funext c
  rw [cube_add, cube_add, h]

theorem key_le_of_sweep_le (I : ℕ) {x z : Point}
    (h : sweep ρ I x ≤ sweep ρ I z) : key ρ I x ≤ key ρ I z := by
  unfold sweep at h
  have hx := abs_le.mp (abs_height_le x)
  have hz := abs_le.mp (abs_height_le z)
  have : ((key ρ I x - key ρ I z : ℤ) : ℝ) < 1 := by push_cast; linarith
  have : key ρ I x - key ρ I z < 1 := by exact_mod_cast this
  omega

/-- **Convexity of the cubes for the sweep order.** -/
theorem cube_eq_of_sweep_between (hρ : 0 < ρ) {I j : ℕ} (hj : j ≤ I) {x y z : Point}
    (hxy : cube ρ j x = cube ρ j y) (hxz : sweep ρ I x ≤ sweep ρ I z)
    (hzy : sweep ρ I z ≤ sweep ρ I y) : cube ρ j z = cube ρ j x := by
  set n := 3 * (I + 1)
  have hkxz := key_le_of_sweep_le I hxz
  have hkzy := key_le_of_sweep_le I hzy
  -- `x` and `y` have the same digits at the positions `≥ 3j`
  have hdxy : ∀ k, 3 * j ≤ k → digit ρ x k = digit ρ y k := by
    intro k hk
    unfold digit
    rw [cube_eq_of_le (show j ≤ k / 3 by omega) hxy]
  have hmain : ∀ m, m ≤ n - 3 * j → ∀ k, n - m ≤ k → k < n → digit ρ z k = digit ρ x k := by
    intro m
    induction m with
    | zero => intro _ k hk hkn; omega
    | succ m ih =>
      intro hm k hk hkn
      rcases (show n - m ≤ k ∨ k = n - (m + 1) by omega) with h | h
      · exact ih (by omega) k h hkn
      · have habove : ∀ i, k < i → i < n → digit ρ z i = digit ρ x i :=
          fun i hi hin => ih (by omega) i (by omega) hin
        have h1 : digit ρ x k ≤ digit ρ z k :=
          digit_le_of_key_le hkn (digit_bound hρ x) (digit_bound hρ z)
            (fun i hi hin => (habove i hi hin).symm) hkxz
        have h2 : digit ρ z k ≤ digit ρ y k :=
          digit_le_of_key_le hkn (digit_bound hρ z) (digit_bound hρ y)
            (fun i hi hin => by rw [habove i hi hin, hdxy i (by omega)]) hkzy
        rw [← hdxy k (by omega)] at h2
        exact le_antisymm h2 h1
  funext c
  have hk := hmain (n - 3 * j) le_rfl (3 * j + c) (by omega) (by omega)
  unfold digit at hk
  have h3 : (3 * j + c) / 3 = j := by omega
  have hc : (⟨(3 * j + (c : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := by
    ext; simp only; omega
  simp only [h3, hc, add_left_inj] at hk
  exact hk

/-- Two points of one cube of `𝒢_j` are at distance `≤ 2 · 2^j ρ`. -/
theorem dist_le_of_cube_eq (hρ : 0 < ρ) {j : ℕ} {x y : Point} (h : cube ρ j x = cube ρ j y) :
    dist x y ≤ 2 * (2 ^ j * ρ) := by
  set s := 2 ^ j * ρ
  have hs : 0 < s := by positivity
  have hc : ∀ c, ((x : Space) c - (y : Space) c) ^ 2 ≤ s ^ 2 := by
    intro c
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h c)
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  rw [show 2 * s = √((2 * s) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  simp only [Real.dist_eq, sq_abs, Fin.sum_univ_three]
  nlinarith [hc 0, hc 1, hc 2]

/-- A set of diameter `≤ c₀ 2^j ρ` sees cube coordinates within `M = ⌈c₀⌉ + 1` of each other. -/
theorem cube_sub_le (hρ : 0 < ρ) {j : ℕ} {c₀ : ℝ} {x z : Point}
    (h : dist x z ≤ c₀ * 2 ^ j * ρ) (c : Fin 3) :
    cube ρ j z c - ((⌈c₀⌉₊ : ℕ) + 1 : ℤ) ≤ cube ρ j x c ∧
      cube ρ j x c ≤ cube ρ j z c + ((⌈c₀⌉₊ : ℕ) + 1 : ℤ) := by
  set s := 2 ^ j * ρ
  have hs : 0 < s := by positivity
  have hd : |(x : Space) c / s - (z : Space) c / s| ≤ c₀ := by
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact (abs_coord_sub_le x z c).trans (by rw [mul_assoc] at h; exact h)
  rw [abs_le] at hd
  have hC : c₀ ≤ (⌈c₀⌉₊ : ℝ) := Nat.le_ceil c₀
  have fx := Int.floor_le ((x : Space) c / s)
  have fx' := Int.lt_floor_add_one ((x : Space) c / s)
  have fz := Int.floor_le ((z : Space) c / s)
  have fz' := Int.lt_floor_add_one ((z : Space) c / s)
  unfold cube
  constructor
  · have : ((⌊(z : Space) c / s⌋ - ((⌈c₀⌉₊ : ℕ) + 1 : ℤ) : ℤ) : ℝ) < ⌊(x : Space) c / s⌋ + 1 := by
      push_cast; linarith
    exact Int.le_of_lt_add_one (by exact_mod_cast this)
  · have : ((⌊(x : Space) c / s⌋ : ℤ) : ℝ) < ⌊(z : Space) c / s⌋ + ((⌈c₀⌉₊ : ℕ) + 1 : ℤ) + 1 := by
      push_cast; linarith
    exact Int.le_of_lt_add_one (by exact_mod_cast this)

/-- **Cubes met by a covered set.** If `P` is covered by `n` sets of diameter `≤ c₀ 2^j ρ`, the
cubes of `𝒢_j` meeting `P` are among `(2M + 1)³ n` cubes. -/
theorem exists_cubes_of_coveredBy (hρ : 0 < ρ) {j : ℕ} {c₀ n : ℝ} {P : Set Point}
    (h : CoveredBy P (c₀ * 2 ^ j * ρ) n) :
    ∃ Z : Finset (Fin 3 → ℤ), (∀ x ∈ P, cube ρ j x ∈ Z) ∧
      (Z.card : ℝ) ≤ (2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1 : ℕ) ^ 3 * n := by
  classical
  obtain ⟨kc, S, hcov, hdiam, hkn⟩ := h
  set M : ℤ := ((⌈c₀⌉₊ : ℕ) + 1 : ℤ)
  let box : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) :=
    fun t => Fintype.piFinset fun c => Icc (t c - M) (t c + M)
  have hbox : ∀ t, (box t).card = (2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1 : ℕ) ^ 3 := by
    intro t
    have hI : ∀ c, (Finset.Icc (t c - M) (t c + M)).card = 2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1 := by
      intro c
      rw [Int.card_Icc]
      simp only [M]
      omega
    simp only [box, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl (fun c _ => hI c)]
    simp
  refine ⟨univ.biUnion fun m : Fin kc => if hm : (S m).Nonempty then box (cube ρ j hm.some)
    else ∅, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hcov hx)
    have hne : (S m).Nonempty := ⟨x, hm⟩
    refine mem_biUnion.mpr ⟨m, mem_univ _, ?_⟩
    rw [dif_pos hne]
    refine Fintype.mem_piFinset.mpr fun c => mem_Icc.mpr ?_
    have hd : dist x hne.some ≤ c₀ * 2 ^ j * ρ :=
      (dist_le_diam_of_mem (isBounded_point _) hm hne.some_mem).trans (hdiam m)
    exact cube_sub_le hρ hd c
  · have hcard : (univ.biUnion fun m : Fin kc => if hm : (S m).Nonempty then
        box (cube ρ j hm.some) else ∅).card ≤ kc * (2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1) ^ 3 := by
      refine (card_biUnion_le).trans ?_
      calc ∑ m : Fin kc, (if hm : (S m).Nonempty then box (cube ρ j hm.some) else ∅).card
          ≤ ∑ _m : Fin kc, (2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1) ^ 3 := by
            refine sum_le_sum fun m _ => ?_
            split_ifs
            · rw [hbox]
            · simp
        _ = kc * (2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1) ^ 3 := by simp
    have hcard' : ((univ.biUnion fun m : Fin kc => if hm : (S m).Nonempty then
        box (cube ρ j hm.some) else ∅).card : ℝ) ≤ kc * ((2 * ((⌈c₀⌉₊ : ℕ) + 1) + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hcard
    refine hcard'.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hkn (by positivity)

theorem measurable_sweep (ρ : ℝ) (I : ℕ) : Measurable (sweep ρ I) := by
  have hcoord : ∀ (j : ℕ) (c : Fin 3), Measurable fun y : Point => ((cube ρ j y c : ℤ) : ℝ) := by
    intro j c
    have hc : Continuous fun y : Point => (y : Space) c / (2 ^ j * ρ) := by fun_prop
    exact (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp hc.measurable.floor
  have hkey : Measurable fun y : Point => ((key ρ I y : ℤ) : ℝ) := by
    simp only [key, digit, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow]
    exact Finset.measurable_sum _ fun k _ =>
      ((hcoord _ _).add measurable_const).const_mul _
  exact (hkey.const_mul 3).add continuous_height.measurable

/-- The sweep takes each value on a null set. -/
theorem measure_sweep_eq (ρ : ℝ) (I : ℕ) (t : ℝ) : σ (sweep ρ I ⁻¹' {t}) = 0 := by
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null fun m : ℤ =>
    measure_height_eq (t - 3 * m))
  refine mem_iUnion.mpr ⟨key ρ I y, ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sweep] at hy
  simp only [mem_setOf_eq]
  linarith

theorem sweep_bounds (hρ : 0 < ρ) (I : ℕ) (y : Point) :
    -2 < sweep ρ I y ∧ sweep ρ I y ≤ 3 * ((2 * bnd ρ + 1 : ℤ) : ℝ) ^ (3 * (I + 1)) + 1 := by
  have h0 : (0 : ℝ) ≤ key ρ I y := by exact_mod_cast key_nonneg hρ I y
  have h1 : ((key ρ I y : ℤ) : ℝ) ≤ ((2 * bnd ρ + 1 : ℤ) : ℝ) ^ (3 * (I + 1)) := by
    exact_mod_cast (key_lt hρ I y).le
  have hh := abs_le.mp (abs_height_le y)
  unfold sweep
  constructor <;> linarith

open Classical in
/-- **Diameter of a piece.** If a set is split by the grids `𝒢_j` exactly at `b` levels
`j ≤ I` (and `1 < 2^I ρ`), its diameter is at most `2^{b+1} ρ`. -/
theorem diam_le_pow_bad (hρ : 0 < ρ) {I : ℕ} (hI : 1 < 2 ^ I * ρ) (E : Set Point) :
    diam E ≤ 2 ^ (((range (I + 1)).filter fun j =>
      ∃ x ∈ E, ∃ y ∈ E, cube ρ j x ≠ cube ρ j y).card + 1) * ρ := by
  set b := ((range (I + 1)).filter fun j => ∃ x ∈ E, ∃ y ∈ E, cube ρ j x ≠ cube ρ j y).card
  by_cases h : ∃ j, j ≤ I ∧ ¬ ∃ x ∈ E, ∃ y ∈ E, cube ρ j x ≠ cube ρ j y
  · have hj0 := Nat.find_spec h
    have hmin : ∀ j < Nat.find h, ∃ x ∈ E, ∃ y ∈ E, cube ρ j x ≠ cube ρ j y := by
      intro j hj
      have := Nat.find_min h hj
      by_contra hc
      exact this ⟨by omega, hc⟩
    have hb : Nat.find h ≤ b := by
      have hsub : range (Nat.find h) ⊆ (range (I + 1)).filter fun j =>
          ∃ x ∈ E, ∃ y ∈ E, cube ρ j x ≠ cube ρ j y := by
        intro j hj
        rw [Finset.mem_range] at hj
        exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmin j hj⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    refine (diam_le_of_forall_dist_le (C := 2 * (2 ^ Nat.find h * ρ)) (by positivity)
      fun x hx y hy => ?_).trans ?_
    · by_contra hne
      exact hj0.2 ⟨x, hx, y, hy, fun he => hne (dist_le_of_cube_eq hρ he)⟩
    · rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hρ.le
  · push Not at h
    have hb : b = I + 1 := by
      simp only [b]
      rw [filter_true_of_mem fun j hj => h j (by rw [Finset.mem_range] at hj; omega), card_range]
    rw [hb]
    calc diam E ≤ 2 := diam_le_two E
      _ ≤ 2 ^ (I + 1 + 1) * ρ := by
        rw [pow_succ, pow_succ]
        nlinarith

end Paper3.SqrtUpper.F
