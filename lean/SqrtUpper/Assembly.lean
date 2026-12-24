import SqrtUpper.Statements
import UpperBound.Upper70
import Proof.Bridge

/-!
# Paper 3, upper bound: assembly from the nodes

`Paper3.upperTarget_of_nodes` (Theorem W: `D_N ≤ C √N`), proved from the node statements of
`SqrtUpper/Statements.lean`: `NodeH → NodeC → NodeE → NodeF → NodeW → NodeA → Paper3.UpperTarget`.

It goes through `core_bound` (Step 3): for a packing of strained hexagons with
`s ≤ s_*` whose leftover region has covering numbers `n_i`,
`2(V*_N − A_N) ≤ C_C Σ (s² + o) + |½ log(2/√3) − e_hex| · K + C_F Σ_{i≤I} (i+1) n_i`, `K ≤ C_F n_0`.
Small `N` are covered by paper 2, `D_N ≤ 70 N^{2/3}` (`Paper2.upper_all_70`).
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset

namespace Paper3.SqrtUpper

open SphericalLogEnergy

/-! ## Elementary facts -/

/-- `κ₀ = 8π/√3`, so that `ρ_N² = κ₀/N`. -/
def kappa0 : ℝ := 8 * π / √3

theorem kappa0_pos : 0 < kappa0 := by unfold kappa0; positivity

theorem cellArea_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cellArea N := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold cellArea; positivity

theorem rhoN_eq {N : ℕ} : rhoN N = √kappa0 / √(N : ℝ) := by
  unfold rhoN rhoOf cellArea kappa0
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg N)]
  congr 1
  ring

theorem rhoN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < rhoN N := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [rhoN_eq]
  exact div_pos (Real.sqrt_pos.2 kappa0_pos) (Real.sqrt_pos.2 this)

theorem log_rhoN {N : ℕ} (hN : 2 ≤ N) :
    log (rhoN N) = log (cellArea N) / 2 + log (2 / √3) / 2 := by
  have hA := cellArea_pos hN
  unfold rhoN rhoOf
  rw [Real.log_sqrt (by positivity), show 2 * cellArea N / √3 = cellArea N * (2 / √3) by ring,
    Real.log_mul hA.ne' (by positivity)]
  ring

theorem log_cellArea {N : ℕ} (hN : 2 ≤ N) : log (cellArea N) = log (4 * π) - log N := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold cellArea
  rw [Real.log_div (by positivity) this.ne']

theorem eHex_eq (hH : NodeH) : eHex = Smale7.ErrorControl.RouteA.CBHS - log (4 * π) / 2 :=
  hH.limUnder_eq

theorem sigma_univ : σ.real Set.univ = 4 * π := sphereArea_total pole

/-- `Σ_{i<n} (i+1) xⁱ ≤ 1/(1−x)²` for `0 ≤ x < 1`. -/
theorem sum_weighted_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) * x ^ i ≤ 1 / (1 - x) ^ 2 := by
  have key : ∀ n : ℕ, (∑ i ∈ range n, ((i : ℝ) + 1) * x ^ i) * (1 - x) ^ 2 =
      1 - ((n : ℝ) + 1) * x ^ n + n * x ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      push_cast
      ring
  have hpos : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
  rw [le_div_iff₀ hpos, key]
  have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
  have h1 : (n : ℝ) * x ^ (n + 1) ≤ ((n : ℝ) + 1) * x ^ n := by
    have : (n : ℝ) * x ^ (n + 1) = (n * x ^ n) * x := by ring
    rw [this]
    have h2 : (n : ℝ) * x ^ n * x ≤ n * x ^ n * 1 :=
      mul_le_mul_of_nonneg_left hx1.le (by positivity)
    nlinarith
  linarith

/-- The top level `I`: `2^I ρ > 1`, and `2^i ρ ≤ 2` for all `i ≤ I` (if `0 < ρ ≤ 1`). -/
theorem exists_top_level {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    ∃ I : ℕ, 1 < 2 ^ I * ρ ∧ ∀ i ≤ I, 2 ^ i * ρ ≤ 2 := by
  classical
  have hex : ∃ I : ℕ, 1 < 2 ^ I * ρ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ρ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_lt_iff₀ h0).1 hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  rcases lt_or_eq_of_le hi with hlt | heq
  · have := not_lt.1 (Nat.find_min hex hlt)
    linarith
  · have hne : Nat.find hex ≠ 0 := by
      intro h0'
      have := Nat.find_spec hex
      rw [h0'] at this
      simp at this
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmin := not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [heq, hk, pow_succ]
    have : (2 : ℝ) ^ k * 2 * ρ = 2 * (2 ^ k * ρ) := by ring
    linarith

/-! ## The common core: energy of a packing (Step 3) -/

/-- **Core bound.** Nodes E, H, C and F applied to a packing of strained hexagons. -/
theorem core_bound (hH : NodeH) (hE : NodeE) {s₀ CC : ℝ}
    (hC : ∀ A : ℝ, 0 < A → ∀ c : CellChart A, c.s ≤ s₀ →
      ∃ cell : RegularCell A, cell.D = c.image ∧
        cell.W ≤ eHex + log A / 2 + CC * (c.s ^ 2 + c.o))
    {c₀ CF : ℝ}
    (hF : ∀ N : ℕ, 2 ≤ N → ∀ P : Set Point, MeasurableSet P →
      ∀ K : ℕ, σ.real P = K * cellArea N → ∀ I : ℕ, 1 < 2 ^ I * rhoN N → ∀ n : ℕ → ℝ,
      (∀ i ≤ I, CoveredBy P (c₀ * 2 ^ i * rhoN N) (n i)) →
      ∃ E : Fin K → Set Point,
        (∀ k, MeasurableSet (E k) ∧ E k ⊆ P ∧ σ.real (E k) = cellArea N) ∧
        (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) ∧
        (K : ℝ) ≤ CF * n 0 ∧
        ∑ k, (log (diam (E k)) - log (rhoN N)) ≤
          CF * ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * n i)
    {N : ℕ} (hN : 2 ≤ N) (pk : CellPacking (cellArea N)) (hs : ∀ j, (pk.chart j).s ≤ s₀)
    (I : ℕ) (hI : 1 < 2 ^ I * rhoN N) (n : ℕ → ℝ)
    (hcov : ∀ i ≤ I, CoveredBy pk.rest (c₀ * 2 ^ i * rhoN N) (n i)) :
    pk.m ≤ N ∧
    2 * (Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N) ≤
      CC * ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) +
      |log (2 / √3) / 2 - eHex| * (CF * n 0) +
      CF * ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * n i := by
  have hA : 0 < cellArea N := cellArea_pos hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  choose cell hcellD hcellW using fun j => hC (cellArea N) hA (pk.chart j) (hs j)
  have hmeas : ∀ j, MeasurableSet (pk.chart j).image := fun j => hcellD j ▸ (cell j).measurableSet_D
  -- the cells fill `m (cellArea N)` of the area
  have hUnion : σ.real (⋃ j, (pk.chart j).image) = pk.m * (cellArea N) := by
    have h := measureReal_biUnion_finset₀ (μ := σ) (s := (Finset.univ : Finset (Fin pk.m)))
      (f := fun j => (pk.chart j).image)
      (fun i _ j _ hij => pk.null_inter i j hij) (fun j _ => (hmeas j).nullMeasurableSet)
    simp only [Finset.mem_univ, Set.iUnion_true] at h
    rw [h]
    have h1 : ∀ j, σ.real (pk.chart j).image = (cellArea N) := fun j => by
      rw [← hcellD j]; exact (cell j).area
    simp [h1]
  have hrestM : MeasurableSet pk.rest := (MeasurableSet.iUnion hmeas).compl
  have hrest : σ.real pk.rest = 4 * π - pk.m * (cellArea N) := by
    unfold CellPacking.rest
    rw [measureReal_compl (MeasurableSet.iUnion hmeas), sigma_univ, hUnion]
  have hNA : (N : ℝ) * (cellArea N) = 4 * π := by rw [cellArea]; field_simp
  have hm : pk.m ≤ N := by
    have h0 : 0 ≤ σ.real pk.rest := measureReal_nonneg
    rw [hrest] at h0
    have h2 : (pk.m : ℝ) * (cellArea N) ≤ N * (cellArea N) := by linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hA
  refine ⟨hm, ?_⟩
  set K := N - pk.m with hKdef
  have hK : (K : ℝ) = N - pk.m := by rw [hKdef, Nat.cast_sub hm]
  have hrestK : σ.real pk.rest = K * (cellArea N) := by rw [hrest, hK]; linarith
  obtain ⟨E, hEprop, hEnull, hKle, hlog⟩ := hF N hN pk.rest hrestM K hrestK I hI n hcov
  -- the energy criterion
  have hV := hE N hN pk.m K cell E (by omega)
    (fun i j hij => by rw [hcellD i, hcellD j]; exact pk.null_inter i j hij)
    (fun k => ⟨(hEprop k).1, (hEprop k).2.2⟩) hEnull
    (fun i k => by
      have : (cell i).D ∩ E k = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hyE
        have h' := (hEprop k).2.1 hyE
        unfold CellPacking.rest at h'
        exact h' (Set.mem_iUnion.2 ⟨i, hcellD i ▸ hy⟩)
      rw [this, measure_empty])
  -- the cell lemma on every cell
  have hW : ∑ j, (cell j).W ≤
      pk.m * (eHex + log (cellArea N) / 2) + CC * ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) := by
    calc ∑ j, (cell j).W ≤ ∑ j, (eHex + log (cellArea N) / 2 + CC * ((pk.chart j).s ^ 2 + (pk.chart j).o)) :=
          sum_le_sum fun j _ => hcellW j
      _ = pk.m * (eHex + log (cellArea N) / 2) + CC * ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) := by
          rw [sum_add_distrib, ← mul_sum]; simp; ring
  -- the filling lemma on the lumps
  have hL : ∑ k, log (diam (E k)) =
      ∑ k, (log (diam (E k)) - log (rhoN N)) + K * log (rhoN N) := by
    rw [sum_sub_distrib]; simp
  -- constants
  set e := eHex with he_def
  set ℓ := log (2 / √3) / 2 with hℓ
  have he : e = Smale7.ErrorControl.RouteA.CBHS - log (4 * π) / 2 := eHex_eq hH
  have hlA : log (cellArea N) = log (4 * π) - log N := log_cellArea hN
  have hlρ : log (rhoN N) = log (cellArea N) / 2 + ℓ := log_rhoN hN
  have hmK : (pk.m : ℝ) + K = N := by rw [hK]; ring
  have hkey : (pk.m : ℝ) * (e + log (cellArea N) / 2) + K * (log (cellArea N) / 2 + ℓ) =
      N * Smale7.ErrorControl.RouteA.CBHS - N * log N / 2 + K * (ℓ - e) := by
    linear_combination (e + log (cellArea N) / 2) * hmK + (N : ℝ) * he + ((N : ℝ) / 2) * hlA
  have hKabs : (K : ℝ) * (ℓ - e) ≤ |ℓ - e| * (CF * n 0) := by
    calc (K : ℝ) * (ℓ - e) ≤ K * |ℓ - e| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (CF * n 0) * |ℓ - e| := mul_le_mul_of_nonneg_right hKle (abs_nonneg _)
      _ = |ℓ - e| * (CF * n 0) := by ring
  have hAN : Smale7.ErrorControl.RouteA.AN N = Smale7.ErrorControl.RouteA.kappa / 2 * (N : ℝ) ^ 2 -
      (1 / 4) * N * log N + Smale7.ErrorControl.RouteA.CBHS / 2 * N := rfl
  have hKρ : (K : ℝ) * log (rhoN N) = K * (log (cellArea N) / 2 + ℓ) := by rw [hlρ]
  rw [hAN]
  linarith

/-! ## Theorem W -/

/-- **Theorem W**: `D_N ≤ C √N` for every `N ≥ 2`, i.e.
`Paper3.UpperTarget`, from the nodes. -/
theorem _root_.Paper3.upperTarget_of_nodes (hH : NodeH) (hC : NodeC) (hE : NodeE) (hF : NodeF)
    (hW : NodeW) (hA : NodeA) : Paper3.UpperTarget := by
  obtain ⟨s₀, CC, hs₀, hCC, hC'⟩ := hC
  obtain ⟨CA, c₀, hCA, hc₀, N₀, hA'⟩ := hA hW s₀ hs₀
  obtain ⟨CF, hCF, hF'⟩ := hF c₀ hc₀
  set q := √kappa0 with hq
  have hqpos : 0 < q := Real.sqrt_pos.2 kappa0_pos
  set L := |log (2 / √3) / 2 - eHex| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  have hs2 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  set x := 1 / √2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; exact hs2
  set G := 1 / (1 - x) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set B := (CC * CA + L * CF * CA + CF * CA * G) / q with hB
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ CC * CA := mul_nonneg hCC hCA
    have h2 : 0 ≤ L * CF * CA := mul_nonneg (mul_nonneg hL0 hCF) hCA
    have h3 : 0 ≤ CF * CA * G := mul_nonneg (mul_nonneg hCF hCA) hG0
    exact div_nonneg (by linarith) hqpos.le
  set N₁ := max (max N₀ ⌈kappa0⌉₊) 2 with hN₁
  refine ⟨B / 2 + 70 * (N₁ : ℝ) ^ ((1 : ℝ) / 6) + 1, by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsqN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  by_cases hlarge : N₁ ≤ N
  · have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlarge
    have hκ : kappa0 ≤ N := by
      have h1 : ⌈kappa0⌉₊ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlarge
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hρ1 : rhoN N ≤ 1 := by
      rw [rhoN_eq, div_le_one hsqN]
      exact Real.sqrt_le_sqrt hκ
    obtain ⟨pk, hpks, hpkS, hpkcov⟩ := hA' N hN0
    obtain ⟨I, hI, hIle⟩ := exists_top_level (rhoN_pos hN) hρ1
    set n : ℕ → ℝ := fun i => CA / (√2 ^ i * rhoN N) with hn
    have hcov : ∀ i ≤ I, CoveredBy pk.rest (c₀ * 2 ^ i * rhoN N) (n i) :=
      fun i hi => hpkcov i (hIle i hi)
    obtain ⟨-, hcore⟩ := core_bound hH hE hC' hF' hN pk hpks I hI n hcov
    have hinv : CA / rhoN N = CA / q * √(N : ℝ) := by
      rw [rhoN_eq, ← hq]; field_simp
    have hni : ∀ i : ℕ, n i = CA / rhoN N * x ^ i := by
      intro i
      rw [hn, hx, one_div_pow]
      field_simp
    have hn0 : n 0 = CA / rhoN N := by rw [hni]; simp
    have hT : ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * n i ≤ CA / rhoN N * G := by
      have h1 : ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * n i =
          CA / rhoN N * ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * x ^ i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hni]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (sum_weighted_geom_le hx0 hx1 (I + 1))
        (div_nonneg hCA (rhoN_pos hN).le)
    have hfin : 2 * (Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N) ≤ B * √(N : ℝ) := by
      have hc1 := mul_le_mul_of_nonneg_left hpkS hCC
      have hc3 := mul_le_mul_of_nonneg_left hT hCF
      have hc4 : B * √(N : ℝ) = CC * (CA / rhoN N) + L * (CF * (CA / rhoN N)) +
          CF * (CA / rhoN N * G) := by rw [hinv, hB]; field_simp
      rw [← hL, hn0] at hcore
      linarith
    have hR : 0 ≤ (70 * (N₁ : ℝ) ^ ((1 : ℝ) / 6) + 1) * √(N : ℝ) := by positivity
    have hexp : (B / 2 + 70 * (N₁ : ℝ) ^ ((1 : ℝ) / 6) + 1) * √(N : ℝ) =
        B / 2 * √(N : ℝ) + (70 * (N₁ : ℝ) ^ ((1 : ℝ) / 6) + 1) * √(N : ℝ) := by ring
    linarith
  · have hNM : (N : ℝ) ≤ N₁ := by exact_mod_cast (le_of_lt (not_le.1 hlarge))
    have h70 := Paper2.upper_all_70 N hN
    have hsplit : (N : ℝ) ^ ((2 : ℝ) / 3) = √(N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    have hmono : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hNpos.le hNM (by norm_num)
    have hB2 : 0 ≤ B / 2 * √(N : ℝ) := by positivity
    have hm2 := mul_le_mul_of_nonneg_left hmono hsqN.le
    have hexp : (B / 2 + 70 * (N₁ : ℝ) ^ ((1 : ℝ) / 6) + 1) * √(N : ℝ) =
        B / 2 * √(N : ℝ) + 70 * (√(N : ℝ) * (N₁ : ℝ) ^ ((1 : ℝ) / 6)) + √(N : ℝ) := by ring
    rw [hsplit] at h70
    linarith

end Paper3.SqrtUpper
