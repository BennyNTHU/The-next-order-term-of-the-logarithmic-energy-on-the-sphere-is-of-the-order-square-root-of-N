import SqrtLimit.U.Defs
import SqrtUpper.Assembly
import SqrtUpper.NodeC
import SqrtUpper.NodeH
import SqrtUpper.E.Basic

/-!
# Node U: `NodeU` from the sub-props of `U/Defs.lean`

* `core`: pieces that overlap in null sets and whose complement has small `Spread` bound `2(V*_N − A_N)`
  (`EnergyPieces`, `FillSharp`, `NodeH`; the number of points comes out exactly because all areas are multiples of `A`).
* `mix_bound`: a `MixPack` bounds `2(V*_N − A_N)` (`NodeC` for the cells, `BlockTransfer` for the copies).
* `skeleton_bound`: a good skeleton bounds `limsup ρ_N D_N` by its price.
* `nodeU_of`: with `SkeletonProp`, `NodeU`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoN rhoOf cellArea eHex hexAt CellChart CellPacking CoveredBy RegularCell nodeC nodeH)
open Paper3.SqrtUpper.P1 (Frame)

/-! ## Cells as pieces -/

/-- A regular cell is a piece with one point. -/
def ofCell {A : ℝ} (c : RegularCell A) : Piece A where
  D := c.D
  pts := {c.x}
  E := c.E
  W := c.W
  measurableSet_D := c.measurableSet_D
  area := by simp [c.area]
  mem_interior := by simpa using c.mem_interior
  aestronglyMeasurable_E := c.aestronglyMeasurable_E
  sq_integrable := by simpa using c.sq_integrable
  pole_bound := by simpa using c.pole_bound
  weak_div := by simpa using c.weak_div
  energy := by simpa using c.energy

/-! ## The core bound -/

/-- `½ log(2/√3) − e_hex` in absolute value, plus `1`. -/
def L₁ : ℝ := |log (2 / √3) / 2 - eHex| + 1

theorem L₁_pos : 0 < L₁ := by unfold L₁; positivity

/-- The statement of `FillSharp` for fixed constants. -/
def FillAt (c₀ C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ P : Set Point, MeasurableSet P →
    ∀ K : ℕ, σ.real P = K * cellArea N → ∀ I : ℕ, 1 < 2 ^ I * rhoN N → ∀ n : ℕ → ℝ,
    (∀ i ≤ I, CoveredBy P (c₀ * 2 ^ i * rhoN N) (n i)) →
    ∃ E : Fin K → Set Point,
      (∀ k, MeasurableSet (E k) ∧ E k ⊆ P ∧ σ.real (E k) = cellArea N) ∧
      (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) ∧
      (K : ℝ) ≤ C * n 0 ∧
      ∑ k, (log (diam (E k)) - log (rhoN N)) ≤ C * ∑ i ∈ Finset.range (I + 1), n i

theorem core (hE : EnergyPieces) {c₀ CF : ℝ} (hCF : 0 ≤ CF) (hF : FillAt c₀ CF) {N : ℕ} (hN : 2 ≤ N)
    (hρ1 : rhoN N ≤ 1) {ι : Type} [Fintype ι] (pc : ι → Piece (cellArea N))
    (hnull : ∀ i j, i ≠ j → σ ((pc i).D ∩ (pc j).D) = 0) {B : ℝ}
    (hB : Spread c₀ (rhoN N) (⋃ i, (pc i).D)ᶜ B) :
    2 * (Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N) ≤
      ∑ i, ((pc i).W - (pc i).pts.card * (eHex + log (cellArea N) / 2)) + L₁ * CF * B := by
  have hA : 0 < cellArea N := Paper3.SqrtUpper.cellArea_pos hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNA : (N : ℝ) * cellArea N = 4 * π := by rw [cellArea]; field_simp
  set P : Set Point := (⋃ i, (pc i).D)ᶜ with hPdef
  have hmeas : MeasurableSet (⋃ i, (pc i).D) := MeasurableSet.iUnion fun i => (pc i).measurableSet_D
  set m : ℕ := ∑ i, (pc i).pts.card with hm
  have hU : σ.real (⋃ i, (pc i).D) = m * cellArea N := by
    rw [Paper3.SqrtUpper.E.measureReal_iUnion_eq _ (fun i => (pc i).measurableSet_D) hnull, hm,
      Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (pc i).area
  have hPa : σ.real P = 4 * π - m * cellArea N := by
    rw [hPdef, measureReal_compl hmeas, Paper3.SqrtUpper.sigma_univ, hU]
  have hmN : m ≤ N := by
    have h0 : 0 ≤ σ.real P := measureReal_nonneg
    rw [hPa] at h0
    have h2 : (m : ℝ) * cellArea N ≤ N * cellArea N := by linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hA
  set K := N - m with hKdef
  have hK : (K : ℝ) = N - m := by rw [hKdef, Nat.cast_sub hmN]
  have hPK : σ.real P = K * cellArea N := by rw [hPa, hK]; linarith
  obtain ⟨n, hn0, hcov, hsum⟩ := hB
  obtain ⟨I, hI, hI2⟩ := Paper3.SqrtUpper.exists_top_level (Paper3.SqrtUpper.rhoN_pos hN) hρ1
  obtain ⟨E, hEp, hEn, hKle, hlog⟩ := hF N hN P hmeas.compl K hPK I hI n fun i hi => hcov i (hI2 i hi)
  have hS := hsum I (hI2 I le_rfl)
  have hn0B : n 0 ≤ B := (Finset.single_le_sum (f := n) (fun i _ => hn0 i)
    (Finset.mem_range.mpr (Nat.succ_pos I))).trans hS
  have hV := hE N hN ι K pc E (by omega) hnull (fun k => ⟨(hEp k).1, (hEp k).2.2⟩) hEn (fun i k => by
    have : (pc i).D ∩ E k = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hy hyE
      exact (hEp k).2.1 hyE (mem_iUnion.2 ⟨i, hy⟩)
    rw [this, measure_empty])
  have hL : ∑ k, log (diam (E k)) = ∑ k, (log (diam (E k)) - log (rhoN N)) + K * log (rhoN N) := by
    rw [Finset.sum_sub_distrib]; simp
  set e := eHex with he_def
  set ℓ := log (2 / √3) / 2 with hℓ
  have he : e = Smale7.ErrorControl.RouteA.CBHS - log (4 * π) / 2 := Paper3.SqrtUpper.eHex_eq nodeH
  have hlA : log (cellArea N) = log (4 * π) - log N := Paper3.SqrtUpper.log_cellArea hN
  have hlρ : log (rhoN N) = log (cellArea N) / 2 + ℓ := Paper3.SqrtUpper.log_rhoN hN
  have hmK : (m : ℝ) + K = N := by rw [hK]; ring
  have hkey : (m : ℝ) * (e + log (cellArea N) / 2) + K * (log (cellArea N) / 2 + ℓ) =
      N * Smale7.ErrorControl.RouteA.CBHS - N * log N / 2 + K * (ℓ - e) := by
    linear_combination (e + log (cellArea N) / 2) * hmK + (N : ℝ) * he + ((N : ℝ) / 2) * hlA
  have hKabs : (K : ℝ) * (ℓ - e) ≤ |ℓ - e| * (CF * B) := by
    calc (K : ℝ) * (ℓ - e) ≤ K * |ℓ - e| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (CF * B) * |ℓ - e| :=
          mul_le_mul_of_nonneg_right (hKle.trans (mul_le_mul_of_nonneg_left hn0B hCF)) (abs_nonneg _)
      _ = |ℓ - e| * (CF * B) := by ring
  have hAN : Smale7.ErrorControl.RouteA.AN N = Smale7.ErrorControl.RouteA.kappa / 2 * (N : ℝ) ^ 2 -
      (1 / 4) * N * log N + Smale7.ErrorControl.RouteA.CBHS / 2 * N := rfl
  have hKρ : (K : ℝ) * log (rhoN N) = K * (log (cellArea N) / 2 + ℓ) := by rw [hlρ]
  have hW : ∑ i, ((pc i).W - (pc i).pts.card * (e + log (cellArea N) / 2)) =
      ∑ i, (pc i).W - m * (e + log (cellArea N) / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm, Nat.cast_sum]
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hS hCF)
  have hL1 : L₁ * CF * B = |ℓ - e| * (CF * B) + CF * B := by rw [L₁]; ring
  rw [hW, hAN, hL1]
  linarith

/-! ## Mixed packings -/

/-- The statement of `NodeC` for fixed constants. -/
def CellAt (s₀ CC : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ c : CellChart A, c.s ≤ s₀ → ∃ cell : RegularCell A, cell.D = c.image ∧
    cell.W ≤ eHex + log A / 2 + CC * (c.s ^ 2 + c.o)

/-- `BlockTransfer` for one block, one area and one error. -/
def TransferAt (b : Block) (A κ : ℝ) : Prop :=
  ∀ (F : Frame) (t : ℝ), ∃ pc : Piece A, pc.D = blockImg b F A t ∧ pc.pts.card = b.pts.card ∧
    pc.W ≤ b.W + b.pts.card * (log A / 2) + κ

theorem mix_bound (hE : EnergyPieces) {c₀ CF : ℝ} (hCF : 0 ≤ CF) (hF : FillAt c₀ CF) {s₀ CC : ℝ}
    (hC : CellAt s₀ CC) {N : ℕ} (hN : 2 ≤ N) (hρ1 : rhoN N ≤ 1) {sk : Skeleton} {κ κ' B : ℝ}
    (hT : ∀ i, TransferAt (sk.blk i) (cellArea N) κ') (mp : MixPack (cellArea N) sk) (hmp : mp.Good s₀ c₀ κ B) :
    2 * (Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N) ≤
      CC * ∑ j, ((mp.pk.chart j).s ^ 2 + (mp.pk.chart j).o) +
      ∑ i, (mp.num i : ℝ) * ((sk.blk i).W - (sk.blk i).pts.card * eHex + κ') + L₁ * CF * (B / rhoN N) := by
  classical
  have hA : 0 < cellArea N := Paper3.SqrtUpper.cellArea_pos hN
  choose cell hcD hcW using fun j => hC (cellArea N) hA (mp.pk.chart j) (hmp.s_le j)
  choose pb hbD hbc hbW using fun x => hT (mp.j x) (sk.F (mp.j x)) (mp.τ x)
  let pc : Fin mp.pk.m ⊕ Fin mp.k → Piece (cellArea N) := Sum.elim (fun j => ofCell (cell j)) pb
  have hD1 : ∀ j, (pc (Sum.inl j)).D = (mp.pk.chart j).image := hcD
  have hD2 : ∀ x, (pc (Sum.inr x)).D = mp.img x := hbD
  have hnull : ∀ i j, i ≠ j → σ ((pc i).D ∩ (pc j).D) = 0 := by
    rintro (i | x) (j | y) hij
    · rw [hD1, hD1]; exact mp.pk.null_inter i j fun h => hij (by rw [h])
    · rw [hD1, hD2]; exact hmp.null_mix i y
    · rw [hD1, hD2, inter_comm]; exact hmp.null_mix j x
    · rw [hD2, hD2]; exact hmp.null_blocks x y fun h => hij (by rw [h])
  have hrest : (⋃ i, (pc i).D)ᶜ = mp.rest := by
    ext y
    simp only [MixPack.rest, CellPacking.rest, mem_compl_iff, mem_iUnion, Sum.exists, hD1, hD2, Set.mem_sdiff, not_or]
  have h := core hE hCF hF hN hρ1 pc hnull (B := B / rhoN N) (by rw [hrest]; exact hmp.spread)
  refine h.trans (add_le_add ?_ le_rfl)
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hcW j
    show (cell j).W - (({(cell j).x} : Finset Point).card : ℝ) * _ ≤ _
    rw [Finset.card_singleton, Nat.cast_one, one_mul]
    linarith
  · have h1 : ∀ x : Fin mp.k, (pc (Sum.inr x)).W - (pc (Sum.inr x)).pts.card * (eHex + log (cellArea N) / 2) ≤
        (fun i => (sk.blk i).W - (sk.blk i).pts.card * eHex + κ') (mp.j x) := by
      intro x
      have h2 := hbW x
      show (pb x).W - ((pb x).pts.card : ℝ) * _ ≤ _
      rw [hbc x]
      simp only
      linarith
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := mp.j)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => (sk.blk i).W - (sk.blk i).pts.card * eHex + κ')
      fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
    rfl

/-! ## Limits -/

theorem rhoOf_mul (A : ℝ) : rhoOf A = rhoOf 1 * √A := by
  rw [rhoOf, rhoOf, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

theorem tendsto_cellArea : Tendsto cellArea atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat (4 * π)

theorem tendsto_rhoN : Tendsto rhoN atTop (𝓝 0) := by
  have h1 : Continuous rhoOf := by unfold rhoOf; fun_prop
  have h2 := (h1.tendsto 0).comp tendsto_cellArea
  rwa [show rhoOf 0 = 0 by simp [rhoOf]] at h2

theorem len_ge (b : Block) : 16 ≤ b.len := by
  have h1 : (1 : ℝ) ≤ b.win := by exact_mod_cast b.win_pos
  have h2 := b.R_ge
  unfold Block.len; nlinarith

/-- The contribution of the copies on one arc. -/
theorem copies_le (b : Block) {A n lam κ : ℝ} (h : |n * (b.len * √A) - lam| ≤ κ) (hl : lam ≤ 2)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) :
    rhoOf A * (n * (b.W - b.pts.card * eHex + κ)) / 2 ≤ lam * b.eLen + κ * (|b.eLen| + rhoOf 1) := by
  have hlen := len_ge b
  have hr : 0 ≤ rhoOf 1 := Real.sqrt_nonneg _
  have e : rhoOf A * (n * (b.W - b.pts.card * eHex + κ)) / 2 =
      lam * b.eLen + (n * (b.len * √A) - lam) * b.eLen + n * (b.len * √A) * (rhoOf 1 * κ / (2 * b.len)) := by
    rw [rhoOf_mul A, Block.eLen]
    field_simp
    ring
  rw [e]
  have h1 : (n * (b.len * √A) - lam) * b.eLen ≤ κ * |b.eLen| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have h2 : n * (b.len * √A) ≤ 3 := by have := (abs_le.mp h).2; linarith
  have h3 : 0 ≤ rhoOf 1 * κ / (2 * b.len) := by positivity
  have h4 : rhoOf 1 * κ / (2 * b.len) ≤ rhoOf 1 * κ / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h5 := mul_le_mul_of_nonneg_right h2 h3
  nlinarith

/-- **A good skeleton bounds `limsup ρ_N D_N` by its price.** -/
theorem skeleton_bound (hE : EnergyPieces) (hT : BlockTransfer) {c₀ CF : ℝ} (hCF : 0 ≤ CF) (hF : FillAt c₀ CF)
    {s₀ CC C : ℝ} (hCC : 0 ≤ CC) (hC : CellAt s₀ CC) (sk : Skeleton) (J : ℕ)
    (hab : ∀ j, -1 ≤ sk.a j ∧ sk.a j ≤ sk.b j ∧ sk.b j ≤ 1)
    (hR : ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ mp : MixPack (cellArea N) sk, mp.Good s₀ c₀ κ (C * sk.side J + κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, rhoN N * (Smale7.Vstar N - Smale7.ErrorControl.RouteA.AN N) ≤
      sk.price ((CC + L₁ * CF) * C / 2) +
        (CC + L₁ * CF) * C / 2 * (sk.nR * ((J + 1) * (1 / 8) ^ J)) + ε := by
  have hL := L₁_pos
  have hr : 0 ≤ rhoOf 1 := Real.sqrt_nonneg _
  set X := CC + L₁ * CF with hX
  have hX0 : 0 ≤ X := by positivity
  set M := X / 2 + ∑ i, (|(sk.blk i).eLen| + rhoOf 1) + 1 with hM
  have hS0 : 0 ≤ ∑ i, (|(sk.blk i).eLen| + rhoOf 1) := Finset.sum_nonneg fun i _ => by positivity
  have hM0 : 0 < M := by positivity
  set κ := min 1 (ε / M) with hκdef
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκM : κ * M ≤ ε := by
    calc κ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = ε := div_mul_cancel₀ _ hM0.ne'
  obtain ⟨N₀, hN₀⟩ := hR κ hκ
  choose η hη hTη using fun i => hT (sk.blk i) κ hκ
  have ev1 : ∀ᶠ N : ℕ in atTop, ∀ i, cellArea N < η i :=
    eventually_all.mpr fun i => tendsto_cellArea.eventually (gt_mem_nhds (hη i))
  have ev2 : ∀ᶠ N : ℕ in atTop, rhoN N < 1 := tendsto_rhoN.eventually (gt_mem_nhds one_pos)
  filter_upwards [ev1, ev2, eventually_ge_atTop N₀, eventually_ge_atTop 2] with N h1 h2 h3 h4
  have hA : 0 < cellArea N := Paper3.SqrtUpper.cellArea_pos h4
  have hρ : 0 < rhoN N := Paper3.SqrtUpper.rhoN_pos h4
  obtain ⟨mp, hmp⟩ := hN₀ N h3
  have hb := mix_bound hE hCF hF hC h4 h2.le (fun i => hTη i (cellArea N) hA (h1 i)) mp hmp
  have hs : rhoN N * ∑ j, ((mp.pk.chart j).s ^ 2 + (mp.pk.chart j).o) ≤ C * sk.side J + κ := by
    have := mul_le_mul_of_nonneg_left hmp.strain hρ.le
    rwa [show rhoOf (cellArea N) = rhoN N from rfl, mul_div_cancel₀ _ hρ.ne'] at this
  -- the copies
  have hcop : ∑ i, rhoN N * ((mp.num i : ℝ) * ((sk.blk i).W - (sk.blk i).pts.card * eHex + κ)) / 2 ≤
      ∑ i, ((sk.b i - sk.a i) * (sk.blk i).eLen + κ * (|(sk.blk i).eLen| + rhoOf 1)) :=
    Finset.sum_le_sum fun i _ => copies_le (sk.blk i) (hmp.count i)
      (by have := hab i; linarith) hκ.le hκ1
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hcop
  have hpr : ∑ i, (sk.b i - sk.a i) * (sk.blk i).eLen + X * C / 2 * ∑ i, (sk.b i - sk.a i) * (sk.blk i).tol ≤
      ∑ i, (sk.b i - sk.a i) * max 0 ((sk.blk i).eLen + X * C / 2 * (sk.blk i).tol) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := hab i
    have := mul_le_mul_of_nonneg_left (le_max_right 0 ((sk.blk i).eLen + X * C / 2 * (sk.blk i).tol))
      (by linarith : 0 ≤ sk.b i - sk.a i)
    linarith
  -- the total
  have h6 := mul_le_mul_of_nonneg_left hb hρ.le
  have h7 : rhoN N * (L₁ * CF * ((C * sk.side J + κ) / rhoN N)) = L₁ * CF * (C * sk.side J + κ) := by
    field_simp
  have h8 := mul_le_mul_of_nonneg_left hs hCC
  have h9 : κ * M = κ * (X / 2) + κ * ∑ i, (|(sk.blk i).eLen| + rhoOf 1) + κ := by rw [hM]; ring
  have hXX : X * (C * sk.side J + κ) = CC * (C * sk.side J + κ) + L₁ * CF * (C * sk.side J + κ) := by
    rw [hX]; ring
  have hside : X * (C * sk.side J + κ) / 2 = X * C / 2 * ∑ i, (sk.b i - sk.a i) * (sk.blk i).tol +
      X * C / 2 * ∑ i, (sk.b' i - sk.a' i) + X * C / 2 * (sk.nR * ((J + 1) * (1 / 8) ^ J)) + κ * (X / 2) := by
    rw [Skeleton.side]; ring
  rw [mul_add, mul_add, h7] at h6
  unfold Skeleton.price
  linarith

/-! ## `NodeU` -/

/-- **`NodeU` from the sub-props.** -/
theorem nodeU_of (hE : EnergyPieces) (hF : FillSharp) (hT : BlockTransfer) (hB : FlatBlocks) (hK : SkeletonProp)
    (hG : PatchProp) (hS : StripProp) (hR : GlueProp) : NodeU := by
  obtain ⟨s₀, CC, hs₀, hCC, hC⟩ := nodeC
  obtain ⟨C, c₀, Λ, m₁, hC0, hc₀, hΛ, hm₁, hR⟩ := hR hG hS s₀ hs₀
  obtain ⟨CF, hCF, hF⟩ := hF c₀ hc₀
  have hL := L₁_pos
  obtain ⟨K, m₀, hK0, hm₀, hK⟩ := hK hB ((CC + L₁ * CF) * C / 2) Λ m₁ (by positivity) hΛ hm₁
  refine ⟨K, m₀, hK0, hm₀, fun P hP ε hε => ?_⟩
  obtain ⟨sk, hsk, hpr⟩ := hK P hP (ε / 2) (half_pos hε)
  filter_upwards [skeleton_bound hE hT hCF hF hCC hC sk P.J hsk.ab (hR P.J sk hsk) (half_pos hε)] with N hN
  refine hN.trans ?_
  linarith

end Paper3.SqrtLimit.U
