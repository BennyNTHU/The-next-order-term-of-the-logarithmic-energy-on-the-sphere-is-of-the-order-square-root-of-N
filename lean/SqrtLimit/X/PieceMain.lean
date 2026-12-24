import SqrtLimit.X.Piece.CellFields
import SqrtLimit.X.Assembly

/-!
# Node X, sub-node X1: flattening (`PieceStatement`)

The box of the minimiser in Archimedes' equal-area chart, in units of
the lattice; every field of `Piece` holds up to the distortion `ep N L = 2 (tN (L + 3))² + 100 tN`, and `ep · L → 0`
(`small`). Files, in `SqrtLimit/X/Piece/`:

| File | Content |
|---|---|
| `Trial`, `Flat` | the trial potential on a ray, uniformly in the configuration; the planar action is `cellSectorAction` |
| `Gnom`, `Chart`, `GnomChart` | the gnomonic coordinate as a nearly isometric map of the chart |
| `NearIso`, `CellAct`, `TrialAE` | change of variables in the action, the singular terms cancel |
| `Box`, `Area` | cells, distances, area formula, excess measure in the plane |
| `Pot`, `Push`, `Test`, `Field` | the potential; the field, repair of its poles, divergence |
| `Mis`, `Ineq`, `CellFields` | field mismatch pointwise, the excess inequality, the fields of single cells |
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_pos)
open Paper3.SqrtUpper.P1 (Frame)

namespace PieceAux

/-- The boxes are flat: the distortion, summed over the length, is small. -/
theorem small {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ A L : ℝ, Admissible N A L →
    lb N L ≤ η ∧ ep N L * L ≤ η := by
  have hc : Tendsto (fun N => rhoN N ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_rhoN.rpow_const (p := (1 / 5 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (show (0 : ℝ) < min 1 (η / 200) by positivity)))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN A L hAd => ?_⟩
  obtain ⟨-, -, hL1, hl⟩ := hAd
  have h3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hρ := rhoN_pos (show 2 ≤ N by omega)
  have ht : 0 < tN N := PieceAux.tN_pos (by omega)
  set x := rhoN N ^ (1 / 5 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 := hN₁ N ((le_max_left _ _).trans hN)
  have hxa : x < 1 := hx1.trans_le (min_le_left _ _)
  have hxb : x < η / 200 := hx1.trans_le (min_le_right _ _)
  have e1 : rhoN N ^ (2 / 5 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have e2 : rhoN N = x ^ 5 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  rw [e1] at hl
  have h2 : x ^ 5 ≤ 2 * tN N := by
    rw [← e2, rhoN_eq_tN]; exact mul_le_mul_of_nonneg_right rhoOf_one_bounds.2 ht.le
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hlb : lb N L ≤ 4 * (tN N * L) := by unfold lb; nlinarith
  have hlb0 : 0 ≤ lb N L := by unfold lb; positivity
  refine ⟨by linarith, ?_⟩
  have h4 : tN N ^ 2 * L ^ 3 ≤ 2 * x := by
    have h5 : (tN N * L) ^ 3 ≤ (x ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hl 3
    have h6 : tN N * (tN N ^ 2 * L ^ 3) ≤ tN N * (2 * x) := by
      calc tN N * (tN N ^ 2 * L ^ 3) = (tN N * L) ^ 3 := by ring
        _ ≤ x * x ^ 5 := by rw [show x * x ^ 5 = (x ^ 2) ^ 3 by ring]; exact h5
        _ ≤ x * (2 * tN N) := mul_le_mul_of_nonneg_left h2 hx0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 ht
  have h7 : lb N L ^ 2 ≤ 16 * (tN N * L) ^ 2 := by
    refine (pow_le_pow_left₀ hlb0 hlb 2).trans (le_of_eq (by ring))
  have h8 : lb N L ^ 2 * L ≤ 16 * (tN N ^ 2 * L ^ 3) := by
    refine (mul_le_mul_of_nonneg_right h7 (by linarith)).trans (le_of_eq (by ring))
  have e3 : ep N L * L = 2 * (lb N L ^ 2 * L) + 100 * (tN N * L) := by unfold ep; ring
  rw [e3]
  linarith

/-- The constant of the pieces. -/
def CP : ℝ := (3 * BT + Mm + 10) ^ 2 * 4

theorem CP_ge : 12000 ≤ CP := by
  have := Mm_ge
  have hB : BT = 11000 := rfl
  unfold CP; rw [hB]; nlinarith

end PieceAux

open PieceAux

/-- **X1.** -/
theorem pieceStatement : PieceStatement := by
  have hCP := CP_ge
  have hBT : BT = 11000 := rfl
  have hKc := Kc_nonneg
  have hCc := Cc_nonneg
  have hCE := CE_pos
  refine ⟨CP, by linarith, fun δ hδ => ?_⟩
  set Cs := (1 + 2 / δ) * CE ^ 2 + Cc with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set η := min (1 / 1000) (min (δ / 8) (min (δ / (Cs + 1)) (min 1 (δ / 16) / (75 + 6 * Kc)))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N₀, hN₀, hsmall⟩ := small hη0
  refine ⟨N₀, fun N hN X hX F A L hAd => ?_⟩
  obtain ⟨hlb, hep⟩ := hsmall N hN A L hAd
  obtain ⟨hA0, hAL, hL1, -⟩ := hAd
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN0 : 0 < N := by omega
  have b1 : η ≤ 1 / 1000 := min_le_left _ _
  have b2 : η ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : η ≤ δ / (Cs + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : η ≤ min 1 (δ / 16) / (75 + 6 * Kc) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he0 : 0 < ep N L := by unfold ep; have := PieceAux.tN_pos hN0; positivity
  have hepL : ep N L ≤ ep N L * L := le_mul_of_one_le_right he0.le hL1
  have hcx : Cx X L := ⟨hN0, KeptMargin.separated_of_minimizer hN3 hX, hL1, by linarith, by linarith⟩
  -- the points
  have hfin := finite_pts (F := F) (A := A) hcx hAL
  set P := hfin.toFinset with hP
  have H : Pk X F A L P := ⟨hcx, hA0, hAL, fun w => by rw [hP, Set.Finite.mem_toFinset]; rfl⟩
  obtain ⟨Z, hZL, hZ1, hZ2⟩ := H.exists_Z
  have hZ : ZP X F A L P Z := ⟨hZ1, hZ2⟩
  have hae : ∀ p ∈ P, 0 ≤ aP X F L Cc p := fun p hp => by
    obtain ⟨i, hi⟩ := H.idx hp
    rw [H.aP_eq hi]
    have := Excess.pointExcess_nonneg hN0 hcx.hs i
    positivity
  have hCsη : Cs * (ep N L * L) ≤ δ := by
    have h1 : ep N L * L ≤ δ / (Cs + 1) := hep.trans b3
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg he0.le (zero_le_one.trans hL1)]
  have hdisk : ∀ {p w : ℂ}, ‖w - p‖ < 27 / 100 → w ∈ ball p (27 / 100) := fun h => by rw [mem_ball, dist_eq_norm]; exact h
  let D : Piece CP δ A L :=
    { P := P
      E := Ef X F A L P
      Z := Z
      K := rawK X F
      a := aP X F L Cc
      q := qP X F
      e := exM X F (Rc A L)
      s := Cs * ep N L
      finite_e := hcx.exM_finite (Rc_meas A L) H.Rc_sub
      s_nonneg := by positivity
      s_le := (mul_le_mul_of_nonneg_left hepL hCs0).trans hCsη
      s_mul_le := by
        refine le_trans ?_ hCsη
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAL he0.le) hCs0
      mem_P := fun p hp => H.P_rec hp
      sep := fun p hp p' hp' hne => le_trans (by norm_num) (H.sepP hp hp' hne)
      measurable_E := H.Ef_measurable
      weak := fun φ hφ hs => H.Ef_weak hφ hs
      field_bound := H.Ef_bound
      lipschitz_Z := hZL
      z_bound := fun w hw hfar => (H.z_bound hZ hw hfar).trans (by linarith)
      z_pole := fun p hp hpi w hne hr => (H.z_pole hZ hp hpi hne hr).trans (by linarith)
      measurable_K := fun p hp => by
        obtain ⟨i, hi⟩ := H.idx hp
        exact (hcx.rawK_closed (H.inB2 (H.P_rec hp)) hi).measurableSet
      K_sub := fun p hp w hw => by
        obtain ⟨i, hi⟩ := H.idx hp
        rw [mem_closedBall, dist_eq_norm]
        exact (hcx.rawK_norm (H.inB2 (H.P_rec hp)) hi hw).trans (by norm_num)
      ball_sub_K := fun p hp _ => by
        obtain ⟨i, hi⟩ := H.idx hp
        exact (ball_subset_ball (by norm_num)).trans (hcx.ball_sub (H.inB2 (H.P_rec hp)) hi)
      null_K := fun p hp p' hp' hne => H.null_cells hp hp' hne
      z_off := fun w hw h => H.off_zero hZ hw h
      dir_bound := fun p hp hpi => H.dir_bound hZ hp hpi
      a_nonneg := hae
      cell := fun p hp hpi => H.cell_trial hZ hp hpi
      excess := fun Ω hΩs hΩ => H.excess_ineq hZ hδ hCc (by linarith)
        (mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) he0.le)
        (mul_le_mul_of_nonneg_right (by rw [hCs]; have : 0 ≤ (1 + 2 / δ) * CE ^ 2 := by positivity
                                        linarith) he0.le) hΩs hΩ
      q_le := fun p hp => by
        obtain ⟨i, hi⟩ := H.idx hp
        rw [H.qP_eq hi]
        have : (0 : ℝ) ≤ (Strain.deg (fun k => (X k : Space)) i : ℝ) := Nat.cast_nonneg _
        linarith
      deg_bound := fun p hp _ => by
        obtain ⟨i, hi⟩ := H.idx hp
        have h1 := deg_le hN0 hcx.hs i
        have h2 := Excess.pointExcess_nonneg hN0 hcx.hs i
        rw [H.qP_eq hi, H.aP_eq hi]
        have h3 : 0 ≤ Cc * ep N L := by positivity
        have h4 : 1000 * (1 + 2 * Excess.pointExcess X i) ≤ CP * (1 + 2 * Excess.pointExcess X i) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h5 : 0 ≤ CP * (Cc * ep N L) := by positivity
        linarith }
  refine ⟨D, ?_, fun p _ => rfl, fun Ω hΩs hΩ => ?_, ?_, fun w hw hfar => (H.pot_close hZ hw hfar).trans (by linarith),
    fun p hp i hi => ?_⟩
  · intro w hw
    have h1 := H.mem w
    refine h1.trans ⟨fun ⟨_, i, hi⟩ => ⟨i, (hcx.sph_iff (H.inB3 hw) _).mpr hi⟩, fun ⟨i, hi⟩ => ⟨hw, i, (hcx.sph_iff (H.inB3 hw) _).mp hi⟩⟩
  · change (exM X F (Rc A L)).real Ω = _
    rw [hcx.exM_real (Rc_meas A L) H.Rc_sub hΩ hΩs]
    congr 1
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hcx.sph_iff (H.inB3 (hΩs hw)) _).mpr rfl⟩
    · rintro ⟨w, hw, he⟩; exact ⟨w, hw, (hcx.sph_iff (H.inB3 (hΩs hw)) _).mp he⟩
  · refine H.field_int ?_
    have h1 : ep N L * L ≤ min 1 (δ / 16) / (75 + 6 * Kc) := hep.trans b4
    rw [le_div_iff₀ (by positivity)] at h1
    set y := (75 + 6 * Kc) * (ep N L * L) with hy
    have hy0 : 0 ≤ y := by positivity
    have h2 : y ≤ 1 := by rw [hy, mul_comm]; exact h1.trans (min_le_left _ _)
    have h3 : y ≤ δ / 16 := by rw [hy, mul_comm]; exact h1.trans (min_le_right _ _)
    nlinarith
  · have hi' : sphPt F N p = X i := (hcx.sph_iff (H.inB3 (H.P_rec hp)) _).mp hi
    exact H.qP_eq hi'

end Paper3.SqrtLimit.X
