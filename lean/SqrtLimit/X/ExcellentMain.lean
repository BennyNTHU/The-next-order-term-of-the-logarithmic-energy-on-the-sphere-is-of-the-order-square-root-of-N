import SqrtLimit.X.Excellent.FieldMain
import SqrtLimit.X.Excellent.Cells
import SqrtLimit.X.Excellent.Direction
import SqrtLower.Assembly

/-!
# Node X, sub-node X3: excellent disks

Little excess on a disk: the piece is close to an exact lattice on a smaller one, and the lattice direction of the
configuration is that of this lattice. Proof (`Excellent/`):

1. little excess makes the points separated (`≥ s − κ`) and covering (`≤ s/√3 + κ`), with an edge of length `s ± κ`
   (`Local`); such a set is a lattice up to `κ'` (`Plane`);
2. the explicit trial potential of a cell depends continuously on its facets, so `z` is uniformly close to the lattice
   potential off the points (`Trial`, `Facet`, `LatPot`, `Pot`);
3. hence the field is close in `L²` (`Weak`, `Smooth`, `Cacc`, `Field`, `FieldMain`);
4. cells (`Cells`) and direction (`Direction`).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy
open Paper3.SqrtLimit.O (cE cE_pos cB cB_pos)
open SphericalLogEnergy.Strain (errB3c errB3c_nonneg etaS)
open ExcAux

namespace ExcAux

theorem NearLat.mono {P : Set ℂ} {w₀ : ℂ} {R α : ℝ} {o : ℂ} {η η' : ℝ} (h : NearLat P w₀ R α o η) (hη : η ≤ η') :
    NearLat P w₀ R α o η' :=
  ⟨fun m hm => let ⟨p, hp, h1⟩ := h.pts m hm; ⟨p, hp, h1.trans hη⟩,
    fun p hp hpw => let ⟨m, h1⟩ := h.lat p hp hpw; ⟨m, h1.trans hη⟩⟩

/-- The mismatch of the trial potential on a disk is paid by the excess. -/
theorem mismatch_le {C₀ δ A L : ℝ} (D : Piece C₀ δ A L) {w₀ : ℂ} {R ε n : ℝ} (hR : 1 ≤ R) (hδ1 : δ ≤ 1)
    (sub : ball w₀ (3 * R + 10) ⊆ inner A L) (hex : D.e.real (ball w₀ (3 * R + 10)) ≤ ε)
    (hn : ∑ p ∈ D.P, (ball w₀ (R + 2)).indicator (fun _ => (1 : ℝ)) p ≤ n) :
    ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 ≤ 4 * π * (2 * ε + δ * (π * (R + 2) ^ 2 + n)) := by
  classical
  haveI := D.finite_e
  have hsub : ball w₀ (R + 2) ⊆ ball w₀ (3 * R + 10) := ball_subset_ball (by linarith)
  have h := D.excess (ball w₀ (R + 2)) (hsub.trans sub) measurableSet_ball
  have hδ0 : 0 ≤ δ := D.s_nonneg.trans D.s_le
  have h1 : 0 ≤ (∑ p ∈ D.P, (ball w₀ (R + 2)).indicator D.a p) / 2 :=
    div_nonneg (Finset.sum_nonneg fun p hp => by
      by_cases h : p ∈ ball w₀ (R + 2)
      · rw [indicator_of_mem h]; exact D.a_nonneg p hp
      · rw [indicator_of_notMem h]) (by norm_num)
  have h2 : 0 ≤ alp / 2 * volume.real (ball w₀ (R + 2) \ ⋃ p ∈ D.P, D.K p) :=
    mul_nonneg (div_nonneg O.edgePressure_pos.le (by norm_num)) measureReal_nonneg
  have h3 : D.e.real (ball w₀ (R + 2)) ≤ ε := (measureReal_mono hsub).trans hex
  have h4 : 0 ≤ D.e.real (ball w₀ (R + 2)) := measureReal_nonneg
  rw [vol_ball w₀ (by linarith)] at h
  have h5 : (0 : ℝ) ≤ ∑ p ∈ D.P, (ball w₀ (R + 2)).indicator (fun _ => (1 : ℝ)) p :=
    Finset.sum_nonneg fun p _ => indicator_nonneg (fun _ _ => zero_le_one) p
  have h6 : D.s * (π * (R + 2) ^ 2 + ∑ p ∈ D.P, (ball w₀ (R + 2)).indicator (fun _ => (1 : ℝ)) p) ≤
      δ * (π * (R + 2) ^ 2 + n) := mul_le_mul D.s_le (by linarith) (by positivity) hδ0
  have h7 : (1 + δ) * D.e.real (ball w₀ (R + 2)) ≤ 2 * ε := by nlinarith
  have h8 : (∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2) / (4 * π) ≤
      2 * ε + δ * (π * (R + 2) ^ 2 + n) := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h8

/-- The number of points of the piece in the disk. -/
theorem count_le {C₀ δ A L : ℝ} {D : Piece C₀ δ A L} {w₀ : ℂ} {R α κ : ℝ} {o : ℂ} (h : Fh D w₀ R α o κ) :
    ∑ p ∈ D.P, (ball w₀ (R + 2)).indicator (fun _ => (1 : ℝ)) p ≤ 4 * (R + 5) ^ 2 := by
  classical
  obtain ⟨I, p, M⟩ := h.exists_mt
  refine le_trans ?_ M.card
  have e : ∑ q ∈ D.P, (ball w₀ (R + 2)).indicator (fun _ => (1 : ℝ)) q =
      ((D.P.filter fun q => q ∈ ball w₀ (R + 2)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q ∈ ball w₀ (R + 2) <;> simp [h]
  rw [e]
  have h1 : (D.P.filter fun q => q ∈ ball w₀ (R + 2)) ⊆ I.image p := by
    intro q hq
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hq
    rw [mem_ball, dist_eq_norm] at h3
    obtain ⟨m, hm, e⟩ := M.matched h h2 (by linarith)
    exact Finset.mem_image.2 ⟨m, hm, e.symm⟩
  exact_mod_cast (Finset.card_le_card h1).trans Finset.card_image_le

end ExcAux

set_option maxHeartbeats 1000000 in
/-- **X3 (excellent disks).** -/
theorem excellentStatement : ExcellentStatement := by
  intro C₀ _ R η hR hη
  obtain ⟨κf, hκf, hκf1, HF⟩ := field_close C₀ hR hη
  obtain ⟨κp, hκp, hκp1, HP⟩ := pot_close (η := κf / 2) (by positivity)
  set κ := min (min κf κp) (η / 200) with hκd
  have k1 : κ ≤ κf := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κp := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ η / 200 := min_le_right _ _
  have hκ : 0 < κ := by positivity
  have k4 : κ ≤ 1 / 1000 := k1.trans hκf1
  obtain ⟨κg, hκg, HG⟩ := growth hR hκ
  set κn := min κg κ with hκnd
  have n1 : κn ≤ κg := min_le_left _ _
  have n2 : κn ≤ κ := min_le_right _ _
  have hκn : 0 < κn := by positivity
  have hκn1 : κn ≤ 1 / 1000 := n2.trans k4
  clear_value κn κ
  have hcE := cE_pos
  have hcB := cB_pos
  have herr := errB3c_nonneg
  have halp : 0 < alp := O.edgePressure_pos
  have hη1 : 0 < etaS ^ 2 := by unfold etaS; norm_num
  -- the size of the box
  set q := min (etaS ^ 2 / 6) (κn ^ 2 / 200) with hq
  have hq0 : 0 < q := by positivity
  set θ := min (min (1 / 100000) (κn / 1000000)) (q / (16 * (errB3c + 1))) with hθd
  have t1 : θ ≤ 1 / 100000 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ ≤ κn / 1000000 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : θ ≤ q / (16 * (errB3c + 1)) := min_le_right _ _
  have hθ : 0 < θ := by positivity
  clear_value θ
  have hθq : errB3c * (2 * θ) ^ 4 ≤ q := by
    rw [le_div_iff₀ (by positivity)] at t3
    have h1 : (2 * θ) ^ 4 ≤ 16 * θ := by
      have h2 : θ ^ 4 ≤ θ := by
        have := pow_le_pow_of_le_one hθ.le (by linarith) (show 1 ≤ 4 by norm_num)
        rwa [pow_one] at this
      calc (2 * θ) ^ 4 = 16 * θ ^ 4 := by ring
        _ ≤ _ := by linarith
    calc errB3c * (2 * θ) ^ 4 ≤ errB3c * (16 * θ) := mul_le_mul_of_nonneg_left h1 herr
      _ ≤ θ * (16 * (errB3c + 1)) := by nlinarith
      _ ≤ q := t3
  have hθ1 : errB3c * (2 * θ) ^ 4 ≤ etaS ^ 2 / 6 := hθq.trans (min_le_left _ _)
  -- the excess
  set ε := min (min (min (1 / 100000) (κn ^ 2 / 1600)) (min (alp / 32 * κn ^ 2) (cB / 2)))
    (min (κn ^ 2 / (200 * cE)) (κf / 60)) with hεd
  have e1 : ε ≤ 1 / 100000 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε ≤ κn ^ 2 / 1600 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε ≤ alp / 32 * κn ^ 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ cB / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e5 : ε ≤ κn ^ 2 / (200 * cE) := (min_le_right _ _).trans (min_le_left _ _)
  have e6 : ε ≤ κf / 60 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := by positivity
  clear_value ε
  have hπ := pi_gt_three
  have hπ2 := pi_lt_d2
  have e3' : ε < alp * π / 32 * κn ^ 2 := by
    have : 0 < alp * κn ^ 2 := by positivity
    nlinarith
  have hεc : ε < cB := by linarith
  have h5 : cE * ε + errB3c * (2 * θ) ^ 4 ≤ κn ^ 2 / 100 := by
    have h1 : cE * ε ≤ κn ^ 2 / 200 := by
      rw [le_div_iff₀ (by positivity)] at e5; linarith
    have h2 : errB3c * (2 * θ) ^ 4 ≤ κn ^ 2 / 200 := hθq.trans (min_le_right _ _)
    linarith
  have κκ : κn ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκn.le n2 2
  -- the flattening error
  set V : ℝ := π * (R + 2) ^ 2 + 4 * (R + 5) ^ 2 with hV
  have hV0 : 0 < V := by positivity
  obtain ⟨N₁, HN⟩ := exists_small hθ t1
  refine ⟨ε, min (min 1 (κf / 2)) (κf / (26 * V)), max N₁ (2 ^ 21), hε, by positivity, ?_⟩
  intro N hN X hX F δ A L hadm hδ D hfit w₀ hsub hex
  have d1 : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ κf / 2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ κf / (26 * V) := hδ.trans (min_le_right _ _)
  have hN21 : 2 ^ 21 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := le_trans (by norm_num) hN21
  have c : Cx X F D w₀ R θ ε :=
    { S := HN N ((le_max_left _ _).trans hN) A L hadm
      hs := KeptMargin.separated_of_minimizer hN3 hX
      hZ := Strain.SqrtLower.hull_of_minimizer hN21 X hX
      fit := hfit
      sub := hsub
      ex := hex
      hR := hR }
  -- the lattice
  have hnet := c.net hκn (by linarith) t2 e1 e2 e3'
  obtain ⟨p₀, hp₀, hpw₀⟩ := hnet.cov w₀ (by rw [sub_self, norm_zero]; linarith)
  rw [norm_sub_rev] at hpw₀
  have hcl := clip_bds
  obtain ⟨q₀, hq₀, hpq⟩ := c.edge hκn (by linarith) (by linarith) hθ1 hεc h5 hp₀ (by linarith)
  obtain ⟨α, o, hlat⟩ := HG (↑D.P) w₀ p₀ q₀ (hnet.mono n1) hp₀ hq₀ (by linarith) (hpq.trans n1)
  have G : ∀ κ', κ ≤ κ' → Reg D X F w₀ R α o κ' := fun κ' hκ' =>
    { net := hnet.mono (n2.trans hκ')
      lat := hlat.mono hκ'
      sepX := fun p hp i j hi hij => by
        have := c.sepX hκ (by linarith) (by linarith) e1 (by linarith) hp hi hij
        linarith
      facet := fun p hp i hi a ha hw => (c.facet' hκ e1 (by linarith) hp hi ha hw).trans hκ' }
  -- the potential
  have hpot : ∀ w, ‖w - w₀‖ ≤ R + 2 → (∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖) → |logPot D.P D.Z w - latZ α o w| ≤ κf := by
    intro w hw hoff
    have h1 := HP c (by linarith) (G κp k2) w hw (fun p hp => by linarith [hoff p hp])
    have h2 := hfit.pot w (hsub (by rw [mem_ball, dist_eq_norm]; linarith)) hoff
    have h3 := abs_add_le (logPot D.P D.Z w - rawZ X F w) (rawZ X F w - latZ α o w)
    rw [sub_add_sub_cancel] at h3
    linarith
  have hF : Fh D w₀ R α o κf := ⟨hR, hκf, hκf1, hsub, hlat.mono k1, hpot⟩
  have hmis : ∫ w in ball w₀ (R + 2), ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2 ≤ κf := by
    refine (mismatch_le D hR d1 hsub hex (count_le hF)).trans ?_
    rw [← hV]
    have h1 : δ * V ≤ κf / 26 := by
      rw [le_div_iff₀ (by positivity)] at d3
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : 2 * ε + δ * V ≤ κf * (2 / 60 + 1 / 26) := by linarith
    calc 4 * π * (2 * ε + δ * V) ≤ 4 * 3.15 * (κf * (2 / 60 + 1 / 26)) := by
          refine mul_le_mul (by linarith) h2 ?_ (by norm_num)
          have : 0 ≤ δ := D.s_nonneg.trans D.s_le
          positivity
      _ ≤ κf := by nlinarith
  obtain ⟨hfield, hpotI⟩ := HF hF hmis
  refine ⟨α, o, ⟨fun p hp hpw => ?_, fun l hl hlw => ?_, hfield, hpotI, fun p hp hpw l hl hpl => ?_⟩, fun w z hw hz => ?_⟩
  · obtain ⟨m, hm⟩ := hlat.lat p hp (by linarith)
    exact ⟨_, mem_Lat.2 ⟨m, rfl⟩, hm.trans (by linarith)⟩
  · obtain ⟨m, rfl⟩ := mem_Lat.1 hl
    obtain ⟨p, hp, h1⟩ := hlat.pts m (by linarith)
    exact ⟨p, hp, h1.trans (by linarith)⟩
  · exact (cell_close c (G κ le_rfl) hκ k4 (by linarith) hp hpw hl hpl).trans (by linarith)
  · exact (dir_close c (G κ le_rfl) hκ k4 (by linarith) hθ1 hεc hw hz).trans (by linarith)

end Paper3.SqrtLimit.X
