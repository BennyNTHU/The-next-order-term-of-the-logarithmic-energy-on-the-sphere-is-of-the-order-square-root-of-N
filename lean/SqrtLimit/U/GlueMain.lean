import SqrtLimit.U.Glue.Choice

/-!
# Node U, sub-prop (R): `GlueProp`

A rotated copy of one patch in every region of the skeleton, strips along the block arcs, lumps elsewhere. Order of the
choices: skeleton, `κ` → `w, C₁, η` of the blocks → size `δ` of the small rotations → patch (`κ'`, `r`) → `N₀`.
Parts: `Glue/Rot` (rotations), `Glue/Avg` (averaging over small rotations), `Glue/Cover` (`Spread`), `Glue/Interval`,
`Glue/Angle`, `Glue/Geom`, `Glue/Data` (the mixed packing and its leftover region), `Glue/Sums`, `Glue/Build`,
`Glue/Choice`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy GlueAux
open Paper3.SqrtUpper (σ rhoOf rhoN cellArea)
open Paper3.SqrtUpper.P1 (Frame)

/-- **(R) Gluing.** -/
theorem glueProp : GlueProp := by
  intro hG hS s₀ hs₀
  set s₁ := min s₀ (1 / 2) with hs₁
  have hs₁0 : 0 < s₁ := lt_min hs₀ (by norm_num)
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := hG s₁ hs₁0
  obtain ⟨CS, cS, mS, hCS, hcS, hmS, hS⟩ := hS s₁ hs₁0
  refine ⟨CG + CS + 2, max (max cG cS) 5, 10000 + 200 * CG, mS, by positivity,
    le_trans (by norm_num) (le_max_right _ _), by positivity, hmS, ?_⟩
  intro J sk hsk κ hκ
  have hab : ∀ j, -1 ≤ sk.a j ∧ sk.b j ≤ 1 := fun j => ⟨(hsk.ab j).1, (hsk.ab j).2.2⟩
  have hnB : (0 : ℝ) ≤ sk.nB := Nat.cast_nonneg _
  have hnR : (0 : ℝ) ≤ sk.nR := Nat.cast_nonneg _
  have hnL : (0 : ℝ) ≤ sk.nL := Nat.cast_nonneg _
  -- strips
  set κ₁ := κ / (10 * (sk.nB + 1)) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁s : 2 * sk.nB * κ₁ ≤ κ / 5 := by
    rw [hκ₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  choose w C₁ η hw hC₁ hη hS using fun j => hS (sk.blk j) (hsk.m_le j) κ₁ hκ₁0
  obtain ⟨η₀, hη₀, hη₀le⟩ := pos_lb η hη
  obtain ⟨wm, hwm0, hwm⟩ := ub w
  obtain ⟨M, hM0, hM⟩ := ub fun j => C₁ j + 4 * (2 * (2 * w j + 33) + 1) ^ 2
  -- the tubes
  obtain ⟨w₀', hw₀', htube⟩ := hsk.tube
  set w₀ := min w₀' (1 / 2) with hw₀
  have hw₀0 : 0 < w₀ := lt_min hw₀' (by norm_num)
  have hw₀l : w₀ ≤ w₀' := min_le_left _ _
  have hw₀h : w₀ ≤ 1 / 2 := min_le_right _ _
  -- rotations
  set q : ℝ := (1 / 4) ^ J with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ := q / 400 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 50 := by rw [hδ]; linarith
  set X := M + 4 * sk.nB + 4 * sk.nL with hX
  have hX0 : 0 ≤ X := by positivity
  set lam := κ₁ with hlam
  -- the patch
  obtain ⟨κ', hκ'0, k1, k2, k3, k4, k5⟩ := exists_kappa hq0 hη₀ hκ₁0 hδ0 hκ hX0 hnB hnR
  set r := 2 * wm + 20 with hr
  obtain ⟨N₁, hG⟩ := hG J κ' r hκ'0 (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_small hη₀ hw₀0 hwm0 hX0 hκ N₁
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨e3, e4, r1, r2, r3, r4, hsm⟩ := hN₀ N hN
  have hA : 0 < cellArea N := SqrtUpper.cellArea_pos e4
  have hρ : 0 < rhoN N := SqrtUpper.rhoN_pos e4
  have hρA : rhoOf (cellArea N) = rhoN N := rfl
  obtain ⟨pt, H₀, hpt⟩ := hG N e3
  set BG := CG * ((J + 1) * (1 / 8) ^ J) + κ' with hBG
  -- the rotations
  have hBo : IsOpen (⋃ q, pt.pure q) := isOpen_iUnion hpt.isOpen_pure
  choose H₀' hu hv hw' hrot using fun i =>
    exists_rot hsk (J_large hCG hsk) H₀ hBo.measurableSet.compl hδ0 hδ1 hpt.area k4 i
  have h4δ : 4 * δ = q / 100 := by rw [hδ]; ring
  rw [h4δ] at hu hv hw'
  let g : Fin sk.nR → Rot := fun i => rotTo (H₀' i) (sk.H i)
  have hg : ∀ i, (g i).frame (H₀' i) = sk.H i := fun i => rotTo_frame _ _
  -- the strips
  have hstrip : ∀ s : Ix pt g, ∃ st : Strip (cellArea N), st.Good (sk.blk s.1) (sk.F s.1) ((g (sk.l s.1)).frame (pt.fr s.2.1.1))
      ((g (sk.r s.1)).frame (pt.fr s.2.1.2)) (w s.1 * rhoOf (cellArea N)) (sInf (cut pt g s.1 s.2.1))
      (sSup (cut pt g s.1 s.2.1)) s₁ cS CS (C₁ s.1) κ₁ := by
    intro s
    obtain ⟨c1, c2, c3, -, -, -⟩ := cut_ends pt g hpt hab s
    obtain ⟨t, ht⟩ := s.2.2
    have hn := arc_near hsk s.1 ht.1.1.1 ht.1.1.2
    refine hS s.1 N e4 (lt_of_lt_of_le r1 (hη₀le _)) _ _ _ _ _ (by linarith [hab s.1]) c2 (by linarith [hab s.1])
      (fun t h0 h1 => ?_) ?_ ?_
    · have := near_G pt g hpt hab s h0 h1
      exact ⟨this.1.trans (k2.trans (hη₀le _)), this.2.trans (k2.trans (hη₀le _))⟩
    · exact angle_ok pt hpt (hg _) hCG k1 (hu _) (hv _) (hw' _) ht.2.2 hn.2 (sk.blk s.1).m_le (hsk.m_ge s.1)
        (hsk.fit_r s.1)
    · exact angle_ok pt hpt (hg _) hCG k1 (hu _) (hv _) (hw' _) ht.1.2 hn.1 (sk.blk s.1).m_le (hsk.m_ge s.1)
        (hsk.fit_l s.1)
  choose st hst using hstrip
  have hwr : ∀ j, w j * rhoOf (cellArea N) ≤ wm * rhoN N := fun j => mul_le_mul_of_nonneg_right (hwm j) hρ.le
  have HD : (mkD pt g w st).Good w₀ s₁ cS CS κ₁ C₁ :=
    mkD_good pt g hpt hsk hA (min_le_right _ _) r2 hw (fun j => by rw [hr]; linarith [hwm j]) hw₀h
      ⟨fun j z h => htube.1 j z (lt_of_lt_of_le h hw₀l),
        fun j j' hj z z' h1 h2 h3 h4 => htube.2 j j' hj z z' (lt_of_lt_of_le h1 hw₀l) h2 h3
          (lt_of_lt_of_le h4 hw₀l)⟩
      (fun j => by have := hwr j; rw [hρA] at this ⊢; linarith)
      (fun j => by have := hwr j; rw [hρA] at this ⊢; linarith) hst
  have hBud : (mkD pt g w st).Budget C₁ κ₁ cG BG lam (sk.nB * (2 * pt.Q)) M κ := by
    refine
      { κ₁_nonneg := hκ₁0.le
        lam_nonneg := hκ₁0.le
        C₁_nonneg := hC₁
        M_ge := hM
        M_nonneg := hM0
        restP := fun i => (patch_budget pt hpt (g i) (hg i) (hu i) (hsk.near i) hρ.le).1
        strainP := fun i => (patch_budget pt hpt (g i) (hg i) (hu i) (hsk.near i) hρ.le).2
        card_S := ?_
        badV := fun j => ?_
        small₂ := hκ₁s
        small₃ := by rw [hlam]; linarith
        small₄ := ?_ }
    · classical
      have := card_Ix pt g hpt hab
      have h2 : (Fintype.card (Ix pt g) : ℝ) ≤ ((sk.nB * (2 * pt.Q) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      refine le_trans (le_of_eq ?_) h2
      congr 1
    · refine (measure_mono (bad_sub pt g hpt hab w st j)).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add (hrot _ j (Or.inl rfl)) (hrot _ j (Or.inr rfl))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    · rw [← hX, hρA]
      have hc : pt.Q * (rhoN N * Lg (rhoN N)) ≤ κ' := by
        have := hpt.card
        rw [hρA] at this
        refine le_trans (le_of_eq ?_) this
        unfold Lg; ring
      have h2 : 2 * sk.nB * X * (pt.Q * (rhoN N * Lg (rhoN N))) ≤ 2 * sk.nB * X * κ' := by gcongr
      calc _ = 2 * sk.nB * X * (pt.Q * (rhoN N * Lg (rhoN N))) + X * (rhoN N * Lg (rhoN N)) := by ring
        _ ≤ _ := by linarith
  have hgood := GData.mix_good HD hBud hκ hCS hCG hsk.ab (fun j => (hsk.ab' j).2.1) hBG k3
    (c₀ := max (max cG cS) 5) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  exact ⟨GData.mix HD, { hgood with s_le := fun j => (hgood.s_le j).trans (min_le_left _ _) }⟩

end Paper3.SqrtLimit.U
