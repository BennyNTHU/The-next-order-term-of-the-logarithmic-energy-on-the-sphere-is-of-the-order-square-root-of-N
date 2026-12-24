import SqrtLimit.X.Glue.Total

/-!
# Node X7: the glued block

`glueStatement`: from a piece with chosen cuts to a block before the correction, with exactly neutral rectangles and the
energy budget. The construction is in `SqrtLimit/X/Glue/`.
Order of the constants: `C₀` → `Y` → `R₀` → `R, m` → `η, δ₀, a₀, L₀`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X

open Paper3.SqrtUpper (eHex)
open GlueAux

namespace GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L} {c : Cut D κ T m Y R η βl βr}

/-- The glued block, with its budget still in the coordinates of the piece. -/
theorem exists_pre (hF : Fine c) (hm : 0 < m) (hm1 : m ≤ 1) {ch : Choice c} (hQ : FreeQ c ch.Q) (hn : Neutral ch) :
    ∃ G : Pre, G.win = c.win ∧ G.R = R ∧ G.m = m ∧ G.βl = βl ∧ G.βr = βr ∧ G.bad.card ≤ c.bad.card + 2 ∧ G.xr - G.xl ≤ 2 * A ∧
      G.pts.card = (pt c ch.Q).card ∧ G.budget =
        ((∑ p ∈ pt c ch.Q, (2 * AA c p + log (rr ch.Q p) - 1)) + ∫ w in Sc ch, OM c ch.Q w) +
        (∫ w in Sc ch \ WW ch, ms c ch.Q w) / (2 * π) + (∫ w in WW ch, ms c ch.Q w) / π +
        16 / π * ∑ i, ((rx1 ch i - rx0 ch i) ^ 2 + (ry1 ch i - ry0 ch i) ^ 2) * ∫ w, fd ch i w ^ 2 := by
  obtain ⟨Sh, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := shape hF hm hm1 ch hQ
  have hok := Sc_ok hF ch
  have hfin : volume (Sc ch) ≠ ⊤ := hok.bdd.measure_lt_top.ne
  obtain ⟨M, hM⟩ := ZT_lip hF ch.Q
  obtain ⟨M', hM'⟩ := fd_bdd hF ch
  have hgr := ZT_grad hF ch.Q
  have hmis : ∀ X : Set ℂ, ∀ᵐ w ∂(volume.restrict X), ms c ch.Q w =
      ‖E1 c ch.Q w - gradient (logPot (pt c ch.Q) (ZT c ch.Q)) w‖ ^ 2 := fun X => by
    filter_upwards [ae_restrict_of_ae hgr] with w hw
    rw [hw]; rfl
  obtain ⟨G, g1, g2⟩ := mkPre (bb c) Sh (Sc ch) (pt c ch.Q) s1 s2 (E1 c ch.Q) (ZT c ch.Q) M _ (rx0 ch) (rx1 ch) (ry0 ch) (ry1 ch)
    (fd ch) hM (tau_S hF hQ hok).2 (measurable_E1 _).aestronglyMeasurable (fun r hr => E1_sq_int hF hQ hok.meas hfin hr)
    ((ms_int hF hQ hfin).congr (hmis _))
    ((measurable_E1 _).sub (measurable_gradient _)).aestronglyMeasurable (E1_pole_bound hF hQ _)
    (fun φ hφ => (weak_Sc hF hQ hφ).1) (fun i => (RB_dim hF i).1) (fun i => (RB_dim hF i).2)
    (fun i => by rw [RB_eq]; exact RB_Sc hF i) (fun w => by simp only [RB_eq]; exact RB_overlap hF w)
    fd_meas ⟨M', hM'⟩ (fun i w hw => fd_off hF i (by rwa [RB_eq] at hw)) (fd_neutral hF hn) (fun φ hφ => (weak_Sc hF hQ hφ).2)
  refine ⟨G, by rw [g1, s4], by rw [g1, s5], by rw [g1, s6], by rw [g1, s7], by rw [g1, s8], by rw [g1]; exact s9,
    by rw [g1]; exact s10, by rw [g1]; exact s3, ?_⟩
  have hU : (⋃ i, boxC (rx0 ch i) (rx1 ch i) (ry0 ch i) (ry1 ch i)) = UU ch := iUnion_congr fun i => RB_eq ch i
  have e1 : ∫ z in Sc ch \ UU ch, ‖E1 c ch.Q z - gradient (logPot (pt c ch.Q) (ZT c ch.Q)) z‖ ^ 2 =
      ∫ w in Sc ch \ WW ch, ms c ch.Q w := by
    rw [setIntegral_congr_set ((ae_eq_refl (Sc ch)).diff (UU_ae hF ch))]
    exact (integral_congr_ae (hmis _)).symm
  have e2 : ∫ z in UU ch, ‖E1 c ch.Q z - gradient (logPot (pt c ch.Q) (ZT c ch.Q)) z‖ ^ 2 = ∫ w in WW ch, ms c ch.Q w := by
    rw [setIntegral_congr_set (UU_ae hF ch)]
    exact (integral_congr_ae (hmis _)).symm
  rw [g2, hU, e1, e2]

end GlueAux

set_option maxHeartbeats 1000000 in
/-- **X7.** -/
theorem glueStatement : GlueStatement := by
  intro C₀ hC₀
  have hgam := gam_nonneg
  refine ⟨gam + 5, by linarith, fun κ T hκ hκ1 hT => ?_⟩
  have hKG := KG_ge C₀
  have hKB := KB_ge C₀
  have hKF : 1 ≤ KF C₀ := by
    have h1 := alp_nonneg
    have h2 : 1 ≤ BB C₀ ^ 2 := one_le_pow₀ (BB_ge C₀).1
    unfold KF; nlinarith
  have hKE : 0 ≤ KE C₀ := by have := KC_ge C₀; have := abs_nonneg C₀; unfold KE; positivity
  have hH := abs_nonneg eHex
  set Y : ℝ := max 20 (6 + KB C₀) with hY
  have hY20 : 20 ≤ Y := le_max_left _ _
  have hYK : 6 + KB C₀ ≤ Y := le_max_right _ _
  set r1 : ℝ := (3602 * KG C₀ + 68 * |eHex|) / κ with hr1
  set r2 : ℝ := 26000 * (T * Y / κ) + Y with hr2
  refine ⟨Y, max (4 * Y + 40) (max r1 r2), by linarith, le_trans (by linarith) (le_max_left _ _), fun R m hR0 _ hm hm1 => ?_⟩
  have hR1 : 4 * Y + 40 ≤ R := (le_max_left _ _).trans hR0
  have hR2 : r1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR0)
  have hR3 : r2 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR0)
  have hR120 : 120 ≤ R := by linarith
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ (by linarith)
  -- the small numbers
  set ε : ℝ := κ / (10 ^ 12 * (KF C₀ * R ^ 4)) with hε
  have hden : 1 ≤ KF C₀ * R ^ 4 := by nlinarith
  have hε0 : 0 < ε := by positivity
  have hεe : ε * (KF C₀ * R ^ 4) = κ / 10 ^ 12 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 / 10 ^ 12 := by
    have : ε * 1 ≤ ε * (KF C₀ * R ^ 4) := mul_le_mul_of_nonneg_left hden hε0.le
    rw [hεe] at this
    linarith
  set W : ℝ := 10 * |eHex| + 4 * (KE C₀ * (1 + 30 * R ^ 2)) with hW
  have hW0 : 0 ≤ W := by positivity
  set a₀ : ℝ := κ / (Y * W + 1) with ha₀
  have ha0 : 0 < a₀ := by have : 0 ≤ Y * W := mul_nonneg (by linarith) hW0; positivity
  refine ⟨a₀, ε, 4 * R / (1 - κ) + 1, min ε (κ / (2 * T + 80)), ha0, hε0, lt_min hε0 (by positivity),
    fun δ A L βl βr hδ0 hδ hA hAL hL D hTL c => ?_⟩
  have hδε : δ ≤ ε := hδ.trans (min_le_left _ _)
  have hδT : δ * (2 * T + 80) ≤ κ := by
    have := hδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have h1κ : 0 < 1 - κ := by linarith
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 4 * R / (1 - κ) := by positivity
    linarith
  have hL4 : 4 * R ≤ (1 - κ) * L := by
    have h : 4 * R / (1 - κ) ≤ L := by linarith
    rw [div_le_iff₀ h1κ] at h; linarith
  have hwin : 4 ≤ c.win := by
    have h := hL4.trans c.long
    have : (4 : ℝ) ≤ c.win := le_of_mul_le_mul_right h (by linarith)
    exact_mod_cast this
  have hF : Fine c := ⟨hY20, hR1, hε0, hε1.trans (by norm_num), hwin⟩
  have hnR : (c.win : ℝ) * R ≤ L := by
    have h1 := c.low_room
    have h2 := c.high_room
    linarith
  have hn0 : (0 : ℝ) ≤ c.win := Nat.cast_nonneg _
  have hnL : (c.win : ℝ) ≤ L := by nlinarith
  -- the smallness conditions
  have hRR : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hR1' : R ≤ R ^ 4 := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ R by linarith) (show 1 ≤ 4 by norm_num)
  have hs : 16 * R * (KF C₀ * (2 * bW R ε δ)) ≤ 1 / 2 := by
    have e1 : 16 * R * (KF C₀ * (2 * bW R ε δ)) = 128 * 10 ^ 6 * (KF C₀ * R ^ 2 * (ε + δ)) := by unfold bW; ring
    have h1 : KF C₀ * R ^ 2 * (ε + δ) ≤ KF C₀ * R ^ 4 * (2 * ε) := by gcongr; linarith
    rw [e1]
    linarith
  have hρ : ρw κ T Y δ ≤ R := by
    refine le_trans ?_ hR3
    have : Y * δ ≤ Y * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    unfold ρw; linarith
  have hδ1 : 20000 * δ ≤ 1 := by linarith
  -- the choice of the new points, the block, the budget
  obtain ⟨ch, hQ, n1, n2, n3⟩ := exists_choice hF (by linarith) hs hρ hYK
  have hn : Neutral ch := ⟨n1, n2⟩
  obtain ⟨G, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := exists_pre hF hm hm1 hQ hn
  refine ⟨G, g1, g2, g3, g4, g5, g6, g7, ?_⟩
  have t1 := energy_total hF (by linarith) hL1 hTL hQ hn
  have t2 := boxes_total hF hδ1 hs hρ hQ hn
  rw [g9, g8]
  -- the four errors
  have f1 : 2 * (c.win : ℝ) * (KF C₀ * (26 * ε + 1000 * (R * δ) + 2 * bW R ε δ) + 240 * R ^ 3 * (KF C₀ * (2 * bW R ε δ))) ≤ κ * L := by
    have h1 : KF C₀ * (26 * ε + 1000 * (R * δ) + 2 * bW R ε δ) + 240 * R ^ 3 * (KF C₀ * (2 * bW R ε δ)) ≤
        4 * 10 ^ 9 * (ε * (KF C₀ * R ^ 4)) := by
      have k1 : bW R ε δ ≤ 8 * 10 ^ 6 * (R * ε) := by
        unfold bW
        have : R * (ε + δ) ≤ R * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have k2 : R * δ ≤ R * ε := mul_le_mul_of_nonneg_left hδε (by linarith)
      have k3 : R * ε ≤ R ^ 4 * ε := mul_le_mul_of_nonneg_right hR1' hε0.le
      have k4 : ε ≤ R ^ 4 * ε := le_mul_of_one_le_left hε0.le hR4
      have k5 : 240 * R ^ 3 * (2 * bW R ε δ) ≤ 240 * R ^ 3 * (2 * (8 * 10 ^ 6 * (R * ε))) := by gcongr
      have k6 : 240 * R ^ 3 * (2 * (8 * 10 ^ 6 * (R * ε))) = 3.84 * 10 ^ 9 * (R ^ 4 * ε) := by ring
      have k7 : 26 * ε + 1000 * (R * δ) + 2 * bW R ε δ + 240 * R ^ 3 * (2 * bW R ε δ) ≤ 4 * 10 ^ 9 * (R ^ 4 * ε) := by linarith
      calc _ = KF C₀ * (26 * ε + 1000 * (R * δ) + 2 * bW R ε δ + 240 * R ^ 3 * (2 * bW R ε δ)) := by ring
        _ ≤ KF C₀ * (4 * 10 ^ 9 * (R ^ 4 * ε)) := mul_le_mul_of_nonneg_left k7 (by linarith)
        _ = _ := by ring
    rw [hεe] at h1
    have h2 : 2 * (c.win : ℝ) * (KF C₀ * (26 * ε + 1000 * (R * δ) + 2 * bW R ε δ) + 240 * R ^ 3 * (KF C₀ * (2 * bW R ε δ))) ≤
        2 * L * (4 * 10 ^ 9 * (κ / 10 ^ 12)) := by
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h3 : 0 ≤ κ * L := by positivity
    linarith
  have f2 : (c.win : ℝ) * (3602 * KG C₀ + 68 * |eHex|) ≤ κ * L := by
    have h1 : 3602 * KG C₀ + 68 * |eHex| ≤ R * κ := by rwa [hr1, div_le_iff₀ hκ] at hR2
    have h2 := mul_le_mul_of_nonneg_left h1 hn0
    have h3 := mul_le_mul_of_nonneg_right hnR hκ.le
    linarith
  have f3 : A * Y * W ≤ κ * L := by
    have h0 : 0 ≤ Y * W := mul_nonneg (by linarith) hW0
    have h1 : A * (Y * W + 1) ≤ κ * L := by
      have h2 := mul_le_mul_of_nonneg_right hAL (by linarith : 0 ≤ Y * W + 1)
      have h3 : a₀ * L * (Y * W + 1) = κ * L := by rw [ha₀]; field_simp
      linarith
    linarith
  have f4 : 2 * (δ * (T * L)) + 76 * (δ * L) ≤ κ * L := by
    have h1 := mul_le_mul_of_nonneg_right hδT (by linarith : 0 ≤ L)
    have h2 : 0 ≤ δ * L := by positivity
    linarith
  have f5 : |eHex| * (ch.Q.card : ℝ) ≤ |eHex| * (68 * c.win + 10 * (A * Y)) := mul_le_mul_of_nonneg_left n3 hH
  have e3 : A * Y * W = |eHex| * (10 * (A * Y)) + 4 * (A * Y) * (KE C₀ * (1 + 30 * R ^ 2)) := by rw [hW]; ring
  have h6 : 0 ≤ κ * L := by positivity
  have e4 : (gam + 5) * κ * L = gam * (κ * L) + 5 * (κ * L) := by ring
  rw [e4]
  linarith

end Paper3.SqrtLimit.X
