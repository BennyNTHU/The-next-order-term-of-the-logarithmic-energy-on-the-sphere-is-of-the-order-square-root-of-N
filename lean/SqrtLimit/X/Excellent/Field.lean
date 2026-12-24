import SqrtLimit.X.Excellent.Cacc

/-!
# X3, part 11: closeness of the field

On the disk of radius `R + 5/2` let `V = E + Σ ∇log |w − p_m| − ∇hg` (the poles of `E` and of the lattice field are
removed). `V` is bounded and divergence-free (`Vweak`), and `V = (E − ∇z) + ∇ξ` with the Lipschitz function
`ξ = z − latZ + Σ (log |w − p_m| − log |w − l_m|)`, which is small off the points. `cacc` gives `∫ |V|²` small.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy.Triangular (spacing)

/-- The lattice points in a disk: finitely many, with a bound. -/
theorem exists_I (α : ℝ) (o w₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ I : Finset (ℤ × ℤ), (∀ m, m ∈ I ↔ ‖lp α o m - w₀‖ ≤ r) ∧ (I.card : ℝ) ≤ 4 * (r + 1) ^ 2 := by
  have hs := spacing_bds
  have bound : ∀ J : Finset (ℤ × ℤ), (∀ m ∈ J, ‖lp α o m - w₀‖ ≤ r) → (J.card : ℝ) ≤ 4 * (r + 1) ^ 2 := by
    intro J hJ
    have hd : (J : Set (ℤ × ℤ)).PairwiseDisjoint fun m => ball (lp α o m) (1 / 2) := by
      intro m _ m' _ h
      refine ball_disjoint_ball ?_
      rw [dist_eq_norm]; linarith [lp_sep (α := α) (o := o) h]
    have h1 : (∑ m ∈ J, volume.real (ball (lp α o m) (1 / 2))) = volume.real (⋃ m ∈ J, ball (lp α o m) (1 / 2)) :=
      (measureReal_biUnion_finset hd fun _ _ => measurableSet_ball).symm
    have h2 : volume.real (⋃ m ∈ J, ball (lp α o m) (1 / 2)) ≤ volume.real (ball w₀ (r + 1)) := by
      refine measureReal_mono (iUnion₂_subset fun m hm => ball_subset_ball' ?_) measure_ball_lt_top.ne
      rw [dist_eq_norm]; linarith [hJ m hm]
    have vb : ∀ (c : ℂ) (ρ : ℝ), 0 ≤ ρ → volume.real (ball c ρ) = π * ρ ^ 2 := fun c ρ hρ => by
      rw [measureReal_def, Complex.volume_ball]
      simp [ENNReal.toReal_ofReal hρ]; ring
    rw [← h1, vb _ _ (by linarith)] at h2
    simp only [vb _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.sum_const, nsmul_eq_mul] at h2
    have := pi_pos
    have h3 : π * ((J.card : ℝ) / 4) ≤ π * (r + 1) ^ 2 := by linarith
    linarith [le_of_mul_le_mul_left h3 this]
  have hfin : {m : ℤ × ℤ | ‖lp α o m - w₀‖ ≤ r}.Finite := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * (r + 1) ^ 2)
    obtain ⟨J, hJ, hc⟩ := Set.Infinite.exists_subset_card_eq h n
    have := bound J fun m hm => hJ hm
    rw [hc] at this; linarith
  refine ⟨hfin.toFinset, fun m => by simp, bound _ fun m hm => by simpa using hm⟩

theorem vol_ball (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) : volume.real (ball c ρ) = π * ρ ^ 2 := by
  rw [measureReal_def, Complex.volume_ball]
  simp [ENNReal.toReal_ofReal hρ]; ring

theorem log_sub_le {x y b : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) : |log x - log y| ≤ |x - y| / b := by
  have key : ∀ x y : ℝ, b ≤ x → b ≤ y → log x - log y ≤ |x - y| / b := by
    intro x y hx hy
    have hx0 := hb.trans_le hx
    have hy0 := hb.trans_le hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    rw [h2] at h1
    refine h1.trans ?_
    calc (x - y) / y ≤ |x - y| / y := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor
  · have := key y x hy hx
    rw [abs_sub_comm] at this; linarith
  · exact key x y hx hy

theorem polU_sub_le {p l w : ℂ} {b : ℝ} (hb : 0 < b) (hp : b ≤ ‖w - p‖) (hl : b ≤ ‖w - l‖) :
    ‖polU p w - polU l w‖ ≤ ‖p - l‖ / b ^ 2 := by
  have e : ∀ q : ℂ, polU q w = (starRingEnd ℂ (w - q))⁻¹ := by
    intro q
    rw [polU]
    by_cases h : w - q = 0
    · rw [h]; simp
    · have h1 : (starRingEnd ℂ) (w - q) ≠ 0 := (map_ne_zero _).2 h
      have h2 : ((‖w - q‖ ^ 2 : ℝ) : ℂ) = (w - q) * starRingEnd ℂ (w - q) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h2]; field_simp
  have hp0 : w - p ≠ 0 := norm_pos_iff.1 (hb.trans_le hp)
  have hl0 : w - l ≠ 0 := norm_pos_iff.1 (hb.trans_le hl)
  have h1 : (starRingEnd ℂ) (w - p) ≠ 0 := (map_ne_zero _).2 hp0
  have h2 : (starRingEnd ℂ) (w - l) ≠ 0 := (map_ne_zero _).2 hl0
  rw [e, e, inv_sub_inv h1 h2, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, ← map_sub, Complex.norm_conj,
    show w - l - (w - p) = p - l by ring, sq]
  gcongr

variable {C₀ δ A L : ℝ}

/-- The hypotheses for the field. -/
structure Fh (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (κ : ℝ) : Prop where
  hR : 1 ≤ R
  hκ : 0 < κ
  hκ1 : κ ≤ 1 / 1000
  sub : ball w₀ (3 * R + 10) ⊆ inner A L
  lat : NearLat (↑D.P) w₀ R α o κ
  pot : ∀ w, ‖w - w₀‖ ≤ R + 2 → (∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖) → |logPot D.P D.Z w - latZ α o w| ≤ κ

/-- The lattice points `I` and the points `p m` of the piece next to them. -/
structure Mt (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (κ : ℝ) (I : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℂ) : Prop where
  mem : ∀ m, m ∈ I ↔ ‖lp α o m - w₀‖ ≤ R + 4
  card : (I.card : ℝ) ≤ 4 * (R + 5) ^ 2
  pP : ∀ m ∈ I, p m ∈ D.P
  near : ∀ m ∈ I, ‖p m - lp α o m‖ ≤ κ

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R α : ℝ} {o : ℂ} {κ : ℝ} (h : Fh D w₀ R α o κ)

include h in
theorem Fh.exists_mt : ∃ I p, Mt D w₀ R α o κ I p := by
  classical
  have hR := h.hR
  obtain ⟨I, hI, hc⟩ := exists_I α o w₀ (r := R + 4) (by linarith)
  have hp : ∀ m, ∃ q, m ∈ I → q ∈ D.P ∧ ‖q - lp α o m‖ ≤ κ := fun m => by
    by_cases hm : m ∈ I
    · obtain ⟨q, h1, h2⟩ := h.lat.pts m (by linarith [(hI m).1 hm])
      exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose p hp using hp
  exact ⟨I, p, hI, hc.trans (le_of_eq (by ring)), fun m hm => (hp m hm).1, fun m hm => (hp m hm).2⟩

variable {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ} (M : Mt D w₀ R α o κ I p)
include h M

theorem Mt.inj : Set.InjOn p I := by
  intro m hm m' hm' he
  by_contra hne
  have h1 := lp_sep (α := α) (o := o) hne
  have h2 := M.near m hm
  have h3 := M.near m' hm'
  rw [he] at h2
  have : ‖lp α o m - lp α o m'‖ ≤ 2 * κ := by
    calc _ = ‖(p m' - lp α o m') - (p m' - lp α o m)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  linarith [spacing_bds.1, h.hκ1]

/-- Points of the piece near the disk are matched. -/
theorem Mt.matched {q : ℂ} (hq : q ∈ D.P) (hqw : ‖q - w₀‖ ≤ R + 29 / 10) : ∃ m ∈ I, q = p m := by
  obtain ⟨m, hm⟩ := h.lat.lat q hq (by linarith)
  have h1 := norm_sub_le_norm_sub_add_norm_sub (lp α o m) q w₀
  rw [norm_sub_rev (lp α o m) q] at h1
  have hmI : m ∈ I := (M.mem m).2 (by linarith [h.hκ1])
  refine ⟨m, hmI, ?_⟩
  by_contra hne
  have h2 := D.sep q hq (p m) (M.pP m hmI) hne
  have h3 := M.near m hmI
  have : ‖q - p m‖ ≤ 2 * κ := by
    calc _ = ‖(q - lp α o m) - (p m - lp α o m)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  linarith [h.hκ1]

omit h in
/-- A lattice point of `I` next to a point of the disk. -/
theorem Mt.close {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) : ∃ m ∈ I, ‖w - lp α o m‖ < spacing := by
  obtain ⟨m, hm⟩ := exists_lp_near α o w
  have h1 := norm_sub_le_norm_sub_add_norm_sub (lp α o m) w w₀
  rw [norm_sub_rev (lp α o m) w] at h1
  exact ⟨m, (M.mem m).2 (by linarith), by linarith [spacing_bds.1]⟩

open Classical in
/-- The unmatched points are far. -/
theorem Mt.rest {q : ℂ} (hq : q ∈ D.P \ I.image p) {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) : 4 / 10 ≤ ‖w - q‖ := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
  by_contra hc
  push Not at hc
  have h3 := norm_sub_le_norm_sub_add_norm_sub q w w₀
  rw [norm_sub_rev q w] at h3
  obtain ⟨m, hm, e⟩ := M.matched h h1 (by linarith)
  exact h2 (Finset.mem_image.2 ⟨m, hm, e.symm⟩)

open Classical in
omit h in
theorem Mt.sub : I.image p ⊆ D.P := fun q hq => by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hq; exact M.pP m hm

open Classical in
theorem Mt.sum_split (f : ℂ → ℂ) : ∑ q ∈ D.P, f q = ∑ m ∈ I, f (p m) + ∑ q ∈ D.P \ I.image p, f q := by
  rw [← Finset.sum_sdiff M.sub, add_comm, Finset.sum_image (M.inj h)]

open Classical in
theorem Mt.sum_splitR (f : ℂ → ℝ) : ∑ q ∈ D.P, f q = ∑ m ∈ I, f (p m) + ∑ q ∈ D.P \ I.image p, f q := by
  rw [← Finset.sum_sdiff M.sub, add_comm, Finset.sum_image (M.inj h)]

end

/-- The field without poles. -/
def Eb (D : Piece C₀ δ A L) (α : ℝ) (o : ℂ) (I : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℂ) (w : ℂ) : ℂ :=
  D.E w + ∑ m ∈ I, polU (p m) w - gradient (hg α o I) w

/-- The same, cut off. -/
def Vf (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (I : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℂ) : ℂ → ℂ :=
  (closedBall w₀ (R + 5 / 2)).indicator (Eb D α o I p)

section
variable {D : Piece C₀ δ A L} {w₀ : ℂ} {R α : ℝ} {o : ℂ} {κ : ℝ} (h : Fh D w₀ R α o κ)
  {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ} (M : Mt D w₀ R α o κ I p)

theorem Eb_meas : Measurable (Eb D α o I p) :=
  (D.measurable_E.add (Finset.measurable_sum _ fun m _ => measurable_polU (p m))).sub (measurable_gradient _)

theorem Vf_meas : Measurable (Vf D w₀ R α o I p) := Eb_meas.indicator isClosed_closedBall.measurableSet

include M in
theorem Mt.hgC {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) : ContDiffAt ℝ 2 (hg α o I) w ∧ (Laplacian.laplacian (hg α o I)) w = 2 * π := by
  obtain ⟨m, hm, hmw⟩ := M.close hw
  exact ⟨hg_contDiffAt hm hmw, hg_lap hm hmw⟩

include M in
/-- `∇hg` is bounded on the disk. -/
theorem Mt.hg_bound : ∃ B, 0 ≤ B ∧ ∀ w ∈ closedBall w₀ (R + 5 / 2), ‖gradient (hg α o I) w‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ (R + 5 / 2)).exists_bound_of_continuousOn (f := fderiv ℝ (hg α o I)) (fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    exact (((M.hgC hw).1.fderiv_right (m := 1) (by norm_num)).continuousAt).continuousWithinAt)
  refine ⟨max B 0, le_max_right _ _, fun w hw => ?_⟩
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact (hB w hw).trans (le_max_left _ _)

theorem not_mem_P (P : Finset ℂ) : ∀ᵐ w : ℂ, w ∉ P := by
  have := (P.finite_toSet.countable).ae_notMem (volume : Measure ℂ)
  simpa using this

include h in
theorem Fh.mrec {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) : w ∈ recC (-A) A 0 L := by
  have h1 := h.sub (show w ∈ ball w₀ (3 * R + 10) by rw [mem_ball, dist_eq_norm]; linarith [h.hR])
  exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩

include h M

theorem Mt.V_bound : ∃ B, 0 ≤ B ∧ ∀ᵐ w, ‖Vf D w₀ R α o I p w‖ ≤ B := by
  classical
  obtain ⟨B1, hB1⟩ := D.field_bound
  obtain ⟨B2, hB2, hB2'⟩ := M.hg_bound
  refine ⟨max B1 0 + (D.P \ I.image p).card * (4 / 10)⁻¹ + B2, by positivity, ?_⟩
  filter_upwards [not_mem_P D.P] with w hw
  unfold Vf
  by_cases hwb : w ∈ closedBall w₀ (R + 5 / 2)
  · rw [indicator_of_mem hwb]
    have hwb' : ‖w - w₀‖ ≤ R + 5 / 2 := by rwa [mem_closedBall, dist_eq_norm] at hwb
    have h1 := hB1 w (h.mrec hwb') hw
    change ‖D.E w + ∑ q ∈ D.P, polU q w‖ ≤ B1 at h1
    have e : Eb D α o I p w = (D.E w + ∑ q ∈ D.P, polU q w) - ∑ q ∈ D.P \ I.image p, polU q w - gradient (hg α o I) w := by
      rw [Eb, M.sum_split h fun q => polU q w]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h1.trans (le_max_left _ _)) ?_)) (hB2' w hwb))
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
    rw [norm_polU]
    exact inv_anti₀ (by norm_num) (M.rest h hq hwb')
  · rw [indicator_of_notMem hwb, norm_zero]; positivity

/-- **`V` is divergence-free.** -/
theorem Mt.Vweak {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball w₀ (R + 5 / 2)) :
    ∫ w, ⟪Vf D w₀ R α o I p w, gradient φ w⟫_ℝ = 0 := by
  classical
  have hg0 : ∀ w, w ∉ ball w₀ (R + 5 / 2) → gradient φ w = 0 := fun w hw =>
    grad_zero (notMem_tsupport_iff_eventuallyEq.1 fun h' => hw (hs h'))
  have hgc := continuous_gradientC hφ
  obtain ⟨K, hK⟩ := (hasCompactSupport_grad hc).exists_bound_of_continuous hgc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨B, hB0, hB⟩ := M.V_bound h
  obtain ⟨B2, hB2, hB2'⟩ := M.hg_bound
  have hbfin : volume (ball w₀ (R + 5 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  have bd : ∀ (f : ℂ → ℂ) (C : ℝ), Measurable f → 0 ≤ C → (∀ᵐ w, w ∈ ball w₀ (R + 5 / 2) → ‖f w‖ ≤ C) →
      Integrable fun w => ⟪f w, gradient φ w⟫_ℝ := by
    intro f C hf hC hfC
    refine Integrable.mono' ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const (C := C * K) hbfin))
      (hf.inner hgc.measurable).aestronglyMeasurable ?_
    filter_upwards [hfC] with w hw
    by_cases hwb : w ∈ ball w₀ (R + 5 / 2)
    · rw [indicator_of_mem hwb]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hw hwb) (hK w) (norm_nonneg _) hC)
    · rw [indicator_of_notMem hwb, hg0 w hwb, inner_zero_right, norm_zero]
  have iV := bd (Vf D w₀ R α o I p) B Vf_meas hB0 (hB.mono fun w hw _ => hw)
  have ig := bd (gradient (hg α o I)) B2 (measurable_gradient _) hB2 (Eventually.of_forall fun w hw => hB2' w (ball_subset_closedBall hw))
  have ip : Integrable fun w => ∑ m ∈ I, ⟪polU (p m) w, gradient φ w⟫_ℝ := integrable_finsetSum _ fun m _ => polU_int (p m) hφ hc
  have pt : ∀ w, ⟪D.E w, gradient φ w⟫_ℝ = ⟪Vf D w₀ R α o I p w, gradient φ w⟫_ℝ + ⟪gradient (hg α o I) w, gradient φ w⟫_ℝ -
      ∑ m ∈ I, ⟪polU (p m) w, gradient φ w⟫_ℝ := by
    intro w
    by_cases hwb : w ∈ ball w₀ (R + 5 / 2)
    · rw [Vf, indicator_of_mem (ball_subset_closedBall hwb), Eb, ← sum_inner, ← inner_add_left, ← inner_sub_left]
      congr 1; ring
    · simp [hg0 w hwb]
  have hbox : tsupport φ ⊆ boxC (-A) A 0 L := fun w hw => by
    have h1 := h.sub (show w ∈ ball w₀ (3 * R + 10) from ball_subset_ball (by linarith [h.hR]) (hs hw))
    exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩
  have hW := D.weak φ hφ hbox
  simp only [pt] at hW
  have iVg : Integrable fun w => ⟪Vf D w₀ R α o I p w, gradient φ w⟫_ℝ + ⟪gradient (hg α o I) w, gradient φ w⟫_ℝ := iV.add ig
  rw [integral_sub iVg ip, integral_add iV ig, integral_finsetSum _ fun m _ => polU_int (p m) hφ hc] at hW
  have hh := c2_weak (u := hg α o I) (B := ball w₀ (R + 5 / 2)) (c := 2 * π)
    (fun w hw => (M.hgC (by rw [mem_ball, dist_eq_norm] at hw; exact hw.le)).1)
    (fun w hw => (M.hgC (by rw [mem_ball, dist_eq_norm] at hw; exact hw.le)).2) hφ hc hs
  have hsum : ∑ q ∈ D.P, φ q = ∑ m ∈ I, φ (p m) := by
    rw [M.sum_splitR h φ, add_eq_left]
    refine Finset.sum_eq_zero fun q hq => ?_
    by_contra hne
    have h1 := hs (subset_tsupport _ hne)
    rw [mem_ball, dist_eq_norm] at h1
    have h2 := M.rest h hq h1.le
    rw [sub_self, norm_zero] at h2; linarith
  rw [hh, hsum] at hW
  simp only [polU_weak _ hφ hc] at hW
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hW
  linarith

open Classical in
/-- The Lipschitz function `ξ`. -/
theorem Mt.exists_xi : ∃ (ξ : ℂ → ℝ) (K : ℝ≥0), LipschitzWith K ξ ∧ ∀ w ∈ closedBall w₀ (R + 5 / 2),
    ξ w = D.Z w - (hg α o I w + ∑ q ∈ D.P \ I.image p, log ‖w - q‖) := by
  obtain ⟨K1, hK1⟩ := D.lipschitz_Z
  have hC : ContDiffOn ℝ 1 (fun w => hg α o I w + ∑ q ∈ D.P \ I.image p, log ‖w - q‖) (closedBall w₀ (R + 5 / 2)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    refine ContDiffAt.contDiffWithinAt (((M.hgC hw).1.of_le (by norm_num)).add (ContDiffAt.sum fun q hq => ?_))
    have h1 : w - q ≠ 0 := norm_pos_iff.1 (by linarith [M.rest h hq hw])
    exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ h1).log (norm_ne_zero_iff.2 h1)
  obtain ⟨K2, hK2⟩ := hC.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨ξ, h1, h2⟩ := ((hK1.lipschitzOnWith (s := closedBall w₀ (R + 5 / 2))).sub hK2).extend_real
  exact ⟨ξ, _, h1, fun w hw => (h2 hw).symm⟩

open Classical in
/-- `V − ∇ξ = E − ∇z`. -/
theorem Mt.grad_xi {ξ : ℂ → ℝ} (hξ : ∀ w ∈ closedBall w₀ (R + 5 / 2),
    ξ w = D.Z w - (hg α o I w + ∑ q ∈ D.P \ I.image p, log ‖w - q‖)) :
    ∀ᵐ w, w ∈ ball w₀ (R + 5 / 2) → Vf D w₀ R α o I p w - gradient ξ w = D.E w - gradient (logPot D.P D.Z) w := by
  obtain ⟨K1, hK1⟩ := D.lipschitz_Z
  filter_upwards [hK1.ae_differentiableAt, not_mem_P D.P] with w hd hwP hw
  have hw' : ‖w - w₀‖ ≤ R + 5 / 2 := by rw [mem_ball, dist_eq_norm] at hw; exact hw.le
  have hdg : DifferentiableAt ℝ (hg α o I) w := (M.hgC hw').1.differentiableAt (by norm_num)
  have e1 : ξ =ᶠ[𝓝 w] fun w => (D.Z w - hg α o I w) - ∑ q ∈ D.P \ I.image p, log ‖w - q‖ := by
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    rw [hξ y (ball_subset_closedBall hy)]; ring
  have hne : ∀ q ∈ D.P, w ≠ q := fun q hq h => hwP (h ▸ hq)
  have e2 : gradient ξ w = gradient D.Z w - gradient (hg α o I) w - ∑ q ∈ D.P \ I.image p, polU q w := by
    rw [grad_congr e1, gradient_sub_sum (Z := fun w => D.Z w - hg α o I w) (hd.sub hdg) fun q hq =>
      hasGradientAt_log (hne q (Finset.mem_sdiff.1 hq).1), grad_sub hd hdg]
  have e3 : gradient (logPot D.P D.Z) w = gradient D.Z w - ∑ q ∈ D.P, polU q w :=
    gradient_sub_sum hd fun q hq => hasGradientAt_log (hne q hq)
  rw [Vf, indicator_of_mem (ball_subset_closedBall hw), Eb, e2, e3, M.sum_split h fun q => polU q w]
  ring

/-- Points far from the lattice are far from the points. -/
theorem Mt.far {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) {b : ℝ} (hb1 : b ≤ 3 / 10) (hb : ∀ m ∈ I, b + κ ≤ ‖w - lp α o m‖) :
    ∀ q ∈ D.P, b ≤ ‖w - q‖ := by
  classical
  intro q hq
  by_cases hqi : q ∈ I.image p
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hqi
    have h1 := norm_sub_le_norm_sub_add_norm_sub w (p m) (lp α o m)
    linarith [hb m hm, M.near m hm]
  · linarith [M.rest h (Finset.mem_sdiff.2 ⟨hq, hqi⟩) hw]

open Classical in
/-- `ξ` in terms of the potentials. -/
theorem Mt.xi_eq {w : ℂ} (hw : ‖w - w₀‖ ≤ R + 5 / 2) (hoff : ∀ m ∈ I, w ≠ lp α o m) :
    D.Z w - (hg α o I w + ∑ q ∈ D.P \ I.image p, log ‖w - q‖) =
      (logPot D.P D.Z w - latZ α o w) + ∑ m ∈ I, (log ‖w - p m‖ - log ‖w - lp α o m‖) := by
  obtain ⟨m, hm, hmw⟩ := M.close hw
  rw [hg_off hmw (hoff m hm), logPot, M.sum_splitR h fun q => log ‖w - q‖, Finset.sum_sub_distrib]
  ring

end

end Paper3.SqrtLimit.X.ExcAux
