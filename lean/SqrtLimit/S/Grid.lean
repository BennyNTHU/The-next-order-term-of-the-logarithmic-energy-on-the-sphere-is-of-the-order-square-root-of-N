import SqrtLimit.S.Basic
import SqrtLimit.U.SkelArc

/-!
# Node S, sub-node (Gr): the grid

* `mem_side`: a square that contains a point of the open side `(q, k)` is `q` or its neighbour `nb (q, k)`; hence `bdP_swap`;
* `card_adj`: a closed square meets at most `6 · 19²` closed squares;
* `sum_enI_le`: the open squares are disjoint.

The neighbour `nb` across a side (also across an edge of the cube) is from `U/SkelGeom.lean`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (Closed OpenSide nb nb_spec sPt_open mem_sqo_iff mem_cellS_iff inward sqo_openSide isOpen_sqo
  nb_openSide norm_sPt closed_iff closed_u_pos closed_u_sq)

variable {J : ℕ}

theorem sPt_eq_U (q : Sq J) (k : Fin 4) (t : ℝ) : sPt q k t = U.Skel.sPt q k t := rfl

theorem gnom_mem_sqo {q : Sq J} {z : ℂ} (h1 : |z.re - (centre q).re| < 1 / 2 ^ J) (h2 : |z.im - (centre q).im| < 1 / 2 ^ J) :
    gnom q.1 z ∈ sqo q := by
  have hs : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [← eps_eq] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [gnom, inner_gnomF_u]; exact hs
  · rw [gnom, inner_gnomF_u, inner_gnomF_v, show (√(1 + ‖z‖ ^ 2))⁻¹ * z.re - (centre q).re * (√(1 + ‖z‖ ^ 2))⁻¹ =
      (√(1 + ‖z‖ ^ 2))⁻¹ * (z.re - (centre q).re) by ring, abs_mul, abs_of_pos hs, mul_comm (eps J)]
    gcongr
  · rw [gnom, inner_gnomF_u, inner_gnomF_w, show (√(1 + ‖z‖ ^ 2))⁻¹ * z.im - (centre q).im * (√(1 + ‖z‖ ^ 2))⁻¹ =
      (√(1 + ‖z‖ ^ 2))⁻¹ * (z.im - (centre q).im) by ring, abs_mul, abs_of_pos hs, mul_comm (eps J)]
    gcongr

/-- A square with a point on an open side of `q` is `q` or the neighbour. -/
theorem mem_side {q q' : Sq J} {k : Fin 4} {x : Space} (hx : ‖x‖ = 1) (h : OpenSide q k x) (h' : x ∈ cellS q')
    (hne : q ≠ q') : q' = (nb (q, k)).1 := by
  rw [mem_cellS_iff q' hx] at h'
  have hc : gnom q'.1 (centre q') ∈ sqo q' := gnom_mem_sqo (by simp) (by simp)
  have hin : ∀ d ∈ sqo q', ∀ e : ℝ, 0 < e → x + e • d ∈ sqo q' := by
    intro d hd e he
    rw [mem_sqo_iff] at hd ⊢
    intro j
    rw [inner_add_left, inner_smul_left]
    have := h' j
    have h2 := mul_neg_of_pos_of_neg he (hd j)
    simp only [RCLike.conj_to_real]; linarith
  -- an inner direction that is not along the side
  have key : ∀ d ∈ sqo q', ⟪d, (U.Skel.S q k).w⟫_ℝ < 0 → False := by
    intro d hd hlt
    obtain ⟨e, h1, h2⟩ := ((inward h hlt).and self_mem_nhdsWithin).exists
    exact hne (sqo_unique h1 (hin d hd e h2))
  set c := gnom q'.1 (centre q') with hcd
  rcases lt_trichotomy ⟪c, (U.Skel.S q k).w⟫_ℝ 0 with hlt | heq | hgt
  · exact (key c hc hlt).elim
  · -- perturb
    have hcont : Tendsto (fun δ : ℝ => c + δ • (-(U.Skel.S q k).w)) (𝓝[>] 0) (𝓝 (c + (0 : ℝ) • (-(U.Skel.S q k).w))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have e1 := hcont.eventually_mem ((isOpen_sqo q').mem_nhds (by simpa using hc))
    obtain ⟨δ, h1, h2⟩ := (e1.and self_mem_nhdsWithin).exists
    refine (key _ h1 ?_).elim
    rw [inner_add_left, heq, inner_smul_left, inner_neg_left, U.Skel.inner_self_w]
    simp only [RCLike.conj_to_real, zero_add]
    have : (0 : ℝ) < δ := h2
    linarith
  · have h3 := nb_openSide (p := (q, k)) hx h
    have hlt : ⟪c, (U.Skel.S (nb (q, k)).1 (nb (q, k)).2).w⟫_ℝ < 0 := by
      rw [(nb_spec (q, k)).2.1, inner_neg_right]; linarith
    obtain ⟨e, h1, h2⟩ := ((inward h3 hlt).and self_mem_nhdsWithin).exists
    exact (sqo_unique h1 (hin c hc e h2)).symm

theorem bdP_swap {q q' : Sq J} (hne : q ≠ q') {f : Space → ℝ} (hf : Nice f) : bdP q q' f ≤ 4 * bdI q' f := by
  classical
  have hterm : ∀ k : Fin 4, 0 ≤ (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, f (sPt q' k t) := fun k =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => hf.2.1 _)
  have hbd : ∀ k : Fin 4, (1 / 2 : ℝ) ^ J * (∫ t in (-1 : ℝ)..1, if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) ≤
      bdI q' f := by
    intro k
    by_cases h : q' = (nb (q, k)).1
    · obtain ⟨-, -, ς, hς, hs⟩ := nb_spec (q, k)
      have h1 : ∫ t in (-1 : ℝ)..1, (if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) ≤
          ∫ t in (-1 : ℝ)..1, f (sPt q k t) :=
        intervalIntegral.integral_mono (by norm_num) (hf.iiP q q' k) (hf.ii q k) fun t => by
          dsimp only; split_ifs; exacts [le_rfl, hf.2.1 _]
      have h2 : ∫ t in (-1 : ℝ)..1, f (sPt q k t) = ∫ t in (-1 : ℝ)..1, f (sPt q' (nb (q, k)).2 t) := by
        have e : ∀ t, f (sPt q k t) = f (sPt q' (nb (q, k)).2 (ς * t)) := fun t => by
          subst h
          have h3 : sPt (nb (q, k)).1 (nb (q, k)).2 (ς * t) = sPt q k (ς * (ς * t)) := hs (ς * t)
          rw [h3]; congr 2; rcases hς with rfl | rfl <;> ring
        simp_rw [e]
        rcases hς with rfl | rfl
        · simp
        · have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun t => f (sPt q' (nb (q, k)).2 t))
          simpa using this
      refine (mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)).trans ?_
      exact Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, f (sPt q' k t))
        (fun k _ => hterm k) (Finset.mem_univ _)
    · have : ∫ t in (-1 : ℝ)..1, (if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [h1] with t ht ht'
        rw [uIoc_of_le (by norm_num)] at ht'
        refine if_neg fun hc => h (mem_side (norm_sPt q k t) (sPt_open q k ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩) hc hne)
      rw [this]
      simpa using bdI_nonneg (q := q') hf.2.1
  calc bdP q q' f ≤ ∑ _k : Fin 4, bdI q' f := Finset.sum_le_sum fun k _ => hbd k
    _ = _ := by simp

/-! ## Counting neighbours -/

/-- Two unit vectors with a coordinate in the cone of a face. -/
theorem quot_close {a b u w : ℝ} {ε c c' h : ℝ} (hu : 1 / 3 ≤ u ^ 2) (hu0 : 0 < u) (hw : 1 / 3 ≤ w ^ 2) (hw0 : 0 < w)
    (hb1 : |b| ≤ 1) (hw1 : w ≤ 1) (h1 : |a - c * u| ≤ h * u) (h2 : |b - c' * w| ≤ h * w) (hd : |a - b| ≤ ε)
    (hdu : |u - w| ≤ ε) : |c - c'| ≤ 2 * h + 6 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hd
  have e1 : |a / u - c| ≤ h := by
    rw [show a / u - c = (a - c * u) / u by field_simp, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]; exact h1
  have e2 : |b / w - c'| ≤ h := by
    rw [show b / w - c' = (b - c' * w) / w by field_simp, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]; exact h2
  have e3 : |a / u - b / w| ≤ 6 * ε := by
    have huw : 1 / 3 ≤ u * w := by nlinarith [sq_nonneg (u - w), mul_pos hu0 hw0]
    have e : a / u - b / w = ((a - b) * w - b * (u - w)) / (u * w) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hu0 hw0), div_le_iff₀ (mul_pos hu0 hw0)]
    calc |(a - b) * w - b * (u - w)| ≤ |(a - b) * w| + |b * (u - w)| := abs_sub _ _
      _ = |a - b| * w + |b| * |u - w| := by rw [abs_mul, abs_mul, abs_of_pos hw0]
      _ ≤ ε * 1 + 1 * ε := by gcongr
      _ ≤ 6 * ε * (u * w) := by nlinarith
  rw [abs_le] at *
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem dist_cell {q : Sq J} {x y : Space} (hx : x ∈ cellS q) (hy : y ∈ cellS q) : ‖x - y‖ ≤ 3 * (1 / 2) ^ J := by
  have h1 := U.CubeMis.dist_centre_sq hx
  have h2 := U.CubeMis.dist_centre_sq hy
  have e : ((1 : ℝ) / 4) ^ J = ((1 / 2) ^ J) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e] at h1 h2
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  set h : ℝ := (1 / 2) ^ J
  have key : ∀ d : ℝ, 0 ≤ d → d ^ 2 ≤ 2 * h ^ 2 → d ≤ 3 / 2 * h := fun d hd h3 => by nlinarith
  calc ‖x - y‖ = ‖((frameQ q).u - y) - ((frameQ q).u - x)‖ := by congr 1; abel
    _ ≤ ‖(frameQ q).u - y‖ + ‖(frameQ q).u - x‖ := norm_sub_le _ _
    _ ≤ 3 / 2 * h + 3 / 2 * h := add_le_add (key _ (norm_nonneg _) h2) (key _ (norm_nonneg _) h1)
    _ = _ := by ring

/-- Two squares of one face that meet the same square have close indices. -/
theorem index_close {q q₁ q₂ : Sq J} (hf : q₁.1 = q₂.1) (h₁ : (cellS q ∩ cellS q₁).Nonempty)
    (h₂ : (cellS q ∩ cellS q₂).Nonempty) :
    |((q₁.2.1 : ℕ) : ℤ) - (q₂.2.1 : ℕ)| ≤ 10 ∧ |((q₁.2.2 : ℕ) : ℤ) - (q₂.2.2 : ℕ)| ≤ 10 := by
  obtain ⟨x, hx, hx1⟩ := h₁
  obtain ⟨y, hy, hy2⟩ := h₂
  have nx : ‖x‖ = 1 := by obtain ⟨z, -, rfl⟩ := hx; exact norm_gnomU _ _
  have ny : ‖y‖ = 1 := by obtain ⟨z, -, rfl⟩ := hy; exact norm_gnomU _ _
  have hd := dist_cell hx hy
  rw [mem_cellS_iff _ nx] at hx1
  rw [mem_cellS_iff _ ny] at hy2
  have u1 := closed_u_sq nx hx1
  have u2 := closed_u_sq ny hy2
  have p1 := closed_u_pos nx hx1
  have p2 := closed_u_pos ny hy2
  obtain ⟨a1, a2⟩ := (closed_iff _ _).1 hx1
  obtain ⟨b1, b2⟩ := (closed_iff _ _).1 hy2
  rw [← hf] at u2 p2 b1 b2
  have hin : ∀ v : Space, ‖v‖ = 1 → |⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ| ≤ 3 * eps J := by
    intro v hv
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]; exact hd
  have hone : ∀ v : Space, ‖v‖ = 1 → |⟪y, v⟫_ℝ| ≤ 1 := fun v hv => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, ny, mul_one]
  have hU := U.CubeMis.norm_u (face q₁.1)
  have hV := U.CubeMis.norm_v (face q₁.1)
  have hW := U.CubeMis.norm_w (face q₁.1)
  have hu1 := (le_abs_self _).trans (hone _ hU)
  have k1 := quot_close u1 p1 u2 p2 (hone _ hV) hu1 a1 b1 (hin _ hV) (hin _ hU)
  have k2 := quot_close u1 p1 u2 p2 (hone _ hW) hu1 a2 b2 (hin _ hW) (hin _ hU)
  rw [centre_re', centre_re'] at k1
  rw [centre_im', centre_im'] at k2
  have hε := eps_pos J
  have fin : ∀ m n : ℕ, |(-1 + (2 * (m : ℝ) + 1) * eps J) - (-1 + (2 * (n : ℝ) + 1) * eps J)| ≤
      2 * eps J + 6 * (3 * eps J) → |(m : ℤ) - n| ≤ 10 := by
    intro m n h
    have e : (-1 + (2 * (m : ℝ) + 1) * eps J) - (-1 + (2 * (n : ℝ) + 1) * eps J) = ((m : ℝ) - n) * (2 * eps J) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * eps J)] at h
    have h2 : |(m : ℝ) - n| ≤ 10 := by
      by_contra hc; push Not at hc; nlinarith
    exact_mod_cast h2
  exact ⟨fin _ _ k1, fin _ _ k2⟩
where
  norm_gnomU (f : Fin 6) (z : ℂ) : ‖gnom f z‖ = 1 := by
    have h := gnomF_unit (face f) z
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem card_adj (q : Sq J) : Nat.card {q' : Sq J // (cellS q ∩ cellS q').Nonempty} ≤ 6 * (21 * 21) := by
  classical
  -- a reference square on every face
  have href : ∀ f : Fin 6, ∃ r : Sq J, (∃ q' : Sq J, q'.1 = f ∧ (cellS q ∩ cellS q').Nonempty) →
      r.1 = f ∧ (cellS q ∩ cellS r).Nonempty := by
    intro f
    by_cases h : ∃ q' : Sq J, q'.1 = f ∧ (cellS q ∩ cellS q').Nonempty
    · obtain ⟨r, hr⟩ := h; exact ⟨r, fun _ => hr⟩
    · exact ⟨q, fun h' => absurd h' h⟩
  choose r hr using href
  have hr' : ∀ q' : Sq J, (cellS q ∩ cellS q').Nonempty →
      |((q'.2.1 : ℕ) : ℤ) - ((r q'.1).2.1 : ℕ)| ≤ 10 ∧ |((q'.2.2 : ℕ) : ℤ) - ((r q'.1).2.2 : ℕ)| ≤ 10 := fun q' h => by
    obtain ⟨h1, h2⟩ := hr q'.1 ⟨q', rfl, h⟩
    exact index_close h1.symm h h2
  let φ : {q' : Sq J // (cellS q ∩ cellS q').Nonempty} → Fin 6 × (Fin 21 × Fin 21) := fun a =>
    (a.1.1, ⟨(((a.1.2.1 : ℕ) : ℤ) - ((r a.1.1).2.1 : ℕ) + 10).toNat, by
        have := abs_le.1 (hr' a.1 a.2).1; omega⟩,
      ⟨(((a.1.2.2 : ℕ) : ℤ) - ((r a.1.1).2.2 : ℕ) + 10).toNat, by
        have := abs_le.1 (hr' a.1 a.2).2; omega⟩)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨f, k, l⟩, ha⟩ ⟨⟨f', k', l'⟩, hb⟩ h
    simp only [φ, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    have a1 := abs_le.1 (hr' _ ha).1
    have a2 := abs_le.1 (hr' _ ha).2
    have b1 := abs_le.1 (hr' _ hb).1
    have b2 := abs_le.1 (hr' _ hb).2
    simp only at a1 a2 b1 b2
    have e1 : k = k' := Fin.ext (by omega)
    have e2 : l = l' := Fin.ext (by omega)
    subst e1; subst e2; rfl
  have h := Nat.card_le_card_of_injective φ hφ
  simpa [Nat.card_eq_fintype_card] using h

/-! ## The open squares are disjoint -/

/-- The inverse of `act R`. -/
def unact (R : Frame) (y : Space) : Space := !₂[⟪y, R.u⟫_ℝ, ⟪y, R.v⟫_ℝ, ⟪y, R.w⟫_ℝ]

theorem unact_act (R : Frame) (x : Space) : unact R (act R x) = x := by
  apply Paper3.SqrtUpper.P1.ext3 <;> simp [unact, act, R.inner_comb_u, R.inner_comb_v, R.inner_comb_w]

theorem continuous_unact (R : Frame) : Continuous (unact R) := by
  unfold unact
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> exact continuous_id.inner continuous_const

theorem sum_enI_le {N : ℕ} {X : Configuration N} (hN : 3 ≤ N) (hX : IsMinimizer X) (hρ : 0 ≤ rhoN N) (R : Frame) (J : ℕ) :
    ∑ q : Sq J, enI X R q ≤ rhoN N * (Excess.excessMeasure X).real univ := by
  haveI := Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer hN hX)
  let B : Sq J → Set Point := fun q => {p : Point | unact R p ∈ sqo q}
  have hm : ∀ q, MeasurableSet (B q) := fun q =>
    ((isOpen_sqo q).preimage ((continuous_unact R).comp continuous_subtype_val)).measurableSet
  have hd : ((Finset.univ : Finset (Sq J)) : Set (Sq J)).PairwiseDisjoint B := by
    intro q _ q' _ hne
    refine Set.disjoint_left.2 fun p h h' => hne (sqo_unique h h')
  have h1 : ∀ q : Sq J, enI X R q ≤ rhoN N * (Excess.excessMeasure X).real (B q) := by
    intro q
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hρ
    rintro p ⟨z, h1, h2, h3⟩
    change unact R p ∈ sqo q
    rw [← h3, unact_act]; exact gnom_mem_sqo h1 h2
  calc _ ≤ ∑ q : Sq J, rhoN N * (Excess.excessMeasure X).real (B q) := Finset.sum_le_sum fun q _ => h1 q
    _ = rhoN N * (Excess.excessMeasure X).real (⋃ q ∈ Finset.univ, B q) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hd fun q _ => hm q]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hρ

theorem gridStatement : GridStatement := by
  refine ⟨⟨6 * (21 * 21), by norm_num, fun J q => card_adj q, fun J q q' hne f hf h => ?_⟩, fun N X hN hX R J => ?_⟩
  · have hn : Nice f := ⟨hf, fun x => (h x).1, 1, fun x => (h x).2⟩
    refine (bdP_swap hne hn).trans ?_
    have := bdI_nonneg (q := q') hn.2.1
    push_cast; nlinarith
  · refine sum_enI_le hN hX ?_ R J
    rw [Paper3.SqrtUpper.rhoN]; exact Real.sqrt_nonneg _

end Paper3.SqrtLimit.S
