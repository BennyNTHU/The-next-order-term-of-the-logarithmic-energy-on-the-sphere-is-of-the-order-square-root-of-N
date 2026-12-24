import SqrtLimit.U.Patch.Def
import SqrtUpper.A.Defect

/-!
# Node G (`PatchProp`), part 9: the geometry near the centre of a square of the crude level

`H = cen J M` is the untwisted frame of the square `(0, 0, 0)` of level `M`; the pattern has level `j = M + 5`, `g = 2^{−j}`.
Within `4g` of `H.u` the face coordinates are within `16g` of the centre `−1 + 32g` (`near_coords`). Hence no crude line
passes there (`no_crude`), there are at most `2^13 4^{−j} 2^l 2^J` edges of level `l` (`card_near`), and the frames there have
nearly the direction of `H` (`turn`).
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A3.Compat (cone sqo_sub_cone centre_re' centre_im' c_eq s0_eq c_abs s0_abs)
open Paper3.SqrtUpper.A3.Defect (norm_pt dist_pt inner_sub_le ratio_lip)

/-- The square `(0, 0, 0)`. -/
def q0 (J : ℕ) : Sq J := (0, ⟨0, by positivity⟩, ⟨0, by positivity⟩)

/-- The untwisted frame of the square `(0, 0, 0)` of level `M`. -/
def cen (J M : ℕ) : Frame := frameAt 0 J (q0 J) M

theorem pow_five (M : ℕ) : 1 / (2 : ℝ) ^ M = 32 * (1 / 2) ^ (M + 5) := by
  rw [pow_add, one_div_pow]; norm_num; ring

theorem cen_u (J M : ℕ) :
    (cen J M).u = gnom 0 ⟨-1 + 32 * (1 / 2) ^ (M + 5), -1 + 32 * (1 / 2) ^ (M + 5)⟩ := by
  rw [cen, frameAt_u]
  congr 1
  rw [← pow_five]
  apply Complex.ext <;> simp [centreAt, coord, q0]

theorem small_g {M : ℕ} (hM : 4 ≤ M) : (1 / 2 : ℝ) ^ (M + 5) ≤ 1 / 512 := by
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 9 ≤ M + 5 by omega)).trans ?_
  norm_num

theorem near_coords {J M : ℕ} (hM : 4 ≤ M) {P : Space} (hP : ‖P - (cen J M).u‖ ≤ 4 * (1 / 2) ^ (M + 5)) :
    1 / 2 ≤ ⟪P, (face 0).u⟫_ℝ ∧
    |⟪P, (face 0).v⟫_ℝ / ⟪P, (face 0).u⟫_ℝ - (-1 + 32 * (1 / 2) ^ (M + 5))| ≤ 16 * (1 / 2) ^ (M + 5) ∧
    |⟪P, (face 0).w⟫_ℝ / ⟪P, (face 0).u⟫_ℝ - (-1 + 32 * (1 / 2) ^ (M + 5))| ≤ 16 * (1 / 2) ^ (M + 5) := by
  have hg := small_g hM
  have hg0 : (0 : ℝ) < (1 / 2) ^ (M + 5) := by positivity
  rw [cen_u] at hP
  set g : ℝ := (1 / 2) ^ (M + 5)
  set x : ℝ := -1 + 32 * g with hx
  have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have d1 := (inner_sub_le P _ (face 0).u (face 0).uu).trans hP
  have d2 := (inner_sub_le P _ (face 0).v (face 0).vv).trans hP
  have d3 := (inner_sub_le P _ (face 0).w (face 0).ww).trans hP
  rw [gnom, inner_gnomF_u] at d1
  rw [gnom, inner_gnomF_v] at d2
  rw [gnom, inner_gnomF_w] at d3
  simp only at d2 d3
  have hs : 0.57 ≤ (√(1 + ‖(⟨x, x⟩ : ℂ)‖ ^ 2))⁻¹ := by
    have h1 : 1 + ‖(⟨x, x⟩ : ℂ)‖ ^ 2 ≤ 3 := by
      rw [normSq_eq]; have := (sq_le_one_iff_abs_le_one x).mpr hx1; simp only; linarith
    have h2 : √(1 + ‖(⟨x, x⟩ : ℂ)‖ ^ 2) ≤ 1.74 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (norm_num; linarith)]
    have h3 : 0 < √(1 + ‖(⟨x, x⟩ : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [le_inv_comm₀ (by norm_num) h3]
    refine h2.trans (by norm_num)
  set s := (√(1 + ‖(⟨x, x⟩ : ℂ)‖ ^ 2))⁻¹
  have hs0 : 0 < s := by linarith
  have ha : 1 / 2 ≤ ⟪P, (face 0).u⟫_ℝ := by have := (abs_le.mp d1).1; linarith
  have hb : |s * x| ≤ s := by
    rw [abs_mul, abs_of_pos hs0]; exact mul_le_of_le_one_right hs0.le hx1
  have r1 := ratio_lip (by norm_num) ha hs0 hb d1 d2
  have r2 := ratio_lip (by norm_num) ha hs0 hb d1 d3
  rw [mul_div_cancel_left₀ _ hs0.ne'] at r1 r2
  exact ⟨ha, r1.trans (le_of_eq (by ring)), r2.trans (le_of_eq (by ring))⟩

theorem near_cone {J M : ℕ} (hM : 4 ≤ M) {P : Space} (hP : ‖P - (cen J M).u‖ ≤ 4 * (1 / 2) ^ (M + 5)) :
    P ∈ cone 0 := by
  obtain ⟨h0, h1, h2⟩ := near_coords hM hP
  have hg := small_g hM
  have hg0 : (0 : ℝ) < (1 / 2) ^ (M + 5) := by positivity
  have ha : 0 < ⟪P, (face 0).u⟫_ℝ := by linarith
  have key : ∀ b : ℝ, |b / ⟪P, (face 0).u⟫_ℝ - (-1 + 32 * (1 / 2) ^ (M + 5))| ≤ 16 * (1 / 2) ^ (M + 5) →
      |b| < ⟪P, (face 0).u⟫_ℝ := by
    intro b h
    rw [abs_le] at h
    have h3 : |b / ⟪P, (face 0).u⟫_ℝ| < 1 := by rw [abs_lt]; constructor <;> linarith [h.1, h.2]
    rwa [abs_div, abs_of_pos ha, div_lt_one ha] at h3
  exact ⟨key _ h1, key _ h2⟩

/-- An open cone meets no other closed cone. -/
theorem cone_unique' {f f' : Fin 6} {P : Space} (h : P ∈ cone f)
    (h' : |⟪P, (face f').v⟫_ℝ| ≤ ⟪P, (face f').u⟫_ℝ ∧ |⟪P, (face f').w⟫_ℝ| ≤ ⟪P, (face f').u⟫_ℝ) : f = f' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  rw [abs_lt] at h1 h2
  rw [abs_le] at h3 h4
  by_contra hne
  revert hne h1 h2 h3 h4
  simp only [P1.inner3, face, P1.frameOf, P1.cross0, P1.cross1, P1.cross2]
  fin_cases f <;> fin_cases f' <;> simp [faceU, faceW, e0, e1, e2] <;> intros <;> linarith

/-- The position of an edge near the centre. -/
theorem near_edge {J M : ℕ} (hM : 4 ≤ M) (e : Edge J) (hP : ‖e.v1 - (cen J M).u‖ ≤ 4 * (1 / 2) ^ (M + 5)) :
    e.f = 0 ∧ |e.c - (-1 + 32 * (1 / 2) ^ (M + 5))| ≤ 16 * (1 / 2) ^ (M + 5) ∧
      |e.s0 - (-1 + 32 * (1 / 2) ^ (M + 5))| ≤ 16 * (1 / 2) ^ (M + 5) := by
  have hσ : 0 < (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have iu : ⟪e.v1, (face e.f).u⟫_ℝ = (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ := inner_gnomF_u _ _
  have iv : ⟪e.v1, (face e.f).v⟫_ℝ = (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ * (e.pt e.s0).re := inner_gnomF_v _ _
  have iw : ⟪e.v1, (face e.f).w⟫_ℝ = (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ * (e.pt e.s0).im := inner_gnomF_w _ _
  have hc := c_abs e
  have hs := s0_abs e
  have hpt : |(e.pt e.s0).re| ≤ 1 ∧ |(e.pt e.s0).im| ≤ 1 := by
    unfold Edge.pt; split_ifs <;> [exact ⟨hc, hs⟩; exact ⟨hs, hc⟩]
  have hf : e.f = 0 := (cone_unique' (near_cone hM hP) (by
    rw [iu, iv, iw, abs_mul, abs_mul, abs_of_pos hσ]
    exact ⟨mul_le_of_le_one_right hσ.le hpt.1, mul_le_of_le_one_right hσ.le hpt.2⟩)).symm
  obtain ⟨-, h1, h2⟩ := near_coords hM hP
  rw [← hf, iu, iv, mul_div_cancel_left₀ _ hσ.ne'] at h1
  rw [← hf, iu, iw, mul_div_cancel_left₀ _ hσ.ne'] at h2
  refine ⟨hf, ?_⟩
  unfold Edge.pt at h1 h2
  cases hv : e.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h1 h2
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h2⟩

open Classical in
/-- The edges near the centre. -/
def nearE (J M : ℕ) : Finset (Edge J) :=
  Finset.univ.filter fun e => ‖e.v1 - (cen J M).u‖ ≤ 4 * (1 / 2) ^ (M + 5)

theorem card_near {J M : ℕ} (hM : 4 ≤ M) (hJ : M ≤ J) {l : ℕ} (hl : M < l) :
    (((nearE J M).filter fun e => e.level = l).card : ℝ) ≤ 2 ^ 13 * (1 / 4) ^ (M + 5) * 2 ^ l * 2 ^ J := by
  classical
  set g : ℝ := (1 / 2) ^ (M + 5) with hg
  have hg0 : 0 < g := by positivity
  have hgM : g * 2 ^ M = 1 / 32 := by
    rw [hg, pow_add, mul_right_comm, ← mul_pow]; norm_num
  set N₁ := ⌊24 * g * 2 ^ l⌋₊ + 1
  set N₂ := ⌊24 * g * 2 ^ J⌋₊ + 1
  have hdvd : ∀ e : Edge J, e.level = l → 2 ^ (J - l) ∣ (e.m : ℕ) ∧ J = l + (J - l) := by
    intro e he
    have h1 := Hol.dvd_level e
    have h2 := level_le e
    rw [he] at h1 h2
    exact ⟨h1, by omega⟩
  have hbd : ∀ e ∈ nearE J M, ((e.m : ℕ) : ℝ) ≤ 24 * g * 2 ^ J ∧ ((e.k : ℕ) : ℝ) ≤ 24 * g * 2 ^ J := by
    intro e he
    obtain ⟨-, h1, h2⟩ := near_edge hM e (Finset.mem_filter.mp he).2
    rw [c_eq] at h1
    rw [s0_eq] at h2
    have h1 := (abs_le.mp h1).2
    have h2 := (abs_le.mp h2).2
    have h3 := eps_mul J
    have h4 : (0 : ℝ) < 2 ^ J := by positivity
    have key : ∀ x : ℝ, x * eps J ≤ 24 * g → x ≤ 24 * g * 2 ^ J := by
      intro x hx
      have := mul_le_mul_of_nonneg_right hx h4.le
      rwa [mul_assoc x, h3, mul_one] at this
    exact ⟨key _ (by linarith), key _ (by linarith)⟩
  have key : ((nearE J M).filter fun e => e.level = l).card ≤
      ((Finset.univ : Finset Bool) ×ˢ Finset.range N₁ ×ˢ Finset.range N₂).card := by
    refine Finset.card_le_card_of_injOn (fun e => (e.vert, (e.m : ℕ) / 2 ^ (J - l), (e.k : ℕ))) ?_ ?_
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨⟨m', hm'⟩, hJl⟩ := hdvd e he2
      obtain ⟨b1, b2⟩ := hbd e he1
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.coe_range, Set.mem_Iio]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), Nat.lt_succ_of_le (Nat.le_floor b2)⟩
      rw [hm', Nat.mul_div_cancel_left _ (by positivity)]
      rw [hm', hJl, show l + (J - l) - l = J - l by omega, pow_add] at b1
      push_cast at b1
      have h5 : (0 : ℝ) < 2 ^ (J - l) := by positivity
      refine le_of_mul_le_mul_left ?_ h5
      linarith
    · intro e he e' he' h
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨he1', he2'⟩ := Finset.mem_filter.mp he'
      have h1 := hdvd e he2
      have h2 := hdvd e' he2'
      have f1 := (near_edge hM e (Finset.mem_filter.mp he1).2).1
      have f2 := (near_edge hM e' (Finset.mem_filter.mp he1').2).1
      simp only [Prod.mk.injEq] at h
      obtain ⟨hv, hm, hk⟩ := h
      have hmm : (e.m : ℕ) = e'.m := by
        rw [← Nat.div_mul_cancel h1.1, ← Nat.div_mul_cancel h2.1, hm]
      cases e; cases e'
      simp only at f1 f2 hv hk hmm
      subst f1 f2 hv
      congr
      · exact Fin.ext hmm
      · exact Fin.ext hk
  have hcard : ((Finset.univ : Finset Bool) ×ˢ Finset.range N₁ ×ˢ Finset.range N₂).card = 2 * (N₁ * N₂) := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]
  rw [hcard] at key
  have hN : ∀ n : ℕ, M ≤ n → ((⌊24 * g * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) ≤ 56 * g * 2 ^ n := by
    intro n hn
    have h1 := Nat.floor_le (by positivity : 0 ≤ 24 * g * 2 ^ n)
    have h2 : (2 : ℝ) ^ M ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h3 := mul_le_mul_of_nonneg_left h2 hg0.le
    push_cast; linarith
  have h1 := hN l hl.le
  have h2 := hN J hJ
  have h4 : ((1 : ℝ) / 4) ^ (M + 5) = g ^ 2 := by rw [hg, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : ((((nearE J M).filter fun e => e.level = l).card : ℕ) : ℝ) ≤ 2 * ((N₁ : ℝ) * N₂) := by
    exact_mod_cast key
  refine h5.trans ?_
  have h6 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : 0 ≤ g ^ 2 * 2 ^ l * 2 ^ J := by positivity
  rw [h4]
  nlinarith

/-- No crude line passes near the centre. -/
theorem no_crude {c : Consts} (S : Setup c) (hM : 4 ≤ S.M) {f : Fin 6} {vert : Bool} {m : ℕ} (hm : S.Crude m)
    {P : Point} (hP : P ∈ S.circ f vert m) (hd : ‖(P : Space) - (cen S.J S.M).u‖ ≤ 4 * (1 / 2) ^ (S.M + 5)) :
    False := by
  have hf := cone_unique' (near_cone hM hd) hP.1
  subst hf
  obtain ⟨h0, h1, h2⟩ := near_coords hM hd
  have ha : 0 < ⟪(P : Space), (face 0).u⟫_ℝ := by linarith
  have hg0 : (0 : ℝ) < (1 / 2) ^ (S.M + 5) := by positivity
  have hx : |-1 + 2 * (m : ℝ) / 2 ^ S.J - (-1 + 32 * (1 / 2) ^ (S.M + 5))| ≤ 16 * (1 / 2) ^ (S.M + 5) := by
    have h3 := hP.2
    cases vert
    · simp only [Bool.false_eq_true, if_false] at h3
      rwa [h3, mul_div_cancel_right₀ _ ha.ne'] at h2
    · simp only [if_true] at h3
      rwa [h3, mul_div_cancel_right₀ _ ha.ne'] at h1
  have hdvd : 2 ^ (S.J - S.M) ∣ m := by
    rcases hm with rfl | h
    · exact dvd_zero _
    · exact (pow_dvd_pow 2 (by omega)).trans pow_padicValNat_dvd
  obtain ⟨k, rfl⟩ := hdvd
  have e1 : 2 * ((2 ^ (S.J - S.M) * k : ℕ) : ℝ) / 2 ^ S.J = 64 * (1 / 2) ^ (S.M + 5) * k := by
    have h4 : (2 : ℝ) ^ S.J = 2 ^ (S.J - S.M) * 2 ^ S.M := by
      rw [← pow_add]; congr 1; have := S.hM; omega
    have h5 := pow_five S.M
    push_cast
    rw [h4, show 64 * (1 / 2 : ℝ) ^ (S.M + 5) * k = 2 * k * (32 * (1 / 2) ^ (S.M + 5)) by ring, ← h5]
    field_simp
  rw [e1, abs_le] at hx
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h] at hx; push_cast at hx; linarith [hx.1]
  · have h6 : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h7 := mul_le_mul_of_nonneg_left h6 hg0.le
    linarith [hx.2]

/-! ## The direction of the frames -/

theorem frameAt_q0 {J M : ℕ} (hM : M ≤ J) {q : Sq J} (hf : q.1 = 0) (h1 : (q.2.1 : ℕ) < 2 ^ (J - M))
    (h2 : (q.2.2 : ℕ) < 2 ^ (J - M)) {i : ℕ} (hi : i ≤ M) : frameAt 0 J q i = frameAt 0 J (q0 J) i := by
  have key : ∀ i ≤ M, centreAt J q i = centreAt J (q0 J) i := by
    intro i hi
    have h3 : 2 ^ (J - M) ≤ 2 ^ (J - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (q.2.1 : ℕ) / 2 ^ (J - i) = 0 := Nat.div_eq_of_lt (h1.trans_le h3)
    have h5 : (q.2.2 : ℕ) / 2 ^ (J - i) = 0 := Nat.div_eq_of_lt (h2.trans_le h3)
    simp [centreAt, coord, q0, h4, h5]
  induction i with
  | zero => simp only [frameAt, hf, q0]
  | succ i ih =>
    simp only [frameAt, ih (by omega), key _ hi, zero_mul, hf]
    rfl

/-- Every square has a side inside its face. -/
theorem exists_side {J : ℕ} (hJ : 1 ≤ J) (q : Sq J) : ∃ e : Edge J, q = e.left ∨ q = e.right := by
  obtain ⟨f, k, l⟩ := q
  rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
  · have h1 : 1 < 2 ^ J := Nat.one_lt_two_pow (by omega)
    refine ⟨⟨f, true, ⟨1, h1⟩, l, Nat.one_pos⟩, Or.inl ?_⟩
    simp only [Edge.left, if_true, Edge.mPred]
    rw [show k = ⟨1 - 1, by omega⟩ from Fin.ext h]
  · exact ⟨⟨f, true, k, l, h⟩, Or.inr (by simp [Edge.right])⟩

theorem norm_cross_le (F : Frame) (x : Space) : ‖P1.cross x F.u‖ ≤ ‖x‖ := by
  have h1 := Hol.norm_zE_sq F (P1.cross x F.u)
  have h2 := Hol.norm_zE_sq F x
  have e1 : ⟪P1.cross x F.u, F.u⟫_ℝ = 0 := by
    rw [Hol.inner_u_cross, F.uv, F.uw]; ring
  have e2 : ‖Hol.zE F (P1.cross x F.u)‖ ^ 2 = ‖Hol.zE F x‖ ^ 2 := by
    rw [normSq_eq, normSq_eq]
    simp only [Hol.zE, Hol.inner_v_cross, Hol.inner_w_cross, F.uu, F.uv, F.uw]; ring
  rw [e1, e2] at h1
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ⟪x, F.u⟫_ℝ]) (norm_nonneg _) |>.2

/-- Two frames with the same centre `b`, seen from a frame with a near centre. -/
theorem norm_v_sub_le (E F G : Frame) (h : G.u = F.u) (hE : ‖F.u - E.u‖ ≤ 1 / 2) :
    ‖G.v - F.v‖ ≤ 2 * ‖Hol.zE E G.w - Hol.zE E F.w‖ := by
  have h1 : ‖G.v - F.v‖ ≤ ‖G.w - F.w‖ := by
    rw [Hol.frame_v_eq G, Hol.frame_v_eq F, h]
    have e : P1.cross G.w F.u - P1.cross F.w F.u = P1.cross (G.w - F.w) F.u := by
      apply P1.ext3 <;> simp <;> ring
    rw [e]; exact norm_cross_le F _
  refine h1.trans ?_
  rw [← Hol.zE_sub]
  set x := G.w - F.w with hx
  have h2 := Hol.norm_zE_sq E x
  have h3 : ⟪x, F.u⟫_ℝ = 0 := by
    rw [hx, inner_sub_left, real_inner_comm F.u F.w, F.uw, ← h, real_inner_comm G.u G.w, G.uw, sub_zero]
  have h4 : |⟪x, E.u⟫_ℝ| ≤ ‖x‖ * (1 / 2) := by
    have h5 : ⟪x, E.u⟫_ℝ = -⟪x, F.u - E.u⟫_ℝ := by rw [inner_sub_right, h3]; ring
    rw [h5, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs] at h5
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg ‖x‖]

theorem twist_v_sub (F : Frame) {φ : ℝ} (h0 : 0 ≤ φ) : ‖F.v - (twist F φ).v‖ ≤ 2 * φ := by
  have e1 : F.v - (twist F φ).v = (1 - cos φ) • F.v + (-sin φ) • F.w := by
    show F.v - (cos φ • F.v + sin φ • F.w) = _
    rw [sub_smul, one_smul, neg_smul]; abel
  have n1 : ‖F.v‖ = 1 := by
    have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]
  have n2 : ‖F.w‖ = 1 := by
    have := F.ww; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.w]
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, n1, n2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have h1 : |1 - cos φ| ≤ φ := by
    have h2 := Real.abs_cos_sub_cos_le 0 φ
    rwa [cos_zero, zero_sub, abs_neg, abs_of_nonneg h0] at h2
  have h2 : |sin φ| ≤ φ := (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg h0)
  linarith

/-- The frames near the centre have nearly the direction of `cen J M`. -/
theorem turn {C' : ℝ} (hC : 0 ≤ C') {J M : ℕ} (hM : 4 ≤ M) (hJ : M + 5 ≤ J) {q : Sq J} {P : Space}
    (hP1 : ‖P - (fr C' M J q).u‖ ≤ 2 * eps J) (hq : P ∈ sqo q)
    (hP : ‖P - (cen J M).u‖ ≤ 2 * (1 / 2) ^ (M + 5)) :
    ‖(transport (cen J M) (fr C' M J q).u).v - (fr C' M J q).v‖ ≤
      (5000 + 2048 * C') * (1 / 4) ^ (M + 5) := by
  set g : ℝ := (1 / 2) ^ (M + 5) with hg
  have hg0 : 0 < g := by positivity
  have hgs : g ≤ 1 / 512 := small_g hM
  have hε0 := eps_pos J
  have hεg : eps J ≤ g := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  have hg4 : ((1 : ℝ) / 4) ^ (M + 5) = g ^ 2 := by rw [hg, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hgM : ((1 : ℝ) / 4) ^ M = 1024 * g ^ 2 := by rw [← hg4, pow_add]; norm_num; ring
  have hP4 : ‖P - (cen J M).u‖ ≤ 4 * (1 / 2) ^ (M + 5) := hP.trans (by linarith)
  -- the ancestor of `q`
  have hanc : frameAt 0 J q M = cen J M := by
    have hf : q.1 = 0 := (Compat.cone_unique (near_cone hM hP4) (sqo_sub_cone q hq)).symm
    obtain ⟨h0, h1, h2⟩ := near_coords hM hP4
    obtain ⟨-, h3, h4⟩ := hq
    rw [hf] at h3 h4
    rw [centre_re'] at h3
    rw [centre_im'] at h4
    have ha : 0 < ⟪P, (face 0).u⟫_ℝ := by linarith
    have key : ∀ (k : ℕ) (b : ℝ),
        |b - (-1 + (2 * (k : ℝ) + 1) * eps J) * ⟪P, (face 0).u⟫_ℝ| < eps J * ⟪P, (face 0).u⟫_ℝ →
        |b / ⟪P, (face 0).u⟫_ℝ - (-1 + 32 * g)| ≤ 16 * g → k < 2 ^ (J - M) := by
      intro k b h5 h6
      have h7 : (-1 + 2 * k * eps J) * ⟪P, (face 0).u⟫_ℝ < b := by linarith [(abs_lt.mp h5).1]
      rw [← lt_div_iff₀ ha] at h7
      have h8 : k * eps J < 32 * g := by linarith [(abs_le.mp h6).2]
      have h9 : 32 * g = eps J * 2 ^ (J - M) := by
        rw [hg, ← pow_five, div_eq_iff (by positivity), mul_assoc, ← pow_add, show J - M + M = J by omega, eps_mul]
      rw [h9, mul_comm] at h8
      exact_mod_cast lt_of_mul_lt_mul_left h8 hε0.le
    exact frameAt_q0 (by omega) hf (key _ _ h3 h1) (key _ _ h4 h2) le_rfl
  obtain ⟨e, he⟩ := exists_side (by omega : 1 ≤ J) q
  set F := frameOf 0 J q with hF
  set H := cen J M with hH
  have hu : (fr C' M J q).u = F.u := twist_u _ _
  rw [hu] at hP1 ⊢
  have hb : ⟪F.u, F.u⟫_ℝ = 1 := F.uu
  have d1 : ‖F.u - H.u‖ ≤ 4 * g := by
    have := norm_sub_le_norm_sub_add_norm_sub F.u P H.u
    rw [norm_sub_rev F.u P] at this
    linarith
  have d2 : ‖F.u - e.frame.u‖ ≤ 2 * g := by
    have h1 : ‖F.u - e.frame.u‖ ^ 2 ≤ 2 * (1 / 4) ^ J := Hol.u_near 0 e he le_rfl
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
    have h2 : ((1 : ℝ) / 4) ^ J ≤ (1 / 4) ^ (M + 5) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
    rw [hg4] at h2; nlinarith
  have d3 : ‖H.u - e.frame.u‖ ≤ 6 * g := by
    have := norm_sub_le_norm_sub_add_norm_sub H.u F.u e.frame.u
    rw [norm_sub_rev H.u F.u] at this
    linarith
  have hin : 0 ≤ ⟪H.u, F.u⟫_ℝ := by
    have h1 := Hol.norm_sub_sq_frame H hb
    have h2 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    rw [real_inner_comm] at h1
    nlinarith
  have s1 := Hol.norm_zE_transport e.frame H hb hin
  have s1' : ‖Hol.zE e.frame (transport H F.u).w - Hol.zE e.frame H.w‖ ≤ 32 * g ^ 2 := by
    refine s1.trans ?_
    have := mul_le_mul d1 (add_le_add d3 d2) (by positivity) (by positivity)
    linarith
  have s2 := Hol.steps 0 e he M (J - M) (by omega)
  have hp : Hol.phase 0 J q M (J - M) = 0 := by simp [Hol.phase]
  rw [hp, show M + (J - M) = J by omega, hanc] at s2
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at s2
  have s2' : ‖Hol.zE e.frame F.w - Hol.zE e.frame H.w‖ ≤ 7 / 3 * (1024 * g ^ 2) := by
    refine s2.trans ?_
    rw [← hgM]
    have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    linarith
  have hGu : (transport H F.u).u = F.u := transport_u H (by linarith) hb
  have s3 := norm_v_sub_le e.frame F (transport H F.u) hGu (d2.trans (by linarith))
  have s4 := norm_sub_le_norm_sub_add_norm_sub (Hol.zE e.frame (transport H F.u).w)
    (Hol.zE e.frame H.w) (Hol.zE e.frame F.w)
  rw [norm_sub_rev (Hol.zE e.frame H.w)] at s4
  -- the twist
  set φ := ph C' M J q J with hφ
  obtain ⟨p1, p2⟩ := ph_bounds hC M J q J
  have s5 : ‖F.v - (fr C' M J q).v‖ ≤ 2 * φ := twist_v_sub F p1
  have s6 := norm_sub_le_norm_sub_add_norm_sub (transport H F.u).v F.v (fr C' M J q).v
  rw [hgM] at p2
  rw [hg4]
  linarith [sq_nonneg g]

end Paper3.SqrtLimit.U.Patch'
