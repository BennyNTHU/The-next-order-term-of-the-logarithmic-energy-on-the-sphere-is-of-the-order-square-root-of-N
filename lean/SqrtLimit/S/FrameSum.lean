import SqrtLimit.S.Grid

/-!
# Node S, sub-node (Fr): the frames of neighbouring squares

* `anc_angle`: between the ancestor of level `a` and the square itself the angle of a fixed tangent vector changes by
  `O(4^{−a})` (mod `2π`);
* `misor_turn`: neighbours with a common ancestor of level `a` have `misor (turn q q') ≤ 620 · 4^{−a}`;
* `card_diff`: at most `24 · 2^a · 2^J` pairs (square, side) are separated at level `a`;
* `sum_bdP_le`: sums over ordered pairs of squares are sums over pairs (square, side).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (nb nb_spec norm_sPt sPt_open)
open Paper3.SqrtLimit.U.CubeMis

variable {J : ℕ}

/-! ## Ancestors -/

/-- A point of `q` is near the centres of all ancestors of `q`. -/
theorem anc_near {q : Sq J} {x : Space} (hx : x ∈ cellS q) {i : ℕ} (hi : i ≤ J) :
    ‖(frameAt 1 J q i).u - x‖ ^ 2 ≤ 2 * (1 / 4) ^ i := by
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hx
  rw [frameAt_u]
  refine (Hol.gnom_dist _ _ _).trans ?_
  rw [normSq_eq, Complex.sub_re, Complex.sub_im]
  have key : ∀ (k : ℕ) (t : ℝ), |t - (-1 + (2 * (k : ℝ) + 1) / 2 ^ J)| ≤ 1 / 2 ^ J →
      (coord J i k - t) ^ 2 ≤ (1 / 4) ^ i := by
    intro k t ht
    set P : ℕ := 2 ^ (J - i) with hP
    have hP0 : (0 : ℝ) < P := by rw [hP]; positivity
    have hPJ : (2 : ℝ) ^ J = P * 2 ^ i := by
      rw [hP]; push_cast; rw [← pow_add]; congr 1; omega
    have h1 : ((k / P : ℕ) : ℝ) * P ≤ k := by exact_mod_cast Nat.div_mul_le_self k P
    have h2 : (k : ℝ) + 1 ≤ (((k / P : ℕ) : ℝ) + 1) * P := by
      have : k < (k / P + 1) * P := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by rw [hP]; positivity)
      exact_mod_cast this
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    have e4 : ((1 : ℝ) / 4) ^ i = (1 / 2 ^ i) ^ 2 := by
      rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
    rw [e4, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le] at ht
    rw [hPJ] at ht
    have e1 : (2 * (k : ℝ) + 1) / (P * 2 ^ i) = (2 * k + 1) / P / 2 ^ i := by rw [div_div]
    have e2 : 1 / ((P : ℝ) * 2 ^ i) = 1 / P / 2 ^ i := by rw [div_div]
    rw [e1, e2] at ht
    set m : ℝ := ((k / P : ℕ) : ℝ)
    have a1 : 2 * m ≤ 2 * k / P := by rw [le_div_iff₀ hP0]; linarith
    have a2 : (2 * k + 2) / P ≤ 2 * m + 2 := by rw [div_le_iff₀ hP0]; linarith
    have b1 : 2 * m / 2 ^ i ≤ 2 * k / P / 2 ^ i := by gcongr
    have b2 : (2 * k + 2) / P / 2 ^ i ≤ (2 * m + 2) / 2 ^ i := by gcongr
    have c1 : 2 * (k : ℝ) / P / 2 ^ i = (2 * k + 1) / P / 2 ^ i - 1 / P / 2 ^ i := by ring
    have c2 : (2 * (k : ℝ) + 2) / P / 2 ^ i = (2 * k + 1) / P / 2 ^ i + 1 / P / 2 ^ i := by ring
    have c3 : (2 * m + 2) / 2 ^ i = 2 * m / 2 ^ i + 2 * (1 / 2 ^ i) := by ring
    have c4 : coord J i k = -1 + 2 * m / 2 ^ i + 1 / 2 ^ i := by
      change -1 + (2 * m + 1) / 2 ^ i = _; ring
    rw [c4, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  rw [centre_re] at hz1
  rw [centre_im] at hz2
  have a := key _ _ hz1
  have b := key _ _ hz2
  simp only [centreAt]
  linarith

theorem angleIn_twist_self (T : Frame) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : angleIn (twist T t) T.v = -t := by
  have hz : Paper3.SqrtUpper.A.Hol.zE T T.v = 1 := by
    apply Complex.ext
    · simp only [Hol.zE, T.vv, Complex.one_re]
    · simp only [Hol.zE, T.vw, Complex.one_im]
  rw [angleIn_eq, zE_twist, hz, mul_one, Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  constructor <;> linarith [pi_gt_three]

/-- One level. -/
theorem anc_step {q : Sq J} {x n : Space} (hx : x ∈ cellS q) (hn : n ≠ 0) (hxn : ⟪n, x⟫_ℝ = 0) {i : ℕ} (hi : i + 1 ≤ J) :
    ∃ k : ℤ, |angleIn (frameAt 1 J q (i + 1)) n - angleIn (frameAt 1 J q i) n + 2 * π * k| ≤ 161 * (1 / 4) ^ i := by
  set G := frameAt 1 J q i with hG
  set b := gnom q.1 (centreAt J q (i + 1)) with hb
  set t : ℝ := 1 * (1 / 4) ^ (i + 1) * col J q (i + 1) with ht
  have hbb : ⟪b, b⟫_ℝ = 1 := gnomF_unit _ _
  have hGu : G.u = gnom q.1 (centreAt J q i) := frameAt_u _ _ _ _
  set T := transport G b with hT
  have hTu : T.u = b := transport_u G (by rw [hGu]; exact inner_gnomF_gt _ _ _) hbb
  have hG' : frameAt 1 J q (i + 1) = twist T t := rfl
  have h1 := anc_near hx (by omega : i ≤ J)
  have h2 := anc_near hx hi
  have hp : ((1 : ℝ) / 4) ^ (i + 1) = (1 / 4) ^ i * (1 / 4) := pow_succ _ _
  have hp0 : (0 : ℝ) < (1 / 4) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 4) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hG'u : (twist T t).u = b := by rw [twist_u, hTu]
  obtain ⟨k, hk⟩ := exists_angle (G := G) (G' := twist T t) (r := √(2 * (1 / 4) ^ i)) hn hxn
    (Real.le_sqrt_of_sq_le h1) (Real.le_sqrt_of_sq_le (by rw [← hG']; exact h2.trans (by rw [hp]; linarith)))
  rw [hG'u, ← hT, Real.sq_sqrt (by positivity)] at hk
  have hc := Hol.col_mem J q (i + 1)
  have ht0 : 0 ≤ t := by rw [ht]; have := hc.1; positivity
  have ht1 : t ≤ (1 / 4) ^ i := by
    rw [ht, one_mul, hp]
    have : (1 / 4 : ℝ) ^ i * (1 / 4) * col J q (i + 1) ≤ (1 / 4 : ℝ) ^ i * (1 / 4) * 1 := by gcongr; exact hc.2
    linarith
  rw [angleIn_twist_self T ht0 (ht1.trans hp1)] at hk
  refine ⟨-k, ?_⟩
  rw [hG', abs_le] at *
  push_cast
  constructor <;> linarith [hk.1, hk.2]

/-- From the ancestor of level `a` to the level `a + n`. -/
theorem anc_angle {q : Sq J} {x v : Space} (hx : x ∈ cellS q) (hn : v ≠ 0) (hxn : ⟪v, x⟫_ℝ = 0) (a n : ℕ) (h : a + n ≤ J) :
    ∃ k : ℤ, |angleIn (frameAt 1 J q (a + n)) v - angleIn (frameAt 1 J q a) v + 2 * π * k| ≤
      644 / 3 * ((1 / 4) ^ a - (1 / 4) ^ (a + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := anc_step hx hn hxn (i := a + n) (by omega)
    refine ⟨k + l, ?_⟩
    have hp : ((1 : ℝ) / 4) ^ (a + n + 1) = (1 / 4) ^ (a + n) * (1 / 4) := pow_succ _ _
    rw [show a + (n + 1) = a + n + 1 by ring, hp]
    rw [abs_le] at *
    push_cast
    constructor <;> linarith [hk.1, hk.2, hl.1, hl.2]

/-- `frameAt` depends only on the ancestor. -/
theorem frameAt_congr {J : ℕ} {q q' : Sq J} (hf : q.1 = q'.1) {a : ℕ}
    (h1 : (q.2.1 : ℕ) / 2 ^ (J - a) = (q'.2.1 : ℕ) / 2 ^ (J - a))
    (h2 : (q.2.2 : ℕ) / 2 ^ (J - a) = (q'.2.2 : ℕ) / 2 ^ (J - a)) : frameAt 1 J q a = frameAt 1 J q' a := by
  have hd : ∀ k k' : ℕ, k / 2 ^ (J - a) = k' / 2 ^ (J - a) → ∀ i ≤ a, k / 2 ^ (J - i) = k' / 2 ^ (J - i) := by
    intro k k' h i hi
    have e : 2 ^ (J - i) = 2 ^ (J - a) * 2 ^ ((J - i) - (J - a)) := by rw [← pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
  have key : ∀ i ≤ a, frameAt 1 J q i = frameAt 1 J q' i := by
    intro i
    induction i with
    | zero => intro _; simp only [frameAt, hf]
    | succ i ih =>
      intro hi
      have e1 := hd _ _ h1 (i + 1) hi
      have e2 := hd _ _ h2 (i + 1) hi
      simp only [frameAt, ih (by omega), hf, centreAt, coord, col, e1, e2]
  exact key a le_rfl

/-- The same ancestor at level `a`. -/
def SameAnc (a : ℕ) (q q' : Sq J) : Prop := q.1 = q'.1 ∧ (q.2.1 : ℕ) / 2 ^ (J - a) = (q'.2.1 : ℕ) / 2 ^ (J - a) ∧
  (q.2.2 : ℕ) / 2 ^ (J - a) = (q'.2.2 : ℕ) / 2 ^ (J - a)

theorem exists_tangent (x : Space) : ∃ v : Space, v ≠ 0 ∧ ⟪v, x⟫_ℝ = 0 := by
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · refine ⟨!₂[1, 0, 0], fun h0 => ?_, ?_⟩
    · have := congrArg (fun z : Space => z 0) h0; simp at this
    · rw [Paper3.SqrtUpper.P1.inner3]; simp [h.1]
  · refine ⟨!₂[-x 1, x 0, 0], fun h0 => h ?_, ?_⟩
    · have a := congrArg (fun z : Space => z 0) h0
      have b := congrArg (fun z : Space => z 1) h0
      simp at a b; exact ⟨b, a⟩
    · rw [Paper3.SqrtUpper.P1.inner3]; simp; ring

/-- **Neighbours with a common ancestor of level `a`.** -/
theorem misor_turn {q q' : Sq J} {x : Space} (hx : x ∈ cellS q) (hx' : x ∈ cellS q') {a : ℕ} (ha : a ≤ J)
    (h : SameAnc a q q') : misor (turn q q') ≤ 620 * (1 / 4) ^ a := by
  obtain ⟨v, hv, hvx⟩ := exists_tangent x
  obtain ⟨n, rfl⟩ : ∃ n, J = a + n := ⟨J - a, by omega⟩
  obtain ⟨k, hk⟩ := anc_angle hx hv hvx a n le_rfl
  obtain ⟨l, hl⟩ := anc_angle hx' hv hvx a n le_rfl
  obtain ⟨m, hm⟩ := exists_angle hv hvx (dist_centre hx) (dist_centre hx')
  rw [Real.sq_sqrt (by positivity)] at hm
  rw [frameAt_congr h.1 h.2.1 h.2.2] at hk
  have hp : ((1 : ℝ) / 4) ^ (a + n) ≤ (1 / 4) ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp0 : (0 : ℝ) < (1 / 4) ^ (a + n) := by positivity
  have e1 : frameAt 1 (a + n) q (a + n) = frameQ q := rfl
  have e2 : frameAt 1 (a + n) q' (a + n) = frameQ q' := rfl
  rw [e1] at hk; rw [e2] at hl
  have h3 := misor_le (turn q q') (-(6 * (m + l - k)))
  refine h3.trans ?_
  have e : π / 3 * ((-(6 * (m + l - k)) : ℤ) : ℝ) = -(2 * π * (m + l - k)) := by push_cast; ring
  rw [e]
  unfold turn
  rw [abs_le] at *
  constructor <;> linarith [hk.1, hk.2, hl.1, hl.2, hm.1, hm.2]

/-! ## Counting -/

/-- The index of the line of the side `k`. -/
def lineIx (q : Sq J) (k : Fin 4) : ℕ := (![(q.2.1 : ℕ) + 1, q.2.1, (q.2.2 : ℕ) + 1, q.2.2] : Fin 4 → ℕ) k

theorem cell_of_nb (q : Sq J) (k : Fin 4) : sPt q k 0 ∈ cellS q ∧ sPt q k 0 ∈ cellS (nb (q, k)).1 := by
  refine ⟨sPt_mem q k (by norm_num), ?_⟩
  obtain ⟨-, -, ς, -, hs⟩ := nb_spec (q, k)
  have h := hs 0
  rw [mul_zero] at h
  rw [sPt_eq_U, show U.Skel.sPt q k 0 = U.Skel.sPt (nb (q, k)).1 (nb (q, k)).2 0 from h.symm, ← sPt_eq_U]
  exact sPt_mem _ _ (by norm_num)

theorem sPt_zero_mem {q q' : Sq J} (hf : q'.1 = q.1) (k : Fin 4)
    (h1 : |(centre q).re + eps J * (![1, -1, 0, 0] : Fin 4 → ℝ) k - (centre q').re| ≤ eps J)
    (h2 : |(centre q).im + eps J * (![0, 0, 1, -1] : Fin 4 → ℝ) k - (centre q').im| ≤ eps J) :
    sPt q k 0 ∈ cellS q' := by
  refine ⟨centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * (![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩] : Fin 4 → ℂ) k, ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.add_re, Complex.re_ofReal_mul, ← eps_eq]
    refine le_trans (le_of_eq ?_) h1
    fin_cases k <;> rfl
  · rw [Complex.add_im, Complex.im_ofReal_mul, ← eps_eq]
    refine le_trans (le_of_eq ?_) h2
    fin_cases k <;> rfl
  · rw [hf]; rfl

set_option maxHeartbeats 2000000 in
/-- If the line of the side is not a line of level `≤ a`, then the two squares have the same ancestor at level `a`. -/
theorem same_of_not_dvd {q : Sq J} {k : Fin 4} {a : ℕ} (h : ¬2 ^ (J - a) ∣ lineIx q k) :
    SameAnc a q (nb (q, k)).1 := by
  obtain ⟨f, k₁, k₂⟩ := q
  have hdv : 2 ^ (J - a) ∣ 2 ^ J := pow_dvd_pow 2 (Nat.sub_le _ _)
  have hε := eps_pos J
  -- the neighbour is identified by one common point
  have hid : ∀ q' : Sq J, q' ≠ (f, k₁, k₂) → sPt (f, k₁, k₂) k 0 ∈ cellS q' → q' = (nb ((f, k₁, k₂), k)).1 := by
    intro q' hne hm
    exact mem_side (norm_sPt _ k 0) (sPt_open _ k (by norm_num)) hm hne.symm
  have hdiv : ∀ m : ℕ, ¬2 ^ (J - a) ∣ m + 1 → (m + 1) / 2 ^ (J - a) = m / 2 ^ (J - a) := by
    intro m hm
    rw [Nat.succ_div, if_neg hm]; simp
  have hup : ∀ m : Fin (2 ^ J), ¬2 ^ (J - a) ∣ (m : ℕ) + 1 → (m : ℕ) + 1 < 2 ^ J := fun m hm =>
    lt_of_le_of_ne m.isLt fun e => hm (by rw [show (m : ℕ) + 1 = 2 ^ J from e]; exact hdv)
  have hdn : ∀ m : Fin (2 ^ J), ¬2 ^ (J - a) ∣ (m : ℕ) → ∃ l : ℕ, (m : ℕ) = l + 1 := fun m hm =>
    ⟨m - 1, by have : (m : ℕ) ≠ 0 := fun e => hm (by rw [e]; exact dvd_zero _); omega⟩
  have hne1 : ∀ k₁' : Fin (2 ^ J), (k₁' : ℕ) ≠ k₁ → ((f, k₁', k₂) : Sq J) ≠ (f, k₁, k₂) := fun k₁' h e => by
    simp only [Prod.mk.injEq] at e; exact h (by rw [e.2.1])
  have hne2 : ∀ k₂' : Fin (2 ^ J), (k₂' : ℕ) ≠ k₂ → ((f, k₁, k₂') : Sq J) ≠ (f, k₁, k₂) := fun k₂' h e => by
    simp only [Prod.mk.injEq] at e; exact h (by rw [e.2.2])
  have habs : |(0 : ℝ)| ≤ eps J := by rw [abs_zero]; exact hε.le
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hcase with rfl | rfl | rfl | rfl
  · change ¬2 ^ (J - a) ∣ (k₁ : ℕ) + 1 at h
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (2 ^ J), (k' : ℕ) = k₁ + 1 := ⟨⟨_, hup _ h⟩, rfl⟩
    have hk'' : (k' : ℝ) = k₁ + 1 := by exact_mod_cast hk'
    have hm : sPt ((f, k₁, k₂) : Sq J) 0 0 ∈ cellS ((f, k', k₂) : Sq J) := by
      refine sPt_zero_mem (q := (f, k₁, k₂)) (q' := (f, k', k₂)) rfl 0 ?_ ?_
      · rw [centre_re', centre_re']
        refine le_of_eq ((congrArg abs (?_ : _ = -eps J)).trans (by rw [abs_neg, abs_of_pos hε]))
        simp [hk'']; ring
      · rw [centre_im', centre_im']; refine le_trans (le_of_eq ?_) habs; congr 1; simp
    rw [← hid _ (hne1 k' (by omega)) hm]
    refine ⟨rfl, ?_, rfl⟩
    change (k₁ : ℕ) / _ = (k' : ℕ) / _
    rw [hk']; exact (hdiv _ h).symm
  · change ¬2 ^ (J - a) ∣ (k₁ : ℕ) at h
    obtain ⟨l, hl⟩ := hdn _ h
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (2 ^ J), (k' : ℕ) = l := ⟨⟨l, by omega⟩, rfl⟩
    have hk'' : (k₁ : ℝ) = k' + 1 := by rw [hk']; exact_mod_cast hl
    have hm : sPt ((f, k₁, k₂) : Sq J) 1 0 ∈ cellS ((f, k', k₂) : Sq J) := by
      refine sPt_zero_mem (q := (f, k₁, k₂)) (q' := (f, k', k₂)) rfl 1 ?_ ?_
      · rw [centre_re', centre_re']
        refine le_of_eq ((congrArg abs (?_ : _ = eps J)).trans (abs_of_pos hε))
        simp [hk'']; ring
      · rw [centre_im', centre_im']; refine le_trans (le_of_eq ?_) habs; congr 1; simp
    rw [← hid _ (hne1 k' (by omega)) hm]
    refine ⟨rfl, ?_, rfl⟩
    change (k₁ : ℕ) / _ = (k' : ℕ) / _
    rw [hl] at h
    rw [hk', hl]; exact hdiv _ h
  · change ¬2 ^ (J - a) ∣ (k₂ : ℕ) + 1 at h
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (2 ^ J), (k' : ℕ) = k₂ + 1 := ⟨⟨_, hup _ h⟩, rfl⟩
    have hk'' : (k' : ℝ) = k₂ + 1 := by exact_mod_cast hk'
    have hm : sPt ((f, k₁, k₂) : Sq J) 2 0 ∈ cellS ((f, k₁, k') : Sq J) := by
      refine sPt_zero_mem (q := (f, k₁, k₂)) (q' := (f, k₁, k')) rfl 2 ?_ ?_
      · rw [centre_re', centre_re']; refine le_trans (le_of_eq ?_) habs; congr 1; simp
      · rw [centre_im', centre_im']
        refine le_of_eq ((congrArg abs (?_ : _ = -eps J)).trans (by rw [abs_neg, abs_of_pos hε]))
        simp [hk'']; ring
    rw [← hid _ (hne2 k' (by omega)) hm]
    refine ⟨rfl, rfl, ?_⟩
    change (k₂ : ℕ) / _ = (k' : ℕ) / _
    rw [hk']; exact (hdiv _ h).symm
  · change ¬2 ^ (J - a) ∣ (k₂ : ℕ) at h
    obtain ⟨l, hl⟩ := hdn _ h
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (2 ^ J), (k' : ℕ) = l := ⟨⟨l, by omega⟩, rfl⟩
    have hk'' : (k₂ : ℝ) = k' + 1 := by rw [hk']; exact_mod_cast hl
    have hm : sPt ((f, k₁, k₂) : Sq J) 3 0 ∈ cellS ((f, k₁, k') : Sq J) := by
      refine sPt_zero_mem (q := (f, k₁, k₂)) (q' := (f, k₁, k')) rfl 3 ?_ ?_
      · rw [centre_re', centre_re']; refine le_trans (le_of_eq ?_) habs; congr 1; simp
      · rw [centre_im', centre_im']
        refine le_of_eq ((congrArg abs (?_ : _ = eps J)).trans (abs_of_pos hε))
        simp [hk'']; ring
    rw [← hid _ (hne2 k' (by omega)) hm]
    refine ⟨rfl, rfl, ?_⟩
    change (k₂ : ℕ) / _ = (k' : ℕ) / _
    rw [hl] at h
    rw [hk', hl]; exact hdiv _ h

open Classical in
/-- At most `24 · 2^a · 2^J` pairs (square, side) are separated at level `a`. -/
theorem card_diff (J a : ℕ) (ha : a ≤ J) :
    (Finset.univ.filter fun p : Sq J × Fin 4 => ¬SameAnc a p.1 (nb p).1).card ≤ 24 * (2 ^ a * 2 ^ J) := by
  -- multiples of `P = 2^(J−a)`
  have hP : 0 < 2 ^ (J - a) := by positivity
  have hPa : 2 ^ J = 2 ^ (J - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have c0 : (Finset.univ.filter fun m : Fin (2 ^ J) => 2 ^ (J - a) ∣ (m : ℕ)).card ≤ 2 ^ a := by
    rw [← Finset.card_range (2 ^ a)]
    refine Finset.card_le_card_of_injOn (fun m => (m : ℕ) / 2 ^ (J - a)) ?_ ?_
    · intro m _
      rw [Finset.coe_range, mem_Iio, Nat.div_lt_iff_lt_mul hP, mul_comm, ← hPa]; exact m.isLt
    · intro m hm m' hm' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hm hm'
      have h1 := Nat.div_mul_cancel hm
      have h2 := Nat.div_mul_cancel hm'
      simp only at e
      rw [e] at h1
      exact Fin.ext (h1.symm.trans h2)
  have c1 : (Finset.univ.filter fun m : Fin (2 ^ J) => 2 ^ (J - a) ∣ (m : ℕ) + 1).card ≤ 2 ^ a := by
    rw [← Finset.card_range (2 ^ a)]
    refine Finset.card_le_card_of_injOn (fun m => (m : ℕ) / 2 ^ (J - a)) ?_ ?_
    · intro m _
      rw [Finset.coe_range, mem_Iio, Nat.div_lt_iff_lt_mul hP, mul_comm, ← hPa]; exact m.isLt
    · intro m hm m' hm' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hm hm'
      have key : ∀ x : ℕ, 2 ^ (J - a) ∣ x + 1 → x + 1 = (x / 2 ^ (J - a) + 1) * 2 ^ (J - a) := by
        intro x hx
        have h1 := Nat.div_mul_cancel hx
        rw [← h1, Nat.succ_div, if_pos hx]
      have h1 := key _ hm
      have h2 := key _ hm'
      simp only at e
      rw [e] at h1
      exact Fin.ext (by omega)
  have hsub : (Finset.univ.filter fun p : Sq J × Fin 4 => ¬SameAnc a p.1 (nb p).1) ⊆
      Finset.univ.filter fun p : Sq J × Fin 4 => 2 ^ (J - a) ∣ lineIx p.1 p.2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hc
    exact hp (same_of_not_dvd hc)
  refine (Finset.card_le_card hsub).trans ?_
  have e : (Finset.univ.filter fun p : Sq J × Fin 4 => 2 ^ (J - a) ∣ lineIx p.1 p.2).card =
      ∑ k : Fin 4, (Finset.univ.filter fun q : Sq J => 2 ^ (J - a) ∣ lineIx q k).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  have hk : ∀ k : Fin 4, (Finset.univ.filter fun q : Sq J => 2 ^ (J - a) ∣ lineIx q k).card ≤ 6 * (2 ^ a * 2 ^ J) := by
    have hprod : ∀ A B : Finset (Fin (2 ^ J)), ((Finset.univ : Finset (Fin 6)) ×ˢ (A ×ˢ B)).card = 6 * (A.card * B.card) :=
      fun A B => by rw [Finset.card_product, Finset.card_product]; simp
    have hu : (Finset.univ : Finset (Fin (2 ^ J))).card = 2 ^ J := by simp
    have q1 : ∀ S : Finset (Fin (2 ^ J)), S.card ≤ 2 ^ a → ∀ Q : Finset (Sq J), (∀ q ∈ Q, q.2.1 ∈ S) →
        Q.card ≤ 6 * (2 ^ a * 2 ^ J) := fun S hS Q hQ => by
      refine (Finset.card_le_card (t := Finset.univ ×ˢ (S ×ˢ Finset.univ)) fun q hq => ?_).trans ?_
      · rw [Finset.mem_product, Finset.mem_product]; exact ⟨Finset.mem_univ _, hQ q hq, Finset.mem_univ _⟩
      · rw [hprod, hu]; gcongr
    have q2 : ∀ S : Finset (Fin (2 ^ J)), S.card ≤ 2 ^ a → ∀ Q : Finset (Sq J), (∀ q ∈ Q, q.2.2 ∈ S) →
        Q.card ≤ 6 * (2 ^ a * 2 ^ J) := fun S hS Q hQ => by
      refine (Finset.card_le_card (t := Finset.univ ×ˢ (Finset.univ ×ˢ S)) fun q hq => ?_).trans ?_
      · rw [Finset.mem_product, Finset.mem_product]; exact ⟨Finset.mem_univ _, Finset.mem_univ _, hQ q hq⟩
      · rw [hprod, hu, mul_comm (2 ^ J)]; gcongr
    intro k
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hcase with rfl | rfl | rfl | rfl
    · exact q1 _ c1 _ fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
    · exact q1 _ c0 _ fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
    · exact q2 _ c1 _ fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
    · exact q2 _ c0 _ fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
  rw [e]
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  simp; ring

/-! ## Sums over ordered pairs -/

open Classical in
/-- On the side `(q, k)` only the neighbour contributes. -/
theorem side_term {q q' : Sq J} (hne : q ≠ q') (k : Fin 4) (f : Space → ℝ) :
    ∫ t in (-1 : ℝ)..1, (if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) =
      if q' = (nb (q, k)).1 then ∫ t in (-1 : ℝ)..1, f (sPt q k t) else 0 := by
  split_ifs with h
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    refine if_pos ?_
    obtain ⟨t', ht', e⟩ := U.Skel.nb_sPt (q, k) ht
    rw [h, sPt_eq_U, show U.Skel.sPt q k t = _ from e, ← sPt_eq_U]
    exact sPt_mem _ _ ht'
  · have : ∫ t in (-1 : ℝ)..1, (if sPt q k t ∈ cellS q' then f (sPt q k t) else 0) = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [h1] with t ht ht'
      rw [uIoc_of_le (by norm_num)] at ht'
      exact if_neg fun hc => h (mem_side (norm_sPt q k t) (sPt_open q k ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩) hc hne)
    rw [this]; simp

theorem nb_ne (p : Sq J × Fin 4) : (nb p).1 ≠ p.1 := (nb_spec p).1

/-- **Sums over ordered pairs of squares are sums over pairs (square, side).** -/
theorem sum_bdP (f : Sq J → Sq J → Space → ℝ) :
    ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, bdP q q' (f q q') =
      ∑ p : Sq J × Fin 4, (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, f p.1 (nb p).1 (sPt p.1 p.2 t) := by
  classical
  refine Eq.trans ?_ (Fintype.sum_prod_type fun p : Sq J × Fin 4 =>
    (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, f p.1 (nb p).1 (sPt p.1 p.2 t)).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold bdP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hst : ∀ q' ∈ Finset.univ.erase q, (∫ t in (-1 : ℝ)..1, (if sPt q k t ∈ cellS q' then f q q' (sPt q k t) else 0)) =
      if q' = (nb (q, k)).1 then ∫ t in (-1 : ℝ)..1, f q q' (sPt q k t) else 0 := fun q' hq' =>
    side_term (Finset.ne_of_mem_erase hq').symm k (f q q')
  rw [Finset.sum_congr rfl hst]
  rw [Finset.sum_ite_eq' (Finset.univ.erase q) (nb (q, k)).1, if_pos (Finset.mem_erase.2 ⟨nb_ne (q, k), Finset.mem_univ _⟩)]

theorem sameAnc_J {q q' : Sq J} (h : SameAnc J q q') : q = q' := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at h2 h3
  exact Prod.ext h1 (Prod.ext (Fin.ext h2) (Fin.ext h3))

/-- **Sum over the levels**: `g` a monotone function of the misorientation of the frames. -/
theorem sum_levels {g : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ g t) (hg : ∀ s t, 0 ≤ s → s ≤ t → g s ≤ g t) (J : ℕ) :
    ∑ p : Sq J × Fin 4, (1 / 2) ^ J * g (misor (turn p.1 (nb p).1)) ≤
      24 * g 1 + 48 * ∑ a ∈ Finset.range J, 2 ^ a * g (620 * (1 / 4) ^ a) := by
  classical
  let A : ℕ → Finset (Sq J × Fin 4) := fun a => Finset.univ.filter fun p => ¬SameAnc a p.1 (nb p).1
  have hpt : ∀ p : Sq J × Fin 4, g (misor (turn p.1 (nb p).1)) ≤ (if p ∈ A 0 then g 1 else 0) +
      ∑ a ∈ Finset.range J, (if p ∈ A (a + 1) then g (620 * (1 / 4) ^ a) else 0) := by
    intro p
    have hs0 : ∀ a ∈ Finset.range J, 0 ≤ if p ∈ A (a + 1) then g (620 * (1 / 4 : ℝ) ^ a) else 0 := fun a _ => by
      split_ifs; exacts [h0 _ (by positivity), le_rfl]
    by_cases hA : p ∈ A 0
    · rw [if_pos hA]
      exact (hg _ _ (misor_nonneg _) (misor_lt_one _).le).trans (le_add_of_nonneg_right (Finset.sum_nonneg hs0))
    · rw [if_neg hA, zero_add]
      -- the largest level with a common ancestor
      have hex : ∃ a, a < J ∧ SameAnc a p.1 (nb p).1 ∧ ¬SameAnc (a + 1) p.1 (nb p).1 := by
        by_contra hcon
        push Not at hcon
        have hall : ∀ a ≤ J, SameAnc a p.1 (nb p).1 := by
          intro a
          induction a with
          | zero => intro _; simpa [A] using hA
          | succ a ih => intro h; exact hcon a (by omega) (ih (by omega))
        exact nb_ne p (sameAnc_J (hall J le_rfl)).symm
      obtain ⟨a, ha, h1, h2⟩ := hex
      have hmem : p ∈ A (a + 1) := by simpa [A] using h2
      obtain ⟨c1, c2⟩ := cell_of_nb p.1 p.2
      refine (hg _ _ (misor_nonneg _) (misor_turn c1 c2 ha.le h1)).trans ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hs0 (Finset.mem_range.2 ha))
      rw [if_pos hmem]
  have hc : ∀ a ≤ J, (1 / 2 : ℝ) ^ J * (A a).card ≤ 24 * 2 ^ a := by
    intro a ha
    have h1 : ((A a).card : ℝ) ≤ 24 * (2 ^ a * 2 ^ J) := by exact_mod_cast card_diff J a ha
    have h2 : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
    calc _ ≤ (1 / 2 : ℝ) ^ J * (24 * (2 ^ a * 2 ^ J)) := by gcongr
      _ = 24 * 2 ^ a * (2 ^ J * (1 / 2) ^ J) := by ring
      _ = _ := by rw [h2, mul_one]
  have hsum : ∀ (a : ℕ) (c : ℝ), ∑ p : Sq J × Fin 4, (if p ∈ A a then c else 0) = (A a).card * c := fun a c => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ ∑ p : Sq J × Fin 4, (1 / 2 : ℝ) ^ J * ((if p ∈ A 0 then g 1 else 0) +
        ∑ a ∈ Finset.range J, (if p ∈ A (a + 1) then g (620 * (1 / 4) ^ a) else 0)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) (by positivity)
    _ = (1 / 2 : ℝ) ^ J * (A 0).card * g 1 +
        ∑ a ∈ Finset.range J, (1 / 2 : ℝ) ^ J * (A (a + 1)).card * g (620 * (1 / 4) ^ a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, Finset.sum_comm]
        simp_rw [hsum]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 24 * 2 ^ 0 * g 1 + ∑ a ∈ Finset.range J, 24 * 2 ^ (a + 1) * g (620 * (1 / 4) ^ a) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hc 0 (Nat.zero_le _)) (h0 _ zero_le_one))
          (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hc _ (Finset.mem_range.1 ha)) (h0 _ (by positivity)))
    _ = _ := by
        rw [pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [pow_succ]; ring

/-! ## The statement -/

theorem PhiM_mono {m s t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 2) (hs : 0 ≤ s) (h : s ≤ t) : PhiM m s ≤ PhiM m t := by
  have hl := one_le_lg hm (by linarith)
  have h1 : min s m ≤ min t m := min_le_min_right _ h
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
    (hRS_mono (le_min hs hm.le) h1 ((min_le_right _ _).trans (by linarith)))

theorem PhiM_le {m t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 2) (ht : 0 ≤ t) : PhiM m t ≤ 2 * (m * lg m) := by
  have hl := one_le_lg hm (by linarith)
  have h1 := min_le_right t m
  have h2 := (hRS_mono (le_min ht hm.le) h1 (by linarith)).trans (hRS_le_lg hm le_rfl)
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ lg m)
  unfold PhiM; linarith

/-- `m 4^{−j} ≤ t ≤ s`, `m 4^{−j} ≤ s`: `Φ(t) ≤ s l(m) (2 + 2j)`. -/
theorem PhiM_small {m t s : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 2) (j : ℕ) (h1 : m * (1 / 4) ^ j ≤ t) (h2 : t ≤ s) :
    PhiM m t ≤ s * lg m * (2 + 2 * j) := by
  have hl := one_le_lg hm (by linarith)
  have hp : (0 : ℝ) < (1 / 4) ^ j := by positivity
  have hp1 : ((1 : ℝ) / 4) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set y := min t m with hy
  have hy1 : m * (1 / 4) ^ j ≤ y := le_min h1 (by nlinarith)
  have hy0 : 0 < y := (mul_pos hm hp).trans_le hy1
  have hys : y ≤ s := (min_le_left _ _).trans h2
  have hlog : log (1 / y) ≤ log (1 / m) + 2 * j := by
    calc log (1 / y) ≤ log (1 / m * 4 ^ j) := by
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ hy0]
          have e : (1 : ℝ) / 4 ^ j = (1 / 4) ^ j := by rw [div_pow, one_pow]
          calc (1 : ℝ) = 1 / m * 4 ^ j * (m * (1 / 4) ^ j) := by rw [← e]; field_simp
            _ ≤ _ := by gcongr
      _ = log (1 / m) + j * log 4 := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ _ := by
          have : log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e : PhiM m t = y * (lg m + (1 + log (1 / y))) := by unfold PhiM hRS; rw [← hy]; ring
  rw [e]
  calc y * (lg m + (1 + log (1 / y))) ≤ y * (lg m * (2 + 2 * j)) := by
        gcongr
        have : 1 + log (1 / y) ≤ lg m + 2 * j := by unfold lg; linarith
        nlinarith
    _ ≤ s * (lg m * (2 + 2 * j)) := by gcongr
    _ = _ := by ring

theorem sum_two_pow (n : ℕ) : ∑ a ∈ Finset.range n, (2 : ℝ) ^ a ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem sum_tail (n : ℕ) : ∑ j ∈ Finset.range n, (2 + 2 * (j : ℝ)) * (1 / 2) ^ j = 8 - (8 + 4 * n) * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

theorem frameStatement : FrameStatement := by
  refine ⟨2000000, by norm_num, fun J m hm hm1 => ?_⟩
  have hl := one_le_lg hm (by linarith)
  have hl0 : 0 < lg m := by linarith
  rw [sum_bdP fun q q' _ => PhiM m (misor (turn q q'))]
  have e1 : ∀ p : Sq J × Fin 4, (1 / 2 : ℝ) ^ J * ∫ _ in (-1 : ℝ)..1, PhiM m (misor (turn p.1 (nb p).1)) =
      2 * ((1 / 2) ^ J * PhiM m (misor (turn p.1 (nb p).1))) := fun p => by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun p _ => e1 p, ← Finset.mul_sum]
  have h1 := sum_levels (g := PhiM m) (fun t ht => PhiM_nonneg' hm hm1 ht) (fun s t hs h => PhiM_mono hm hm1 hs h) J
  -- the level `A` with `4^A ≤ 1/m < 4^(A+1)`
  obtain ⟨A, hA1, hA2⟩ := exists_nat_pow_near (show 1 ≤ 1 / m by rw [le_div_iff₀ hm]; linarith) (show (1 : ℝ) < 4 by norm_num)
  have hs0 : 0 < √m := Real.sqrt_pos.2 hm
  have hs2 : √m * √m = m := Real.mul_self_sqrt hm.le
  have h2A : 2 ^ A * m ≤ √m := by
    have h3 : (2 ^ A * √m) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hm.le, ← pow_mul, mul_comm A 2, pow_mul]
      rw [le_div_iff₀ hm] at hA1; norm_num; exact hA1
    have h4 : 2 ^ A * √m ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    calc (2 : ℝ) ^ A * m = (2 ^ A * √m) * √m := by rw [mul_assoc, hs2]
      _ ≤ 1 * √m := by gcongr
      _ = _ := one_mul _
  have hmm : m ≤ √m := by
    have : √m ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    nlinarith
  have hterm : ∀ a : ℕ, 0 ≤ 2 ^ a * PhiM m (620 * (1 / 4) ^ a) := fun a =>
    mul_nonneg (by positivity) (PhiM_nonneg' hm hm1 (by positivity))
  have hsum : ∑ a ∈ Finset.range J, 2 ^ a * PhiM m (620 * (1 / 4) ^ a) ≤ 20000 * (√m * lg m) + 2 * (√m * lg m) := by
    calc _ ≤ ∑ a ∈ Finset.range (A + J), 2 ^ a * PhiM m (620 * (1 / 4) ^ a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun a _ _ => hterm a
      _ = ∑ a ∈ Finset.range A, 2 ^ a * PhiM m (620 * (1 / 4) ^ a) +
          ∑ j ∈ Finset.range J, 2 ^ (A + j) * PhiM m (620 * (1 / 4) ^ (A + j)) := Finset.sum_range_add _ _ _
      _ ≤ 2 * (√m * lg m) + 20000 * (√m * lg m) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ ∑ a ∈ Finset.range A, 2 ^ a * (2 * (m * lg m)) :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (PhiM_le hm hm1 (by positivity)) (by positivity)
              _ = (∑ a ∈ Finset.range A, (2 : ℝ) ^ a) * (2 * (m * lg m)) := (Finset.sum_mul _ _ _).symm
              _ ≤ 2 ^ A * (2 * (m * lg m)) := by gcongr; exact sum_two_pow A
              _ = 2 * ((2 ^ A * m) * lg m) := by ring
              _ ≤ _ := by gcongr
          · have hj : ∀ j : ℕ, 2 ^ (A + j) * PhiM m (620 * (1 / 4) ^ (A + j)) ≤
                2480 * (√m * lg m) * ((2 + 2 * (j : ℝ)) * (1 / 2) ^ j) := by
              intro j
              have hq : (0 : ℝ) < (1 / 4) ^ j := by positivity
              have e2 : ((1 : ℝ) / 4) ^ A = 1 / 4 ^ A := by rw [div_pow, one_pow]
              have b1 : m ≤ (1 / 4) ^ A := by
                rw [e2, le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hm] at hA1; linarith
              have b2 : ((1 : ℝ) / 4) ^ A ≤ 4 * m := by
                rw [div_lt_iff₀ hm, pow_succ] at hA2
                rw [e2, div_le_iff₀ (by positivity)]; nlinarith
              have h3 := PhiM_small (t := 620 * (1 / 4) ^ (A + j)) (s := 2480 * m * (1 / 4) ^ j) hm hm1 j
                (by rw [pow_add]; nlinarith) (by rw [pow_add]; nlinarith)
              calc _ ≤ 2 ^ (A + j) * (2480 * m * (1 / 4) ^ j * lg m * (2 + 2 * j)) := by gcongr
                _ = 2480 * ((2 ^ A * m) * lg m) * ((2 + 2 * j) * (2 ^ j * (1 / 4) ^ j)) := by rw [pow_add]; ring
                _ ≤ 2480 * (√m * lg m) * ((2 + 2 * j) * (2 ^ j * (1 / 4) ^ j)) := by gcongr
                _ = _ := by rw [← mul_pow]; norm_num
            calc _ ≤ ∑ j ∈ Finset.range J, 2480 * (√m * lg m) * ((2 + 2 * (j : ℝ)) * (1 / 2) ^ j) :=
                  Finset.sum_le_sum fun j _ => hj j
              _ = 2480 * (√m * lg m) * (8 - (8 + 4 * J) * (1 / 2) ^ J) := by rw [← Finset.mul_sum, sum_tail]
              _ ≤ 2480 * (√m * lg m) * 8 := by
                  gcongr
                  have : (0 : ℝ) ≤ (8 + 4 * J) * (1 / 2) ^ J := by positivity
                  linarith
              _ ≤ _ := by nlinarith [mul_pos hs0 hl0]
      _ = _ := by ring
  have h2 : PhiM m 1 ≤ 2 * (√m * lg m) := (PhiM_le hm hm1 zero_le_one).trans (by gcongr)
  have h3 := mul_pos hs0 hl0
  linarith
where
  PhiM_nonneg' {m t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 2) (ht : 0 ≤ t) : 0 ≤ PhiM m t := by
    have h0 : 0 ≤ min t m := le_min ht hm.le
    have := one_le_lg hm (by linarith)
    exact add_nonneg (mul_nonneg (by linarith) h0) (hRS_nonneg h0 ((min_le_right _ _).trans (by linarith)))

end Paper3.SqrtLimit.S
