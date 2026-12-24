import SqrtLimit.S.FrameSum
import SqrtLimit.U.SkelArc

/-!
# Node S, sub-node (Wr), part 1: squares of a deeper level

* `up`: the ancestor of level `J` of a square of level `J' ≥ J`; `cell_up`, `frameAt_up`, `angle_up`;
* `sPt_up`: a side of a small square on a side of its ancestor, in the parameter of the ancestor; `sum_side`: the small sides
  on one side of the ancestor add up to it;
* `turn_up`: the turn of two neighbours against the turn of their ancestors;
* `arc_chord`: the length `arcLen` of a circle in a small square bounds the angles of its points (`Chord.arc`);
  `arc_null`: two small squares that a circle cuts properly have only a null set of the circle in common.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U (arc)
open Paper3.SqrtLimit.U.Skel (nb nb_spec norm_sPt sPt_open Closed mem_cellS_iff OpenSide)
open Paper3.SqrtLimit.U.CubeMis

variable {J J' : ℕ}

/-! ## The ancestor -/

/-- The ancestor of level `J`. -/
def up (J : ℕ) {J' : ℕ} (h : J ≤ J') (q : Sq J') : Sq J :=
  (q.1, ⟨(q.2.1 : ℕ) / 2 ^ (J' - J), by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show J + (J' - J) = J' by omega]; exact q.2.1.isLt⟩,
    ⟨(q.2.2 : ℕ) / 2 ^ (J' - J), by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show J + (J' - J) = J' by omega]; exact q.2.2.isLt⟩)

theorem up_eq_iff (h : J ≤ J') (q q' : Sq J') : up J h q = up J h q' ↔ SameAnc J q q' := by
  simp only [up, SameAnc, Prod.ext_iff, Fin.ext_iff]

theorem eps_up (h : J ≤ J') : eps J = eps J' * 2 ^ (J' - J) := by
  have e : (2 : ℝ) ^ J' = 2 ^ J * 2 ^ (J' - J) := by rw [← pow_add]; congr 1; omega
  rw [eps_eq, eps_eq, e]; field_simp

/-- The coordinate of a centre, relative to the ancestor. -/
theorem centre_up (h : J ≤ J') (k : ℕ) : (-1 + (2 * (k : ℝ) + 1) * eps J') - (-1 + (2 * ((k / 2 ^ (J' - J) : ℕ) : ℝ) + 1) * eps J) =
    (2 * ((k % 2 ^ (J' - J) : ℕ) : ℝ) + 1 - 2 ^ (J' - J)) * eps J' := by
  have e : (k : ℝ) = 2 ^ (J' - J) * ((k / 2 ^ (J' - J) : ℕ) : ℝ) + ((k % 2 ^ (J' - J) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k (2 ^ (J' - J))).symm
  rw [eps_up h]
  nth_rewrite 1 [e]
  ring

theorem mod_bounds (n k : ℕ) : 0 ≤ ((k % 2 ^ n : ℕ) : ℝ) ∧ ((k % 2 ^ n : ℕ) : ℝ) + 1 ≤ 2 ^ n := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : k % 2 ^ n + 1 ≤ 2 ^ n := Nat.mod_lt _ (by positivity)
  exact_mod_cast this

theorem sqBox_up (h : J ≤ J') (q : Sq J') : sqBox q ⊆ sqBox (up J h q) := by
  intro z ⟨h1, h2⟩
  have hε := eps_pos J'
  have key : ∀ (k : ℕ) (t : ℝ), |t - (-1 + (2 * (k : ℝ) + 1) * eps J')| ≤ eps J' →
      |t - (-1 + (2 * ((k / 2 ^ (J' - J) : ℕ) : ℝ) + 1) * eps J)| ≤ eps J := by
    intro k t ht
    have e := centre_up h k
    obtain ⟨b1, b2⟩ := mod_bounds (J' - J) k
    have e2 := eps_up h
    rw [abs_le] at ht ⊢
    have c1 := mul_le_mul_of_nonneg_right b2 hε.le
    have c2 := mul_nonneg b1 hε.le
    constructor <;> nlinarith [ht.1, ht.2]
  rw [← eps_eq, centre_re'] at h1
  rw [← eps_eq, centre_im'] at h2
  constructor
  · rw [← eps_eq, centre_re']; exact key _ _ h1
  · rw [← eps_eq, centre_im']; exact key _ _ h2

theorem cell_up (h : J ≤ J') (q : Sq J') : cellS q ⊆ cellS (up J h q) := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, sqBox_up h q hz, rfl⟩

theorem frameAt_up (h : J ≤ J') (q : Sq J') : frameAt 1 J' q J = frameQ (up J h q) := by
  have hd : ∀ (k i : ℕ), i ≤ J → k / 2 ^ (J' - J) / 2 ^ (J - i) = k / 2 ^ (J' - i) := by
    intro k i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have key : ∀ i ≤ J, frameAt 1 J' q i = frameAt 1 J (up J h q) i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e1 := hd q.2.1 (i + 1) hi
      have e2 := hd q.2.2 (i + 1) hi
      simp only [frameAt, ih (by omega), centreAt, coord, col, up, e1, e2]
  exact key J le_rfl

/-- The angle of a tangent vector in the frame of a small square and in the frame of its ancestor. -/
theorem angle_up (h : J ≤ J') {q : Sq J'} {x v : Space} (hx : x ∈ cellS q) (hv : v ≠ 0) (hvx : ⟪v, x⟫_ℝ = 0) :
    ∃ k : ℤ, |angleIn (frameQ q) v - angleIn (frameQ (up J h q)) v + 2 * π * k| ≤ 215 * (1 / 4) ^ J := by
  obtain ⟨n, rfl⟩ : ∃ n, J' = J + n := ⟨J' - J, by omega⟩
  obtain ⟨k, hk⟩ := anc_angle hx hv hvx J n le_rfl
  rw [frameAt_up h] at hk
  refine ⟨k, le_trans hk ?_⟩
  have : (0 : ℝ) ≤ (1 / 4) ^ (J + n) := by positivity
  have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
  linarith

/-- The turn of two neighbours against the turn of their ancestors. -/
theorem turn_up (h : J ≤ J') {q q' : Sq J'} {x : Space} (hx : x ∈ cellS q) (hx' : x ∈ cellS q') :
    misor (turn q q' - turn (up J h q) (up J h q')) ≤ 750 * (1 / 4) ^ J := by
  obtain ⟨v, hv, hvx⟩ := exists_tangent x
  obtain ⟨k₁, h1⟩ := angle_up h hx hv hvx
  obtain ⟨k₂, h2⟩ := angle_up h hx' hv hvx
  obtain ⟨k₃, h3⟩ := exists_angle hv hvx (dist_centre hx) (dist_centre hx')
  obtain ⟨k₄, h4⟩ := exists_angle hv hvx (dist_centre (cell_up h q hx)) (dist_centre (cell_up h q' hx'))
  rw [Real.sq_sqrt (by positivity)] at h3 h4
  have hp : ((1 : ℝ) / 4) ^ J' ≤ (1 / 4) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine (misor_le _ (-(6 * (k₂ - k₁ + k₃ - k₄)))).trans ?_
  have e : π / 3 * ((-(6 * (k₂ - k₁ + k₃ - k₄)) : ℤ) : ℝ) = -(2 * π * (k₂ - k₁ + k₃ - k₄)) := by push_cast; ring
  rw [e]
  unfold turn
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## Sides -/

/-- The index that runs along the side `k`. -/
def runIx (q : Sq J) (k : Fin 4) : ℕ := (![q.2.2, q.2.2, q.2.1, q.2.1] : Fin 4 → Fin (2 ^ J)) k

/-- A small side on a side of the ancestor, in the parameter of the ancestor. -/
theorem sPt_up (h : J ≤ J') {q : Sq J'} {k : Fin 4} (hd : 2 ^ (J' - J) ∣ lineIx q k) (t : ℝ) :
    sPt q k t = sPt (up J h q) k ((2 * ((runIx q k % 2 ^ (J' - J) : ℕ) : ℝ) + 1 + t) / 2 ^ (J' - J) - 1) := by
  set P : ℕ := 2 ^ (J' - J) with hP
  have hP0 : 0 < P := by positivity
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hPc : ((2 : ℝ) ^ (J' - J)) = P := by rw [hP]; push_cast; rfl
  have he := eps_up h
  rw [hPc] at he
  have hu : ∀ m : ℕ, P ∣ m + 1 → m % P + 1 = P := by
    intro m hm
    have h1 := Nat.mod_lt m hP0
    have h2 : (m % P + 1) % P = 0 := by rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hm
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hrun : ∀ m : ℕ, (-1 + (2 * (m : ℝ) + 1) * eps J') + eps J' * t =
      (-1 + (2 * ((m / P : ℕ) : ℝ) + 1) * eps J) + eps J * ((2 * ((m % P : ℕ) : ℝ) + 1 + t) / P - 1) := by
    intro m
    have e := centre_up h m
    rw [← hP, hPc] at e
    have e2 : eps J * ((2 * ((m % P : ℕ) : ℝ) + 1 + t) / P - 1) = (2 * ((m % P : ℕ) : ℝ) + 1 + t - P) * eps J' := by
      rw [he]; field_simp
    rw [e2]; linear_combination e
  have hhi : ∀ m : ℕ, P ∣ m + 1 → (-1 + (2 * (m : ℝ) + 1) * eps J') + eps J' * 1 =
      (-1 + (2 * ((m / P : ℕ) : ℝ) + 1) * eps J) + eps J * 1 := by
    intro m hm
    have e := centre_up h m
    rw [← hP, hPc] at e
    have e3 : ((m % P : ℕ) : ℝ) = P - 1 := by
      have := hu m hm
      have : ((m % P + 1 : ℕ) : ℝ) = P := by rw [this]
      push_cast at this ⊢; linarith
    rw [e3] at e; rw [he] at e ⊢; linear_combination e
  have hlo : ∀ m : ℕ, P ∣ m → (-1 + (2 * (m : ℝ) + 1) * eps J') + eps J' * (-1) =
      (-1 + (2 * ((m / P : ℕ) : ℝ) + 1) * eps J) + eps J * (-1) := by
    intro m hm
    have e := centre_up h m
    rw [← hP, hPc, Nat.mod_eq_zero_of_dvd hm] at e
    rw [he] at e ⊢; push_cast at e; linear_combination e
  have hz : ∀ {q₁ : Sq J'} {q₂ : Sq J} {w w' : ℂ}, q₁.1 = q₂.1 →
      (centre q₁).re + eps J' * w.re = (centre q₂).re + eps J * w'.re →
      (centre q₁).im + eps J' * w.im = (centre q₂).im + eps J * w'.im →
      gnom q₁.1 (centre q₁ + (((1 / 2 : ℝ) ^ J' : ℝ) : ℂ) * w) = gnom q₂.1 (centre q₂ + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * w') := by
    intro q₁ q₂ w w' h1 h2 h3
    rw [h1]; congr 1
    apply Complex.ext
    · rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; exact h2
    · rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; exact h3
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hcase with rfl | rfl | rfl | rfl
  · refine hz (w := ⟨1, t⟩) (w' := ⟨1, _⟩) rfl ?_ ?_
    · rw [centre_re', centre_re']; exact hhi _ hd
    · rw [centre_im', centre_im', hPc]; exact hrun _
  · refine hz (w := ⟨-1, t⟩) (w' := ⟨-1, _⟩) rfl ?_ ?_
    · rw [centre_re', centre_re']; exact hlo _ hd
    · rw [centre_im', centre_im', hPc]; exact hrun _
  · refine hz (w := ⟨t, 1⟩) (w' := ⟨_, 1⟩) rfl ?_ ?_
    · rw [centre_re', centre_re', hPc]; exact hrun _
    · rw [centre_im', centre_im']; exact hhi _ hd
  · refine hz (w := ⟨t, -1⟩) (w' := ⟨_, -1⟩) rfl ?_ ?_
    · rw [centre_re', centre_re', hPc]; exact hrun _
    · rw [centre_im', centre_im']; exact hlo _ hd

/-- `[−1,1]` cut into `P` equal pieces. -/
theorem sum_pieces {g : ℝ → ℝ} {P : ℕ} (hP : 0 < P) (hg : ∀ a b, IntervalIntegrable g volume a b) :
    ∑ r ∈ Finset.range P, (1 / (P : ℝ)) * ∫ t in (-1 : ℝ)..1, g ((2 * (r : ℝ) + 1 + t) / P - 1) = ∫ s in (-1 : ℝ)..1, g s := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : ∀ r : ℕ, (1 / (P : ℝ)) * ∫ t in (-1 : ℝ)..1, g ((2 * (r : ℝ) + 1 + t) / P - 1) =
      ∫ s in (2 * (r : ℝ) / P - 1)..(2 * ((r + 1 : ℕ) : ℝ) / P - 1), g s := by
    intro r
    have e : (fun t : ℝ => g ((2 * (r : ℝ) + 1 + t) / P - 1)) = fun t => g (t / P + ((2 * r + 1) / P - 1)) := by
      funext t; congr 1; ring
    rw [e, intervalIntegral.integral_comp_div_add (fun s => g s) hPr.ne', smul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hPr.ne', one_mul]
    congr 1 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun r _ => h1 r,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun r : ℕ => 2 * (r : ℝ) / P - 1) fun r _ => hg _ _]
  congr 1
  · simp
  · field_simp; ring

open Classical in
/-- **The small sides on one side of a large square.** -/
theorem sum_side (h : J ≤ J') (Q : Sq J) (k : Fin 4) {f : Space → ℝ} (hf : Nice f) :
    ∑ q : Sq J', (if up J h q = Q ∧ 2 ^ (J' - J) ∣ lineIx q k then
      (1 / 2) ^ J' * ∫ t in (-1 : ℝ)..1, f (sPt q k t) else 0) ≤ (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, f (sPt Q k t) := by
  set P : ℕ := 2 ^ (J' - J) with hP
  have hP0 : 0 < P := by positivity
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  let A : Finset (Sq J') := Finset.univ.filter fun q => up J h q = Q ∧ P ∣ lineIx q k
  let g : ℝ → ℝ := fun s => f (sPt Q k s)
  have hg : ∀ a b, IntervalIntegrable g volume a b := fun a b => by
    obtain ⟨h1, h2, B, h3⟩ := hf
    exact ii_of_bounded (h1.comp (continuous_sPt Q k).measurable) (fun _ => h2 _) (fun _ => h3 _) a b
  have he : (1 / 2 : ℝ) ^ J' = (1 / 2) ^ J * (1 / P) := by
    have := eps_up h
    rw [show eps J = (1 / 2 : ℝ) ^ J from rfl, show eps J' = (1 / 2 : ℝ) ^ J' from rfl] at this
    rw [this, hP]; push_cast; field_simp
  let T : ℕ → ℝ := fun r => (1 / (P : ℝ)) * ∫ t in (-1 : ℝ)..1, g ((2 * (r : ℝ) + 1 + t) / P - 1)
  have hT0 : ∀ r, 0 ≤ T r := fun r => mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => hf.2.1 _)
  have hterm : ∀ q ∈ A, (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, f (sPt q k t) = (1 / 2) ^ J * T (runIx q k % P) := by
    intro q hq
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    have e : ∀ t, f (sPt q k t) = g ((2 * ((runIx q k % P : ℕ) : ℝ) + 1 + t) / P - 1) := fun t => by
      rw [sPt_up h h2, h1]; simp only [g, hP]; push_cast; rfl
    simp_rw [e]
    rw [he, mul_assoc]
  -- the index determines the square
  have hinj : InjOn (fun q : Sq J' => runIx q k % P) A := by
    intro q hq q' hq' e
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
    rw [← h1', up_eq_iff] at h1
    obtain ⟨a1, a2, a3⟩ := h1
    rw [← hP] at a2 a3
    have hm : ∀ m m' : ℕ, m / P = m' / P → m % P = m' % P → m = m' := fun m m' x y => by
      rw [← Nat.div_add_mod m P, ← Nat.div_add_mod m' P, x, y]
    have hu : ∀ m : ℕ, P ∣ m + 1 → m % P + 1 = P := by
      intro m hm
      have h1 := Nat.mod_lt m hP0
      have h2 : (m % P + 1) % P = 0 := by rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hm
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    refine Prod.ext a1 (Prod.ext (Fin.ext (hm _ _ a2 ?_)) (Fin.ext (hm _ _ a3 ?_)))
    · rcases hcase with rfl | rfl | rfl | rfl
      · have x := hu _ h2; have y := hu _ h2'; omega
      · exact (Nat.mod_eq_zero_of_dvd h2).trans (Nat.mod_eq_zero_of_dvd h2').symm
      · exact e
      · exact e
    · rcases hcase with rfl | rfl | rfl | rfl
      · exact e
      · exact e
      · have x := hu _ h2; have y := hu _ h2'; omega
      · exact (Nat.mod_eq_zero_of_dvd h2).trans (Nat.mod_eq_zero_of_dvd h2').symm
  calc _ = ∑ q ∈ A, (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, f (sPt q k t) := (Finset.sum_filter _ _).symm
    _ = ∑ q ∈ A, (1 / 2 : ℝ) ^ J * T (runIx q k % P) := Finset.sum_congr rfl hterm
    _ = (1 / 2 : ℝ) ^ J * ∑ r ∈ A.image fun q => runIx q k % P, T r := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ J * ∑ r ∈ Finset.range P, T r := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => hT0 r) (by positivity)
        intro r hr
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
        exact Finset.mem_range.2 (Nat.mod_lt _ hP0)
    _ = _ := by rw [sum_pieces hP0 hg]

/-! ## Circles in a square -/

/-- The circle of `E`. -/
def cp (E : Frame) (φ : ℝ) : Space := cos φ • E.u + sin φ • E.w

theorem inner_cp (E : Frame) (φ : ℝ) (w : Space) : ⟪cp E φ, w⟫_ℝ = cos φ * ⟪E.u, w⟫_ℝ + sin φ * ⟪E.w, w⟫_ℝ := by
  rw [cp, inner_add_left, inner_smul_left, inner_smul_left]; simp

theorem inner_cp_cp (E : Frame) (φ ψ : ℝ) : ⟪cp E φ, cp E ψ⟫_ℝ = cos (φ - ψ) := by
  have h1 : ⟪E.u, cp E ψ⟫_ℝ = cos ψ := by
    rw [real_inner_comm, inner_cp, E.uu, real_inner_comm, E.uw]; ring
  have h2 : ⟪E.w, cp E ψ⟫_ℝ = sin ψ := by
    rw [real_inner_comm, inner_cp, E.uw, E.ww]; ring
  rw [inner_cp, h1, h2, cos_sub]

theorem norm_cp (E : Frame) (φ : ℝ) : ‖cp E φ‖ = 1 := by
  have h := inner_cp_cp E φ φ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem continuous_cp (E : Frame) : Continuous (cp E) := by unfold cp; fun_prop

/-- The part of the circle in a square has parameters in an interval of length `2`. -/
theorem exists_param (E : Frame) (q : Sq J) (h : ∃ x ∈ cellS q, ⟪x, E.v⟫_ℝ = 0) :
    ∃ φ₀ : ℝ, ∀ x ∈ cellS q, ⟪x, E.v⟫_ℝ = 0 → ∃ s ∈ Ioo (-1 : ℝ) 1, x = cp E (φ₀ + s) := by
  have hunit : ∀ x ∈ cellS q, ‖x‖ = 1 := by
    rintro x ⟨z, -, rfl⟩; exact index_close.norm_gnomU _ _
  have hv0 : E.v ≠ 0 := by rw [← norm_pos_iff, norm_v]; norm_num
  obtain ⟨x, hx, hxv⟩ := h
  obtain ⟨F, hFw, hF⟩ := U.Skel.exists_chordFrame q hv0 ⟨x, hunit x hx, hxv, (mem_cellS_iff q (hunit x hx)).1 hx⟩
  rw [norm_v, inv_one, one_smul] at hFw
  -- `F.u` is a point of the circle
  have hu0 : ⟪F.u, E.v⟫_ℝ = 0 := by
    have := F.uw; rw [hFw, inner_neg_right] at this; linarith
  set a := ⟪F.u, E.u⟫_ℝ with ha
  set c := ⟪F.u, E.w⟫_ℝ with hc
  have hFu : F.u = a • E.u + (0 : ℝ) • E.v + c • E.w := by
    have := E.expand F.u; rwa [hu0] at this
  have hac : a ^ 2 + c ^ 2 = 1 := by
    have := Defect.frame_sq E (norm_u F)
    rw [hu0] at this; linarith
  obtain ⟨φ₀, h1, h2⟩ : ∃ φ₀ : ℝ, a = cos φ₀ ∧ c = sin φ₀ := by
    have hz : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
      have := normSq_eq (⟨a, c⟩ : ℂ)
      simp only at this
      rw [hac] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have h0 : (⟨a, c⟩ : ℂ) ≠ 0 := by rw [← norm_pos_iff, hz]; norm_num
    refine ⟨Complex.arg ⟨a, c⟩, ?_, ?_⟩
    · rw [Complex.cos_arg h0, hz, div_one]
    · rw [Complex.sin_arg, hz, div_one]
  have hFv : F.v = (-c) • E.u + (0 : ℝ) • E.v + a • E.w := by
    have e : F.v = Paper3.SqrtUpper.P1.cross ((0 : ℝ) • E.u + (-1 : ℝ) • E.v + (0 : ℝ) • E.w)
        (a • E.u + (0 : ℝ) • E.v + c • E.w) := by
      rw [← hFu, Hol.frame_v_eq F, hFw]; congr 1; simp
    have k1 : ⟪F.v, E.u⟫_ℝ = -c := by rw [e, inner_cross_u]; ring
    have k2 : ⟪F.v, E.v⟫_ℝ = 0 := by rw [e, inner_cross_v]; ring
    have k3 : ⟪F.v, E.w⟫_ℝ = a := by rw [e, inner_cross_w]; ring
    have := E.expand F.v
    rwa [k1, k2, k3] at this
  refine ⟨φ₀, fun y hy hyv => ?_⟩
  obtain ⟨s, hs, e⟩ := hF y (hunit y hy) hyv ((mem_cellS_iff q (hunit y hy)).1 hy)
  refine ⟨s, hs, ?_⟩
  rw [e, U.Skel.arc_eq, hFu, hFv, h1, h2, cp, cos_add, sin_add]
  module

theorem cp_periodic (E : Frame) : Function.Periodic (cp E) (2 * π) := fun φ => by
  simp only [cp, cos_add_two_pi, sin_add_two_pi]

theorem arcLen_eq (E : Frame) (q : Sq J) (φ₀ : ℝ) :
    arcLen E q = volume.real {s : ℝ | s ∈ Ioc (-π) π ∧ cp E (φ₀ + s) ∈ cellS q} := by
  classical
  let f : ℝ → ℝ := (cp E ⁻¹' cellS q).indicator 1
  have hm : MeasurableSet (cp E ⁻¹' cellS q) := (isClosed_cellS q).measurableSet.preimage (continuous_cp E).measurable
  have hp : Function.Periodic f (2 * π) := fun φ => by
    simp only [f, indicator_apply, mem_preimage, cp_periodic E φ, Pi.one_apply]
  have h1 : arcLen E q = ∫ φ in (-π)..π, f φ := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hm,
      measureReal_restrict_apply hm, inter_comm]
    rfl
  have hm2 : MeasurableSet ((fun s => cp E (φ₀ + s)) ⁻¹' cellS q) :=
    (isClosed_cellS q).measurableSet.preimage ((continuous_cp E).comp (continuous_const.add continuous_id)).measurable
  have h2 : volume.real {s : ℝ | s ∈ Ioc (-π) π ∧ cp E (φ₀ + s) ∈ cellS q} = ∫ s in (-π)..π, f (φ₀ + s) := by
    have e : (fun s => f (φ₀ + s)) = ((fun s => cp E (φ₀ + s)) ⁻¹' cellS q).indicator 1 := by
      funext s; simp only [f, indicator_apply, mem_preimage, Pi.one_apply]
    rw [e, intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hm2,
      measureReal_restrict_apply hm2, inter_comm]
    rfl
  rw [h1, h2, intervalIntegral.integral_comp_add_left f φ₀]
  have := hp.intervalIntegral_add_eq (-π) (φ₀ + -π)
  rw [show -π + 2 * π = π by ring, show φ₀ + -π + 2 * π = φ₀ + π by ring] at this
  exact this

/-- **`Chord.arc`.** -/
theorem arc_chord (E : Frame) (q : Sq J) (h : ∃ x ∈ cellS q, ⟪x, E.v⟫_ℝ = 0) :
    ∃ x₀ x₁ : Space, ‖x₀‖ = 1 ∧ ‖x₁‖ = 1 ∧ ∀ x ∈ cellS q, ⟪x, E.v⟫_ℝ = 0 →
      InnerProductGeometry.angle x₀ x + InnerProductGeometry.angle x x₁ ≤ arcLen E q := by
  obtain ⟨φ₀, hφ⟩ := exists_param E q h
  have hπ := pi_gt_three
  set T : Set ℝ := Icc (-1 : ℝ) 1 ∩ (fun s => cp E (φ₀ + s)) ⁻¹' cellS q with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right
    ((isClosed_cellS q).preimage ((continuous_cp E).comp (continuous_const.add continuous_id)))
  have hTn : T.Nonempty := by
    obtain ⟨x, hx, hxv⟩ := h
    obtain ⟨s, hs, e⟩ := hφ x hx hxv
    exact ⟨s, Ioo_subset_Icc_self hs, by rw [mem_preimage, ← e]; exact hx⟩
  set α := sInf T
  set β := sSup T
  have hα : α ∈ T := hTc.sInf_mem hTn
  have hβ : β ∈ T := hTc.sSup_mem hTn
  have hαs : ∀ s ∈ T, α ≤ s := fun s hs => csInf_le hTc.bddBelow hs
  have hβs : ∀ s ∈ T, s ≤ β := fun s hs => le_csSup hTc.bddAbove hs
  have hang : ∀ s t : ℝ, s ≤ t → t - s ≤ π → InnerProductGeometry.angle (cp E (φ₀ + s)) (cp E (φ₀ + t)) = t - s := by
    intro s t h1 h2
    rw [InnerProductGeometry.angle, inner_cp_cp, norm_cp, norm_cp, show φ₀ + s - (φ₀ + t) = -(t - s) by ring, cos_neg]
    simp only [mul_one, div_one]
    exact Real.arccos_cos (by linarith) h2
  -- the arc between the two ends lies in the square
  have hconv : Icc α β ⊆ {s : ℝ | s ∈ Ioc (-π) π ∧ cp E (φ₀ + s) ∈ cellS q} := by
    intro s hs
    refine ⟨⟨by linarith [hα.1.1, hs.1], by linarith [hβ.1.2, hs.2]⟩, ?_⟩
    rcases hs.1.eq_or_lt with e | h1
    · rw [← e]; exact hα.2
    rcases hs.2.eq_or_lt with e | h2
    · rw [e]; exact hβ.2
    rw [mem_cellS_iff q (norm_cp _ _)]
    intro k
    have a1 := (mem_cellS_iff q (norm_cp _ _)).1 hα.2 k
    have a2 := (mem_cellS_iff q (norm_cp _ _)).1 hβ.2 k
    have hβα : β - α < π := by linarith [hα.1.1, hβ.1.2]
    have p1 : 0 < sin (β - s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have p2 : 0 < sin (s - α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have p3 : 0 < sin (β - α) := sin_pos_of_pos_of_lt_pi (by linarith) hβα
    have e : sin (β - α) * ⟪cp E (φ₀ + s), (U.Skel.S q k).w⟫_ℝ =
        sin (β - s) * ⟪cp E (φ₀ + α), (U.Skel.S q k).w⟫_ℝ + sin (s - α) * ⟪cp E (φ₀ + β), (U.Skel.S q k).w⟫_ℝ := by
      simp only [inner_cp]
      have c1 : sin (β - α) * cos (φ₀ + s) = sin (β - s) * cos (φ₀ + α) + sin (s - α) * cos (φ₀ + β) := by
        simp only [sin_sub, cos_add]
        ring
      have c2 : sin (β - α) * sin (φ₀ + s) = sin (β - s) * sin (φ₀ + α) + sin (s - α) * sin (φ₀ + β) := by
        simp only [sin_sub, sin_add]
        ring
      linear_combination ⟪E.u, (U.Skel.S q k).w⟫_ℝ * c1 + ⟪E.w, (U.Skel.S q k).w⟫_ℝ * c2
    by_contra hc
    push Not at hc
    have := mul_pos p3 hc
    rw [e] at this
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p1.le a1, mul_nonpos_of_nonneg_of_nonpos p2.le a2]
  have hlen : β - α ≤ arcLen E q := by
    rw [arcLen_eq E q φ₀]
    have hαβ : α ≤ β := hαs β hβ
    have e : volume.real (Icc α β) = β - α := by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    rw [← e]
    exact measureReal_mono hconv ((measure_mono fun s hs => hs.1).trans_lt measure_Ioc_lt_top).ne
  refine ⟨cp E (φ₀ + α), cp E (φ₀ + β), norm_cp _ _, norm_cp _ _, fun x hx hxv => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hφ x hx hxv
  have hsT : s ∈ T := ⟨Ioo_subset_Icc_self hs, hx⟩
  have b1 := hαs s hsT
  have b2 := hβs s hsT
  have b3 := hα.1.1
  have b4 := hβ.1.2
  rw [hang α s b1 (by linarith), hang s β b2 (by linarith)]
  linarith

theorem zero_null {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) : volume {φ : ℝ | cos φ * A + sin φ * B = 0} = 0 := by
  have h0 : (⟨A, B⟩ : ℂ) ≠ 0 := by
    intro e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    rcases h with h | h
    exacts [h e1, h e2]
  set C := ‖(⟨A, B⟩ : ℂ)‖ with hC
  have hC0 : 0 < C := norm_pos_iff.2 h0
  set ψ := Complex.arg ⟨A, B⟩ with hψ
  have hA : A = C * cos ψ := by rw [hψ, Complex.cos_arg h0, ← hC]; field_simp
  have hB : B = C * sin ψ := by rw [hψ, Complex.sin_arg, ← hC]; field_simp
  refine Set.Countable.measure_zero ?_ _
  refine (Set.countable_range fun k : ℤ => ψ + (2 * k + 1) * π / 2).mono ?_
  intro φ hφ
  rw [mem_setOf_eq, hA, hB] at hφ
  have : cos (φ - ψ) = 0 := by
    have e : C * cos (φ - ψ) = 0 := by rw [cos_sub]; linear_combination hφ
    exact (mul_eq_zero.1 e).resolve_left hC0.ne'
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 this
  exact ⟨k, by dsimp only; linarith⟩

theorem S_inj (q : Sq J) {j k : Fin 4} (h : (U.Skel.S q j).w = (U.Skel.S q k).w) : j = k := by
  by_contra hne
  have h1 := sPt_open q k (t := 0) (by norm_num)
  have h2 := h1.2 j hne
  rw [h, h1.1] at h2
  exact lt_irrefl _ h2

/-- Two different squares that both reach the left side of the circle have only a null set of it in common. -/
theorem arc_null (E : Frame) {q q' : Sq J} (hne : q ≠ q') (h : ∃ x ∈ cellS q, ⟪x, E.v⟫_ℝ < 0)
    (h' : ∃ x ∈ cellS q', ⟪x, E.v⟫_ℝ < 0) : volume {φ : ℝ | cp E φ ∈ cellS q ∧ cp E φ ∈ cellS q'} = 0 := by
  classical
  have hunit : ∀ (q : Sq J), ∀ x ∈ cellS q, ‖x‖ = 1 := by
    rintro q x ⟨z, -, rfl⟩; exact index_close.norm_gnomU _ _
  let Z : Fin 4 → Set ℝ := fun j => if ⟪E.u, (U.Skel.S q j).w⟫_ℝ ≠ 0 ∨ ⟪E.w, (U.Skel.S q j).w⟫_ℝ ≠ 0 then
    {φ : ℝ | cos φ * ⟪E.u, (U.Skel.S q j).w⟫_ℝ + sin φ * ⟪E.w, (U.Skel.S q j).w⟫_ℝ = 0} else ∅
  have hZ : volume (⋃ j, Z j) = 0 := by
    refine measure_iUnion_null fun j => ?_
    simp only [Z]; split_ifs with hc
    · exact zero_null hc
    · exact measure_empty
  refine measure_mono_null ?_ hZ
  rintro φ ⟨hx, hx'⟩
  by_contra hφ
  simp only [mem_iUnion, not_exists] at hφ
  set x := cp E φ with hxd
  have nx : ‖x‖ = 1 := norm_cp _ _
  have cx := (mem_cellS_iff q nx).1 hx
  have cx' := (mem_cellS_iff q' nx).1 hx'
  -- a side through `x` lies on the circle
  have hpar : ∀ j, ⟪x, (U.Skel.S q j).w⟫_ℝ = 0 → (U.Skel.S q j).w = E.v := by
    intro j hj
    have h0 : ¬(⟪E.u, (U.Skel.S q j).w⟫_ℝ ≠ 0 ∨ ⟪E.w, (U.Skel.S q j).w⟫_ℝ ≠ 0) := by
      intro hc
      apply hφ j
      simp only [Z]; rw [if_pos hc, mem_setOf_eq, ← inner_cp]; exact hj
    push Not at h0
    set c := ⟪(U.Skel.S q j).w, E.v⟫_ℝ with hc
    have e := E.expand (U.Skel.S q j).w
    rw [real_inner_comm, h0.1, real_inner_comm E.w, h0.2, ← hc, zero_smul, zero_smul, zero_add, add_zero] at e
    have hc1 : c ^ 2 = 1 := by
      have := U.Skel.inner_self_w q j
      rw [e, inner_smul_left, inner_smul_right, E.vv] at this
      simp only [RCLike.conj_to_real] at this; nlinarith
    obtain ⟨y, hy, hyv⟩ := h
    have h1 := (mem_cellS_iff q (hunit q y hy)).1 hy j
    rw [e, inner_smul_right] at h1
    have hc0 : 0 ≤ c := by
      by_contra hneg; push Not at hneg
      have := mul_pos_of_neg_of_neg hneg hyv; linarith
    have : c = 1 := by nlinarith
    rw [e, this, one_smul]
  by_cases hin : ∀ j, ⟪x, (U.Skel.S q j).w⟫_ℝ < 0
  · -- `x` in the open square `q`
    have hcen : gnom q'.1 (centre q') ∈ sqo q' := gnom_mem_sqo (by simp) (by simp)
    have h1 : ∀ e : ℝ, 0 < e → x + e • gnom q'.1 (centre q') ∈ sqo q' := by
      intro e he
      rw [U.Skel.mem_sqo_iff] at hcen ⊢
      intro j
      rw [inner_add_left, inner_smul_left]
      have := cx' j
      have h2 := mul_neg_of_pos_of_neg he (hcen j)
      simp only [RCLike.conj_to_real]; linarith
    have hc : Tendsto (fun e : ℝ => x + e • gnom q'.1 (centre q')) (𝓝[>] 0) (𝓝 (x + (0 : ℝ) • gnom q'.1 (centre q'))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 := hc.eventually_mem ((U.Skel.isOpen_sqo q).mem_nhds (by simpa using (U.Skel.mem_sqo_iff q x).2 hin))
    obtain ⟨e, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hne (sqo_unique h3 (h1 e h4))
  · push Not at hin
    obtain ⟨j, hj⟩ := hin
    have hj0 : ⟪x, (U.Skel.S q j).w⟫_ℝ = 0 := le_antisymm (cx j) hj
    have hjE := hpar j hj0
    have hopen : OpenSide q j x := by
      refine ⟨hj0, fun i hi => lt_of_le_of_ne (cx i) fun h0 => hi (S_inj q ?_)⟩
      rw [hpar i h0, hjE]
    have hq' := mem_side nx hopen hx' hne
    obtain ⟨y, hy, hyv⟩ := h'
    have h1 := (mem_cellS_iff q' (hunit q' y hy)).1 hy
    rw [hq'] at h1
    have h2 := h1 (nb (q, j)).2
    rw [(nb_spec (q, j)).2.1, inner_neg_right, hjE] at h2
    linarith

end Paper3.SqrtLimit.S
