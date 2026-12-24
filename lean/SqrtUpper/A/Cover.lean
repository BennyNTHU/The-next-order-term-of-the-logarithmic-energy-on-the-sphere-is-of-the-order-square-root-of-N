import SqrtUpper.A.AtlasDef

/-!
# Node A, sub-prop (d): covering numbers of the defect set (`CoverProp`)

`Net P R n`: at most `n` points whose closed `R`-balls cover `P`. With `R = 2^i ρ ≤ 2`:
* a unit-speed arc of length `ℓ` has a net of `ℓ/R + 1` points (`net_arc`);
* the crude circles: `12 (2^{j₀}+1)` great circles, `10/R` points each (`net_crude`);
* the cores of a low edge of level `j`: `min(6C'ε4^{−j}/ρ, 4ε/R) + 1` points (`net_cores`), and
  `∑_j min(2^{−j}, 2^{j−i}) ≤ 4·2^{−i/2}` (`sum_min_le`);
* its end segment: `2ρ4^j/R + 1` points (`net_endSeg`), and `ρ 16^J < 16`;
* the terms `+1`: `4^J ≤ 6·2^{−i/2}/ρ` (`four_pow_le`).
The `C₆ρ`-neighbourhood has the same net with radius `(C₆+1)R`, so `c₀ = 2(C₆+1)`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A3.Cover

open SphericalLogEnergy A

/-! ## Finite nets -/

/-- `P` has an `R`-net with at most `n` points. -/
def Net (P : Set Point) (R n : ℝ) : Prop :=
  ∃ T : Finset Point, (∀ x ∈ P, ∃ y ∈ T, dist x y ≤ R) ∧ (T.card : ℝ) ≤ n

theorem Net.mono {P P' : Set Point} {R n n' : ℝ} (h : Net P R n) (hP : P' ⊆ P) (hn : n ≤ n') :
    Net P' R n' := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, fun x hx => h1 x (hP hx), h2.trans hn⟩

theorem Net.union {P Q : Set Point} {R n m : ℝ} (h : Net P R n) (h' : Net Q R m) :
    Net (P ∪ Q) R (n + m) := by
  classical
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨T', h1', h2'⟩ := h'
  refine ⟨T ∪ T', ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨y, hy, hd⟩ := h1 x hx; exact ⟨y, Finset.mem_union_left _ hy, hd⟩
    · obtain ⟨y, hy, hd⟩ := h1' x hx; exact ⟨y, Finset.mem_union_right _ hy, hd⟩
  · have : ((T ∪ T').card : ℝ) ≤ T.card + T'.card := by exact_mod_cast Finset.card_union_le T T'
    linarith

theorem net_iUnion {α : Type*} [Fintype α] {P : α → Set Point} {R : ℝ} {n : α → ℝ}
    (h : ∀ a, Net (P a) R (n a)) : Net (⋃ a, P a) R (∑ a, n a) := by
  classical
  choose T h1 h2 using h
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hd⟩ := h1 a x ha
    exact ⟨y, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hy⟩, hd⟩
  · have : ((Finset.univ.biUnion T).card : ℝ) ≤ ∑ a, ((T a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact this.trans (Finset.sum_le_sum fun a _ => h2 a)

/-- A net of `Z` covers the `δ`-neighbourhood of `Z`. -/
theorem Net.coveredBy {Z : Set Point} {R n δ : ℝ} (h : Net Z R n) (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    CoveredBy {P : Point | ∃ Q ∈ Z, dist P Q ≤ δ} (2 * (R + δ)) n := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T.card, fun j => closedBall (T.equivFin.symm j : Point) (R + δ), ?_,
    fun j => diam_closedBall (by linarith), h2⟩
  rintro P ⟨Q, hQ, hd⟩
  obtain ⟨y, hy, hQy⟩ := h1 Q hQ
  refine mem_iUnion.mpr ⟨T.equivFin ⟨y, hy⟩, ?_⟩
  simp only [Equiv.symm_apply_apply, mem_closedBall]
  linarith [dist_triangle P Q y]

/-- A unit-speed arc of length `b − a` has an `R`-net of at most `(b − a)/R + 1` points. -/
theorem net_arc {g : ℝ → Point} (hg : ∀ s t, dist (g s) (g t) ≤ |s - t|) {a b R : ℝ}
    (hab : a ≤ b) (hR : 0 < R) : Net {P | ∃ t, a ≤ t ∧ t ≤ b ∧ P = g t} R ((b - a) / R + 1) := by
  classical
  refine ⟨(Finset.range (⌊(b - a) / R⌋₊ + 1)).image (fun k : ℕ => g (a + k * R)), ?_, ?_⟩
  · rintro x ⟨t, h1, h2, rfl⟩
    have h0 : 0 ≤ (t - a) / R := div_nonneg (by linarith) hR.le
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono (?_ : (t - a) / R ≤ (b - a) / R)))), ?_⟩
    · gcongr
    · refine (hg _ _).trans ?_
      have h3 := Nat.floor_le h0
      have h4 := (Nat.lt_floor_add_one ((t - a) / R)).le
      rw [le_div_iff₀ hR] at h3
      rw [div_le_iff₀ hR] at h4
      rw [abs_le]; constructor <;> linarith
  · have h1 : ((Finset.range (⌊(b - a) / R⌋₊ + 1)).image
        (fun k : ℕ => g (a + k * R))).card ≤ ⌊(b - a) / R⌋₊ + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hR.le)
    have h3 : (((Finset.range (⌊(b - a) / R⌋₊ + 1)).image
        (fun k : ℕ => g (a + k * R))).card : ℝ) ≤ ⌊(b - a) / R⌋₊ + 1 := by exact_mod_cast h1
    linarith

/-! ## Great circles -/

theorem norm_comb2 {x y : Space} (hx : ⟪x, x⟫_ℝ = 1) (hy : ⟪y, y⟫_ℝ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (a b : ℝ) : ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hx, hy, hxy,
    real_inner_comm x y, RCLike.conj_to_real]
  ring

/-- The great circle through `x` with direction `y`, by arc length. -/
def gc (x y : Space) (hx : ⟪x, x⟫_ℝ = 1) (hy : ⟪y, y⟫_ℝ = 1) (hxy : ⟪x, y⟫_ℝ = 0) (t : ℝ) : Point :=
  ⟨cos t • x + sin t • y, by
    have h := norm_comb2 hx hy hxy (cos t) (sin t)
    rw [cos_sq_add_sin_sq] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (cos t • x + sin t • y)]⟩

theorem gc_dist {x y : Space} (hx : ⟪x, x⟫_ℝ = 1) (hy : ⟪y, y⟫_ℝ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (s t : ℝ) : dist (gc x y hx hy hxy s) (gc x y hx hy hxy t) ≤ |s - t| := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  have e : (gc x y hx hy hxy s : Space) - gc x y hx hy hxy t =
      (cos s - cos t) • x + (sin s - sin t) • y := by
    simp only [gc, sub_smul]; abel
  rw [e, norm_comb2 hx hy hxy, sq_abs]
  have h1 := one_sub_sq_div_two_le_cos (x := s - t)
  rw [cos_sub] at h1
  nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t]

/-- A great circle has an `R`-net of at most `10/R` points. -/
theorem net_circle {m : Space} (hm : m ≠ 0) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Net {P : Point | ⟪(P : Space), m⟫_ℝ = 0} R (10 / R) := by
  have hm0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  obtain ⟨F, hF⟩ := P1.exists_frame (‖m‖⁻¹ • m)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0])
  refine (net_arc (gc_dist F.vv F.ww F.vw) (a := -π) (b := π) (by linarith [pi_pos]) hR).mono ?_ ?_
  · intro P hP
    have hu : ⟪(P : Space), F.u⟫_ℝ = 0 := by
      rw [hF, inner_smul_right, show ⟪(P : Space), m⟫_ℝ = 0 from hP, mul_zero]
    set b := ⟪(P : Space), F.v⟫_ℝ with hb
    set c := ⟪(P : Space), F.w⟫_ℝ with hc
    have hx : (P : Space) = b • F.v + c • F.w := by
      have := F.expand P; rwa [hu, zero_smul, zero_add] at this
    have hs : b ^ 2 + c ^ 2 = 1 := by
      rw [← norm_comb2 F.vv F.ww F.vw, ← hx, P1.norm_point]; norm_num
    set z : ℂ := ⟨b, c⟩
    have hz : ‖z‖ = 1 := by
      have := normSq_eq z
      have h2 : ‖z‖ ^ 2 = 1 := by rw [this]; exact hs
      nlinarith [norm_nonneg z]
    refine ⟨z.arg, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z, Subtype.ext ?_⟩
    have h1 := Complex.norm_mul_cos_arg z
    have h2 := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at h1 h2
    show (P : Space) = cos z.arg • F.v + sin z.arg • F.w
    rw [h1, h2]; exact hx
  · rw [div_add_one hR.ne']
    gcongr
    linarith [pi_lt_four]

/-! ## The low edges -/

theorem Ψe_axis {J : ℕ} (e : Edge J) (t : ℝ) :
    Ψe e (Complex.I * (t : ℂ)) = gc e.frame.u e.frame.v e.frame.uu e.frame.vv e.frame.uv t := by
  have hz : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
    rw [← mul_assoc, show -Complex.I * Complex.I = 1 by simp]; ring
  rw [Ψe, hz]
  simp [P1.Frame.Ψ, P1.rad, gc]

theorem net_edge {J : ℕ} (e : Edge J) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) :
    Net {P : Point | ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ (P : Space) = Ψe e (Complex.I * (t : ℂ))} R
      ((b - a) / R + 1) := by
  refine (net_arc (gc_dist e.frame.uu e.frame.vv e.frame.uv) hab hR).mono ?_ le_rfl
  rintro P ⟨t, h1, h2, h3⟩
  exact ⟨t, h1, h2, Subtype.ext (h3.trans (Ψe_axis e t))⟩

variable {c : Consts} (S : Setup c)

theorem net_cores (e : S.LowE) {R : ℝ} (hR : 0 < R) :
    Net (S.cores e) R
      (min (6 * c.C' * eps S.J * (1 / 4) ^ e.1.level / S.ρ) (4 * eps S.J / R) + 1) := by
  classical
  have hρ := S.ρ_pos
  have hlen := len_le S.hJ e.1
  have hC := c.hC'
  have hε := eps_pos S.J
  rcases le_total (6 * c.C' * eps S.J * (1 / 4) ^ e.1.level / S.ρ) (4 * eps S.J / R) with h | h
  · rw [min_eq_left h]
    refine ⟨(Finset.range ((S.W e).n + 1)).image fun k =>
      gc e.1.frame.u e.1.frame.v e.1.frame.uu e.1.frame.vv e.1.frame.uv ((S.W e).y k), ?_, ?_⟩
    · rintro P ⟨k, hk, hP⟩
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
      rw [show P = _ from Subtype.ext (hP.trans (Ψe_axis e.1 _)), dist_self]
      exact hR.le
    · refine (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range _))).trans ?_
      push_cast
      have h1 := S.n_le e
      have hD : S.D e * th c e.1 = S.ρ := div_mul_cancel₀ _ (th_pos c e.1).ne'
      have h2 : 0.35 * S.ρ * (S.W e).n ≤ 4 * eps S.J * th c e.1 := by
        have := mul_le_mul_of_nonneg_right (h1.trans hlen) (th_pos c e.1).le
        calc 0.35 * S.ρ * (S.W e).n = 0.35 * S.D e * (S.W e).n * th c e.1 := by
              rw [← hD]; ring
          _ ≤ _ := this
      have hq : (0 : ℝ) < c.C' * eps S.J * (1 / 4) ^ e.1.level := by positivity
      gcongr
      rw [le_div_iff₀ hρ]
      unfold th at h2
      nlinarith
  · rw [min_eq_right h]
    refine (net_edge e.1 (len_nonneg e.1) hR).mono ?_ ?_
    · rintro P ⟨k, hk, hP⟩
      refine ⟨_, ?_, (S.y_mono e hk le_rfl).trans (S.W e).y_n, hP⟩
      rw [← (S.W e).y_zero]; exact S.y_mono e (Nat.zero_le _) hk
    · rw [sub_zero]; gcongr

theorem net_endSeg (e : S.LowE) {R : ℝ} (hR : 0 < R) :
    Net (S.endSeg e) R (2 * S.ρ * 4 ^ e.1.level / R + 1) := by
  refine (net_edge e.1 (S.W e).y_n hR).mono (fun P hP => hP) ?_
  have h1 := (S.W e).y_end
  have hC := c.hC'
  have hρ := S.ρ_pos
  have h2 : S.ρ / th c e.1 ≤ S.ρ * 4 ^ e.1.level / 8 := by
    rw [div_le_iff₀ (th_pos c e.1)]
    have h4 : (4 : ℝ) ^ e.1.level * (1 / 4) ^ e.1.level = 1 := by rw [← mul_pow]; norm_num
    have : S.ρ * 4 ^ e.1.level / 8 * th c e.1 =
        S.ρ * (4 ^ e.1.level * (1 / 4) ^ e.1.level) * (c.C' / 16) := by unfold th; ring
    rw [this, h4]; nlinarith
  have h3 : e.1.len - (S.W e).y (S.W e).n ≤ 2 * S.ρ * 4 ^ e.1.level := by
    have : e.1.len - 16 * (S.ρ / th c e.1) ≤ (S.W e).y (S.W e).n := h1
    linarith
  gcongr

/-! ## The crude circles -/

theorem crude_dvd {j₀ : ℕ} (hj : c.C' / 2 ≤ c.θs * 4 ^ j₀) {m : ℕ} (h : S.Crude m) :
    2 ^ (S.J - j₀) ∣ m := by
  rcases h with rfl | h
  · exact dvd_zero _
  · have hlt : S.J - padicValNat 2 m < j₀ := by
      by_contra hge
      have h1 : ((1 : ℝ) / 4) ^ (S.J - padicValNat 2 m) ≤ (1 / 4) ^ j₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hge)
      have h2 : c.C' / 2 * (1 / 4) ^ (S.J - padicValNat 2 m) ≤ c.θs * 4 ^ j₀ * (1 / 4) ^ j₀ :=
        mul_le_mul hj h1 (by positivity) (by have := c.θs_pos; positivity)
      rw [mul_assoc, ← mul_pow] at h2
      norm_num at h2
      norm_num at h
      linarith
    exact (pow_dvd_pow 2 (by omega)).trans pow_padicValNat_dvd

theorem net_circ (f : Fin 6) (vert : Bool) (m : ℕ) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Net (S.circ f vert m) R (10 / R) := by
  set a : ℝ := -1 + 2 * (m : ℝ) / 2 ^ S.J with ha
  set x : Space := if vert then (face f).v else (face f).w with hx
  have hxu : ⟪x, (face f).u⟫_ℝ = 0 := by
    rw [hx]; split_ifs
    · rw [real_inner_comm]; exact (face f).uv
    · rw [real_inner_comm]; exact (face f).uw
  have hxx : ⟪x, x⟫_ℝ = 1 := by
    rw [hx]; split_ifs
    · exact (face f).vv
    · exact (face f).ww
  refine (net_circle (m := x - a • (face f).u) ?_ hR hR2).mono ?_ le_rfl
  · intro h0
    have := congrArg (fun p => ⟪x, p⟫_ℝ) h0
    simp only [inner_sub_right, inner_smul_right, hxu, hxx, inner_zero_right] at this
    norm_num at this
  · intro P hP
    have hP' : ⟪(P : Space), x⟫_ℝ = a * ⟪(P : Space), (face f).u⟫_ℝ := hP
    show ⟪(P : Space), x - a • (face f).u⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, hP', sub_self]

theorem net_crude {j₀ : ℕ} (hj : c.C' / 2 ≤ c.θs * 4 ^ j₀) (hJ : j₀ ≤ S.J) {R : ℝ} (hR : 0 < R)
    (hR2 : R ≤ 2) :
    Net {P | ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ P ∈ S.circ f vert m} R
      (120 * (2 ^ j₀ + 1) / R) := by
  refine (net_iUnion (α := Fin 6 × Bool × Fin (2 ^ j₀ + 1))
    (P := fun x => S.circ x.1 x.2.1 (2 ^ (S.J - j₀) * x.2.2))
    (fun x => net_circ S _ _ _ hR hR2)).mono ?_ ?_
  · rintro P ⟨f, vert, m, hm, hc, hP⟩
    obtain ⟨k, rfl⟩ := crude_dvd S hj hc
    have hk : k ≤ 2 ^ j₀ := by
      refine Nat.le_of_mul_le_mul_left (hm.trans_eq ?_) (by positivity : 0 < 2 ^ (S.J - j₀))
      rw [← pow_add]; congr 1; omega
    exact mem_iUnion.mpr ⟨(f, vert, ⟨k, Nat.lt_succ_of_le hk⟩), hP⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)

/-! ## Sums over the levels -/

theorem sum_half_le (n : ℕ) : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j = 2 - 2 * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]; linarith [show (0 : ℝ) < (1 / 2) ^ n by positivity]

theorem sum_two_le (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j ≤ 2 * 2 ^ n := by
  have h : ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j = 2 * 2 ^ n - 1 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith

theorem sum_eight_le (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (8 : ℝ) ^ j ≤ 2 * 8 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 8 n]
    linarith [show (0 : ℝ) < 8 ^ n by positivity]

/-- `∑_j min(2^{−j}, 2^{j−i}) ≤ 4·2^{−i/2} − 2^{−i}` (induction `i → i + 2`). -/
theorem sum_min_aux : ∀ i n : ℕ, ∑ j ∈ Finset.range n, min (((1 : ℝ) / 2) ^ j) (2 ^ j / 2 ^ i) ≤
    4 / √2 ^ i - 1 / 2 ^ i
  | 0, n => by
    refine (Finset.sum_le_sum fun j _ => min_le_left _ _).trans ((sum_half_le n).trans ?_)
    norm_num
  | 1, n => by
    refine (Finset.sum_le_sum fun j _ => min_le_left _ _).trans ((sum_half_le n).trans ?_)
    have h1 : √2 ≤ 3 / 2 := by rw [sqrt_le_iff]; norm_num
    have h2 : 4 / (3 / 2 : ℝ) ≤ 4 / √2 := by gcongr
    rw [pow_one, pow_one]; linarith
  | i + 2, 0 => by
    have h := sum_min_aux i 0
    have h2 : √2 ^ (i + 2) = √2 ^ i * 2 := by rw [pow_add, sq_sqrt (by norm_num)]
    rw [Finset.sum_range_zero] at h ⊢
    have e1 : 4 / √2 ^ (i + 2) = 4 / √2 ^ i / 2 := by rw [h2, div_mul_eq_div_div]
    have e2 : (1 : ℝ) / 2 ^ (i + 2) = 1 / 2 ^ i / 4 := by
      rw [pow_add, div_mul_eq_div_div]; norm_num
    have h3 : (0 : ℝ) < 1 / 2 ^ i := by positivity
    rw [e1, e2]; linarith
  | i + 2, n + 1 => by
    have h := sum_min_aux i n
    have h2 : √2 ^ (i + 2) = √2 ^ i * 2 := by rw [pow_add, sq_sqrt (by norm_num)]
    have e1 : 4 / √2 ^ (i + 2) = 4 / √2 ^ i / 2 := by rw [h2, div_mul_eq_div_div]
    have e2 : (1 : ℝ) / 2 ^ (i + 2) = 1 / 2 ^ i / 4 := by
      rw [pow_add, div_mul_eq_div_div]; norm_num
    have e3 : ∀ j : ℕ, min (((1 : ℝ) / 2) ^ (j + 1)) (2 ^ (j + 1) / 2 ^ (i + 2)) =
        1 / 2 * min (((1 : ℝ) / 2) ^ j) (2 ^ j / 2 ^ i) := by
      intro j
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      · rw [pow_succ]; ring
      · rw [pow_succ, pow_add]; field_simp
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun j _ => e3 j, ← Finset.mul_sum, e1, e2]
    have h4 := min_le_right (((1 : ℝ) / 2) ^ 0) (2 ^ 0 / 2 ^ (i + 2))
    rw [pow_zero (2 : ℝ), e2] at h4
    rw [pow_zero (2 : ℝ), e2]
    linarith

theorem sum_min_le (i n : ℕ) :
    ∑ j ∈ Finset.range n, min (((1 : ℝ) / 2) ^ j) (2 ^ j / 2 ^ i) ≤ 4 / √2 ^ i := by
  have := sum_min_aux i n
  linarith [show (0 : ℝ) < 1 / 2 ^ i by positivity]

/-- `ρ 16^J ≤ 16`. -/
theorem rho_pow_le : S.ρ * 16 ^ S.J ≤ 16 := by
  have h1 : S.ρ < 16 * eps S.J ^ 4 := S.hi
  have h2 : eps S.J ^ 4 * 16 ^ S.J = 1 := by
    rw [show (16 : ℝ) ^ S.J = (2 ^ S.J) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← mul_pow, eps_mul, one_pow]
  have h3 : (0 : ℝ) < 16 ^ S.J := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1.le h3.le]

/-- `4^J ≤ 6·2^{−i/2}/ρ` when `2^i ρ ≤ 2`. -/
theorem four_pow_le {i : ℕ} (hi : 2 ^ i * S.ρ ≤ 2) : (4 : ℝ) ^ S.J ≤ 6 / (√2 ^ i * S.ρ) := by
  have hρ := S.ρ_pos
  rw [le_div_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  have h1 : (√2 ^ i) ^ 2 = 2 ^ i := by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by norm_num)]
  have h2 : ((4 : ℝ) ^ S.J) ^ 2 = 16 ^ S.J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (4 ^ S.J * (√2 ^ i * S.ρ)) ^ 2 = (S.ρ * 16 ^ S.J) * (2 ^ i * S.ρ) := by
        rw [mul_pow, mul_pow, h1, h2]; ring
    _ ≤ 16 * 2 := mul_le_mul (rho_pow_le S) hi (by positivity) (by norm_num)
    _ ≤ 6 ^ 2 := by norm_num

theorem two_eps (j : ℕ) (x : ℝ) : 12 * 2 ^ j * 2 ^ S.J * (eps S.J * x) = 12 * 2 ^ j * x := by
  linear_combination 12 * 2 ^ j * x * eps_mul S.J

theorem sum_one_le : ∑ j ∈ Finset.range (S.J + 1), (12 : ℝ) * 2 ^ j * 2 ^ S.J * 1 ≤
    24 * 4 ^ S.J := by
  have h := sum_two_le S.J
  have h4 : (4 : ℝ) ^ S.J = 2 ^ S.J * 2 ^ S.J := by rw [← mul_pow]; norm_num
  have : ∑ j ∈ Finset.range (S.J + 1), (12 : ℝ) * 2 ^ j * 2 ^ S.J * 1 =
      (∑ j ∈ Finset.range (S.J + 1), (2 : ℝ) ^ j) * (12 * 2 ^ S.J) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h4]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 12 * 2 ^ S.J)
  linarith

theorem sum_cores_le (i : ℕ) : ∑ e : S.LowE,
    (min (6 * c.C' * eps S.J * (1 / 4) ^ e.1.level / S.ρ) (4 * eps S.J / (2 ^ i * S.ρ)) + 1) ≤
      288 * c.C' / (√2 ^ i * S.ρ) + 24 * 4 ^ S.J := by
  have hρ := S.ρ_pos
  have hε := eps_pos S.J
  have hC : (16 : ℝ) ≤ c.C' := c.hC'
  refine (S.sum_level_le (g := fun j => min (6 * c.C' * eps S.J * (1 / 4) ^ j / S.ρ)
    (4 * eps S.J / (2 ^ i * S.ρ)) + 1) fun j => by positivity).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ (sum_one_le S)
  have key : ∀ j ∈ Finset.range (S.J + 1), 12 * 2 ^ j * 2 ^ S.J *
      min (6 * c.C' * eps S.J * (1 / 4) ^ j / S.ρ) (4 * eps S.J / (2 ^ i * S.ρ)) ≤
      72 * c.C' / S.ρ * min ((1 / 2) ^ j) (2 ^ j / 2 ^ i) := by
    intro j _
    have h2 : (2 : ℝ) ^ j * (1 / 4) ^ j = (1 / 2) ^ j := by rw [← mul_pow]; norm_num
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    refine min_le_min (le_of_eq ?_) ?_
    · rw [← h2, show 6 * c.C' * eps S.J * (1 / 4) ^ j / S.ρ =
        eps S.J * (6 * c.C' * (1 / 4) ^ j / S.ρ) by ring, two_eps]
      ring
    · rw [show 4 * eps S.J / (2 ^ i * S.ρ) = eps S.J * (4 / (2 ^ i * S.ρ)) by ring, two_eps,
        show 12 * 2 ^ j * (4 / (2 ^ i * S.ρ)) = 48 * (2 ^ j / (2 ^ i * S.ρ)) by ring,
        show 72 * c.C' / S.ρ * (2 ^ j / 2 ^ i) = 72 * c.C' * (2 ^ j / (2 ^ i * S.ρ)) by
          field_simp]
      gcongr; linarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_min_le i _) (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

theorem sum_endSeg_le {R : ℝ} (hR : 0 < R) : ∑ e : S.LowE, (2 * S.ρ * 4 ^ e.1.level / R + 1) ≤
    768 / R + 24 * 4 ^ S.J := by
  have hρ := S.ρ_pos
  refine (S.sum_level_le (g := fun j => 2 * S.ρ * 4 ^ j / R + 1) fun j => by positivity).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ (sum_one_le S)
  have e : ∀ j ∈ Finset.range (S.J + 1), 12 * 2 ^ j * 2 ^ S.J * (2 * S.ρ * 4 ^ j / R) =
      24 * S.ρ * 2 ^ S.J / R * 8 ^ j := by
    intro j _
    rw [show (8 : ℝ) ^ j = 2 ^ j * 4 ^ j by rw [← mul_pow]; norm_num]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_eight_le S.J) (by positivity)).trans ?_
  have h16 : (16 : ℝ) ^ S.J = 2 ^ S.J * 8 ^ S.J := by rw [← mul_pow]; norm_num
  have := rho_pow_le S
  rw [h16] at this
  rw [show 24 * S.ρ * 2 ^ S.J / R * (2 * 8 ^ S.J) = 48 * (S.ρ * (2 ^ S.J * 8 ^ S.J)) / R by ring]
  gcongr; linarith

end Cover

/-- **(d) Covering numbers**: `C = 120(2^{j₀}+1) + 288C' + 1056`, `c₀ = 2(C₆+1)`,
`J₁ = j₀` with `C'/(2θs) ≤ 4^{j₀}`. -/
theorem coverProp : CoverProp := by
  intro c C₆ hC₆
  have hθ := c.θs_pos
  have hC := c.hC'
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (c.C' / 2 / c.θs) (by norm_num : (1 : ℝ) < 4)
  have hj : c.C' / 2 ≤ c.θs * 4 ^ j₀ := by
    rw [div_lt_iff₀ hθ] at hj₀; linarith
  refine ⟨120 * (2 ^ j₀ + 1) + 288 * c.C' + 1056, 2 * (C₆ + 1), j₀, by positivity, by linarith, ?_⟩
  intro S hJ i hi
  have hρ := S.ρ_pos
  set R := 2 ^ i * S.ρ with hRdef
  have hR : 0 < R := by positivity
  have hρR : S.ρ ≤ R := le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
  have hnet := (Cover.net_crude S hj hJ hR hi).union
    ((Cover.net_iUnion fun e => Cover.net_cores S e hR).union
      (Cover.net_iUnion fun e => Cover.net_endSeg S e hR))
  have h1 := Cover.sum_cores_le S i
  have h2 := Cover.sum_endSeg_le S hR
  have h3 := Cover.four_pow_le S hi
  have h4 : ∀ x : ℝ, 0 ≤ x → x / R ≤ x / (√2 ^ i * S.ρ) := by
    intro x hx
    have : √2 ^ i ≤ 2 ^ i := by
      gcongr; rw [sqrt_le_iff]; norm_num
    exact div_le_div_of_nonneg_left hx (by positivity) (by rw [hRdef]; gcongr)
  have h5 := h4 (120 * (2 ^ j₀ + 1)) (by positivity)
  have h6 := h4 768 (by norm_num)
  have hcov := (hnet.mono (le_refl S.Z) le_rfl).coveredBy (δ := C₆ * S.ρ) hR.le (by positivity)
  obtain ⟨k, T, t1, t2, t3⟩ := hcov
  refine ⟨k, T, t1, fun j => (t2 j).trans ?_, t3.trans ?_⟩
  · have : C₆ * S.ρ ≤ C₆ * R := by gcongr
    rw [mul_assoc, ← hRdef]; linarith
  · have e : (120 * (2 ^ j₀ + 1) + 288 * c.C' + 1056) / (√2 ^ i * S.ρ) =
        120 * (2 ^ j₀ + 1) / (√2 ^ i * S.ρ) + 288 * c.C' / (√2 ^ i * S.ρ) +
          768 / (√2 ^ i * S.ρ) + 48 * (6 / (√2 ^ i * S.ρ)) := by ring
    rw [e]; linarith

end Paper3.SqrtUpper.A3
