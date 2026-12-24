import SqrtLimit.U.Patch.Compat
import SqrtLimit.U.Patch.Defect
import SqrtLimit.U.Defs

/-!
# Node G (`PatchProp`), part 8: the pure parts of the fine squares

`pureS q` is the set of the points of the square `q` whose side functionals exceed `20ε²`. Near `pureS q` there are only cells
of the grain chart of `q` (`adm_of_pure`, `only_of_pure`): the lenses stay within `10ε²` of the sides (`not_lens`). It meets
every great circle in an interval (`pure_conv`), and the complement of all `pureS q` has area `O(ε)` (`area_pure`).
-/

noncomputable section

open Real Metric Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A3.Compat (pp tt sg coords dia cone cone_unique sqo_sub_cone dia_sub_cone sqo_unique Ψe_mem_dia
  c_abs centre_re' centre_im' c_eq odd_abs)
open Paper3.SqrtUpper.A3.Defect (norm_pt dist_pt inner_sub_le exists_face eq_gnomF gnomF_lip exists_index)

variable {c : Consts} (S : Setup c)

/-- The points of the square `q` whose side functionals exceed `δ`. -/
def inSq {J : ℕ} (q : Sq J) (δ : ℝ) : Set Space :=
  {P | |⟪P, (face q.1).v⟫_ℝ - (centre q).re * ⟪P, (face q.1).u⟫_ℝ| < eps J * ⟪P, (face q.1).u⟫_ℝ - δ ∧
    |⟪P, (face q.1).w⟫_ℝ - (centre q).im * ⟪P, (face q.1).u⟫_ℝ| < eps J * ⟪P, (face q.1).u⟫_ℝ - δ}

/-- The pure part of the square `q`. -/
def pureS (q : Sq S.J) : Set Point := {P | (P : Space) ∈ inSq q (20 * eps S.J ^ 2)}

theorem inSq_sub_sqo {J : ℕ} {q : Sq J} {δ : ℝ} (hδ : 0 ≤ δ) : inSq q δ ⊆ sqo q := by
  rintro P ⟨h1, h2⟩
  have h3 := (abs_nonneg _).trans_lt h1
  exact ⟨pos_of_mul_pos_right (by linarith) (eps_pos J).le, by linarith, by linarith⟩

theorem centre_abs {J : ℕ} (q : Sq J) : |(centre q).re| ≤ 1 ∧ |(centre q).im| ≤ 1 := by
  rw [centre_re', centre_im']
  have := eps_pos J
  exact ⟨(odd_abs q.2.1.isLt).trans (by linarith), (odd_abs q.2.2.isLt).trans (by linarith)⟩

theorem inSq_stable {J : ℕ} {q : Sq J} {δ d : ℝ} {P P' : Space} (hP : P ∈ inSq q δ) (hd : ‖P' - P‖ ≤ d)
    (hε : eps J ≤ 1) : P' ∈ inSq q (δ - 3 * d) := by
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨c1, c2⟩ := centre_abs q
  have d1 := (inner_sub_le P' P (face q.1).u (face q.1).uu).trans hd
  have d2 := (inner_sub_le P' P (face q.1).v (face q.1).vv).trans hd
  have d3 := (inner_sub_le P' P (face q.1).w (face q.1).ww).trans hd
  have hε0 := eps_pos J
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have key : ∀ t : ℝ, |t| ≤ 1 → |t * (⟪P', (face q.1).u⟫_ℝ - ⟪P, (face q.1).u⟫_ℝ)| ≤ d := fun t ht => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans d1
  have e0 := key (eps J) (by rwa [abs_of_pos hε0])
  have e1 := key _ c1
  have e2 := key _ c2
  rw [mul_sub] at e0 e1 e2
  constructor
  · rw [abs_lt] at h1 ⊢; rw [abs_le] at d2 e0 e1
    constructor <;> linarith [h1.1, h1.2, d2.1, d2.2, e0.1, e0.2, e1.1, e1.2]
  · rw [abs_lt] at h2 ⊢; rw [abs_le] at d3 e0 e2
    constructor <;> linarith [h2.1, h2.2, d3.1, d3.2, e0.1, e0.2, e2.1, e2.2]

/-- Points of a square are within `2ε` of its centre. -/
theorem near_centre {q : Sq S.J} {P : Space} (hP : ‖P‖ = 1) (hq : P ∈ sqo q) : ‖P - (S.fr q).u‖ ≤ 2 * eps S.J := by
  obtain ⟨ha, hv, hw⟩ := hq
  rw [S.fr_u]
  conv_lhs => rw [eq_gnomF (face q.1) hP ha]
  refine (gnomF_lip _ _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  rw [Complex.sub_re, Complex.sub_im]
  have key : ∀ b t : ℝ, |b - t * ⟪P, (face q.1).u⟫_ℝ| < eps S.J * ⟪P, (face q.1).u⟫_ℝ →
      |b / ⟪P, (face q.1).u⟫_ℝ - t| ≤ eps S.J := by
    intro b t h
    have e : b / ⟪P, (face q.1).u⟫_ℝ - t = (b - t * ⟪P, (face q.1).u⟫_ℝ) / ⟪P, (face q.1).u⟫_ℝ := by
      field_simp
    rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact h.le
  linarith [key _ _ hv, key _ _ hw]

/-- The lenses stay within `10ε²` of the sides. -/
theorem not_lens {q : Sq S.J} {P : Space} (hP : P ∈ inSq q (11 * eps S.J ^ 2)) (x : S.LensIx) {z : ℂ}
    (hz : z ∈ (S.L x).Vo) : Ψe x.1.1 z ≠ P := by
  rintro rfl
  obtain ⟨a1, a2, a3, a4⟩ := Vo_kite x hz
  have hd := Ψe_mem_dia S.hJ x.1.1 a1 a2 a3 a4
  have hs := inSq_sub_sqo (by positivity) hP
  have hf := cone_unique (sqo_sub_cone q hs) (dia_sub_cone x.1.1 hd)
  have hx : |z.re| ≤ 24 / 5 * eps S.J ^ 2 := by
    have h1 := hz.1
    have h2 := (S.L x).gap_le z.im
    have h3 := (S.L x).span
    have h4 := S.D_le_eps x.1
    have h5 := S.ρ_pos
    linarith
  obtain ⟨-, -, h3⟩ := coords x.1.1 z
  have hr := x.1.1.r_pos
  have hr1 : x.1.1.r ≤ 1 := by nlinarith [x.1.1.r_sq, sq_nonneg x.1.1.c]
  have hc2 : x.1.1.c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (c_abs x.1.1)
  have h4 : |pp x.1.1 (Ψe x.1.1 z) - x.1.1.c * ⟪Ψe x.1.1 z, (face x.1.1.f).u⟫_ℝ| ≤ 48 / 5 * eps S.J ^ 2 := by
    rw [h3, abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < 1 + x.1.1.c ^ 2)]
    have hsg : |sg x.1.1| = 1 := by unfold sg; split_ifs <;> simp
    rw [hsg, one_mul]
    have b1 : x.1.1.r * (1 + x.1.1.c ^ 2) ≤ 1 * 2 := mul_le_mul hr1 (by linarith) (by positivity) one_pos.le
    have b2 := mul_le_mul hx b1 (by positivity) (by positivity)
    linarith
  have ha := hs.1
  have hε := eps_pos S.J
  rw [c_eq] at h4
  obtain ⟨g1, g2⟩ := hP
  rw [centre_re'] at g1
  rw [centre_im'] at g2
  rw [hf] at g1 g2 ha
  set e := x.1.1
  set a := ⟪Ψe e z, (face e.f).u⟫_ℝ
  have hea : 0 < eps S.J * a := mul_pos hε ha
  have key : ∀ (k m : ℕ) (b : ℝ), |b - (-1 + (2 * (k : ℝ) + 1) * eps S.J) * a| < eps S.J * a - 11 * eps S.J ^ 2 →
      |b - (-1 + 2 * (m : ℝ) * eps S.J) * a| ≤ 48 / 5 * eps S.J ^ 2 → False := by
    intro k m b h1 h2
    rw [abs_lt] at h1
    rw [abs_le] at h2
    have h0 := pow_pos hε 2
    rcases Nat.lt_or_ge k m with h | h
    · have h5 : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
      have h6 := mul_le_mul_of_nonneg_right h5 hea.le
      linarith [h1.1, h1.2, h2.1, h2.2]
    · have h5 : (m : ℝ) ≤ k := by exact_mod_cast h
      have h6 := mul_le_mul_of_nonneg_right h5 hea.le
      linarith [h1.1, h1.2, h2.1, h2.2]
  unfold pp at h4
  cases hv : e.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h4
  · exact key _ _ _ g2 h4
  · exact key _ _ _ g1 h4

/-! ## The atlas and its cells near a pure part -/

/-- The atlas. -/
def atlas : Atlas S.A := Atlas.ofCharts S.chart S.pts (fun κ κ' => compat κ κ') fun _ _ h1 h2 => S.mem_pts.mpr ⟨h1, h2⟩

variable {S} in
/-- Everything near a pure point is in the grain chart. -/
theorem grain_ball {r : ℝ} (hr : 3 * ((r + 3) * S.ρ) ≤ eps S.J ^ 2) {q : Sq S.J} {P : Point} (hP : P ∈ pureS S q)
    {P' : Space} (hP' : ‖P'‖ = 1) (hd : ‖P' - P‖ ≤ (r + 3) * S.ρ) :
    P' ∈ inSq q (11 * eps S.J ^ 2) ∧ P' ∈ (S.fr q).Ψ '' S.grainW q := by
  have hε := eps_pos S.J
  have h1 : P' ∈ inSq q (11 * eps S.J ^ 2) := by
    have h := inSq_stable (q := q) hP hd ((eps_le S.hJ).trans (by norm_num))
    exact ⟨h.1.trans_le (by nlinarith), h.2.trans_le (by nlinarith)⟩
  refine ⟨h1, grain_mem S q hP' (inSq_sub_sqo (by positivity) h1) fun x hx => ?_⟩
  obtain ⟨z, hz, hzP⟩ := hx
  exact not_lens S h1 x hz.1 hzP

theorem adm_of_pure {r : ℝ} (hr0 : 0 ≤ r) (hr : 3 * ((r + 3) * S.ρ) ≤ eps S.J ^ 2) {q : Sq S.J} {P : Point}
    (hP : P ∈ pureS S q) {p : ℂ} (hp : IsLat S.A p) (hp1 : ‖p‖ ≤ 1) (hd : ‖(S.fr q).Ψ p - P‖ ≤ r * S.ρ) :
    (atlas S).Adm (Sum.inl q) p := by
  have hρ := S.ρ_pos
  have hρ' := S.ρ_small
  have hε := eps_pos S.J
  have hε' := eps_le S.hJ
  set F := S.fr q
  have hrρ : 0 ≤ r * S.ρ := by positivity
  have him : |p.im| ≤ 1 / 4 := by
    have h1 : p.im = ⟪F.Ψ p - F.u, F.w⟫_ℝ := by rw [inner_sub_left, F.inner_Ψ_w, F.uw, sub_zero]
    have h2 := inner_sub_le (F.Ψ p) F.u F.w F.ww
    rw [F.inner_Ψ_w, F.uw, sub_zero] at h2
    have h3 := near_centre S (norm_pt P) (inSq_sub_sqo (by positivity) hP)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (F.Ψ p) (P : Space) F.u
    nlinarith
  have hhex : ∀ ζ ∈ hexAt S.A p, |ζ.im| ≤ 1 / 2 ∧ ‖F.Ψ ζ - F.Ψ p‖ ≤ 6 / 5 * S.ρ ∧ |ζ.re| ≤ 2 := by
    intro ζ hζ
    have h1 : ‖ζ - p‖ ≤ 4 / 5 * S.ρ := P1.norm_sub_le_of_mem_hexAt S.A_pos hζ
    have h2 := (Complex.abs_im_le_norm (ζ - p)).trans h1
    have h3 := (Complex.abs_re_le_norm (ζ - p)).trans h1
    rw [Complex.sub_im] at h2
    rw [Complex.sub_re] at h3
    have h4 := abs_sub_abs_le_abs_sub ζ.im p.im
    have h5 := abs_sub_abs_le_abs_sub ζ.re p.re
    have h6 := (Complex.abs_re_le_norm p).trans hp1
    have h7 : |ζ.im| ≤ 1 / 2 := by linarith
    refine ⟨h7, ?_, by linarith⟩
    have h8 := F.lipschitz_Ψ h7 (by linarith : |p.im| ≤ 1 / 2)
    linarith
  refine ⟨hp, ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨b1, b2, b3⟩ := hhex ζ hζ
    have h1 := norm_sub_le_norm_sub_add_norm_sub (F.Ψ ζ) (F.Ψ p) (P : Space)
    obtain ⟨-, ζ', hζ', he⟩ := grain_ball hr hP (F.norm_Ψ (by linarith : |ζ.im| < 1))
      (by rw [add_mul]; linarith)
    have h2 : ζ' = ζ := by
      refine F.injective_Ψ (by linarith [hζ'.2.1]) ?_ he
      have := abs_sub ζ'.re ζ.re
      linarith [hζ'.1, pi_gt_three]
    rw [← h2]; exact hζ'
  · intro y hy
    have hy' : ‖(y : Space) - F.Ψ p‖ < 3 * S.ρ := hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub (y : Space) (F.Ψ p) (P : Space)
    exact (grain_ball hr hP (norm_pt y) (by rw [add_mul]; linarith)).2

theorem only_of_pure {r : ℝ} (hr : 3 * ((r + 3) * S.ρ) ≤ eps S.J ^ 2) {q : Sq S.J} {P : Point}
    (hP : P ∈ pureS S q) {κ : S.ι} {p : ℂ} (hp : (atlas S).Adm κ p) {y : Point} (hy : y ∈ (atlas S).cell κ p)
    (hd : dist y P ≤ r * S.ρ) : κ = Sum.inl q ∧ ‖p‖ ≤ 1 := by
  obtain ⟨ζ, hζ, hζy⟩ := hy
  have hρ := S.ρ_pos
  rw [dist_pt] at hd
  have hin := (grain_ball hr hP (norm_pt y) (by rw [add_mul]; linarith)).1
  rcases κ with q' | x
  · have hW : ζ ∈ S.grainW q' := hp.2.1 hζ
    have h1 : (y : Space) ∈ sqo q' := by
      have h2 := hW.2.2.1
      rwa [show (S.fr q').Ψ ζ = (y : Space) from hζy] at h2
    refine ⟨by rw [sqo_unique h1 (inSq_sub_sqo (by positivity) hin)], ?_⟩
    have hpW : p ∈ S.grainW q' := hp.2.1 (P1.self_mem_hexAt _ p)
    have h2 := Complex.norm_le_abs_re_add_abs_im p
    linarith [hpW.1, hpW.2.1, eps_le S.hJ]
  · obtain ⟨z, hz, -, e₁⟩ := lens_pt x (hp.2.1 hζ)
    exact absurd (e₁.symm.trans hζy) (not_lens S hin x hz)

/-! ## Great circles -/

theorem arc_eq (F : Frame) (t : ℝ) : arc F t = cos t • F.u + sin t • F.v := by
  rw [arc, Tr.wall_comb]
  simp [P1.rad]

theorem arc_norm (F : Frame) (t : ℝ) : ‖arc F t‖ = 1 := norm_wall F (by simp)

theorem arc_conv (F : Frame) (n : Space) {δ x y z : ℝ} (hδ : 0 ≤ δ) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : z - x ≤ 2)
    (h1 : δ < ⟪arc F x, n⟫_ℝ) (h2 : δ < ⟪arc F z, n⟫_ℝ) : δ < ⟪arc F y, n⟫_ℝ := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with h | h
  · rwa [show y = x by linarith]
  have hpi := pi_gt_three
  have s0 : 0 < sin (z - x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 : 0 ≤ sin (z - y) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ sin (y - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s3 : sin (z - x) ≤ sin (z - y) + sin (y - x) := by
    rw [show z - x = (z - y) + (y - x) by ring, sin_add]
    have := mul_le_of_le_one_right s1 (cos_le_one (y - x))
    have := mul_le_of_le_one_left s2 (cos_le_one (z - y))
    linarith
  have e : sin (z - x) * ⟪arc F y, n⟫_ℝ = sin (z - y) * ⟪arc F x, n⟫_ℝ + sin (y - x) * ⟪arc F z, n⟫_ℝ := by
    simp only [arc_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, sin_sub]; ring
  have h3 : sin (z - x) * δ < sin (z - x) * ⟪arc F y, n⟫_ℝ := by
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left h1.le s1
    have a2 := mul_le_mul_of_nonneg_left h2.le s2
    have a3 := mul_le_mul_of_nonneg_right s3 hδ
    rcases eq_or_lt_of_le s1 with h5 | h5
    · have h6 : 0 < sin (y - x) := by linarith
      have := mul_lt_mul_of_pos_left h2 h6
      linarith
    · have := mul_lt_mul_of_pos_left h1 h5
      linarith
  exact lt_of_mul_lt_mul_left h3 s0.le

theorem pure_conv (q : Sq S.J) (F : Frame) :
    OrdConnected {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ ∃ P ∈ pureS S q, (P : Space) = arc F t} := by
  have hδ : 0 ≤ 20 * eps S.J ^ 2 := by positivity
  refine ⟨fun x hx z hz y hy => ⟨⟨hx.1.1.trans hy.1, hy.2.trans hz.1.2⟩, ⟨arc F y, by simpa using arc_norm F y⟩, ?_, rfl⟩⟩
  obtain ⟨hx0, P, hP, hPx⟩ := hx
  obtain ⟨hz0, P', hP', hPz⟩ := hz
  have hP : (P : Space) ∈ inSq q (20 * eps S.J ^ 2) := hP
  have hP' : (P' : Space) ∈ inSq q (20 * eps S.J ^ 2) := hP'
  rw [hPx] at hP
  rw [hPz] at hP'
  have key := fun n => arc_conv F n hδ hy.1 hy.2 (by linarith [hx0.1, hz0.2])
  obtain ⟨g1, g2⟩ := hP
  obtain ⟨g3, g4⟩ := hP'
  have aux : ∀ (m : Space) (t τ : ℝ), ⟪arc F τ, (eps S.J - t) • (face q.1).u + m⟫_ℝ =
      eps S.J * ⟪arc F τ, (face q.1).u⟫_ℝ - t * ⟪arc F τ, (face q.1).u⟫_ℝ + ⟪arc F τ, m⟫_ℝ := by
    intro m t τ; rw [inner_add_right, inner_smul_right]; ring
  have all : ∀ (m : Space) (t : ℝ),
      |⟪arc F x, m⟫_ℝ - t * ⟪arc F x, (face q.1).u⟫_ℝ| < eps S.J * ⟪arc F x, (face q.1).u⟫_ℝ - 20 * eps S.J ^ 2 →
      |⟪arc F z, m⟫_ℝ - t * ⟪arc F z, (face q.1).u⟫_ℝ| < eps S.J * ⟪arc F z, (face q.1).u⟫_ℝ - 20 * eps S.J ^ 2 →
      |⟪arc F y, m⟫_ℝ - t * ⟪arc F y, (face q.1).u⟫_ℝ| <
        eps S.J * ⟪arc F y, (face q.1).u⟫_ℝ - 20 * eps S.J ^ 2 := by
    intro m t h1 h2
    rw [abs_lt] at h1 h2 ⊢
    have k1 := key ((eps S.J - t) • (face q.1).u + m) (by rw [aux]; linarith [h1.1]) (by rw [aux]; linarith [h2.1])
    have k2 := key ((eps S.J - -t) • (face q.1).u + -m) (by rw [aux, inner_neg_right]; linarith [h1.2])
      (by rw [aux, inner_neg_right]; linarith [h2.2])
    rw [aux] at k1 k2
    rw [inner_neg_right] at k2
    constructor <;> linarith
  exact ⟨all _ _ g1 g3, all _ _ g2 g4⟩

/-! ## Area -/

theorem inner_eq_dist (x p : Point) : ⟪(x : Space), (p : Space)⟫_ℝ = 1 - dist x p ^ 2 / 2 := by
  rw [dist_pt, norm_sub_sq_real, norm_pt, norm_pt]; ring

theorem σ_cap (p : Point) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    σ.real {x : Point | b < ⟪(x : Space), (p : Space)⟫_ℝ} = π * (2 - 2 * b) := by
  have hset : {x : Point | b < ⟪(x : Space), (p : Space)⟫_ℝ} = ball p (√(2 - 2 * b)) := by
    ext x
    rw [mem_setOf_eq, mem_ball, inner_eq_dist, lt_sqrt dist_nonneg]
    constructor <;> intro h <;> linarith
  rw [hset, P1.σ_ball (sqrt_pos.mpr (by linarith)) ?_, sq_sqrt (by linarith)]
  rw [sqrt_le_iff]; constructor <;> linarith

/-- The band `|⟨x, n⟩| ≤ δ`, `|n| ≥ 1`, has area at most `4πδ`. -/
theorem σ_band' {n : Space} (hn : 1 ≤ ‖n‖) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    σ.real {x : Point | |⟪(x : Space), n⟫_ℝ| ≤ δ} ≤ 4 * π * δ := by
  have hn0 : 0 < ‖n‖ := by linarith
  let p : Point := ⟨‖n‖⁻¹ • n, by simp [norm_smul, hn0.ne']⟩
  let p' : Point := ⟨-(‖n‖⁻¹ • n), by simp [norm_smul, hn0.ne']⟩
  set B := {x : Point | δ < ⟪(x : Space), (p : Space)⟫_ℝ} with hB
  set B' := {x : Point | δ < ⟪(x : Space), (p' : Space)⟫_ℝ} with hB'
  have hop : ∀ p : Point, MeasurableSet {x : Point | δ < ⟪(x : Space), (p : Space)⟫_ℝ} := fun p =>
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hsub : {x : Point | |⟪(x : Space), n⟫_ℝ| ≤ δ} ⊆ (B ∪ B')ᶜ := by
    intro x hx
    have hx' : |⟪(x : Space), ‖n‖⁻¹ • n⟫_ℝ| ≤ δ := by
      rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hn0)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hn)).trans hx
    rw [abs_le] at hx'
    rintro (h | h)
    · exact absurd h (not_lt.mpr hx'.2)
    · have h' : δ < ⟪(x : Space), -(‖n‖⁻¹ • n)⟫_ℝ := h
      rw [inner_neg_right] at h'; linarith [hx'.1]
  have hdis : Disjoint B B' := by
    rw [Set.disjoint_left]
    intro x h h'
    have h1 : δ < ⟪(x : Space), ‖n‖⁻¹ • n⟫_ℝ := h
    have h2 : δ < ⟪(x : Space), -(‖n‖⁻¹ • n)⟫_ℝ := h'
    rw [inner_neg_right] at h2; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (le_of_eq ?_)
  rw [measureReal_compl ((hop p).union (hop p')), measureReal_union hdis (hop p'), σ_cap p hδ0 hδ, σ_cap p' hδ0 hδ]
  rw [show σ.real univ = 4 * π from sphereArea_total _]
  ring

/-- The complement of the pure parts has area at most `7680 ε`. -/
theorem area_pure (P₀ : Set Point) (hP₀ : ∀ q, pureS S q ⊆ P₀) : σ.real P₀ᶜ ≤ 7680 * eps S.J := by
  have hε := eps_pos S.J
  have hδ : 20 * eps S.J ^ 2 < 1 := by nlinarith [eps_le S.hJ]
  set nn : Fin 6 × Bool × Fin (2 ^ S.J + 1) → Space := fun x =>
    (if x.2.1 then (face x.1).v else (face x.1).w) - (-1 + 2 * (x.2.2 : ℝ) / 2 ^ S.J) • (face x.1).u with hnn
  have hn1 : ∀ x, 1 ≤ ‖nn x‖ := by
    intro x
    have h : ∀ (F : Frame) (m : Space) (a : ℝ), ⟪m, m⟫_ℝ = 1 → ⟪F.u, m⟫_ℝ = 0 → 1 ≤ ‖m - a • F.u‖ := by
      intro F m a h1 h2
      have h3 : ⟪m - a • F.u, m⟫_ℝ = 1 := by rw [inner_sub_left, inner_smul_left, h1, h2]; simp
      have h4 : ‖m‖ = 1 := by rw [real_inner_self_eq_norm_sq] at h1; nlinarith [norm_nonneg m]
      have h5 := real_inner_le_norm (m - a • F.u) m
      rwa [h3, h4, mul_one] at h5
    simp only [hnn]
    split_ifs
    · exact h _ _ _ (face x.1).vv (face x.1).uv
    · exact h _ _ _ (face x.1).ww (face x.1).uw
  have hsub : P₀ᶜ ⊆ ⋃ x, {P : Point | |⟪(P : Space), nn x⟫_ℝ| ≤ 20 * eps S.J ^ 2} := by
    intro P hP
    obtain ⟨f, hv, hw⟩ := exists_face (P : Space)
    have hs := Defect.frame_sq (face f) (norm_pt P)
    set a := ⟪(P : Space), (face f).u⟫_ℝ with ha
    have ha0 : 0 ≤ a := (abs_nonneg _).trans hv
    have hap : 0 < a := by
      rcases eq_or_lt_of_le ha0 with h | h
      · rw [← h] at hv hw
        rw [abs_nonpos_iff.mp hv, abs_nonpos_iff.mp hw, ← h] at hs; norm_num at hs
      · exact h
    have hx : |⟪(P : Space), (face f).v⟫_ℝ / a| ≤ 1 := by
      rw [abs_div, abs_of_pos hap, div_le_one hap]; exact hv
    have hy : |⟪(P : Space), (face f).w⟫_ℝ / a| ≤ 1 := by
      rw [abs_div, abs_of_pos hap, div_le_one hap]; exact hw
    obtain ⟨k₁, hk₁, hx0, hx1⟩ := exists_index S.J hx
    obtain ⟨k₂, hk₂, hy0, hy1⟩ := exists_index S.J hy
    let q : Sq S.J := (f, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩)
    have hnot : (P : Space) ∉ inSq q (20 * eps S.J ^ 2) := fun h => hP (hP₀ q h)
    -- one coordinate
    have key : ∀ (k : ℕ) (b : ℝ), -1 + 2 * (k : ℝ) / 2 ^ S.J ≤ b / a →
        b / a ≤ -1 + 2 * (k : ℝ) / 2 ^ S.J + 2 / 2 ^ S.J →
        ¬ |b - (-1 + (2 * (k : ℝ) + 1) * eps S.J) * a| < eps S.J * a - 20 * eps S.J ^ 2 →
        |b - (-1 + 2 * (k : ℝ) / 2 ^ S.J) * a| ≤ 20 * eps S.J ^ 2 ∨
          |b - (-1 + 2 * ((k + 1 : ℕ) : ℝ) / 2 ^ S.J) * a| ≤ 20 * eps S.J ^ 2 := by
      intro k b h1 h2 h3
      have e1 : 2 * (k : ℝ) / 2 ^ S.J = 2 * k * eps S.J := by rw [eps_eq]; ring
      have e2 : (2 : ℝ) / 2 ^ S.J = 2 * eps S.J := by rw [eps_eq]; ring
      have e3 : 2 * ((k + 1 : ℕ) : ℝ) / 2 ^ S.J = 2 * k * eps S.J + 2 * eps S.J := by
        rw [eps_eq]; push_cast; ring
      rw [e1] at h1 h2 ⊢
      rw [e2] at h2
      rw [e3]
      rw [le_div_iff₀ hap] at h1
      rw [div_le_iff₀ hap] at h2
      rw [not_lt] at h3
      rcases le_abs.mp h3 with h | h
      · right; rw [abs_le]; constructor <;> linarith
      · left; rw [abs_le]; constructor <;> linarith
    have hor : ¬ |⟪(P : Space), (face f).v⟫_ℝ - (centre q).re * a| < eps S.J * a - 20 * eps S.J ^ 2 ∨
        ¬ |⟪(P : Space), (face f).w⟫_ℝ - (centre q).im * a| < eps S.J * a - 20 * eps S.J ^ 2 := by
      by_contra h
      push Not at h
      exact hnot ⟨h.1, h.2⟩
    have hmem : ∀ (vert : Bool) (m : ℕ) (hm : m < 2 ^ S.J + 1),
        |⟪(P : Space), if vert then (face f).v else (face f).w⟫_ℝ - (-1 + 2 * (m : ℝ) / 2 ^ S.J) * a| ≤
          20 * eps S.J ^ 2 → P ∈ ⋃ x, {P : Point | |⟪(P : Space), nn x⟫_ℝ| ≤ 20 * eps S.J ^ 2} := by
      intro vert m hm h
      refine mem_iUnion.mpr ⟨(f, vert, ⟨m, hm⟩), ?_⟩
      show |⟪(P : Space), _ - _ • _⟫_ℝ| ≤ _
      rw [inner_sub_right, inner_smul_right]; exact h
    rw [centre_re', centre_im'] at hor
    rcases hor with h | h
    · rcases key k₁ _ hx0 hx1 h with h' | h'
      · exact hmem true k₁ (by omega) h'
      · exact hmem true (k₁ + 1) (by omega) h'
    · rcases key k₂ _ hy0 hy1 h with h' | h'
      · exact hmem false k₂ (by omega) h'
      · exact hmem false (k₂ + 1) (by omega) h'
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (4 * π * (20 * eps S.J ^ 2)) fun x _ =>
    σ_band' (hn1 x) (by positivity) hδ).trans ?_
  rw [nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  have h2 : (1 : ℝ) ≤ 2 ^ S.J := one_le_pow₀ (by norm_num)
  have h3 := eps_mul S.J
  have hπ := pi_le_four
  have hπ0 := pi_pos
  calc (6 : ℝ) * (2 * (2 ^ S.J + 1)) * (4 * π * (20 * eps S.J ^ 2))
      ≤ 6 * (2 * (2 ^ S.J + 2 ^ S.J)) * (4 * 4 * (20 * eps S.J ^ 2)) := by gcongr
    _ = 7680 * eps S.J * (eps S.J * 2 ^ S.J) := by ring
    _ = _ := by rw [h3, mul_one]

/-- `Q (1 + log(1/ρ)) ρ ≤ 2^22 t`, `Q = 6·4^J`. -/
theorem card_pure : (Fintype.card (Sq S.J) : ℝ) * (1 + log (1 / S.ρ)) * S.ρ ≤ 2 ^ 22 * S.t := by
  have hρ := S.ρ_pos
  have ht := S.t_pos
  have ht1 : S.t ≤ 1 := S.t_le.trans (by norm_num)
  have h1 : log (1 / S.ρ) ≤ 15 / S.t := by
    have a1 : 1 / S.ρ ≤ (1 / S.t) ^ 15 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) S.lo
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_pow] at a2
    have a3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / S.t)
    push_cast at a2
    have : 15 / S.t = 15 * (1 / S.t) := by ring
    linarith
  have h2 : 1 + log (1 / S.ρ) ≤ 16 / S.t := by
    have : 1 ≤ 1 / S.t := by rwa [le_div_iff₀ ht, one_mul]
    have e : 16 / S.t = 1 / S.t + 15 / S.t := by ring
    linarith
  have h3 : S.ρ ≤ 2 ^ 15 * S.t ^ 15 := S.hi
  have h4 : (2 : ℝ) ^ S.J * S.t ^ 4 = 1 := by rw [← S.eps_t, mul_comm]; exact eps_mul S.J
  have h5 : S.t ^ 5 ≤ 1 := pow_le_one₀ ht.le ht1
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  calc (6 : ℝ) * (2 ^ S.J * 2 ^ S.J) * (1 + log (1 / S.ρ)) * S.ρ
      ≤ 6 * (2 ^ S.J * 2 ^ S.J) * (16 / S.t) * (2 ^ 15 * S.t ^ 15) := by gcongr
    _ = 96 * 2 ^ 15 * S.t ^ 5 * S.t * (2 ^ S.J * S.t ^ 4) ^ 2 := by field_simp; ring
    _ ≤ 96 * 2 ^ 15 * 1 * S.t * (2 ^ S.J * S.t ^ 4) ^ 2 := by gcongr
    _ ≤ _ := by rw [h4]; norm_num

end Paper3.SqrtLimit.U.Patch'
