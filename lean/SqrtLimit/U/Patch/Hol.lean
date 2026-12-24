import SqrtUpper.A.WallHyps
import SqrtUpper.A.AtlasDef

/-!
# Node G (`PatchProp`), part 1: twists, frames, holonomy and the hypotheses of `NodeW`

The fine grid has level `J` (`ε = 2^{−J}`), the crude lines have level `≤ L`. The twist of the levels `l > L` is
`tw l = C' 4^{−l} (3/2)^{l−L}` (it decays like `(3/8)^l`; only the levels `> L` are twisted). The frames are
`fr q = twist (frameOf 0 J q) (ph q J)`, `ph q J = Σ_{i≤J} tw i · col_i q`: `frameOf 0` is transport without twist.

* `ph_diff`: `ph right − ph left = ς tw l + (≤ 3/5 tw l)` at an edge of level `l > L`.
* `holonomy`: `ζ_right/|ζ_right| = e^{id} ζ_left/|ζ_left|`, `d = ph right − ph left + O(4^{−l})`.
* `wall_hyps`: the transition maps `Tl, Tr` satisfy the hypotheses of `NodeW` (`A/TransitionLocal.lean`).
-/

noncomputable section

open Real Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.P1 Paper3.SqrtUpper.A Paper3.SqrtUpper.A3

/-! ### Twists -/

/-- The twist of level `l`. -/
def tw (C' : ℝ) (L l : ℕ) : ℝ := if L < l then C' * (1 / 4) ^ l * (3 / 2) ^ (l - L) else 0

theorem tw_nonneg {C' : ℝ} (hC : 0 ≤ C') (L l : ℕ) : 0 ≤ tw C' L l := by
  unfold tw; split_ifs <;> positivity

theorem tw_succ {C' : ℝ} {L l : ℕ} (hl : L < l) : tw C' L (l + 1) = 3 / 8 * tw C' L l := by
  rw [tw, tw, if_pos hl, if_pos (by omega), show l + 1 - L = l - L + 1 by omega, pow_succ, pow_succ]
  ring

/-- The accumulated twist of the levels `1, …, n`. -/
def ph (C' : ℝ) (L J : ℕ) (q : Sq J) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, tw C' L (i + 1) * col J q (i + 1)

/-- The frames of the fine squares. -/
def fr (C' : ℝ) (L J : ℕ) (q : Sq J) : Frame := twist (frameOf 0 J q) (ph C' L J q J)

theorem fr_u (C' : ℝ) (L J : ℕ) (q : Sq J) : (fr C' L J q).u = gnom q.1 (centre q) := by
  rw [fr, twist_u, frameOf_u]

/-- `0 ≤ ph ≤ C' 4^{−L}`. -/
theorem ph_bounds {C' : ℝ} (hC : 0 ≤ C') (L J : ℕ) (q : Sq J) (n : ℕ) :
    0 ≤ ph C' L J q n ∧ ph C' L J q n ≤ C' * (1 / 4) ^ L := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (tw_nonneg hC _ _) (Hol.col_mem J q _).1, ?_⟩
  have h1 : ph C' L J q n ≤ ∑ i ∈ Finset.range n, tw C' L (i + 1) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (tw_nonneg hC _ _) (Hol.col_mem J q _).2
  refine h1.trans ?_
  have h2 : ∀ n, ∑ i ∈ Finset.range n, tw C' L (i + 1) ≤
      if n ≤ L then 0 else 8 / 5 * (tw C' L (L + 1) - 3 / 8 * tw C' L n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      split_ifs with h
      · rw [if_pos (by omega)] at ih
        have : tw C' L (n + 1) = 0 := if_neg (by omega)
        linarith
      · split_ifs at ih with h'
        · have : n = L := by omega
          subst this; linarith
        · rw [tw_succ (l := n) (by omega)]; linarith
  refine (h2 n).trans ?_
  have h3 : tw C' L (L + 1) = 3 / 8 * (C' * (1 / 4) ^ L) := by
    rw [tw, if_pos (by omega), show L + 1 - L = 1 by omega, pow_succ]; ring
  have h4 := tw_nonneg hC L n
  have h5 : 0 ≤ C' * (1 / 4) ^ L := by positivity
  split_ifs
  · exact h5
  · rw [h3]; linarith

theorem ph_diff {C' : ℝ} (hC : 0 ≤ C') {L J : ℕ} (e : Edge J) (hl : L < e.level) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ n : ℕ,
      |ph C' L J e.right (e.level + n) - ph C' L J e.left (e.level + n) - ς * tw C' L e.level| ≤
        3 / 5 * (tw C' L e.level - tw C' L (e.level + n)) := by
  obtain ⟨a, ha⟩ : ∃ a, e.level = a + 1 := ⟨e.level - 1, by have := Hol.level_pos e; omega⟩
  refine ⟨_, Hol.col_diff e, fun n => ?_⟩
  induction n with
  | zero =>
    have h : ∀ q : Sq J, ph C' L J q (e.level + 0) =
        ∑ i ∈ Finset.range a, tw C' L (i + 1) * col J q (i + 1) + tw C' L e.level * col J q e.level := by
      intro q; rw [add_zero, ph, ha, Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range a, tw C' L (i + 1) * col J e.right (i + 1) =
        ∑ i ∈ Finset.range a, tw C' L (i + 1) * col J e.left (i + 1) :=
      Finset.sum_congr rfl fun i hi => by
        rw [Hol.col_eq e (by have := Finset.mem_range.mp hi; omega)]
    rw [h, h, h2, add_zero, sub_self, mul_zero, abs_nonpos_iff]; ring
  | succ n ih =>
    have e1 : ∀ q : Sq J, ph C' L J q (e.level + (n + 1)) = ph C' L J q (e.level + n) +
        tw C' L (e.level + n + 1) * col J q (e.level + n + 1) := fun q => Finset.sum_range_succ _ _
    rw [e1, e1, ← add_assoc]
    have h1 := tw_succ (C' := C') (L := L) (l := e.level + n) (by omega)
    have h0 := tw_nonneg hC L (e.level + n)
    have c1 := Hol.col_mem J e.left (e.level + n + 1)
    have c2 := Hol.col_mem J e.right (e.level + n + 1)
    rw [h1]
    have m1 := mul_nonneg h0 c1.1
    have m2 := mul_nonneg h0 c2.1
    have m3 := mul_nonneg h0 (sub_nonneg.mpr c1.2)
    have m4 := mul_nonneg h0 (sub_nonneg.mpr c2.2)
    rw [abs_le] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

/-! ### Holonomy -/

/-- `ζ_q` for the frames `fr`. -/
def zt (C' : ℝ) (L : ℕ) {J : ℕ} (q : Sq J) (e : Edge J) : ℂ := Hol.zE e.frame (fr C' L J q).w

/-- `ζ_q = e^{i ph q} z₀ + O(4^{−a})` for the `w`-vector `z₀` of the ancestor of level `a`. -/
theorem zt_near (C' : ℝ) (L : ℕ) {J : ℕ} (e : Edge J) {q : Sq J} (hq : q = e.left ∨ q = e.right) {a : ℕ}
    (ha : a ≤ J) : ‖zt C' L q e - Complex.exp ((ph C' L J q J : ℂ) * Complex.I) *
      Hol.zE e.frame (frameAt 0 J q a).w‖ ≤ 7 / 3 * (1 / 4) ^ a := by
  have h1 := Hol.steps 0 e hq a (J - a) (by omega)
  have hp : Hol.phase 0 J q a (J - a) = 0 := by simp [Hol.phase]
  rw [hp, show a + (J - a) = J by omega] at h1
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
  have h2 := Hol.norm_zE_twist e.frame (frameOf 0 J q) (ph C' L J q J)
  have h3 : ‖(frameOf 0 J q).u - e.frame.u‖ ^ 2 ≤ 2 * (1 / 4) ^ J := Hol.u_near 0 e hq le_rfl
  set E := Complex.exp ((ph C' L J q J : ℂ) * Complex.I)
  have key : zt C' L q e - E * Hol.zE e.frame (frameAt 0 J q a).w =
      (Hol.zE e.frame (twist (frameOf 0 J q) (ph C' L J q J)).w - E * Hol.zE e.frame (frameOf 0 J q).w) +
        E * (Hol.zE e.frame (frameAt 0 J q J).w - Hol.zE e.frame (frameAt 0 J q a).w) := by
    unfold zt fr SqrtUpper.A.frameOf; ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
  linarith

theorem holonomy {C' : ℝ} (hC : 0 ≤ C') {L J : ℕ} (e : Edge J) (hl : L < e.level) :
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * tw C' L e.level| ≤ 3 / 5 * tw C' L e.level + 256 * (1 / 4) ^ e.level ∧
      zt C' L e.right e * (‖zt C' L e.left e‖ : ℂ) =
        Complex.exp ((d : ℂ) * Complex.I) * zt C' L e.left e * (‖zt C' L e.right e‖ : ℂ) := by
  obtain ⟨a, ha⟩ : ∃ a, e.level = a + 1 := ⟨e.level - 1, by have := Hol.level_pos e; omega⟩
  have hJ := Hol.level_le e
  have hl' := zt_near C' L e (Or.inl rfl) (by omega : a ≤ J)
  have hr := zt_near C' L e (Or.inr rfl) (by omega : a ≤ J)
  rw [← Hol.frameAt_eq 0 e (by omega : a < e.level)] at hr
  set z0 := Hol.zE e.frame (frameAt 0 J e.left a).w with hz0
  set sl := ph C' L J e.left J
  set sr := ph C' L J e.right J
  obtain ⟨ς, hς, hph⟩ := ph_diff hC e hl
  have hphase := hph (J - e.level)
  rw [show e.level + (J - e.level) = J by omega] at hphase
  have hp : ((1 : ℝ) / 4) ^ a = 4 * (1 / 4) ^ (a + 1) := by rw [pow_succ]; ring
  have harg : |Complex.arg (conj (zt C' L e.left e) * zt C' L e.right e *
      Complex.exp (-((sr - sl : ℝ) : ℂ) * Complex.I))| ≤ 256 * (1 / 4) ^ (a + 1) := by
    have hx0 : (0 : ℝ) ≤ (1 / 4) ^ (a + 1) := by positivity
    rcases Nat.lt_or_ge a 3 with h3 | h3
    · refine (Complex.abs_arg_le_pi _).trans ?_
      have : ((1 : ℝ) / 4) ^ 3 ≤ (1 / 4) ^ (a + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith [pi_le_four]
    · have hx1 : ((1 : ℝ) / 4) ^ (a + 1) ≤ 1 / 256 := by
        refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ a + 1)).trans ?_
        norm_num
      rw [hp] at hl' hr
      have hw1 : ‖(frameAt 0 J e.left a).w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; exact (frameAt 0 J e.left a).ww
      have hz := Hol.norm_zE_sq e.frame (frameAt 0 J e.left a).w
      rw [hw1, ← hz0] at hz
      have hal := Hol.abs_inner_w_le (frameAt 0 J e.left a) e.v1
      rw [norm_sub_rev] at hal
      have hun := Hol.u_near 0 e (Or.inl rfl) (by omega : a ≤ J)
      have hsq : ⟪(frameAt 0 J e.left a).w, e.v1⟫_ℝ ^ 2 ≤ 8 * (1 / 4) ^ (a + 1) := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hal 2
        rw [hp] at hun; linarith
      have h0 : 1 - 8 * (1 / 4) ^ (a + 1) ≤ ‖z0‖ ^ 2 := by
        rw [Edge.frame_u] at hz; linarith
      have h0' : ‖z0‖ ≤ 1 := by
        refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
        nlinarith [sq_nonneg ⟪(frameAt 0 J e.left a).w, e.frame.u⟫_ℝ]
      exact (Hol.arg_bound hx0 hx1 h0 h0' (by linarith) (by linarith)).trans (by linarith)
  refine ⟨_, ς, hς, ?_, Hol.polar _ _ (sr - sl)⟩
  have h0 := tw_nonneg hC L J
  rw [← ha] at harg
  rw [abs_le] at hphase harg ⊢
  constructor <;> linarith [hphase.1, hphase.2, harg.1, harg.2]

/-! ### The hypotheses of `NodeW` -/

/-- The transition from the wall chart of `e` to the chart of the frame `F`, turned by `a`. -/
def TT (a : ℂ) {J : ℕ} (e : Edge J) (F : Frame) (z : ℂ) : ℂ := a * Tr.Tf e.frame F z

theorem wall_hyps : ∃ (K : ℝ) (J₀ : ℕ), 1 ≤ K ∧ ∀ C' : ℝ, 0 ≤ C' → ∀ L J : ℕ, J₀ ≤ J → ∀ e : Edge J,
    L < e.level → ∀ D : ℝ, 0 < D → D ≤ 2 * eps J ^ 2 →
    ∃ a : ℂ, ‖a‖ = 1 ∧
    (∃ O : Set ℂ, IsOpen O ∧ wallRect (100 * D) e.len ⊆ O ∧
      ContDiffOn ℝ 2 (TT a e (fr C' L J e.left)) O ∧ ContDiffOn ℝ 2 (TT a e (fr C' L J e.right)) O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ (TT a e (fr C' L J e.left)) z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ (TT a e (fr C' L J e.right)) z).toLinearMap = 1) ∧
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * tw C' L e.level| ≤ 3 / 5 * tw C' L e.level + 256 * (1 / 4) ^ e.level ∧
      ∀ z ∈ wallRect (100 * D) e.len,
        ‖fderiv ℝ (TT a e (fr C' L J e.left)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * eps J ^ 2 ∧
        ‖fderiv ℝ (TT a e (fr C' L J e.right)) z -
          Complex.exp (-(d : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ‖ ≤ K * eps J ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (TT a e (fr C' L J e.left))) z‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (TT a e (fr C' L J e.right))) z‖ ≤ K := by
  obtain ⟨K₂, hK₂, hK⟩ := Tr.exists_second_bound
  set K₀ : ℝ := 202 with hK₀
  obtain ⟨J₃, hJ₃⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (40 * K₀) by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨K₂ + 1296 * K₀ ^ 2, max 1 J₃, by nlinarith [sq_nonneg K₀], ?_⟩
  intro C' hC L J hJ e hl D hD hDε
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ3 : J₃ ≤ J := (le_max_right _ _).trans hJ
  have hε1 : (1 / 2 : ℝ) ^ J < 1 / (40 * K₀) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ3) hJ₃
  have hlen := Hol.len_le hJ1 e
  change (1 / 2 : ℝ) ^ J < _ at hε1
  have hu : ∀ q, (q = e.left ∨ q = e.right) → ‖(fr C' L J q).u - e.frame.u‖ ≤ 2 * (1 / 2 : ℝ) ^ J := by
    intro q hq
    have h : ‖(fr C' L J q).u - e.frame.u‖ ^ 2 ≤ 2 * (1 / 4) ^ J := Hol.u_near 0 e hq le_rfl
    refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]
    have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    norm_num
  have hw : ∀ q, (q = e.left ∨ q = e.right) →
      |⟪(fr C' L J q).w, e.frame.u⟫_ℝ| ≤ 2 * (1 / 2 : ℝ) ^ J := fun q hq =>
    (Hol.abs_inner_w_le _ _).trans (by rw [norm_sub_rev]; exact hu q hq)
  have heps : eps J = (1 / 2 : ℝ) ^ J := rfl
  rw [heps] at hDε ⊢
  set ε : ℝ := (1 / 2 : ℝ) ^ J with hε
  have hε0 : 0 < ε := by positivity
  set s : ℝ := K₀ * ε with hsdef
  have hs : s ≤ 1 / 40 := by
    rw [lt_div_iff₀ (by positivity)] at hε1; rw [hsdef]; linarith
  have hε2 : ε ≤ 1 / 100 := by rw [hsdef, hK₀] at hs; linarith
  have h2s : 2 * ε ≤ s := by rw [hsdef, hK₀]; linarith
  have hrect : ∀ z ∈ wallRect (100 * D) e.len, |z.re| ≤ s ^ 2 ∧ |z.im| ≤ s := by
    rintro z ⟨hx, hy1, hy2⟩
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    have h4 : s ^ 2 = K₀ ^ 2 * ε ^ 2 := by rw [hsdef]; ring
    refine ⟨by rw [h4, hK₀]; nlinarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;> rw [hsdef, hK₀] <;> linarith
  set Fl := fr C' L J e.left with hFl
  set Fr := fr C' L J e.right with hFr
  have ul := (hu _ (Or.inl rfl)).trans h2s
  have wl := (hw _ (Or.inl rfl)).trans h2s
  have ur := (hu _ (Or.inr rfl)).trans h2s
  have wr := (hw _ (Or.inr rfl)).trans h2s
  set zl := zt C' L e.left e with hzl
  set zr := zt C' L e.right e with hzr
  have hzl0 : zl ≠ 0 := by
    intro h0
    have h4 := Tr.norm_zeta_near (Tr.coord_sq e.frame Fl) wl
    change |‖zl‖ - 1| ≤ _ at h4
    rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at h4
    nlinarith [(abs_nonneg _).trans wl]
  have hzn : (‖zl‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hzl0
  have hs1 : s ^ 2 < 1 / 2 := by nlinarith [(abs_nonneg _).trans wl]
  have hc : ‖zl / (‖zl‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hzl0)]
  refine ⟨zl / (‖zl‖ : ℂ), hc, ⟨{z | |z.re| < 1 / 2 ∧ 0 < ⟪Ψe e z, Fl.u⟫_ℝ ∧ 0 < ⟪Ψe e z, Fr.u⟫_ℝ},
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hcΨ : Continuous (Ψe e) := by unfold Ψe Frame.Ψ rad; fun_prop
    have hcr : Continuous fun z : ℂ => |z.re| := by fun_prop
    have o1 : IsOpen {z | 0 < ⟪Ψe e z, Fl.u⟫_ℝ} :=
      isOpen_lt continuous_const (hcΨ.inner continuous_const)
    have o2 : IsOpen {z | 0 < ⟪Ψe e z, Fr.u⟫_ℝ} :=
      isOpen_lt continuous_const (hcΨ.inner continuous_const)
    exact (isOpen_lt hcr continuous_const).inter (o1.inter o2)
  · intro z hz
    obtain ⟨hx, hy⟩ := hrect z hz
    exact ⟨by linarith, (Tr.near (E := e.frame) hs ul hx hy).1, (Tr.near (E := e.frame) hs ur hx hy).1⟩
  · rintro z ⟨hz, hl, -⟩
    exact (contDiffAt_const.mul (Tr.contDiffAt_Tf e.frame Fl (by linarith) hl)).contDiffWithinAt
  · rintro z ⟨hz, -, hr⟩
    exact (contDiffAt_const.mul (Tr.contDiffAt_Tf e.frame Fr (by linarith) hr)).contDiffWithinAt
  · rintro z ⟨hz, hl, hr⟩
    have hz1 : |z.re| < 1 := by linarith
    exact ⟨Tr.det_cT hc hz1 hl, Tr.det_cT hc hz1 hr⟩
  · obtain ⟨d, ς, hς, hd, hζ⟩ := holonomy hC e hl
    refine ⟨d, ς, hς, hd, fun z hz => ?_⟩
    obtain ⟨hx, hy⟩ := hrect z hz
    have hKε : 1296 * s ^ 2 ≤ (K₂ + 1296 * K₀ ^ 2) * ε ^ 2 := by
      have h6 : 0 ≤ K₂ * ε ^ 2 := mul_nonneg (zero_le_one.trans hK₂) (sq_nonneg ε)
      rw [hsdef, mul_pow, add_mul]; linarith
    have hKK : K₂ ≤ K₂ + 1296 * K₀ ^ 2 := le_add_of_nonneg_right (by positivity)
    have hexp : ‖Complex.exp (-(d : ℂ) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-d); push_cast at this; exact this
    have h3 := Tr.conj_mul_self' zl
    have hleft : zl / (‖zl‖ : ℂ) * conj zl = 1 * (‖zl‖ : ℂ) := by
      rw [div_mul_eq_mul_div, h3]; field_simp
    have hright : zl / (‖zl‖ : ℂ) * conj zr = Complex.exp (-(d : ℂ) * Complex.I) * (‖zr‖ : ℂ) := by
      have h2 := congrArg conj hζ
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I] at h2
      rw [show (d : ℂ) * -Complex.I = -(d : ℂ) * Complex.I by ring] at h2
      rw [div_mul_eq_mul_div, div_eq_iff hzn]
      refine mul_right_cancel₀ hzn ?_
      linear_combination zl * h2 + Complex.exp (-(d : ℂ) * Complex.I) * (‖zr‖ : ℂ) * h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h5 := Tr.first_order (E := e.frame) (F := Fl) hs ul wl hx hy hc (κ := 1) (by simp) hleft
      rw [one_smul] at h5
      exact h5.trans hKε
    · exact (Tr.first_order (E := e.frame) (F := Fr) hs ur wr hx hy hc hexp hright).trans hKε
    · exact (Tr.second_order (E := e.frame) (F := Fl) hK hs ul hx hy hc).trans hKK
    · exact (Tr.second_order (E := e.frame) (F := Fr) hK hs ur hx hy hc).trans hKK

end Paper3.SqrtLimit.U.Patch'
