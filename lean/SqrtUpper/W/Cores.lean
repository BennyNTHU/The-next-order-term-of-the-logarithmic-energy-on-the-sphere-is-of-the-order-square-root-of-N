import SqrtUpper.W.Setup
import SqrtUpper.W.Lattice

/-!
# Node W: the cores

Starting from the core `y₀ = 0`, each step chooses a lattice vector `λ` near
`T₊(0, y₀) − T₋(0, y₀) + 2ςρ` and the next core `y₁` with `∫_{Y₀}^{Y₁} Q_λ(0, t) dt = 0`
(intermediate value theorem; `ς ∂_{Y'} Q_λ ∈ [0.42θ, 4.6θ]` and `ς Q_λ(0, Y₀) ∈ [−3.1ρ, −0.9ρ]`),
until the cores leave `[0, L]`.
-/

noncomputable section
open Complex

namespace Paper3.SqrtUpper.W

namespace Cores

theorem mk_zero_eq (t : ℝ) : (⟨0, t⟩ : ℂ) = (t : ℂ) * I := by
  apply Complex.ext <;> simp

theorem norm_mk_zero (t : ℝ) : ‖(⟨0, t⟩ : ℂ)‖ = |t| := by
  rw [mk_zero_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem abs_apply_I_le (A : ℂ →L[ℝ] ℝ) : |A I| ≤ ‖A‖ := by
  have := A.le_opNorm I
  rwa [Complex.norm_I, mul_one, Real.norm_eq_abs] at this

theorem abs_sign_mul {ς : ℝ} (h : ς = 1 ∨ ς = -1) (x : ℝ) : |ς * x| = |x| := by
  rcases h with h | h <;> simp [h]

/-- Derivative along the vertical line `x = 0`. -/
theorem line_hasDerivAt {h : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W) (hh : ContDiffOn ℝ 2 h W)
    {s : ℝ} (hs : (⟨0, s⟩ : ℂ) ∈ W) :
    HasDerivAt (fun t : ℝ => h ⟨0, t⟩) (fderiv ℝ h ⟨0, s⟩ I) s := by
  have hd : DifferentiableAt ℝ h ⟨0, s⟩ :=
    (hh.contDiffAt (hW.mem_nhds hs)).differentiableAt (by norm_num)
  have hγ : HasDerivAt (fun t : ℝ => (⟨0, t⟩ : ℂ)) I s := by
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).mul_const I
    have he : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun y : ℝ => (y : ℂ) * I := funext mk_zero_eq
    rw [he]; exact h2
  exact hd.hasFDerivAt.comp_hasDerivAt s hγ

/-- Mean value inequality along the vertical line `x = 0`. -/
theorem line_lip {h : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W) (hh : ContDiffOn ℝ 2 h W) {c r C : ℝ}
    (hmem : ∀ s, |s - c| ≤ r → (⟨0, s⟩ : ℂ) ∈ W) (hb : ∀ u ∈ W, ‖fderiv ℝ h u‖ ≤ C)
    {s₁ s₂ : ℝ} (h1 : |s₁ - c| ≤ r) (h2 : |s₂ - c| ≤ r) :
    |h ⟨0, s₂⟩ - h ⟨0, s₁⟩| ≤ C * |s₂ - s₁| := by
  have hI : ∀ s ∈ Set.Icc (c - r) (c + r), (⟨0, s⟩ : ℂ) ∈ W := fun s hs =>
    hmem s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [abs_le] at h1 h2
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => h ⟨0, t⟩) (C := C)
    (fun s hs => (line_hasDerivAt hW hh (hI s hs)).differentiableAt)
    (fun s hs => by
      rw [(line_hasDerivAt hW hh (hI s hs)).deriv, Real.norm_eq_abs]
      exact (abs_apply_I_le _).trans (hb _ (hI s hs)))
    (convex_Icc (c - r) (c + r)) (x := s₁) (y := s₂)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  simpa [Real.norm_eq_abs] using this

/-- Comparison of increments through derivatives. -/
theorem sub_le_sub_of_deriv {φ ψ φ' ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (h : ∀ x ∈ Set.Icc a b, φ' x ≤ ψ' x) : φ b - φ a ≤ ψ b - ψ a := by
  have hm : MonotoneOn (fun x => ψ x - φ x) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      exact ((hψ x hx).sub (hφ x hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      exact ((hψ x hx').sub (hφ x hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hd : HasDerivAt (fun x => ψ x - φ x) (ψ' x - φ' x) x := (hψ x hx').sub (hφ x hx')
      rw [hd.deriv]
      linarith [h x hx']
  have := hm ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only at this
  linarith

theorem hasDerivAt_quad (c k Y x : ℝ) :
    HasDerivAt (fun x => c * (x - Y) + k * (x - Y) ^ 2) (c + 2 * k * (x - Y)) x := by
  have h1 := (hasDerivAt_id x).sub_const Y
  have h2 := (h1.const_mul c).add ((h1.pow 2).const_mul k)
  exact h2.congr_deriv (by norm_num; ring)

/-- The domain of a generating pair contains the vertical segment of half-length `0.49 a` around
`Y = im T(0, y₀)`, `y₀ ∈ [0, L]`. -/
theorem mem_W {T : ℂ → ℂ} {a L η κ : ℝ} (P : PairOf T a L η κ) {O : Set ℂ} (hO : IsOpen O)
    (hRO : wallRect a L ⊆ O) (hT : ContDiffOn ℝ 2 T O)
    (hbd : ∀ z ∈ wallRect a L, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η)
    (hη : η ≤ 1 / 250) (ha : 0 < a) {y₀ s : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ ≤ L)
    (hs : |s - (T ⟨0, y₀⟩).im| ≤ 0.49 * a) : (⟨0, s⟩ : ℂ) ∈ P.W := by
  have hmem : ∀ t, -a ≤ t → t ≤ L + a → (⟨0, t⟩ : ℂ) ∈ wallRect a L := fun t h1 h2 =>
    ⟨by simp [ha.le], h1, h2⟩
  have hdiff : ∀ z ∈ wallRect a L, HasFDerivAt (fun z => T z - z)
      (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ) z := fun z hz =>
    ((hT.contDiffAt (hO.mem_nhds (hRO hz))).differentiableAt (by norm_num)).hasFDerivAt.sub
      (hasFDerivAt_id z)
  have hlip : ∀ t₁ t₂, -a ≤ t₁ → t₁ ≤ L + a → -a ≤ t₂ → t₂ ≤ L + a →
      |(T ⟨0, t₂⟩).im - (T ⟨0, t₁⟩).im - (t₂ - t₁)| ≤ η * |t₂ - t₁| := by
    intro t₁ t₂ a1 b1 a2 b2
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z => T z - z) (C := η)
      (fun z hz => (hdiff z hz).differentiableAt)
      (fun z hz => by rw [(hdiff z hz).fderiv]; exact hbd z hz)
      (convex_wallRect a L) (hmem t₁ a1 b1) (hmem t₂ a2 b2)
    have him := Complex.abs_im_le_norm ((T ⟨0, t₂⟩ - ⟨0, t₂⟩) - (T ⟨0, t₁⟩ - ⟨0, t₁⟩))
    have hn : ‖(⟨0, t₂⟩ : ℂ) - ⟨0, t₁⟩‖ = |t₂ - t₁| := by
      rw [← norm_mk_zero]; congr 1; apply Complex.ext <;> simp
    rw [hn] at this
    simp only [Complex.sub_im] at him
    calc |(T ⟨0, t₂⟩).im - (T ⟨0, t₁⟩).im - (t₂ - t₁)|
        = |(T ⟨0, t₂⟩).im - t₂ - ((T ⟨0, t₁⟩).im - t₁)| := by ring_nf
      _ ≤ _ := him.trans this
  have hup := hlip y₀ (L + a / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hlo := hlip y₀ (-(a / 2)) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L + a / 2 - y₀)] at hup
  rw [abs_of_nonpos (by linarith : -(a / 2) - y₀ ≤ 0)] at hlo
  rw [abs_le] at hup hlo hs
  have e1 := mul_le_mul_of_nonneg_right hη (by linarith : (0 : ℝ) ≤ L + a / 2 - y₀)
  have e2 := mul_le_mul_of_nonneg_right hη (by linarith : (0 : ℝ) ≤ -(-(a / 2) - y₀))
  apply P.dom 0 s (by simp; linarith)
  · nlinarith
  · nlinarith

theorem Ql_line (S : WallData) (l : ℂ) (s : ℝ) :
    S.Ql l ⟨0, s⟩ = S.PP.q ⟨0, s + l.im⟩ - l.re - S.PM.q ⟨0, s⟩ := by
  unfold WallData.Ql
  rw [show ((⟨0, s⟩ : ℂ) + (l.im : ℂ) * I) = ⟨0, s + l.im⟩ by apply Complex.ext <;> simp]

/-- Entries of `DT i` for `‖DT − I‖ ≤ η`. -/
theorem entries_I {A : ℂ →L[ℝ] ℂ} {η : ℝ} (hA : ‖A - ContinuousLinearMap.id ℝ ℂ‖ ≤ η) :
    |(A I).re| ≤ η ∧ |(A I).im - 1| ≤ η := by
  have h1 : ‖(A - ContinuousLinearMap.id ℝ ℂ) I‖ ≤ η := by
    refine ((A - _).le_opNorm I).trans ?_
    rw [Complex.norm_I, mul_one]; exact hA
  have hre := (Complex.abs_re_le_norm _).trans h1
  have him := (Complex.abs_im_le_norm _).trans h1
  simp only [sub_apply, ContinuousLinearMap.id_apply, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hre him
  exact ⟨hre, him⟩

/-- `|∂_{Y'} q₋| ≤ 0.051θ`. -/
theorem dq_minus (S : WallData) {u : ℂ} (hu : u ∈ S.PM.W) :
    |fderiv ℝ S.PM.q u I| ≤ 0.051 * S.θ := by
  obtain ⟨hz, -⟩ := S.PM.inv u hu
  obtain ⟨hr, hm⟩ := entries_I (S.hbd _ (wallRectInt_subset_wallRect _ _ hz)).1
  have hq := S.PM.dYq u hu
  have hδ := S.hδ
  have hθ1 := S.hθ1
  have hθ := S.hθ
  rw [abs_le] at hm
  have hm0 : 0.99 ≤ (fderiv ℝ S.Tm (S.PM.Ψ u) I).im := by linarith
  have habs : |fderiv ℝ S.PM.q u I| * (fderiv ℝ S.Tm (S.PM.Ψ u) I).im =
      |(fderiv ℝ S.Tm (S.PM.Ψ u) I).re| := by
    rw [← hq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (fderiv ℝ S.Tm (S.PM.Ψ u) I).im)]
  have := mul_le_mul_of_nonneg_left hm0 (abs_nonneg (fderiv ℝ S.PM.q u I))
  linarith

/-- `ς ∂_{Y'} q₊ ∈ [0.49θ, 4.02θ]`. -/
theorem dq_plus (S : WallData) {u : ℂ} (hu : u ∈ S.PP.W) :
    0.49 * S.θ ≤ S.ς * fderiv ℝ S.PP.q u I ∧ S.ς * fderiv ℝ S.PP.q u I ≤ 4.02 * S.θ := by
  obtain ⟨hz, -⟩ := S.PP.inv u hu
  have hz' := wallRectInt_subset_wallRect _ _ hz
  obtain ⟨hr, hm⟩ := entries_I (S.hbd _ hz').2.2.1
  have hς := S.hςbd _ hz'
  have hq := S.PP.dYq u hu
  have hθ1 := S.hθ1
  have hθ := S.hθ
  set m := (fderiv ℝ S.Tp (S.PP.Ψ u) I).im
  set r := (fderiv ℝ S.Tp (S.PP.Ψ u) I).re
  set c := fderiv ℝ S.PP.q u I
  rw [abs_le] at hm
  have hsr : S.ς * r ≤ 4 * S.θ := by
    have := le_abs_self (S.ς * r)
    rw [abs_sign_mul S.hς] at this
    linarith [(abs_le.1 hr).2, (abs_le.1 hr).1]
  have hdm : (S.ς * c) * m = S.ς * r := by rw [← hq]; ring
  have hθθ : S.θ * S.θ ≤ S.θ / 1000 := by nlinarith
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : 0 < (0.49 * S.θ - S.ς * c) * m := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra hlt
    push Not at hlt
    have h1 : 0 < (S.ς * c - 4.02 * S.θ) * m := mul_pos (by linarith) (by linarith)
    nlinarith

/-- The conclusion of one step from the core `y₀`: the lattice vector `p.1` and the next core
`p.2` (all the conjuncts of `CoreStep` except `p.2 ≤ L`, plus the step bounds). -/
def StepProp (S : WallData) (y₀ : ℝ) (p : ℂ × ℝ) : Prop :=
  p.1 ∈ triLattice S.ρ S.α ∧ 0.35 * S.D ≤ p.2 - y₀ ∧ p.2 - y₀ ≤ 16 * S.D ∧
    0.39 * S.D ≤ S.Yc p.2 - S.Yc y₀ ∧ S.Yc p.2 - S.Yc y₀ ≤ 15 * S.D ∧
    |p.1.im - (S.Tp ⟨0, y₀⟩ - S.Tm ⟨0, y₀⟩).im| ≤ S.ρ ∧
    (∫ t in S.Yc y₀..S.Yc p.2, S.Ql p.1 ⟨0, t⟩) = 0 ∧
    ∀ t ∈ Set.Icc (S.Yc y₀) (S.Yc p.2), |S.Ql p.1 ⟨0, t⟩| ≤ 80 * S.ρ

set_option maxHeartbeats 400000 in
/-- **One step of the core recursion.** -/
theorem step (S : WallData) {y₀ : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ ≤ S.L) :
    ∃ p : ℂ × ℝ, StepProp S y₀ p := by
  -- constants
  have hθ := S.hθ
  have hρ := S.hρ
  have hθ1 := S.hθ1
  have hδ := S.hδ
  have hδ0 := S.hδ0
  have hDpos : 0 < S.D := div_pos hρ hθ
  have hρD : S.ρ = S.θ * S.D := by unfold WallData.D; field_simp
  have ha : 100 * S.D ≤ S.a := S.ha
  have ha0 : 0 < S.a := by linarith
  have hρs : S.ρ ≤ S.D / 1000 := by rw [hρD]; nlinarith
  -- the point `v = (0, y₀)` and the values of `q₋, p₋, q₊` there
  have hv : (⟨0, y₀⟩ : ℂ) ∈ wallRectInt S.a S.L :=
    ⟨by simp [ha0], by simp only; linarith, by simp only; linarith⟩
  obtain ⟨hu0, hΨ0⟩ := S.PM.mem_of _ hv
  have hu0' : (⟨0, S.Yc y₀⟩ : ℂ) ∈ S.PM.W := hu0
  have hΨ0' : S.PM.Ψ ⟨0, S.Yc y₀⟩ = ⟨0, y₀⟩ := hΨ0
  obtain ⟨hg0Φ, hg0Ψ⟩ := S.PM.gen _ hu0'
  rw [hΨ0'] at hg0Φ hg0Ψ
  have hq0 : S.PM.q ⟨0, S.Yc y₀⟩ = (S.Tm ⟨0, y₀⟩).re := by
    have := congrArg Complex.re hg0Ψ; simpa [genΨ] using this
  have hp0 : S.Yc y₀ + S.PM.p ⟨0, S.Yc y₀⟩ = y₀ := by
    have := congrArg Complex.im hg0Φ; simpa [genΦ] using this
  obtain ⟨hw0, hΨw⟩ := S.PP.mem_of _ hv
  have hw0' : (⟨0, (S.Tp ⟨0, y₀⟩).im⟩ : ℂ) ∈ S.PP.W := hw0
  have hΨw' : S.PP.Ψ ⟨0, (S.Tp ⟨0, y₀⟩).im⟩ = ⟨0, y₀⟩ := hΨw
  have hqp : S.PP.q ⟨0, (S.Tp ⟨0, y₀⟩).im⟩ = (S.Tp ⟨0, y₀⟩).re := by
    have h := (S.PP.gen _ hw0').2
    rw [hΨw'] at h
    have := congrArg Complex.re h; simpa [genΨ] using this
  -- the lattice vector
  obtain ⟨l, hlL, hl⟩ := exists_triLattice_near S.ρ S.α S.hρ
    (S.Tp ⟨0, y₀⟩ - S.Tm ⟨0, y₀⟩ + ((2 * S.ς * S.ρ : ℝ) : ℂ))
  have hlre : |l.re - ((S.Tp ⟨0, y₀⟩).re - (S.Tm ⟨0, y₀⟩).re + 2 * S.ς * S.ρ)| ≤ S.ρ := by
    have := (Complex.abs_re_le_norm _).trans hl
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] using this
  have hlim : |l.im - ((S.Tp ⟨0, y₀⟩).im - S.Yc y₀)| ≤ S.ρ := by
    have := (Complex.abs_im_le_norm _).trans hl
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero] at this
    exact this
  set Y₀ := S.Yc y₀ with hY₀
  set Yp := (S.Tp ⟨0, y₀⟩).im with hYp
  set D := S.D with hD
  -- the domains
  have hWm : ∀ s, |s - Y₀| ≤ 49 * D → (⟨0, s⟩ : ℂ) ∈ S.PM.W := fun s hs =>
    mem_W S.PM S.hO S.hRO S.hCm (fun z hz => (S.hbd z hz).1) (by linarith) ha0 h0 h1
      (hs.trans (by linarith))
  have hWp : ∀ s, |s - Yp| ≤ 49 * D → (⟨0, s⟩ : ℂ) ∈ S.PP.W := fun s hs =>
    mem_W S.PP S.hO S.hRO S.hCp (fun z hz => (S.hbd z hz).2.2.1) (by linarith) ha0 h0 h1
      (hs.trans (by linarith))
  -- `f = ς Q_λ(0, ·)` and its derivative
  set f : ℝ → ℝ := fun s => S.ς * S.Ql l ⟨0, s⟩ with hf
  set f' : ℝ → ℝ := fun s =>
    S.ς * (fderiv ℝ S.PP.q ⟨0, s + l.im⟩ I - fderiv ℝ S.PM.q ⟨0, s⟩ I) with hf'
  have hfd : ∀ s, |s - Y₀| ≤ 17 * D →
      HasDerivAt f (f' s) s ∧ 0.42 * S.θ ≤ f' s ∧ f' s ≤ 4.6 * S.θ := by
    intro s hs
    have hm : (⟨0, s⟩ : ℂ) ∈ S.PM.W := hWm s (by linarith)
    have hp : (⟨0, s + l.im⟩ : ℂ) ∈ S.PP.W := hWp _ (by
      rw [abs_le] at hs hlim ⊢; constructor <;> linarith)
    have e1 := HasDerivAt.comp_add_const s l.im (line_hasDerivAt S.PP.isOpen S.PP.cq hp)
    have e2 := line_hasDerivAt S.PM.isOpen S.PM.cq hm
    have e := ((e1.sub_const l.re).sub e2).const_mul S.ς
    refine ⟨?_, ?_⟩
    · have hfe : f = fun s => S.ς * (S.PP.q ⟨0, s + l.im⟩ - l.re - S.PM.q ⟨0, s⟩) := by
        funext s; simp only [hf, Ql_line]
      rw [hfe]; exact e
    · have b1 := dq_plus S hp
      have b4 : |S.ς * fderiv ℝ S.PM.q ⟨0, s⟩ I| ≤ 0.051 * S.θ := by
        rw [abs_sign_mul S.hς]; exact dq_minus S hm
      have hsplit : f' s = S.ς * fderiv ℝ S.PP.q ⟨0, s + l.im⟩ I -
          S.ς * fderiv ℝ S.PM.q ⟨0, s⟩ I := by simp only [hf']; ring
      rw [abs_le] at b4
      rw [hsplit]; constructor <;> linarith [b1.1, b1.2]
  have hJ : ∀ x ∈ Set.Icc Y₀ (Y₀ + 15 * D), |x - Y₀| ≤ 17 * D := fun x hx => by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hflo : ∀ t ∈ Set.Icc Y₀ (Y₀ + 15 * D), 0.42 * S.θ * (t - Y₀) ≤ f t - f Y₀ := by
    intro t ht
    have := sub_le_sub_of_deriv (φ := fun x => x * (0.42 * S.θ)) (ψ := f)
      (φ' := fun _ => 0.42 * S.θ) (ψ' := f') ht.1
      (fun x _ => hasDerivAt_mul_const _) (fun x hx => (hfd x (hJ x ⟨hx.1, hx.2.trans ht.2⟩)).1)
      (fun x hx => (hfd x (hJ x ⟨hx.1, hx.2.trans ht.2⟩)).2.1)
    linarith
  have hfhi : ∀ t ∈ Set.Icc Y₀ (Y₀ + 15 * D), f t - f Y₀ ≤ 4.6 * S.θ * (t - Y₀) := by
    intro t ht
    have := sub_le_sub_of_deriv (φ := f) (ψ := fun x => x * (4.6 * S.θ))
      (φ' := f') (ψ' := fun _ => 4.6 * S.θ) ht.1
      (fun x hx => (hfd x (hJ x ⟨hx.1, hx.2.trans ht.2⟩)).1) (fun x _ => hasDerivAt_mul_const _)
      (fun x hx => (hfd x (hJ x ⟨hx.1, hx.2.trans ht.2⟩)).2.2)
    linarith
  -- the primitive `F(s) = ∫_{Y₀}^s f`
  have hU : ∀ x ∈ Set.Ioo (Y₀ - D) (Y₀ + 16 * D), |x - Y₀| ≤ 17 * D := fun x hx => by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hfc : ContinuousOn f (Set.Ioo (Y₀ - D) (Y₀ + 16 * D)) := fun x hx =>
    (hfd x (hU x hx)).1.continuousAt.continuousWithinAt
  set F : ℝ → ℝ := fun s => ∫ x in Y₀..s, f x with hF
  have hFd : ∀ s ∈ Set.Icc Y₀ (Y₀ + 15 * D), HasDerivAt F (f s) s := by
    intro s hs
    have hsU : s ∈ Set.Ioo (Y₀ - D) (Y₀ + 16 * D) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    show HasDerivAt (fun u => ∫ x in Y₀..u, f x) (f s) s
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hfc.mono
      rw [Set.uIcc_of_le hs.1]
      intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩
    · exact hfc.stronglyMeasurableAtFilter isOpen_Ioo s hsU
    · exact (hfd s (hU s hsU)).1.continuousAt
  have hF0 : F Y₀ = 0 := intervalIntegral.integral_same
  have hFhi : ∀ s ∈ Set.Icc Y₀ (Y₀ + 15 * D),
      F s ≤ f Y₀ * (s - Y₀) + 2.3 * S.θ * (s - Y₀) ^ 2 := by
    intro s hs
    have := sub_le_sub_of_deriv (φ := F)
      (ψ := fun x => f Y₀ * (x - Y₀) + 2.3 * S.θ * (x - Y₀) ^ 2)
      (φ' := f) (ψ' := fun x => f Y₀ + 2 * (2.3 * S.θ) * (x - Y₀)) hs.1
      (fun x hx => hFd x ⟨hx.1, hx.2.trans hs.2⟩) (fun x _ => hasDerivAt_quad _ _ _ x)
      (fun x hx => by have := hfhi x ⟨hx.1, hx.2.trans hs.2⟩; linarith)
    rw [hF0] at this
    linarith
  have hFlo : ∀ s ∈ Set.Icc Y₀ (Y₀ + 15 * D),
      f Y₀ * (s - Y₀) + 0.21 * S.θ * (s - Y₀) ^ 2 ≤ F s := by
    intro s hs
    have := sub_le_sub_of_deriv (ψ := F)
      (φ := fun x => f Y₀ * (x - Y₀) + 0.21 * S.θ * (x - Y₀) ^ 2)
      (ψ' := f) (φ' := fun x => f Y₀ + 2 * (0.21 * S.θ) * (x - Y₀)) hs.1
      (fun x _ => hasDerivAt_quad _ _ _ x) (fun x hx => hFd x ⟨hx.1, hx.2.trans hs.2⟩)
      (fun x hx => by have := hflo x ⟨hx.1, hx.2.trans hs.2⟩; linarith)
    rw [hF0] at this
    linarith
  -- the value `f(Y₀) = ς Q_λ(0, Y₀)`
  have hYl : |Y₀ + l.im - Yp| ≤ S.ρ := by
    have := hlim; rw [abs_le] at this ⊢; constructor <;> linarith
  have hlq : |S.PP.q ⟨0, Y₀ + l.im⟩ - S.PP.q ⟨0, Yp⟩| ≤ 4 * (4 * S.θ) * |Y₀ + l.im - Yp| :=
    line_lip S.PP.isOpen S.PP.cq hWp (fun u hu => (S.PP.bounds u hu).2.1)
      (by simp; positivity) (hYl.trans (by linarith))
  have hθρ : S.θ * S.ρ ≤ S.ρ / 1000 := by nlinarith
  have hlq' : |S.PP.q ⟨0, Y₀ + l.im⟩ - (S.Tp ⟨0, y₀⟩).re| ≤ 0.016 * S.ρ := by
    rw [← hqp]
    calc _ ≤ 4 * (4 * S.θ) * |Y₀ + l.im - Yp| := hlq
      _ ≤ 4 * (4 * S.θ) * S.ρ := mul_le_mul_of_nonneg_left hYl (by positivity)
      _ ≤ _ := by nlinarith
  have hf0 : f Y₀ = S.ς * (S.PP.q ⟨0, Y₀ + l.im⟩ - l.re - (S.Tm ⟨0, y₀⟩).re) := by
    simp only [hf, Ql_line, hq0]
  have hf0b : -3.1 * S.ρ ≤ f Y₀ ∧ f Y₀ ≤ -0.9 * S.ρ := by
    rw [hf0]
    rw [abs_le] at hlq' hlre
    rcases S.hς with h | h <;> rw [h] at hlre ⊢ <;> constructor <;> linarith
  -- the intermediate value theorem
  have hD39 : Y₀ + 0.39 * D ≤ Y₀ + 15 * D := by linarith
  have hFc : ContinuousOn F (Set.Icc (Y₀ + 0.39 * D) (Y₀ + 15 * D)) := fun x hx =>
    (hFd x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  have hθDD : 0 < S.θ * (D * D) := by positivity
  have hFa : F (Y₀ + 0.39 * D) ≤ 0 := by
    have := hFhi (Y₀ + 0.39 * D) ⟨by linarith, by linarith⟩
    have e1 : f Y₀ * (0.39 * D) ≤ -0.9 * S.ρ * (0.39 * D) :=
      mul_le_mul_of_nonneg_right hf0b.2 (by positivity)
    rw [hρD] at e1
    simp only [add_sub_cancel_left] at this
    linarith
  have hFb : 0 ≤ F (Y₀ + 15 * D) := by
    have := hFlo (Y₀ + 15 * D) ⟨by linarith, le_refl _⟩
    have e1 : -3.1 * S.ρ * (15 * D) ≤ f Y₀ * (15 * D) :=
      mul_le_mul_of_nonneg_right hf0b.1 (by positivity)
    rw [hρD] at e1
    simp only [add_sub_cancel_left] at this
    linarith
  obtain ⟨Y₁, hY₁, hFY₁⟩ := intermediate_value_Icc hD39 hFc ⟨hFa, hFb⟩
  have hint : (∫ t in Y₀..Y₁, S.Ql l ⟨0, t⟩) = 0 := by
    have h := hFY₁
    simp only [hF, hf, intervalIntegral.integral_const_mul] at h
    rcases S.hς with hs | hs <;> rw [hs] at h <;> linarith
  have hQb : ∀ t ∈ Set.Icc Y₀ Y₁, |S.Ql l ⟨0, t⟩| ≤ 80 * S.ρ := by
    intro t ht
    have htJ : t ∈ Set.Icc Y₀ (Y₀ + 15 * D) := ⟨ht.1, ht.2.trans hY₁.2⟩
    have e1 := hflo t htJ
    have e2 := hfhi t htJ
    have e3 : 4.6 * S.θ * (t - Y₀) ≤ 4.6 * S.θ * (15 * D) :=
      mul_le_mul_of_nonneg_left (by linarith [htJ.2]) (by positivity)
    have e4 : 0 ≤ 0.42 * S.θ * (t - Y₀) := mul_nonneg (by positivity) (by linarith [ht.1])
    rw [← abs_sign_mul S.hς]
    change |f t| ≤ _
    rw [abs_le]; constructor <;> nlinarith [hf0b]
  -- the next core `y₁ = im Ψ₋(0, Y₁)`
  have hu1 : (⟨0, Y₁⟩ : ℂ) ∈ S.PM.W :=
    hWm Y₁ (by rw [abs_le]; constructor <;> linarith [hY₁.1, hY₁.2])
  obtain ⟨-, hvm1⟩ := S.PM.inv _ hu1
  have hre1 : (S.PM.Ψ ⟨0, Y₁⟩).re = 0 := by
    have := congrArg Complex.re hvm1; simpa [vertMap] using this
  have him1 : (S.Tm (S.PM.Ψ ⟨0, Y₁⟩)).im = Y₁ := by
    have := congrArg Complex.im hvm1; simpa [vertMap] using this
  have hz1 : S.PM.Ψ ⟨0, Y₁⟩ = ⟨0, (S.PM.Ψ ⟨0, Y₁⟩).im⟩ := Complex.ext hre1 rfl
  have hYc1 : S.Yc (S.PM.Ψ ⟨0, Y₁⟩).im = Y₁ := by
    unfold WallData.Yc; rw [← hz1]; exact him1
  have hp1 : Y₁ + S.PM.p ⟨0, Y₁⟩ = (S.PM.Ψ ⟨0, Y₁⟩).im := by
    have := congrArg Complex.im (S.PM.gen _ hu1).1; simpa [genΦ] using this
  have hY10 : |Y₁ - Y₀| ≤ 15 * D := by rw [abs_le]; constructor <;> linarith [hY₁.1, hY₁.2]
  have hpl : |S.PM.p ⟨0, Y₁⟩ - S.PM.p ⟨0, Y₀⟩| ≤ 2 * S.δ * |Y₁ - Y₀| :=
    line_lip S.PM.isOpen S.PM.cp hWm (fun u hu => (S.PM.bounds u hu).1) (by simp; positivity)
      (hY10.trans (by linarith))
  have hδY : S.δ * |Y₁ - Y₀| ≤ (1 / 20000) * (15 * D) :=
    mul_le_mul (by linarith) hY10 (abs_nonneg _) (by norm_num)
  rw [abs_le] at hpl
  refine ⟨(l, (S.PM.Ψ ⟨0, Y₁⟩).im), ?_⟩
  unfold StepProp
  dsimp only
  rw [hYc1]
  refine ⟨hlL, by linarith [hY₁.1], by linarith [hY₁.2], by linarith [hY₁.1],
    by linarith [hY₁.2], ?_, hint, hQb⟩
  rw [Complex.sub_im]; exact hlim

/-- The step map of the recursion (junk `(0, y + D)` outside `[0, L]`). -/
def next (S : WallData) (y : ℝ) : ℂ × ℝ :=
  if h : 0 ≤ y ∧ y ≤ S.L then Classical.choose (step S h.1 h.2) else (0, y + S.D)

theorem next_spec (S : WallData) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ S.L) :
    StepProp S y (next S y) := by
  unfold next
  rw [dif_pos ⟨h0, h1⟩]
  exact Classical.choose_spec (step S h0 h1)

theorem next_incr (S : WallData) (y : ℝ) :
    0.35 * S.D ≤ (next S y).2 - y ∧ (next S y).2 - y ≤ 16 * S.D := by
  by_cases h : 0 ≤ y ∧ y ≤ S.L
  · have := next_spec S h.1 h.2
    unfold StepProp at this
    exact ⟨this.2.1, this.2.2.1⟩
  · have hD : 0 < S.D := div_pos S.hρ S.hθ
    unfold next
    rw [dif_neg h]
    simp only [add_sub_cancel_left]
    constructor <;> linarith

/-- The cores `y_i`. -/
def seq (S : WallData) : ℕ → ℝ
  | 0 => 0
  | i + 1 => (next S (seq S i)).2

theorem seq_succ (S : WallData) (i : ℕ) : seq S (i + 1) = (next S (seq S i)).2 := rfl

end Cores

open Cores in
/-- **W8: the cores.** -/
theorem exists_cores (S : WallData) : ∃ (n : ℕ) (y : ℕ → ℝ) (lam : ℕ → ℂ),
    y 0 = 0 ∧ y n ≤ S.L ∧ S.L - 16 * S.D ≤ y n ∧
      ∀ i, 1 ≤ i → i ≤ n →
        0.35 * S.D ≤ y i - y (i - 1) ∧ y i - y (i - 1) ≤ 16 * S.D ∧
        lam i ∈ triLattice S.ρ S.α ∧ S.CoreStep (y (i - 1)) (y i) (lam i) := by
  have hD : 0 < S.D := div_pos S.hρ S.hθ
  have hlow : ∀ i : ℕ, 0.35 * S.D * i ≤ seq S i := by
    intro i
    induction i with
    | zero => simp [seq]
    | succ k ih =>
      rw [seq_succ]
      push_cast
      linarith [(next_incr S (seq S k)).1]
  have hnn : ∀ i, 0 ≤ seq S i := fun i =>
    le_trans (by positivity) (hlow i)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, S.L < seq S k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (S.L / (0.35 * S.D))
    refine ⟨k, lt_of_lt_of_le ?_ (hlow k)⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  classical
  obtain ⟨N, hN, hNmin⟩ : ∃ N, S.L < seq S N ∧ ∀ i < N, seq S i ≤ S.L :=
    ⟨Nat.find (⟨k, hk⟩ : ∃ k, S.L < seq S k), Nat.find_spec (⟨k, hk⟩ : ∃ k, S.L < seq S k),
      fun i hi => not_lt.1 (Nat.find_min (⟨k, hk⟩ : ∃ k, S.L < seq S k) hi)⟩
  have hN0 : N ≠ 0 := by
    rintro rfl
    have : seq S 0 = 0 := rfl
    linarith [S.hL]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨n, seq S, fun i => (next S (seq S (i - 1))).1, rfl, hNmin n (by omega), ?_, ?_⟩
  · rw [seq_succ] at hN
    linarith [(next_incr S (seq S n)).2]
  · intro i hi1 hin
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hle : seq S j ≤ S.L := hNmin j (by omega)
    have hsp := next_spec S (hnn j) hle
    have hle1 : seq S (j + 1) ≤ S.L := hNmin (j + 1) (by omega)
    rw [seq_succ] at hle1 ⊢
    unfold StepProp at hsp
    obtain ⟨hlat, hA, hB, hC, hE, hF, hG, hH⟩ := hsp
    unfold WallData.CoreStep
    exact ⟨hA, hB, hlat, hnn j, hle1, hC, hE, hF, hG, hH⟩

end Paper3.SqrtUpper.W
