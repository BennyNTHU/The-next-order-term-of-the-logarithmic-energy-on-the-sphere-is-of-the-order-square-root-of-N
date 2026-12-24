import SqrtLimit.U.Strip.Plane
import SqrtLimit.U.Strip.ShiftLens
import SqrtUpper.A.AssemblyA

/-!
# Strips, part 4: one wall between the lattice of a window and the lattice of a square

`SWall`: the output of `NodeW` for the maps `T₋ z = z + t` (the lattice of the window is exact in the wall chart) and
`T₊ z = a · Ξ_G (ψ (z + s))`, where `a` turns the lattice of the chart of `G` by an angle in `[0.85m, 5.15m]` against the
one of the window. `θ = 1.4 m`.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-- The right map of a wall. -/
def Tpl (F G : Frame) (s a : ℂ) (z : ℂ) : ℂ := a * Tr.Tf F G (z + s)

/-- The output of `NodeW` for one window: cores `0 = y 0 < … < y n ≤ L`, lens `i` between `y i` and `y (i+1)`. -/
structure SWall (A θ L C₃ C₄ s₀ : ℝ) (F G : Frame) (s a t : ℂ) where
  n : ℕ
  y : ℕ → ℝ
  lam : Fin n → ℂ
  lens : Fin n → Lens (rhoOf A) (rhoOf A / θ) C₃ C₄ 0 0 s₀
  y_zero : y 0 = 0
  y_n : y n ≤ L
  y_end : L - 16 * (rhoOf A / θ) ≤ y n
  y₀_eq : ∀ i, (lens i).y₀ = y i
  y₁_eq : ∀ i, (lens i).y₁ = y (i + 1)
  gap_ge : ∀ i < n, 0.35 * (rhoOf A / θ) ≤ y (i + 1) - y i
  gap_le : ∀ i < n, y (i + 1) - y i ≤ 16 * (rhoOf A / θ)
  lam_lat : ∀ i, IsLat A (conj a * lam i)
  glue_left : ∀ i, ∀ z ∈ (lens i).V, z.re ≤ -((lens i).w z) / 8 → (lens i).T z = z + t
  glue_right : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z / 8 ≤ z.re → (lens i).T z = Tpl F G s a z - lam i
  w_le : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z ≤ 2 * gapDist (y i) (y (i + 1)) z.im

/-- The rotation by `−d`, `0.85 m ≤ d ≤ 5.15 m`. -/
theorem rot_bounds' {d m : ℝ} (hm : m ≤ 1 / 100) (h1 : 17 / 20 * m ≤ d) (h2 : d ≤ 103 / 20 * m) (h0 : 0 < m) :
    ‖Complex.exp (-(d : ℂ) * Complex.I) - 1‖ ≤ 103 / 20 * m ∧
      4 / 5 * m ≤ |(Complex.exp (-(d : ℂ) * Complex.I) * Complex.I).re| := by
  have hd : 0 < d := by linarith
  constructor
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -d)
    rw [show Complex.I * ((-d : ℝ) : ℂ) = -(d : ℂ) * Complex.I by push_cast; ring] at h
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hd] at h
    exact h.trans h2
  · have e : (Complex.exp (-(d : ℂ) * Complex.I) * Complex.I).re = sin d := by
      rw [show -(d : ℂ) * Complex.I = ((-d : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      simp
    rw [e]
    have := Real.sin_gt_sub_cube hd
    have h5 : d ^ 2 ≤ 1 / 100 := by nlinarith
    have h4 : d ^ 3 ≤ d * (1 / 100) := by
      rw [pow_succ' d 2]; exact mul_le_mul_of_nonneg_left h5 hd.le
    refine le_trans ?_ (le_abs_self _)
    linarith

theorem exists_swall {s₀ θs C₃ C₄ : ℝ} (hW : NodeWAt s₀ θs C₃ C₄) {K : ℝ}
    (hK : ∀ (α β γ : ℝ) (z : ℂ), α ^ 2 + β ^ 2 + γ ^ 2 = 1 → |z.re| ≤ 1 / 2 → |z.im| ≤ 1 →
      |Tr.fg α β γ z.re z.im| ≤ 1 / 2 →
      DifferentiableAt ℝ (Tr.Gmap α β γ) z ∧ ‖fderiv ℝ (Tr.Gmap α β γ) z‖ ≤ K)
    {A : ℝ} (hA : 0 < A) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 200) (hθ : 7 / 5 * m ≤ θs)
    {L : ℝ} (hL : 0 ≤ L) {F G : Frame} {r : ℝ} (hr : r ≤ 1 / 40) (hu : ‖G.u - F.u‖ ≤ r) (hrm : 1296 * r ^ 2 ≤ m / 20)
    {s a t : ℂ} (ha : ‖a‖ = 1)
    (hrect : ∀ z ∈ wallRect (100 * (rhoOf A / (7 / 5 * m))) L, |(z + s).re| ≤ r ^ 2 ∧ |(z + s).im| ≤ r)
    (hKρ : K ≤ (7 / 5 * m) ^ 2 / rhoOf A)
    {d : ℝ} (hd1 : 17 / 20 * m ≤ d) (hd2 : d ≤ 103 / 20 * m)
    (hrot : a * conj (zt F G) = Complex.exp (-(d : ℂ) * Complex.I) * (‖zt F G‖ : ℂ)) :
    Nonempty (SWall A (7 / 5 * m) L C₃ C₄ s₀ F G s a t) := by
  have hρ := P1.rhoOf_pos hA
  set ρ := rhoOf A with hρdef
  set θ := 7 / 5 * m with hθdef
  have hθ0 : 0 < θ := by positivity
  obtain ⟨hr1, hr2⟩ := rot_bounds' (by linarith) hd1 hd2 hm
  have hexp : ‖Complex.exp (-(d : ℂ) * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-d); push_cast at this; exact this
  have hw : |⟪G.w, F.u⟫_ℝ| ≤ r := (Hol.abs_inner_w_le G F.u).trans ((norm_sub_rev _ _).trans_le hu)
  set f : ℂ → ℂ := fun ζ => a * Tr.Tf F G ζ with hf
  have eTp : Tpl F G s a = fun z => f (z + s) := rfl
  have eD : ∀ z, fderiv ℝ (Tpl F G s a) z = fderiv ℝ f (z + s) := fun z => by
    rw [eTp]; exact fderiv_comp_add_right s
  have eD2 : ∀ z, fderiv ℝ (fderiv ℝ (Tpl F G s a)) z = fderiv ℝ (fderiv ℝ f) (z + s) := fun z => by
    rw [show fderiv ℝ (Tpl F G s a) = fun z => fderiv ℝ f (z + s) from funext eD]
    exact fderiv_comp_add_right s
  set Tm : ℂ → ℂ := fun z => z + t with hTm
  have dTm : ∀ z, fderiv ℝ Tm z = ContinuousLinearMap.id ℝ ℂ := fun z => by
    rw [hTm, fderiv_add_const]; exact fderiv_fun_id
  have d2Tm : ∀ z, fderiv ℝ (fderiv ℝ Tm) z = 0 := fun z => by
    rw [show fderiv ℝ Tm = fun _ => ContinuousLinearMap.id ℝ ℂ from funext dTm]; simp
  have hO : ∃ O : Set ℂ, IsOpen O ∧ wallRect (100 * (ρ / θ)) L ⊆ O ∧ ContDiffOn ℝ 2 Tm O ∧
      ContDiffOn ℝ 2 (Tpl F G s a) O ∧ ∀ z ∈ O, LinearMap.det (fderiv ℝ Tm z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ (Tpl F G s a) z).toLinearMap = 1 := by
    refine ⟨{z | |(z + s).re| < 1 / 2 ∧ 0 < ⟪wallChart F (z + s), G.u⟫_ℝ}, ?_, ?_, ?_, ?_, ?_⟩
    · have hcΨ : Continuous fun z : ℂ => wallChart F (z + s) := by
        unfold wallChart Frame.Ψ rad; fun_prop
      have hcr : Continuous fun z : ℂ => |(z + s).re| := by fun_prop
      have o2 : IsOpen {z : ℂ | 0 < ⟪wallChart F (z + s), G.u⟫_ℝ} :=
        isOpen_lt continuous_const (hcΨ.inner continuous_const)
      exact (isOpen_lt hcr continuous_const).inter o2
    · intro z hz
      obtain ⟨hx, hy⟩ := hrect z hz
      have hr0 : 0 ≤ r := (norm_nonneg _).trans hu
      exact ⟨by nlinarith, (Tr.near hr hu hx hy).1⟩
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · rintro z ⟨hz, hl⟩
      have h1 : ContDiffAt ℝ 2 f (z + s) :=
        contDiffAt_const.mul (Tr.contDiffAt_Tf F G (by linarith) hl)
      exact (h1.comp z (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
    · rintro z ⟨hz, hl⟩
      refine ⟨?_, ?_⟩
      · rw [dTm]; exact LinearMap.det_id
      · rw [eD]; exact Tr.det_cT ha (by linarith) hl
  have hest : ∀ z ∈ wallRect (100 * (ρ / θ)) L,
      ‖fderiv ℝ Tm z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 0 ∧ ‖fderiv ℝ (fderiv ℝ Tm) z‖ ≤ 0 ∧
      ‖fderiv ℝ (Tpl F G s a) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 4 * θ ∧
      θ / 2 ≤ |(fderiv ℝ (Tpl F G s a) z Complex.I).re| ∧
      ‖fderiv ℝ (fderiv ℝ (Tpl F G s a)) z‖ ≤ θ ^ 2 / ρ := by
    intro z hz
    obtain ⟨hx, hy⟩ := hrect z hz
    set E := Complex.exp (-(d : ℂ) * Complex.I) with hE
    have b2 : ‖fderiv ℝ f (z + s) - E • ContinuousLinearMap.id ℝ ℂ‖ ≤ m / 20 :=
      (Tr.first_order hr hu hw hx hy ha hexp hrot).trans hrm
    refine ⟨by rw [dTm, sub_self]; exact norm_zero.le, ?_, ?_, ?_, ?_⟩
    · rw [d2Tm]
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_
      rw [zero_mul]; exact le_of_eq norm_zero
    · rw [eD]
      have h1 : ‖E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ‖ ≤ 103 / 20 * m := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have : (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ) v = (E - 1) * v := by
          simp; ring
        rw [this, norm_mul]
        exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
      have h2 := norm_add_le (fderiv ℝ f (z + s) - E • ContinuousLinearMap.id ℝ ℂ)
        (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ)
      rw [sub_add_sub_cancel] at h2
      linarith
    · rw [eD]
      have h1 := (fderiv ℝ f (z + s) - E • ContinuousLinearMap.id ℝ ℂ).le_opNorm Complex.I
      have h3 : (fderiv ℝ f (z + s) - E • ContinuousLinearMap.id ℝ ℂ) Complex.I =
          fderiv ℝ f (z + s) Complex.I - E * Complex.I := by simp
      rw [h3, Complex.norm_I, mul_one] at h1
      have h4 := Complex.abs_re_le_norm (fderiv ℝ f (z + s) Complex.I - E * Complex.I)
      rw [Complex.sub_re, abs_sub_comm] at h4
      have h5 := abs_sub_abs_le_abs_sub (E * Complex.I).re (fderiv ℝ f (z + s) Complex.I).re
      linarith
    · rw [eD2]
      exact (Tr.second_order hK hr hu hx hy ha).trans hKρ
  obtain ⟨n, y, lam, V, T, w, hy0, hyn, hyend, hall⟩ :=
    hW ρ (Complex.arg (conj (conj a))) θ L (100 * (ρ / θ)) 0 0 Tm (Tpl F G s a) hρ hθ0 hθ hL le_rfl le_rfl
      (by positivity) (by positivity) hO hest
  have hs : ∀ i : Fin n, 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := fun i => ⟨by omega, i.isLt⟩
  have hpt := fun i : Fin n => hall (i + 1) (hs i).1 (hs i).2
  simp only [Nat.add_sub_cancel] at hpt
  have hD : 0 < ρ / θ := div_pos hρ hθ0
  exact ⟨{
    n := n
    y := y
    lam := fun i => lam (i + 1)
    lens := fun i =>
      { y₀ := y i
        y₁ := y (i + 1)
        V := V (i + 1)
        T := T (i + 1)
        w := w (i + 1)
        lt := by linarith [(hpt i).1]
        span := (hpt i).2.1
        isOpen := (hpt i).2.2.2.1
        sub := (hpt i).2.2.2.2.1
        cdT := (hpt i).2.2.2.2.2.2.1
        cdw := (hpt i).2.2.2.2.2.2.2.1
        det := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).1
        wlo := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.1
        dw := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.1
        dT := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.1
        dTs := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.2.1
        d2T := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.2.2 }
    y_zero := hy0
    y_n := hyn
    y_end := hyend
    y₀_eq := fun _ => rfl
    y₁_eq := fun _ => rfl
    gap_ge := fun i hi => (hpt ⟨i, hi⟩).1
    gap_le := fun i hi => (hpt ⟨i, hi⟩).2.1
    lam_lat := fun i => isLat_of_tri (by rw [Complex.norm_conj, ha]) (hpt i).2.2.1
    glue_left := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.1
    glue_right := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.1
    w_le := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.1 }⟩

namespace SWall

variable {A θ L C₃ C₄ s₀ : ℝ} {F G : Frame} {s a t : ℂ} (S : SWall A θ L C₃ C₄ s₀ F G s a t)

theorem y_mono (hD : 0 < rhoOf A / θ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ S.n) : S.y i ≤ S.y k := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k _ ih => linarith [S.gap_ge k (by omega), ih (by omega)]

/-- The number of lenses. -/
theorem n_le : 0.35 * (rhoOf A / θ) * S.n ≤ L := by
  have h : ∀ k ≤ S.n, 0.35 * (rhoOf A / θ) * k ≤ S.y k := by
    intro k hk
    induction k with
    | zero => simp [S.y_zero]
    | succ k ih => have h1 := ih (by omega); have h2 := S.gap_ge k (by omega); push_cast; linarith
  exact (h _ le_rfl).trans S.y_n

theorem y_range (hD : 0 < rhoOf A / θ) {k : ℕ} (hk : k ≤ S.n) : 0 ≤ S.y k ∧ S.y k ≤ L :=
  ⟨S.y_zero ▸ S.y_mono hD (Nat.zero_le k) hk, (S.y_mono hD hk le_rfl).trans S.y_n⟩

end SWall

end Paper3.SqrtLimit.U.StripAux
