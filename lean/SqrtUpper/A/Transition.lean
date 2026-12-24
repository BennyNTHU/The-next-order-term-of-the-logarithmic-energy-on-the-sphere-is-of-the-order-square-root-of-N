import SqrtUpper.A.TransitionLocal

/-!
# Node A, part 4b: the transition maps of a wall, and `WallHyps`

`wallHyps_of`: the hypotheses of `NodeW` for `Tm, Tp` (`WallHyps`) follow from the position of the
two square frames relative to the wall (`FrameNear B`) and from the holonomy lemma (`HolonomyStmt`). The
analysis (closed form of `DTq`, determinant, bounds) is in `A/TransitionLocal.lean`.
-/

noncomputable section

open Real Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A

open SphericalLogEnergy P1 A3

/-- The frames of the two squares of a wall are `O(2^{−J})`-close to the wall frame at `v₁`. -/
def FrameNear (B : ℝ) : Prop :=
  ∃ J₀ : ℕ, ∀ (C' : ℝ) (J : ℕ), J₀ ≤ J → ∀ e : Edge J, ∀ q, (q = e.left ∨ q = e.right) →
    ‖(frameOf C' J q).u - e.v1‖ ≤ B * (1 / 2 : ℝ) ^ J ∧
    |⟪(frameOf C' J q).w, e.v1⟫_ℝ| ≤ B * (1 / 2 : ℝ) ^ J ∧ e.len ≤ B * (1 / 2 : ℝ) ^ J

/-- The misorientation `d` of a wall. -/
def HolonomyStmt : Prop :=
  ∃ (C₁ : ℝ) (J₀ : ℕ), 1 ≤ C₁ ∧ ∀ C' : ℝ, 1 ≤ C' → ∀ J : ℕ, J₀ ≤ J → ∀ e : Edge J,
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * C' * (1 / 4) ^ e.level| ≤ (C' / 3 + C₁) * (1 / 4) ^ e.level ∧
      zeta C' e.right e * (‖zeta C' e.left e‖ : ℂ) =
        Complex.exp ((d : ℂ) * Complex.I) * zeta C' e.left e * (‖zeta C' e.right e‖ : ℂ)

namespace Tr

/-! ### One square, rotated by a unit number `c` -/

theorem norm_mulL_le {c : ℂ} (hc : ‖c‖ = 1) : ‖mulL c‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [hc]

/-- `(α, β, γ)`: `Gmap` for the frames `E, F`. -/
def GF (E F : Frame) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Gmap ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ z

theorem coord_sq (E F : Frame) :
    ⟪F.w, E.u⟫_ℝ ^ 2 + ⟪F.w, E.v⟫_ℝ ^ 2 + ⟪F.w, E.w⟫_ℝ ^ 2 = 1 := by
  have h : ‖F.w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, F.ww]
  exact sum_sq (by nlinarith [norm_nonneg F.w])

/-- `|ζ| = 1 + O(α²)`. -/
theorem norm_zeta_near {α β γ t : ℝ} (hn : α ^ 2 + β ^ 2 + γ ^ 2 = 1) (hα : |α| ≤ t) :
    |‖(⟨β, γ⟩ : ℂ)‖ - 1| ≤ t ^ 2 := by
  have h1 : ‖(⟨β, γ⟩ : ℂ)‖ ^ 2 = 1 - α ^ 2 := by rw [normSq_eq]; linarith
  have h2 : α ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have h0 := norm_nonneg (⟨β, γ⟩ : ℂ)
  have h3 : ‖(⟨β, γ⟩ : ℂ)‖ ≤ 1 := by nlinarith [sq_nonneg α]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]

section
variable {E F : Frame} {c z : ℂ}

theorem hasFDerivAt_cT (hz : |z.re| < 1) (hu : 0 < ⟪wallChart E z, F.u⟫_ℝ) :
    HasFDerivAt (fun ζ => c * Tf E F ζ) ((mulL c).comp (GF E F z)) z :=
  (hasFDerivAt_mul c (Tf E F z)).comp z (hasFDerivAt_Tf E F hz hu)

theorem fg_sq_lt (hz : |z.re| < 1) (hu : 0 < ⟪wallChart E z, F.u⟫_ℝ) :
    fg ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ z.re z.im ^ 2 < 1 := by
  rw [← inner_wall]
  have h := sum_sq (F := F) (norm_wall E hz)
  nlinarith [sq_nonneg ⟪wallChart E z, F.v⟫_ℝ, pow_pos hu 2]

theorem det_cT (hc : ‖c‖ = 1) (hz : |z.re| < 1) (hu : 0 < ⟪wallChart E z, F.u⟫_ℝ) :
    LinearMap.det (fderiv ℝ (fun ζ => c * Tf E F ζ) z).toLinearMap = 1 := by
  rw [(hasFDerivAt_cT hz hu).fderiv, det_eq]
  have h1 := det_Gmap (coord_sq E F) hz (fg_sq_lt hz hu)
  rw [det_eq] at h1
  have h2 : c.re ^ 2 + c.im ^ 2 = 1 := by rw [← normSq_eq, hc, one_pow]
  simp only [ContinuousLinearMap.comp_apply, mulL_apply, Complex.mul_re, Complex.mul_im]
  change _ * _ - _ * _ = (1 : ℝ) at h1
  unfold GF
  linear_combination (c.re ^ 2 + c.im ^ 2) * h1 + h2

/-- The points of the rectangle see `F.u` in front, and `|g| ≤ 4s`. -/
theorem near {s : ℝ} (hs : s ≤ 1 / 40) (hF : ‖F.u - E.u‖ ≤ s) (hx : |z.re| ≤ s ^ 2)
    (hy : |z.im| ≤ s) : 0 < ⟪wallChart E z, F.u⟫_ℝ ∧
      |fg ⟪F.w, E.u⟫_ℝ ⟪F.w, E.v⟫_ℝ ⟪F.w, E.w⟫_ℝ z.re z.im| ≤ 4 * s := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hy
  have hs2 : s ^ 2 ≤ s / 40 := by nlinarith
  have h0 : E.Ψ 0 = E.u := by simp [Frame.Ψ, rad]
  have h1 := E.lipschitz_Ψ (z := -Complex.I * z) (z' := 0)
    (by rw [negI_im, abs_neg]; linarith) (by simp)
  rw [h0, sub_zero, show ‖-Complex.I * z‖ = ‖z‖ by simp] at h1
  have h2 := Complex.norm_le_abs_re_add_abs_im z
  have h3 : ‖wallChart E z - F.u‖ ≤ 4 * s := by
    have := norm_sub_le_norm_sub_add_norm_sub (wallChart E z) E.u F.u
    rw [norm_sub_rev E.u F.u] at this
    change ‖wallChart E z - E.u‖ ≤ _ at h1
    linarith
  have nu : ‖F.u‖ = 1 := by
    have h : ‖F.u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, F.uu]
    nlinarith [norm_nonneg F.u]
  have nw : ‖F.w‖ = 1 := by
    have h : ‖F.w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, F.ww]
    nlinarith [norm_nonneg F.w]
  constructor
  · have h4 := abs_real_inner_le_norm (wallChart E z - F.u) F.u
    rw [inner_sub_left, F.uu, nu, mul_one] at h4
    linarith [(abs_le.mp h4).1]
  · have h4 := abs_real_inner_le_norm (wallChart E z - F.u) F.w
    rw [inner_sub_left, F.uw, nw, mul_one, sub_zero] at h4
    rw [← inner_wall]; exact h4.trans h3

/-- First order: `D(c Tf) = κ + O(s²)` as soon as `c conj ζ = κ|ζ|`. -/
theorem first_order {s : ℝ} (hs : s ≤ 1 / 40) (hF : ‖F.u - E.u‖ ≤ s) (hα : |⟪F.w, E.u⟫_ℝ| ≤ s)
    (hx : |z.re| ≤ s ^ 2) (hy : |z.im| ≤ s) (hc : ‖c‖ = 1) {κ : ℂ} (hκ : ‖κ‖ = 1)
    (h : c * conj (⟨⟪F.w, E.v⟫_ℝ, ⟪F.w, E.w⟫_ℝ⟩ : ℂ) =
      κ * (‖(⟨⟪F.w, E.v⟫_ℝ, ⟪F.w, E.w⟫_ℝ⟩ : ℂ)‖ : ℂ)) :
    ‖fderiv ℝ (fun ζ => c * Tf E F ζ) z - κ • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1296 * s ^ 2 := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hy
  obtain ⟨hu, hg⟩ := near hs hF hx hy
  have hz : |z.re| < 1 := by nlinarith
  have hn := coord_sq E F
  have hG := Gmap_approx (t := 4 * s) hn (by linarith) (by nlinarith) (by linarith)
    (by linarith) hg
  have hN := norm_zeta_near hn hα
  set β := ⟪F.w, E.v⟫_ℝ
  set γ := ⟪F.w, E.w⟫_ℝ
  rw [(hasFDerivAt_cT hz hu).fderiv]
  have e : (mulL c).comp (GF E F z) - κ • ContinuousLinearMap.id ℝ ℂ =
      (mulL c).comp (GF E F z - mulL ⟨β, -γ⟩) +
        mulL (κ * ((‖(⟨β, γ⟩ : ℂ)‖ - 1 : ℝ) : ℂ)) := by
    have hcj : conj (⟨β, γ⟩ : ℂ) = ⟨β, -γ⟩ := rfl
    rw [hcj] at h
    ext1 v
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, mulL_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast
    linear_combination v * h
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(mulL c).comp (GF E F z - mulL ⟨β, -γ⟩)‖ ≤ 80 * (4 * s) ^ 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (norm_mulL_le hc) hG (norm_nonneg _) zero_le_one
    rwa [one_mul] at this
  have h2 : ‖mulL (κ * ((‖(⟨β, γ⟩ : ℂ)‖ - 1 : ℝ) : ℂ))‖ ≤ s ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s) fun v => ?_
    rw [mulL_apply, norm_mul, norm_mul, hκ, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  nlinarith [sq_nonneg s]

/-- Second order. -/
theorem second_order {s K : ℝ} (hK : ∀ (α β γ : ℝ) (z : ℂ),
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 → |z.re| ≤ 1 / 2 → |z.im| ≤ 1 → |fg α β γ z.re z.im| ≤ 1 / 2 →
      DifferentiableAt ℝ (Gmap α β γ) z ∧ ‖fderiv ℝ (Gmap α β γ) z‖ ≤ K)
    (hs : s ≤ 1 / 40) (hF : ‖F.u - E.u‖ ≤ s) (hx : |z.re| ≤ s ^ 2) (hy : |z.im| ≤ s)
    (hc : ‖c‖ = 1) : ‖fderiv ℝ (fderiv ℝ (fun ζ => c * Tf E F ζ)) z‖ ≤ K := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hy
  obtain ⟨hu, hg⟩ := near hs hF hx hy
  have hz : |z.re| < 1 := by nlinarith
  obtain ⟨hd, hb⟩ := hK _ _ _ z (coord_sq E F) (by nlinarith) (by linarith) (by linarith)
  have hcont : ContinuousAt (fun ζ => ⟪wallChart E ζ, F.u⟫_ℝ) z :=
    (hasFDerivAt_wall E hz).continuousAt.inner continuousAt_const
  have hre : ContinuousAt (fun ζ : ℂ => |ζ.re|) z := (by fun_prop : Continuous _).continuousAt
  have hev : fderiv ℝ (fun ζ => c * Tf E F ζ) =ᶠ[nhds z] fun ζ => (mulL c).comp (GF E F ζ) := by
    filter_upwards [hre.eventually (gt_mem_nhds hz), hcont.eventually (lt_mem_nhds hu)] with ζ h1 h2
    exact (hasFDerivAt_cT h1 h2).fderiv
  set Λ : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (mulL c) with hΛ
  have hΛ1 : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    refine (ContinuousLinearMap.opNorm_comp_le (mulL c) M).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_mulL_le hc) (norm_nonneg _)
  have hD : HasFDerivAt (fun ζ => (mulL c).comp (GF E F ζ))
      (Λ.comp (fderiv ℝ (GF E F) z)) z := Λ.hasFDerivAt.comp z hd.hasFDerivAt
  rw [hev.fderiv_eq, hD.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hb' : ‖fderiv ℝ (GF E F) z‖ ≤ K := hb
  have := mul_le_mul_of_nonneg_right hΛ1 (norm_nonneg (fderiv ℝ (GF E F) z))
  rw [one_mul] at this
  exact this.trans hb'

end

/-! ### The rotation parts -/

theorem conj_ωe_mul {C' : ℝ} {J : ℕ} (e : Edge J) (h0 : zeta C' e.left e ≠ 0) :
    conj (ωe C' e) = zeta C' e.left e / (‖zeta C' e.left e‖ : ℂ) := by
  rw [ωe, if_neg h0, map_div₀, Complex.conj_conj, Complex.conj_ofReal]

theorem conj_mul_self' (a : ℂ) : a * conj a = (‖a‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

theorem left_rot {C' : ℝ} {J : ℕ} (e : Edge J) (h0 : zeta C' e.left e ≠ 0) :
    conj (ωe C' e) * conj (zeta C' e.left e) = 1 * (‖zeta C' e.left e‖ : ℂ) := by
  have h1 : (‖zeta C' e.left e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  rw [conj_ωe_mul e h0, div_mul_eq_mul_div, conj_mul_self']
  field_simp

theorem right_rot {C' d : ℝ} {J : ℕ} (e : Edge J) (h0 : zeta C' e.left e ≠ 0)
    (h : zeta C' e.right e * (‖zeta C' e.left e‖ : ℂ) =
      Complex.exp ((d : ℂ) * Complex.I) * zeta C' e.left e * (‖zeta C' e.right e‖ : ℂ)) :
    conj (ωe C' e) * conj (zeta C' e.right e) =
      Complex.exp (-(d : ℂ) * Complex.I) * (‖zeta C' e.right e‖ : ℂ) := by
  have h1 : (‖zeta C' e.left e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have h2 := congrArg conj h
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I] at h2
  rw [show (d : ℂ) * -Complex.I = -(d : ℂ) * Complex.I by ring] at h2
  have h3 := conj_mul_self' (zeta C' e.left e)
  rw [conj_ωe_mul e h0, div_mul_eq_mul_div, div_eq_iff h1]
  have h4 : (zeta C' e.left e * conj (zeta C' e.right e)) * (‖zeta C' e.left e‖ : ℂ) =
      (Complex.exp (-(d : ℂ) * Complex.I) * (‖zeta C' e.right e‖ : ℂ) *
        (‖zeta C' e.left e‖ : ℂ)) * (‖zeta C' e.left e‖ : ℂ) := by
    linear_combination zeta C' e.left e * h2 +
      Complex.exp (-(d : ℂ) * Complex.I) * (‖zeta C' e.right e‖ : ℂ) * h3
  exact mul_right_cancel₀ h1 h4

/-- The half width of the rectangle: `100ρ/θ ≤ 3200 ε²`. -/
theorem width_le {C' : ℝ} (hC : 1 ≤ C') {J : ℕ} (e : Edge J) {θ ρ : ℝ}
    (hθ : θ = C' / 2 * (1 / 4) ^ e.level) (hρ : ρ ≤ 16 * ((1 / 2 : ℝ) ^ J) ^ 4) :
    100 * (ρ / θ) ≤ 3200 * ((1 / 2 : ℝ) ^ J) ^ 2 := by
  have h1 : ((1 / 2 : ℝ) ^ J) ^ 2 ≤ (1 / 4) ^ e.level := by
    rw [← pow_mul, mul_comm, pow_mul, show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
  set ε : ℝ := (1 / 2 : ℝ) ^ J
  have hε : 0 < ε := by positivity
  have hθ1 : ε ^ 2 / 2 ≤ θ := by
    rw [hθ]
    have := mul_le_mul hC h1 (by positivity) (by linarith)
    linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ1
  rw [← mul_div_assoc, div_le_iff₀ hθ0]
  have := mul_le_mul_of_nonneg_left hθ1 (by positivity : 0 ≤ 3200 * ε ^ 2)
  nlinarith

end Tr

open Tr

/-- **`WallHyps` from the holonomy lemma.** -/
theorem wallHyps_of {B : ℝ} (h1 : FrameNear B) (h2 : HolonomyStmt) : WallHyps := by
  obtain ⟨J₁, hN⟩ := h1
  obtain ⟨C₁, J₂, hC₁, hH⟩ := h2
  obtain ⟨K₂, hK₂, hK⟩ := exists_second_bound
  set K₀ : ℝ := 3200 + |B| with hK₀
  have hB := abs_nonneg B
  obtain ⟨J₃, hJ₃⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (40 * K₀) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨C₁, K₂ + 1296 * K₀ ^ 2, max J₁ (max J₂ J₃), hC₁, by nlinarith [sq_nonneg K₀],
    fun C' hC J hJ e θ hθ _ ρ _ hρ => ?_⟩
  have hJ1 : J₁ ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : J₂ ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have hJ3 : J₃ ≤ J := ((le_max_right _ _).trans (le_max_right _ _)).trans hJ
  have ha := width_le hC e hθ hρ
  have hε1 : (1 / 2 : ℝ) ^ J < 1 / (40 * K₀) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ3) hJ₃
  obtain ⟨ul, wl, hlen⟩ := hN C' J hJ1 e e.left (Or.inl rfl)
  obtain ⟨ur, wr, -⟩ := hN C' J hJ1 e e.right (Or.inr rfl)
  set ε : ℝ := (1 / 2 : ℝ) ^ J with hε
  have hε0 : 0 < ε := by positivity
  set s : ℝ := K₀ * ε with hsdef
  have hs : s ≤ 1 / 40 := by
    rw [lt_div_iff₀ (by positivity)] at hε1; rw [hsdef]; linarith
  have hεs : 3200 * ε ≤ s := by rw [hsdef]; nlinarith
  have hBs : B * ε ≤ s := by rw [hsdef]; nlinarith [le_abs_self B]
  have hε2 : ε ≤ 1 := by linarith
  have ha2 : 3200 * ε ^ 2 ≤ s ^ 2 := by nlinarith
  set a := 100 * (ρ / θ) with hadef
  have hrect : ∀ z ∈ wallRect a e.len, |z.re| ≤ s ^ 2 ∧ |z.im| ≤ s := by
    rintro z ⟨hx, hy1, hy2⟩
    have h3 : 3200 * ε ^ 2 ≤ 3200 * ε := by nlinarith
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, ?_⟩⟩
    have : B * ε ≤ |B| * ε := mul_le_mul_of_nonneg_right (le_abs_self B) hε0.le
    rw [hsdef, hK₀]; linarith
  replace ul := ul.trans hBs
  replace wl := wl.trans hBs
  replace ur := ur.trans hBs
  replace wr := wr.trans hBs
  set Fl := frameOf C' J e.left with hFl
  set Fr := frameOf C' J e.right with hFr
  have hc : ‖conj (ωe C' e)‖ = 1 := by rw [Complex.norm_conj, norm_ωe]
  have hzl0 : zeta C' e.left e ≠ 0 := by
    intro h0
    have h4 := norm_zeta_near (coord_sq e.frame Fl) wl
    change |‖zeta C' e.left e‖ - 1| ≤ _ at h4
    rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at h4
    nlinarith [(abs_nonneg _).trans wl]
  have eTm : Tm C' e = fun ζ => conj (ωe C' e) * Tf e.frame Fl ζ := rfl
  have eTp : Tp C' e = fun ζ => conj (ωe C' e) * Tf e.frame Fr ζ := rfl
  have hs1 : s ^ 2 < 1 / 2 := by nlinarith [(abs_nonneg _).trans wl]
  refine ⟨⟨{z | |z.re| < 1 / 2 ∧ 0 < ⟪Ψe e z, Fl.u⟫_ℝ ∧ 0 < ⟪Ψe e z, Fr.u⟫_ℝ}, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · have hcΨ : Continuous (Ψe e) := by unfold Ψe Frame.Ψ rad; fun_prop
    have hcr : Continuous fun z : ℂ => |z.re| := by fun_prop
    have o1 : IsOpen {z | 0 < ⟪Ψe e z, Fl.u⟫_ℝ} :=
      isOpen_lt continuous_const (hcΨ.inner continuous_const)
    have o2 : IsOpen {z | 0 < ⟪Ψe e z, Fr.u⟫_ℝ} :=
      isOpen_lt continuous_const (hcΨ.inner continuous_const)
    exact (isOpen_lt hcr continuous_const).inter (o1.inter o2)
  · intro z hz
    obtain ⟨hx, hy⟩ := hrect z hz
    exact ⟨by linarith, (near (E := e.frame) hs ul hx hy).1, (near (E := e.frame) hs ur hx hy).1⟩
  · rintro z ⟨hz, hl, -⟩
    rw [eTm]
    exact (contDiffAt_const.mul (contDiffAt_Tf e.frame Fl (by linarith) hl)).contDiffWithinAt
  · rintro z ⟨hz, -, hr⟩
    rw [eTp]
    exact (contDiffAt_const.mul (contDiffAt_Tf e.frame Fr (by linarith) hr)).contDiffWithinAt
  · rintro z ⟨hz, hl, hr⟩
    have hz1 : |z.re| < 1 := by linarith
    exact ⟨by rw [eTm]; exact det_cT hc hz1 hl, by rw [eTp]; exact det_cT hc hz1 hr, hz1, hl, hr⟩
  · obtain ⟨d, ς, hς, hd, hζ⟩ := hH C' hC J hJ2 e
    refine ⟨d, ς, hς, hd, fun z hz => ?_⟩
    obtain ⟨hx, hy⟩ := hrect z hz
    have hKε : 1296 * s ^ 2 ≤ (K₂ + 1296 * K₀ ^ 2) * ε ^ 2 := by
      have h6 : 0 ≤ K₂ * ε ^ 2 := mul_nonneg (zero_le_one.trans hK₂) (sq_nonneg ε)
      rw [hsdef, mul_pow, add_mul]; linarith
    have hKK : K₂ ≤ K₂ + 1296 * K₀ ^ 2 := le_add_of_nonneg_right (by positivity)
    have hexp : ‖Complex.exp (-(d : ℂ) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-d); push_cast at this; exact this
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h5 := first_order (E := e.frame) (F := Fl) hs ul wl hx hy hc (κ := 1) (by simp)
        (left_rot e hzl0)
      rw [one_smul] at h5
      rw [eTm]; exact h5.trans hKε
    · rw [eTp]
      exact (first_order (E := e.frame) (F := Fr) hs ur wr hx hy hc hexp
        (right_rot e hzl0 hζ)).trans hKε
    · rw [eTm]; exact (second_order (E := e.frame) (F := Fl) hK hs ul hx hy hc).trans hKK
    · rw [eTp]; exact (second_order (E := e.frame) (F := Fr) hK hs ur hx hy hc).trans hKK

end Paper3.SqrtUpper.A
