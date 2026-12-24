/-
Node C, planar part 6: the cell field along a ray, and the six-fold rotation.

Along the ray of angle `φ` the cell field and `∇H` have the polar components used in
`C/Ray.lean`, with `B = β e^{2iφ}` and `s(r) = polarSlope r φ` (`ray_Q`, `ray_g`); the rotation
by `π/3` maps `B ↦ τ² B` and fixes `s` (`polarSlope_rotate_pow`), and `Σ_{k<6} τ^{2k} = 0`.
-/
import SqrtUpper.C.Ray2
import SqrtUpper.C.Weak

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate
open Paper3.SqrtUpper.H

variable {α : ℝ} {β : ℂ}

/-! ### Rotation -/

theorem direction_rotate (θ : ℝ) (k : ℕ) : direction (θ + k * (π / 3)) = tau ^ k * direction θ := by
  have := polarPoint_rotate 1 θ k
  simpa [polarPoint_eq] using this

theorem polarSlope_rotate {r : ℝ} (hr : |r| < spacing) (θ : ℝ) :
    polarSlope r (θ + π / 3) = polarSlope r θ := by
  have hn : ‖polarPoint r θ‖ < spacing := by rw [polarPoint_norm]; exact hr
  have h1 := polarPoint_rotate r θ 1
  have h2 := direction_rotate θ 1
  simp only [Nat.cast_one, one_mul, pow_one] at h1 h2
  unfold polarSlope
  rw [h1, h2, deriv_harmonicField_rotate hn]
  linear_combination (deriv harmonicField (polarPoint r θ) * direction θ) * conj_tau_mul

theorem polarSlope_rotate_pow {r : ℝ} (hr : |r| < spacing) (θ : ℝ) (k : ℕ) :
    polarSlope r (θ + k * (π / 3)) = polarSlope r θ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show θ + ((k + 1 : ℕ) : ℝ) * (π / 3) = (θ + k * (π / 3)) + π / 3 by push_cast; ring,
        polarSlope_rotate hr, ih]

theorem tau_sq_ne_one : tau ^ 2 ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp only [tau, sq, Complex.mul_im, Complex.one_im] at this
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem sum_tau_sq : ∑ k ∈ Finset.range 6, (tau ^ 2) ^ k = 0 := by
  rw [geom_sum_eq tau_sq_ne_one, ← pow_mul, show 2 * 6 = 6 * 2 by rfl, pow_mul, tau_pow_six]
  simp

/-! ### The ray data of the cell field -/

/-- `B = β e^{2iφ}`. -/
def Bray (β : ℂ) (φ : ℝ) : ℂ := β * direction φ ^ 2

/-- The slope along the ray. -/
def sray (φ : ℝ) : ℝ → ℂ := fun r => polarSlope r φ

theorem Adm.ray (h : Adm α β) (φ : ℝ) : Adm α (Bray β φ) := by
  have hn : ‖Bray β φ‖ = ‖β‖ := by rw [Bray, norm_mul, norm_pow, norm_direction, one_pow, mul_one]
  exact ⟨h.nonneg, hn ▸ h.det, hn ▸ h.small⟩

theorem norm_Bray (β : ℂ) (φ : ℝ) : ‖Bray β φ‖ = ‖β‖ := by
  rw [Bray, norm_mul, norm_pow, norm_direction, one_pow, mul_one]

theorem qf_dir (φ : ℝ) : qf α β (direction φ) = qB α (Bray β φ) := by
  simp [qf, qB, Bray, unitv_direction]

theorem etaf_dir (φ : ℝ) : etaf α β (direction φ) = etaB α (Bray β φ) := by
  simp [etaf, etaB, wf, Bray, unitv_direction]

theorem kf_dir (φ : ℝ) : kf α β (direction φ) = kB α (Bray β φ) := by
  simp [kf, kB, qf_dir]

theorem gradH_ray {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    gradH (polarPoint r φ) = (((-1 / r + aS (sray φ) r : ℝ) : ℂ) +
      ((bS (sray φ) r : ℝ) : ℂ) * Complex.I) * direction φ := by
  rw [gradH_polar_vec hr]
  congr 3
  simp only [qSlope, aS, sray]; ring

theorem field_ray {r : ℝ} (hr : 0 < r) (hro : r < rOut) (φ : ℝ) :
    field α β (polarPoint r φ) = (((-ccB α (Bray β φ) r / r + aS (sray φ) r : ℝ) : ℂ) +
      ((FtB α (Bray β φ) (sray φ) r : ℝ) : ℂ) * Complex.I) * direction φ := by
  have hn : ‖polarPoint r φ‖ = r := by rw [polarPoint_norm, abs_of_pos hr]
  rw [field, gradH_ray hr, corr_of_lt (by rw [hn]; exact hro), hn, unitv_polar hr, kf_polar hr,
    etaf_polar hr, kf_dir, etaf_dir]
  simp only [ccB, FtB]
  push_cast
  field_simp
  ring

theorem Qf_frame (X Y φ : ℝ) :
    Qf α β (((X : ℂ) + (Y : ℂ) * Complex.I) * direction φ) =
      qB α (Bray β φ) * X ^ 2 + qpB α (Bray β φ) * Y ^ 2 + 2 * (-(Bray β φ).im) * X * Y := by
  have hn : ‖((X : ℂ) + (Y : ℂ) * Complex.I) * direction φ‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [norm_mul, norm_direction, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have hb : β * (((X : ℂ) + (Y : ℂ) * Complex.I) * direction φ) ^ 2 =
      Bray β φ * ((X : ℂ) + (Y : ℂ) * Complex.I) ^ 2 := by rw [Bray]; ring
  rw [Qf, hn, hb]
  simp only [qB, qpB, Complex.mul_re, Complex.mul_im, sq, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem ray_Q {r : ℝ} (hr : 0 < r) (hro : r < rOut) (φ : ℝ) :
    r * Qf α β (field α β (polarPoint r φ)) =
      qB α (Bray β φ) * ccB α (Bray β φ) r ^ 2 / r + reg1 α (Bray β φ) (sray φ) r := by
  rw [field_ray hr hro, Qf_frame]
  simp only [reg1]
  field_simp
  ring

theorem ray_g {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    r * ‖gradH (polarPoint r φ)‖ ^ 2 = 1 / r + reg2 (sray φ) r := by
  rw [gradH_ray hr, norm_mul, norm_direction, mul_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [reg2, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

theorem ray_outer {u : ℂ} (hu : rOut ≤ ‖u‖) :
    Qf α β (field α β u) - ‖gradH u‖ ^ 2 = α * ‖gradH u‖ ^ 2 + (β * gradH u ^ 2).re := by
  rw [field, corr_of_ge hu, add_zero, Qf]; ring

/-- The slope along a ray is continuous and bounded on `[0, rOut]`. -/
theorem sray_continuousOn (φ : ℝ) : ContinuousOn (sray φ) (Icc 0 rOut) := by
  intro r hr
  have hs : ‖polarPoint r φ‖ < spacing := by
    rw [polarPoint_norm, abs_of_nonneg hr.1]
    exact hr.2.trans_lt (rOut_lt_inradius.trans inradius_lt_spacing)
  have hp : ContinuousAt (fun t : ℝ => polarPoint t φ) r := by unfold polarPoint; fun_prop
  have hc : ContinuousAt (fun t : ℝ => deriv harmonicField (polarPoint t φ)) r :=
    ContinuousAt.comp (f := fun t : ℝ => polarPoint t φ) (continuousAt_deriv_harmonicField hs) hp
  exact (hc.mul continuousAt_const).continuousWithinAt

theorem exists_ray_K : ∃ K : ℝ, 1 ≤ K ∧ (∀ φ, ∀ r ∈ Icc 0 rOut,
    |aS (sray φ) r| ≤ K ∧ |bS (sray φ) r| ≤ K) ∧ ∀ r, |cut' r| ≤ K := by
  obtain ⟨Ks, hKs, hs⟩ := exists_slope_bound
  obtain ⟨Kc, hKc, hc⟩ := exists_cut'_bound
  refine ⟨π + Ks + Kc + 1, by linarith [pi_pos], fun φ r hr => ?_, fun r => ?_⟩
  · have hr1 : r ≤ 1 := hr.2.trans rOut_le_one
    have hrc : |r| ≤ clipRadius := by
      rw [abs_of_nonneg hr.1]
      have := sectorLength_spec (θ := 0) (by constructor <;> linarith [pi_pos])
      exact hr.2.trans (rOut_lt_inradius.le.trans this.1 |>.trans this.2)
    have hsb := hs r φ hrc
    have h1 := (Complex.abs_re_le_norm (polarSlope r φ)).trans hsb
    have h2 := (Complex.abs_im_le_norm (polarSlope r φ)).trans hsb
    constructor
    · unfold aS sray
      calc |π * r + (polarSlope r φ).re| ≤ |π * r| + |(polarSlope r φ).re| := abs_add_le _ _
        _ ≤ π * 1 + Ks := by
            rw [abs_mul, abs_of_pos pi_pos, abs_of_nonneg hr.1]
            gcongr
        _ ≤ _ := by linarith
    · unfold bS sray; rw [abs_neg]; linarith [pi_pos]
  · linarith [hc r, pi_pos]

end Paper3.SqrtUpper.C
