import SqrtLimit.U.Defs
import SqrtUpper.E.Energy

/-!
# Node U, sub-prop (E), part 1: the Dirichlet principle for one field with many poles

`Fld A n`: a field `ω` on `S²` with `n` poles whose weak divergence is `2π(Σ_i δ_{X i} − A⁻¹ σ|_D)`, `σ(D) = n A`, with
renormalised energy `W`. `Fld.step3`: if `D` is cut into `n` sets of area `A`, the energy of the charges
`δ_{X i} − A⁻¹ σ|_{S i}` is at most `W`. This is Step 3 of `SqrtUpper/E` (`Cell`, `Field`, `Energy`) for one cell with `n`
points instead of `n` cells with one point; the pole bound is only needed almost everywhere.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy
open Paper3.SqrtUpper (σ pole)
open Paper3.SqrtUpper.E

/-- A field with `n` poles and constant background on `D`. -/
structure Fld (A : ℝ) (n : ℕ) where
  D : Set Point
  X : Configuration n
  ω : Point → Space
  W : ℝ
  measurableSet_D : MeasurableSet D
  area : σ.real D = n * A
  inj : Function.Injective X
  integrable : Integrable ω σ
  weak : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
    ∫ y, ⟪ω y, gradient φ (y : Space)⟫_ℝ ∂σ = 2 * π * ∑ i, φ (X i) - 2 * π / A * ∫ y in D, φ y ∂σ
  pole_ae : ∃ r > 0, ∃ M : ℝ, ∀ᵐ z ∂σ, ∀ i, dist z (X i) < r → ‖ω z - poleGradient (X i) z‖ ≤ M
  sq : ∀ η > 0, IntegrableOn (fun z => ‖ω z‖ ^ 2) (capsExterior X η) σ
  energy : Tendsto (fun η => (∫ y in capsExterior X η, ‖ω y‖ ^ 2 ∂σ) / (2 * π) + n * log η) (𝓝[>] 0) (𝓝 W)

namespace Fld

variable {A : ℝ} {n : ℕ} (f : Fld A n)

/-- `ω` is tangent to the sphere almost everywhere. -/
theorem tangent : ∀ᵐ z : Point ∂σ, ⟪(z : Space), f.ω z⟫_ℝ = 0 := by
  have hw : ∀ g : Space → ℝ, ContDiff ℝ 1 g →
      ∫ z : Point, g (z : Space) * ⟪(z : Space), f.ω z⟫_ℝ ∂σ = 0 := by
    intro g hg
    let q : Space → ℝ := fun v => (‖v‖ ^ 2 - 1) * (1 / 2)
    have hq : ContDiff ℝ 1 q := ((contDiff_id.norm_sq ℝ).sub contDiff_const).mul contDiff_const
    have h := f.weak (fun v => g v * q v) (hg.mul hq)
    have hq0 : ∀ z : Point, q z = 0 := by
      intro z; simp [q, norm_eq_of_mem_sphere z]
    have hval : ∀ z : Point, ⟪f.ω z, gradient (fun v => g v * q v) (z : Space)⟫_ℝ =
        g z * ⟪(z : Space), f.ω z⟫_ℝ := by
      intro z
      rw [inner_gradient]
      have hd1 : HasFDerivAt g (fderiv ℝ g z) (z : Space) :=
        (hg.differentiable (by norm_num) _).hasFDerivAt
      have hd2 : HasFDerivAt q ((1 / 2 : ℝ) • (2 • (innerSL ℝ (z : Space)).comp
          (ContinuousLinearMap.id ℝ Space))) (z : Space) :=
        (((hasFDerivAt_id (z : Space)).norm_sq).sub_const 1).mul_const (1 / 2 : ℝ)
      rw [(hd1.fun_mul hd2).fderiv]
      simp [hq0 z]
    simp only [hval, hq0, mul_zero, integral_zero, sum_const_zero] at h
    simpa using h
  have hemb : MeasurableEmbedding (Subtype.val : Point → Space) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  let F : Space → ℝ := fun v =>
    if h : ‖v‖ = 1 then ⟪v, f.ω ⟨v, by simpa using h⟩⟫_ℝ else 0
  have hf : F ∘ Subtype.val = fun z : Point => ⟪(z : Space), f.ω z⟫_ℝ := by
    funext z; simp [F, norm_eq_of_mem_sphere z]
  let μ' : Measure Space := Measure.map Subtype.val σ
  have hint : Integrable F μ' := by
    rw [hemb.integrable_map_iff, hf]
    refine f.integrable.norm.mono'
      (continuous_subtype_val.aestronglyMeasurable.inner f.integrable.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have := abs_real_inner_le_norm (z : Space) (f.ω z)
    rw [norm_eq_of_mem_sphere z, one_mul] at this
    simpa [Real.norm_eq_abs] using this
  have h0 : ∀ᵐ v ∂μ', F v = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
    intro g hg _
    rw [hemb.integral_map]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hw g (hg.of_le (by norm_cast)))
    change g x • F x = _
    rw [smul_eq_mul, ← congrFun hf x]; rfl
  have h1 := (hemb.ae_map_iff (p := fun v => F v = 0)).mp h0
  filter_upwards [h1] with z hz
  have := congrFun hf z
  simp only [Function.comp] at this
  rw [← this]; exact hz

/-- The weak identity tested with the smoothed kernel. -/
theorem pair_sG {δ : ℝ} (hδ : 0 < δ) (y : Point) :
    ∫ z, ⟪f.ω z, sG δ y z⟫_ℝ ∂σ =
      2 * π * ∑ i, sK δ y (f.X i) - 2 * π / A * ∫ z in f.D, sK δ y z ∂σ := by
  let φ : Space → ℝ := fun v => log (δ ^ 2 + ‖v - (y : Space)‖ ^ 2) * (-1 / 2)
  have hpos : ∀ v : Space, δ ^ 2 + ‖v - (y : Space)‖ ^ 2 ≠ 0 := fun v => by positivity
  have hφ : ContDiff ℝ 1 φ :=
    ((contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).log hpos).mul contDiff_const
  have h := f.weak φ hφ
  have hφz : ∀ z : Point, φ z = sK δ y z := by
    intro z; simp [φ, sK, dist_eq_norm, Subtype.dist_eq]; ring
  have hval : ∀ z : Point, ⟪(z : Space), f.ω z⟫_ℝ = 0 →
      ⟪f.ω z, gradient φ (z : Space)⟫_ℝ = ⟪f.ω z, sG δ y z⟫_ℝ := by
    intro z hz
    rw [inner_gradient]
    have hd : HasFDerivAt (fun v : Space => ‖v - (y : Space)‖ ^ 2)
        (2 • (innerSL ℝ ((z : Space) - y)).comp (ContinuousLinearMap.id ℝ Space)) (z : Space) :=
      ((hasFDerivAt_id (z : Space)).sub_const (y : Space)).norm_sq
    have hd2 := ((hd.const_add (δ ^ 2)).log (hpos z)).mul_const (-1 / 2 : ℝ)
    rw [hd2.fderiv]
    simp only [sG]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm (z : Space) (f.ω z), hz, Subtype.dist_eq, dist_eq_norm]
    have hz' : ⟪f.ω z, (z : Space)⟫_ℝ = 0 := by rw [real_inner_comm]; exact hz
    simp
    rw [hz, real_inner_comm (f.ω z) (y : Space)]
    ring
  simp only [hφz] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [f.tangent] with z hz
  exact (hval z hz).symm

/-- The field of the poles. -/
def Fpt (z : Point) : Space := ∑ i, poleGradient (f.X i) z

/-- `γ = ω − Fpt`. -/
def gam (z : Point) : Space := f.ω z - f.Fpt z

/-- The field of the background. -/
def Fnu (z : Point) : Space := ∫ y in f.D, poleGradient y z ∂σ

theorem integrable_Fpt : Integrable f.Fpt σ := integrable_finsetSum _ fun _ _ => integrable_poleGradient _

theorem integrable_gam : Integrable f.gam σ := f.integrable.sub f.integrable_Fpt

theorem measurable_Fpt : Measurable f.Fpt := Finset.measurable_sum _ fun _ _ => poleGradient_measurable _

/-- The key identity. -/
theorem pair_gam (y : Point) (hy : Integrable (fun z => ‖f.gam z‖ * (dist z y)⁻¹) σ) :
    ∫ z, ⟪f.gam z, poleGradient y z⟫_ℝ ∂σ = 2 * π * n * background - 2 * π / A * sm f.D y := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd' (n : ℕ) : d n ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have d0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsGb (k : ℕ) (z : Point) : ‖sG (d k) y z‖ ≤ (d k)⁻¹ := (sG_norm_bound (hd k) y z).1
  have hn (k : ℕ) : ∫ z, ⟪f.gam z, sG (d k) y z⟫_ℝ ∂σ =
      -(2 * π / A) * ∫ z in f.D, sK (d k) y z ∂σ + n * (∫ z, sK (d k) y z ∂σ) / 2 := by
    have h1 : Integrable (fun z => ⟪f.ω z, sG (d k) y z⟫_ℝ) σ :=
      integrable_inner_bdd f.integrable (measurable_sG _ y).aestronglyMeasurable (hsGb k)
    have h2 : ∀ p, Integrable (fun z => ⟪poleGradient (f.X p) z, sG (d k) y z⟫_ℝ) σ :=
      fun p => integrable_inner_bdd (integrable_poleGradient _)
        (measurable_sG _ y).aestronglyMeasurable (hsGb k)
    simp_rw [gam, inner_sub_left]
    rw [integral_sub h1 (by simp_rw [Fpt, sum_inner]; exact integrable_finsetSum _ fun p _ => h2 p),
      f.pair_sG (hd k)]
    simp_rw [Fpt, sum_inner]
    rw [integral_finsetSum _ fun p _ => h2 p]
    simp_rw [pairing_sK (hd k)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hleft : Tendsto (fun k => ∫ z, ⟪f.gam z, sG (d k) y z⟫_ℝ ∂σ) atTop
      (𝓝 (∫ z, ⟪f.gam z, poleGradient y z⟫_ℝ ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f.gam z‖ * (dist z y)⁻¹)
      (fun k => f.integrable_gam.aestronglyMeasurable.inner
        (measurable_sG _ y).aestronglyMeasurable) hy
    · intro k
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (sG_norm_bound (hd k) y z).2 (norm_nonneg _))
    · filter_upwards [ae_ne y] with z hz
      exact tendsto_const_nhds.inner (sG_limit hz d0)
  have hright : Tendsto (fun k => -(2 * π / A) * ∫ z in f.D, sK (d k) y z ∂σ +
        n * (∫ z, sK (d k) y z ∂σ) / 2) atTop
      (𝓝 (-(2 * π / A) * ∫ z in f.D, lk y z ∂σ + n * (∫ z in Set.univ, lk y z ∂σ) / 2)) := by
    refine ((tendsto_integral_sK hd hd' d0 y).const_mul _).add
      (((tendsto_integral_sK hd hd' d0 y (S := Set.univ)).const_mul (n : ℝ)).div_const 2 |>.congr ?_)
    intro k; simp
  have e := tendsto_nhds_unique hleft (hright.congr fun k => (hn k).symm)
  rw [e, Measure.restrict_univ, integral_lk, setIntegral_lk_left]
  ring

/-- At a pole, `|gam| / |· − x_q|` is integrable. -/
theorem integrable_gam_pole (q : Fin n) :
    Integrable (fun z => ‖f.gam z‖ * (dist z (f.X q))⁻¹) σ := by
  obtain ⟨ρ, hρ0, M, hM⟩ := f.pole_ae
  set x := f.X q with hx
  let g : Point → ℝ := fun z => |M| * (dist z x)⁻¹ + ρ⁻¹ * ‖f.ω z‖ + ρ⁻¹ * (dist z x)⁻¹ +
    ∑ p ∈ univ.erase q, (dist z (f.X p))⁻¹ * (dist z x)⁻¹
  have hrec : Integrable (fun z => (dist z x)⁻¹) σ := spherical_reciprocal_integrable pole x
  have hg : Integrable g σ := by
    refine (((hrec.const_mul _).add (f.integrable.norm.const_mul _)).add
      (hrec.const_mul _)).add (integrable_finsetSum _ fun p hp => ?_)
    exact spherical_gradient_product_integrable pole (fun h => (mem_erase.mp hp).1 (f.inj h))
  refine hg.mono' (f.integrable_gam.aestronglyMeasurable.norm.mul
    (measurable_dist.comp (measurable_id.prodMk measurable_const)).inv.aestronglyMeasurable) ?_
  filter_upwards [hM, ae_ne x] with z hMz hzx
  have hd : 0 < dist z x := dist_pos.mpr hzx
  have hdi : 0 ≤ (dist z x)⁻¹ := inv_nonneg.mpr hd.le
  have hsplit : f.gam z = (f.ω z - poleGradient x z) - ∑ p ∈ univ.erase q, poleGradient (f.X p) z := by
    rw [gam, Fpt, ← Finset.add_sum_erase _ _ (mem_univ q)]; abel
  have hn : ‖f.gam z‖ ≤ ‖f.ω z - poleGradient x z‖ + ∑ p ∈ univ.erase q, (dist z (f.X p))⁻¹ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => poleGradient_norm_le _ _)
  have key : ‖f.ω z - poleGradient x z‖ * (dist z x)⁻¹ ≤
      |M| * (dist z x)⁻¹ + ρ⁻¹ * ‖f.ω z‖ + ρ⁻¹ * (dist z x)⁻¹ := by
    by_cases hz : dist z x < ρ
    · have h1 : ‖f.ω z - poleGradient x z‖ * (dist z x)⁻¹ ≤ |M| * (dist z x)⁻¹ :=
        mul_le_mul_of_nonneg_right ((hMz q hz).trans (le_abs_self M)) hdi
      have h2 : 0 ≤ ρ⁻¹ * ‖f.ω z‖ := by positivity
      have h3 : 0 ≤ ρ⁻¹ * (dist z x)⁻¹ := by positivity
      linarith
    · push Not at hz
      have hinv : (dist z x)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 hz
      have h1 : ‖f.ω z - poleGradient x z‖ ≤ ‖f.ω z‖ + (dist z x)⁻¹ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (poleGradient_norm_le _ _))
      have h2 : ‖f.ω z - poleGradient x z‖ * (dist z x)⁻¹ ≤ (‖f.ω z‖ + (dist z x)⁻¹) * ρ⁻¹ :=
        mul_le_mul h1 hinv hdi (by positivity)
      have h3 : 0 ≤ |M| * (dist z x)⁻¹ := by positivity
      have h4 : (‖f.ω z‖ + (dist z x)⁻¹) * ρ⁻¹ = ρ⁻¹ * ‖f.ω z‖ + ρ⁻¹ * (dist z x)⁻¹ := by ring
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f.gam z‖ * (dist z x)⁻¹ ≤ (‖f.ω z - poleGradient x z‖ +
        ∑ p ∈ univ.erase q, (dist z (f.X p))⁻¹) * (dist z x)⁻¹ :=
        mul_le_mul_of_nonneg_right hn hdi
    _ = ‖f.ω z - poleGradient x z‖ * (dist z x)⁻¹ +
        ∑ p ∈ univ.erase q, (dist z (f.X p))⁻¹ * (dist z x)⁻¹ := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ g z := by simp only [g]; linarith

/-! ## The background field -/

theorem norm_Fnu_le (z : Point) : ‖f.Fnu z‖ ≤ 4 * π := norm_integral_pole_le z f.D

theorem integrable_Fnu : Integrable f.Fnu σ :=
  Integrable.of_bound (measurable_poleGradient₂.stronglyMeasurable.integral_prod_right'
    (ν := σ.restrict f.D)).aestronglyMeasurable (4 * π) (ae_of_all _ fun z => f.norm_Fnu_le z)

theorem integral_inner_Fnu {h : Point → Space} (hh : Integrable h σ) :
    ∫ z, ⟪h z, f.Fnu z⟫_ℝ ∂σ = ∫ y in f.D, ∫ z, ⟪h z, poleGradient y z⟫_ℝ ∂σ ∂σ := by
  have hp : ∀ z, ⟪h z, f.Fnu z⟫_ℝ = ∫ y in f.D, ⟪h z, poleGradient y z⟫_ℝ ∂σ := fun z =>
    (integral_inner (integrable_poleGradient_left z) (h z)).symm
  simp_rw [hp]
  exact integral_integral_swap (integrable_prod_inner hh f.D)

theorem setIntegral_const_D (a : ℝ) : ∫ _ in f.D, a ∂σ = n * A * a := by
  rw [setIntegral_const, f.area, smul_eq_mul]

theorem integral_gam_Fnu : ∫ z, ⟪f.gam z, f.Fnu z⟫_ℝ ∂σ =
    n * A * (2 * π * n * background) - 2 * π / A * ∫ y in f.D, sm f.D y ∂σ := by
  rw [f.integral_inner_Fnu f.integrable_gam]
  have h1 : ∫ y in f.D, ∫ z, ⟪f.gam z, poleGradient y z⟫_ℝ ∂σ ∂σ =
      ∫ y in f.D, (2 * π * n * background - 2 * π / A * sm f.D y) ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [(integrable_prod_scalar f.integrable_gam f.D).prod_left_ae] with y hy
    exact f.pair_gam y hy
  rw [h1, integral_sub (integrable_const _) ((integrable_sm f.D).const_mul _), setIntegral_const_D,
    integral_const_mul]

theorem integral_pole_Fnu (y : Point) : ∫ z, ⟪poleGradient y z, f.Fnu z⟫_ℝ ∂σ =
    2 * π * sm f.D y - n * A * (2 * π * background) := by
  rw [f.integral_inner_Fnu (integrable_poleGradient y)]
  have h1 : ∫ y' in f.D, ∫ z, ⟪poleGradient y z, poleGradient y' z⟫_ℝ ∂σ ∂σ =
      ∫ y' in f.D, (2 * π * lk y y' - 2 * π * background) ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne y)] with y' hy'
    change ∫ z, _ ∂(sphereArea pole) = _
    rw [spherical_cross_interaction pole (Ne.symm hy'), lk]; ring
  rw [h1, integral_sub ((integrable_lk y).const_mul _).integrableOn (integrable_const _),
    integral_const_mul, setIntegral_const_D, setIntegral_lk_left]

theorem integral_Fnu_sq : ∫ z, ‖f.Fnu z‖ ^ 2 ∂σ =
    2 * π * ∫ y in f.D, sm f.D y ∂σ - n * A * (n * A * (2 * π * background)) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [f.integral_inner_Fnu f.integrable_Fnu]
  have h1 : ∫ y in f.D, ∫ z, ⟪f.Fnu z, poleGradient y z⟫_ℝ ∂σ ∂σ =
      ∫ y in f.D, (2 * π * sm f.D y - n * A * (2 * π * background)) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← f.integral_pole_Fnu y]
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  rw [h1, integral_sub ((integrable_sm f.D).const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const_D]

/-! ## The limit `η → 0` -/

theorem tendsto_point_energy :
    Tendsto (fun η => (∫ y in capsExterior f.X η, ‖f.Fpt y‖ ^ 2 ∂σ) / (2 * π) + n * log η) (𝓝[>] 0)
      (𝓝 (orderedEnergy f.X - background * (n : ℝ) ^ 2)) := by
  have h0 : HasMeridianGradient (fun _ => (0 : ℝ)) (fun _ => (0 : Space)) := by
    intro p
    exact ae_of_all _ fun θ => ae_of_all _ fun r => by simpa using hasDerivAt_const r (0 : ℝ)
  obtain ⟨D, hD, heq, -⟩ := spherical_trial_comparison pole f.inj (L := 0)
    (LipschitzWith.const (0 : ℝ)) measurable_const ⟨0, fun _ => by simp⟩ h0
  have hpole : ∑ i, trialPoleValue f.X (fun _ => 0) i = orderedEnergy f.X := by
    simp [trialPoleValue, regularPotential, orderedEnergy]
  have hmean : ∫ y, trialPotential f.X (fun _ => 0) y ∂sphereArea pole = 4 * π * background * n := by
    simpa [trialPotential] using configuration_spherical_mean pole f.X
  have hdir : dirichletIntegral pole (fun _ => (0 : Space)) = 0 := by simp [dirichletIntegral]
  rw [hpole, hmean, hdir] at heq
  have hDv : D = orderedEnergy f.X - background * (n : ℝ) ^ 2 := by
    field_simp at heq; linarith
  rw [← hDv]
  refine hD.congr' (eventually_of_mem self_mem_nhdsWithin fun η _ => ?_)
  simp [excisedTrialEnergy, trialGradient, Fpt, Real.log_inv]
  rfl

theorem integrableOn_Fpt_sq {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun z => ‖f.Fpt z‖ ^ 2) (capsExterior f.X η) σ := by
  refine (integrable_const ((n * η⁻¹) ^ 2)).mono'
    (f.measurable_Fpt.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (capsExterior_measurable _ η)] with z hz
  have h1 : ‖f.Fpt z‖ ≤ n * η⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖poleGradient (f.X i) z‖ ≤ η⁻¹ := fun i =>
      (poleGradient_norm_le _ _).trans (inv_anti₀ hη (hz i))
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem tendsto_setIntegral_exterior {h : Point → ℝ} (hh : Integrable h σ) :
    Tendsto (fun η => ∫ y in capsExterior f.X η, h y ∂σ) (𝓝[>] 0) (𝓝 (∫ y, h y ∂σ)) := by
  simp_rw [← integral_indicator (capsExterior_measurable _ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖h z‖)
    (Eventually.of_forall fun η =>
      hh.aestronglyMeasurable.indicator (capsExterior_measurable _ η))
    (Eventually.of_forall fun η => ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
    hh.norm ?_
  have hne : ∀ᵐ z ∂σ, ∀ i, z ≠ f.X i := by
    rw [ae_all_iff]; exact fun i => ae_ne _
  filter_upwards [hne] with z hz
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), z ∈ capsExterior f.X η := by
    have : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ dist z (f.X i) := fun i =>
      ((eventually_lt_nhds (dist_pos.mpr (hz i))).filter_mono nhdsWithin_le_nhds).mono
        fun η h => h.le
    exact (eventually_all.mpr this)
  filter_upwards [hev] with η hη
  rw [Set.indicator_of_mem hη]

/-- The energy of the point charges against the background of `D`. -/
theorem energy_le (hA : 0 < A) :
    ∑ i, ∑ j, lk (f.X i) (f.X j) - 2 * (∑ q, sm f.D (f.X q)) / A + (∫ y in f.D, sm f.D y ∂σ) / A ^ 2 ≤ f.W := by
  let V : Point → Space := fun z => (-(1 / A)) • f.Fnu z
  have hVb : ∀ z, ‖V z‖ ≤ 1 / A * (4 * π) := by
    intro z
    simp only [V, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hA)]
    exact mul_le_mul_of_nonneg_left (f.norm_Fnu_le z) (one_div_pos.mpr hA).le
  have hVm : AEStronglyMeasurable V σ := f.integrable_Fnu.aestronglyMeasurable.const_smul (-(1 / A))
  have igp : ∀ q, Integrable (fun z => ⟪f.gam z, poleGradient (f.X q) z⟫_ℝ) σ := by
    intro q
    refine (f.integrable_gam_pole q).mono'
      (f.integrable_gam.aestronglyMeasurable.inner
        (poleGradient_measurable _).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (poleGradient_norm_le _ _) (norm_nonneg _))
  have igF : Integrable (fun z => ⟪f.gam z, f.Fpt z⟫_ℝ) σ := by
    simp_rw [Fpt, inner_sum]; exact integrable_finsetSum _ fun q _ => igp q
  have igV : Integrable (fun z => ⟪f.gam z, V z⟫_ℝ) σ := integrable_inner_bdd f.integrable_gam hVm hVb
  have iVV : Integrable (fun z => ‖V z‖ ^ 2) σ := by
    refine Integrable.of_bound (hVm.norm.pow 2) ((1 / A * (4 * π)) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hVb z) 2
  let h : Point → ℝ := fun z => 2 * ⟪f.gam z, f.Fpt z⟫_ℝ + 2 * ⟪f.gam z, V z⟫_ℝ - ‖V z‖ ^ 2
  have ih : Integrable h σ := ((igF.const_mul 2).add (igV.const_mul 2)).sub iVV
  have hpt : ∀ z, ‖f.Fpt z‖ ^ 2 + h z ≤ ‖f.ω z‖ ^ 2 := by
    intro z
    have e : f.ω z = f.Fpt z + f.gam z := by simp [gam]
    rw [e, norm_add_sq_real]
    have h1 := norm_sub_sq_real (f.gam z) (V z)
    have h0 := sq_nonneg ‖f.gam z - V z‖
    simp only [h]
    rw [real_inner_comm (f.Fpt z)]
    nlinarith
  have hineq : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∫ y in capsExterior f.X η, ‖f.Fpt y‖ ^ 2 ∂σ) / (2 * π) + n * log η +
        (∫ y in capsExterior f.X η, h y ∂σ) / (2 * π) ≤
      (∫ y in capsExterior f.X η, ‖f.ω y‖ ^ 2 ∂σ) / (2 * π) + n * log η := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hmono : ∫ y in capsExterior f.X η, ‖f.Fpt y‖ ^ 2 ∂σ + ∫ y in capsExterior f.X η, h y ∂σ ≤
        ∫ y in capsExterior f.X η, ‖f.ω y‖ ^ 2 ∂σ := by
      rw [← integral_add (f.integrableOn_Fpt_sq hη) ih.integrableOn]
      exact integral_mono ((f.integrableOn_Fpt_sq hη).add ih.integrableOn) (f.sq η hη) (fun z => hpt z)
    have h2π : 0 < 2 * π := by positivity
    have := div_le_div_of_nonneg_right hmono h2π.le
    rw [add_div] at this
    linarith
  have hlim := le_of_tendsto_of_tendsto
    (f.tendsto_point_energy.add ((f.tendsto_setIntegral_exterior ih).div_const (2 * π))) f.energy hineq
  have hγF : ∫ z, ⟪f.gam z, f.Fpt z⟫_ℝ ∂σ =
      n * (2 * π * n * background) - 2 * π / A * ∑ q, sm f.D (f.X q) := by
    simp_rw [Fpt, inner_sum]
    rw [integral_finsetSum _ fun q _ => igp q, sum_congr rfl fun q _ => f.pair_gam _ (f.integrable_gam_pole q),
      Finset.sum_sub_distrib, Finset.mul_sum (s := univ) (f := fun q => sm f.D (f.X q))]
    simp
  have hγV : ∫ z, ⟪f.gam z, V z⟫_ℝ ∂σ = -(1 / A) * ∫ z, ⟪f.gam z, f.Fnu z⟫_ℝ ∂σ := by
    simp only [V, inner_smul_right]; rw [integral_const_mul]
  have hVV : ∫ z, ‖V z‖ ^ 2 ∂σ = (1 / A) ^ 2 * ∫ z, ‖f.Fnu z‖ ^ 2 ∂σ := by
    simp only [V, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hA), mul_pow]
    rw [integral_const_mul]
  have hint : ∫ z, h z ∂σ = 2 * ∫ z, ⟪f.gam z, f.Fpt z⟫_ℝ ∂σ +
      2 * ∫ z, ⟪f.gam z, V z⟫_ℝ ∂σ - ∫ z, ‖V z‖ ^ 2 ∂σ := by
    have i12 : Integrable (fun z => 2 * ⟪f.gam z, f.Fpt z⟫_ℝ + 2 * ⟪f.gam z, V z⟫_ℝ) σ :=
      (igF.const_mul 2).add (igV.const_mul 2)
    simp only [h]
    rw [integral_sub i12 iVV,
      integral_add (igF.const_mul 2) (igV.const_mul 2), integral_const_mul, integral_const_mul]
  rw [hint, hγF, hγV, hVV, f.integral_gam_Fnu, f.integral_Fnu_sq, orderedEnergy_eq_sum_lk] at hlim
  set S1 := ∑ q, sm f.D (f.X q)
  set S2 := ∫ y in f.D, sm f.D y ∂σ
  have hπ : π ≠ 0 := pi_ne_zero
  have key : ∑ i, ∑ j, lk (f.X i) (f.X j) - background * (n : ℝ) ^ 2 +
      (2 * (n * (2 * π * n * background) - 2 * π / A * S1) +
        2 * (-(1 / A) * (n * A * (2 * π * n * background) - 2 * π / A * S2)) -
        (1 / A) ^ 2 * (2 * π * S2 - n * A * (n * A * (2 * π * background)))) / (2 * π) =
      ∑ i, ∑ j, lk (f.X i) (f.X j) - 2 * S1 / A + S2 / A ^ 2 := by
    field_simp
    ring
  linarith

/-- **Step 3.** `D` cut into `n` sets of area `A`: the energy of the charges is at most `W`. -/
theorem step3 (hA : 0 < A) (S : Fin n → Set Point) (hS : ∀ i, MeasurableSet (S i)) (hSD : ∀ i, S i ⊆ f.D)
    (hSa : ∀ i, σ.real (S i) = A) (hSd : ∀ i j, i ≠ j → σ (S i ∩ S j) = 0) :
    ∑ i, ∑ j, B A (f.X i, S i) (f.X j, S j) ≤ f.W := by
  have hU : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have hUD : (⋃ i, S i) =ᵐ[σ] f.D := by
    refine ae_eq_of_subset_of_measure_ge (Set.iUnion_subset hSD) ?_ hU.nullMeasurableSet (measure_ne_top _ _)
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    change σ.real f.D ≤ σ.real (⋃ i, S i)
    rw [measureReal_iUnion_eq S hS hSd, f.area]
    simp [hSa]
  have hsum : ∀ g : Point → ℝ, Integrable g σ → ∑ i, ∫ y in S i, g y ∂σ = ∫ y in f.D, g y ∂σ := fun g hg => by
    rw [sum_setIntegral_eq S hS hSd hg]; exact setIntegral_congr_set hUD
  have hsm : ∀ w, ∑ i, sm (S i) w = sm f.D w := fun w => hsum _ (integrable_lk_right w)
  refine le_trans (le_of_eq ?_) (f.energy_le hA)
  simp_rw [B_expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => sm (S i) (f.X j)),
    Finset.sum_comm (f := fun i j => ∫ w in S j, sm (S i) w ∂σ)]
  have e2 : ∑ j, ∑ i, ∫ w in S j, sm (S i) w ∂σ = ∫ y in f.D, sm f.D y ∂σ := by
    rw [← hsum _ (integrable_sm f.D)]
    refine sum_congr rfl fun j _ => ?_
    rw [← integral_finsetSum _ (fun i _ => (integrable_sm (S i)).integrableOn)]
    simp_rw [hsm]
  rw [e2]
  simp only [hsm]
  ring

end Fld

end Paper3.SqrtLimit.U
