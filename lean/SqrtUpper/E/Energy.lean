import SqrtUpper.E.Field
import SphericalTrialComparison

/-!
# Node E, Step 3: `𝓔 ≤ Σ W(D_p)`

Dirichlet principle with the cell field `ω` (`omega`), the point field `Fpt` and the background
field `V = −A⁻¹ Fnu`: on the cap exterior `S_η`,
`|ω|² = |Fpt + γ|² ≥ |Fpt|² + 2⟨γ, Fpt⟩ + 2⟨γ, V⟩ − |V|²`.
The excised energy of `Fpt` is Chandler's `spherical_trial_comparison` (trial `f = 0`), the
pairings with `γ` are `pair_gam`, and the energies of `V` follow from
`spherical_cross_interaction` and Fubini. No regularity of the potentials is used.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

variable {A : ℝ} {m : ℕ} {cell : Fin m → RegularCell A}

theorem setIntegral_const_cell (i : Fin m) (a : ℝ) :
    ∫ _ in (cell i).D, a ∂σ = A * a := by
  rw [setIntegral_const, (cell i).area, smul_eq_mul]

/-- `∫ ⟨γ, Fnu⟩`. -/
theorem integral_gam_Fnu (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    ∫ z, ⟪gam cell z, Fnu cell z⟫_ℝ ∂σ =
      ∑ j, (A * (2 * π * m * background) -
        2 * π / A * ∑ i, ∫ y in (cell j).D, sm (cell i).D y ∂σ) := by
  rw [integral_inner_Fnu (cell := cell) (integrable_gam cell)]
  refine sum_congr rfl fun j _ => ?_
  have hae := (integrable_prod_scalar (integrable_gam cell) (cell j).D).prod_left_ae
  have h1 : ∫ y in (cell j).D, ∫ z, ⟪gam cell z, poleGradient y z⟫_ℝ ∂σ ∂σ =
      ∫ y in (cell j).D, (2 * π * m * background - 2 * π / A * ∑ i, sm (cell i).D y) ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    exact pair_gam cell y hy
  rw [h1, integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ =>
      (integrable_sm (cell i).D)).const_mul _), setIntegral_const_cell, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_sm (cell i).D]

/-- `∫ ⟨∇(−log|· − y|), Fnu⟩`. -/
theorem integral_pole_Fnu (y : Point) :
    ∫ z, ⟪poleGradient y z, Fnu cell z⟫_ℝ ∂σ =
      ∑ i, (2 * π * sm (cell i).D y - A * (2 * π * background)) := by
  rw [integral_inner_Fnu (cell := cell) (integrable_poleGradient y)]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∫ y' in (cell i).D, ∫ z, ⟪poleGradient y z, poleGradient y' z⟫_ℝ ∂σ ∂σ =
      ∫ y' in (cell i).D, (2 * π * lk y y' - 2 * π * background) ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne y)] with y' hy'
    change ∫ z, _ ∂(sphereArea pole) = _
    rw [spherical_cross_interaction pole (Ne.symm hy'), lk]; ring
  rw [h1, integral_sub ((integrable_lk y).const_mul _).integrableOn (integrable_const _),
    integral_const_mul, setIntegral_const_cell, setIntegral_lk_left]

/-- `∫ |Fnu|²`. -/
theorem integral_Fnu_sq :
    ∫ z, ‖Fnu cell z‖ ^ 2 ∂σ =
      ∑ j, ∑ i, (2 * π * ∫ y in (cell j).D, sm (cell i).D y ∂σ - A * (A * (2 * π * background))) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [integral_inner_Fnu (cell := cell) (integrable_Fnu (cell := cell))]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∫ y in (cell j).D, ∫ z, ⟪Fnu cell z, poleGradient y z⟫_ℝ ∂σ ∂σ =
      ∫ y in (cell j).D, ∑ i, (2 * π * sm (cell i).D y - A * (2 * π * background)) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← integral_pole_Fnu y]
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  rw [h1, integral_finsetSum _ fun i _ => (show Integrable (fun y => 2 * π * sm (cell i).D y -
    A * (2 * π * background)) (σ.restrict (cell j).D) from
      ((integrable_sm (cell i).D).const_mul _).sub (integrable_const _))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_sub ((integrable_sm (cell i).D).const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const_cell]

/-- The excised energy of the point field (Chandler's trial comparison with `f = 0`). -/
theorem tendsto_point_energy (hinj : Function.Injective fun i => (cell i).x) :
    Tendsto (fun η => (∫ y in capsExterior (fun i => (cell i).x) η, ‖Fpt cell y‖ ^ 2 ∂σ) / (2 * π) +
        m * log η) (𝓝[>] 0)
      (𝓝 (orderedEnergy (fun i => (cell i).x) - background * (m : ℝ) ^ 2)) := by
  set X : Configuration m := fun i => (cell i).x
  have h0 : HasMeridianGradient (fun _ => (0 : ℝ)) (fun _ => (0 : Space)) := by
    intro p
    exact ae_of_all _ fun θ => ae_of_all _ fun r => by simpa using hasDerivAt_const r (0 : ℝ)
  obtain ⟨D, hD, heq, -⟩ := spherical_trial_comparison pole hinj (L := 0)
    (LipschitzWith.const (0 : ℝ)) measurable_const ⟨0, fun _ => by simp⟩ h0
  have hpole : ∑ i, trialPoleValue X (fun _ => 0) i = orderedEnergy X := by
    simp [trialPoleValue, regularPotential, orderedEnergy]
  have hmean : ∫ y, trialPotential X (fun _ => 0) y ∂sphereArea pole = 4 * π * background * m := by
    simpa [trialPotential] using configuration_spherical_mean pole X
  have hdir : dirichletIntegral pole (fun _ => (0 : Space)) = 0 := by simp [dirichletIntegral]
  rw [hpole, hmean, hdir] at heq
  have hDv : D = orderedEnergy X - background * (m : ℝ) ^ 2 := by
    field_simp at heq; linarith
  rw [← hDv]
  refine hD.congr' (eventually_of_mem self_mem_nhdsWithin fun η _ => ?_)
  simp [excisedTrialEnergy, trialGradient, Fpt, X, Real.log_inv]
  rfl

/-! ## The cell energies on the cap exterior -/

theorem norm_omega_sq_ae (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    ∀ᵐ z ∂σ, ‖omega cell z‖ ^ 2 = ∑ i, (cell i).D.indicator (fun z => ‖(cell i).E z‖ ^ 2) z := by
  filter_upwards [ae_unique hdisj, omega_eq_of_mem hdisj] with z hu hω
  by_cases h : ∃ i, z ∈ (cell i).D
  · obtain ⟨i, hi⟩ := h
    rw [hω i hi, Finset.sum_eq_single i (fun j _ hji => Set.indicator_of_notMem
      (fun hj => hji (hu j i hj hi)) _) (by simp), Set.indicator_of_mem hi]
  · push Not at h
    simp [omega, Set.indicator_of_notMem (h _)]

theorem integrableOn_cell_sq (i : Fin m) {η : ℝ} (hη : 0 < η) :
    IntegrableOn ((cell i).D.indicator fun z => ‖(cell i).E z‖ ^ 2)
      (capsExterior (fun i => (cell i).x) η) σ := by
  rw [IntegrableOn, integrable_indicator_iff (cell i).measurableSet_D, IntegrableOn,
    Measure.restrict_restrict (cell i).measurableSet_D]
  refine ((cell i).sq_integrable η hη).mono_set fun z hz => ⟨hz.1, ?_⟩
  have := hz.2 i
  simp only [mem_ball, not_lt]
  exact this

theorem ext_inter_ae (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) {η : ℝ}
    (hball : ∀ j, ∀ y, dist y (cell j).x < η → y ∈ (cell j).D) (i : Fin m) :
    (capsExterior (fun i => (cell i).x) η ∩ (cell i).D : Set Point) =ᵐ[σ]
      ((cell i).D \ ball (cell i).x η : Set Point) := by
  rw [Filter.eventuallyEq_set]
  filter_upwards [ae_unique hdisj] with z hu
  constructor
  · intro hz
    refine ⟨hz.2, fun hb => ?_⟩
    rw [mem_ball] at hb
    exact absurd (hz.1 i) (not_le.mpr hb)
  · intro hz
    refine ⟨fun j => ?_, hz.1⟩
    by_contra hlt
    push Not at hlt
    have hj := hu j i (hball j z hlt) hz.1
    subst hj
    exact hz.2 (mem_ball.mpr hlt)

theorem cell_energy_eq (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) {η : ℝ}
    (hη : 0 < η) (hball : ∀ j, ∀ y, dist y (cell j).x < η → y ∈ (cell j).D) :
    ∫ y in capsExterior (fun i => (cell i).x) η, ‖omega cell y‖ ^ 2 ∂σ =
      ∑ i, ∫ y in (cell i).D \ ball (cell i).x η, ‖(cell i).E y‖ ^ 2 ∂σ := by
  rw [integral_congr_ae (ae_restrict_of_ae (norm_omega_sq_ae hdisj)),
    integral_finsetSum _ fun i _ => integrableOn_cell_sq i hη]
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (cell i).measurableSet_D]
  exact setIntegral_congr_set (ext_inter_ae hdisj hball i)

theorem integrableOn_omega_sq (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) {η : ℝ}
    (hη : 0 < η) :
    IntegrableOn (fun z => ‖omega cell z‖ ^ 2) (capsExterior (fun i => (cell i).x) η) σ := by
  refine (integrable_finsetSum (μ := σ.restrict (capsExterior (fun i => (cell i).x) η))
    (f := fun i => (cell i).D.indicator fun z => ‖(cell i).E z‖ ^ 2) univ
    fun i _ => integrableOn_cell_sq (cell := cell) i hη).congr ?_
  filter_upwards [ae_restrict_of_ae (norm_omega_sq_ae hdisj)] with z hz
  exact hz.symm

theorem integrableOn_Fpt_sq {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun z => ‖Fpt cell z‖ ^ 2) (capsExterior (fun i => (cell i).x) η) σ := by
  refine (integrable_const ((m * η⁻¹) ^ 2)).mono'
    ((measurable_Fpt cell).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (capsExterior_measurable _ η)] with z hz
  have h1 : ‖Fpt cell z‖ ≤ m * η⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖poleGradient (cell i).x z‖ ≤ η⁻¹ := fun i =>
      (poleGradient_norm_le _ _).trans (inv_anti₀ hη (hz i))
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem tendsto_setIntegral_exterior {h : Point → ℝ} (hh : Integrable h σ) :
    Tendsto (fun η => ∫ y in capsExterior (fun i => (cell i).x) η, h y ∂σ) (𝓝[>] 0)
      (𝓝 (∫ y, h y ∂σ)) := by
  simp_rw [← integral_indicator (capsExterior_measurable _ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖h z‖)
    (Eventually.of_forall fun η =>
      hh.aestronglyMeasurable.indicator (capsExterior_measurable _ η))
    (Eventually.of_forall fun η => ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
    hh.norm ?_
  have hne : ∀ᵐ z ∂σ, ∀ i, z ≠ (cell i).x := by
    rw [ae_all_iff]; exact fun i => ae_ne _
  filter_upwards [hne] with z hz
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), z ∈ capsExterior (fun i => (cell i).x) η := by
    have : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ dist z (cell i).x := fun i =>
      ((eventually_lt_nhds (dist_pos.mpr (hz i))).filter_mono nhdsWithin_le_nhds).mono
        fun η h => h.le
    exact (eventually_all.mpr this)
  filter_upwards [hev] with η hη
  rw [Set.indicator_of_mem hη]

/-! ## Step 3 -/

theorem orderedEnergy_eq_sum_lk {n : ℕ} (X : Configuration n) :
    orderedEnergy X = ∑ i, ∑ j, lk (X i) (X j) := by
  unfold orderedEnergy
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ i), lk_self, zero_add]
  rfl

/-- **Step 3.** The energy `𝓔 = Σ_{i,j} B(c_i, c_j)` of the cell charges
`δ_{x_i} − A⁻¹ σ|_{D_i}` is at most `Σ W(D_i)`. -/
theorem step3 (hA : 0 < A) (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    ∑ i, ∑ j, B A ((cell i).x, (cell i).D) ((cell j).x, (cell j).D) ≤ ∑ i, (cell i).W := by
  set X : Configuration m := fun i => (cell i).x with hX
  have hinj := injective_x hdisj
  let V : Point → Space := fun z => (-(1 / A)) • Fnu cell z
  have hVb : ∀ z, ‖V z‖ ≤ 1 / A * (m * (4 * π)) := by
    intro z
    simp only [V, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hA)]
    exact mul_le_mul_of_nonneg_left (norm_Fnu_le z) (one_div_pos.mpr hA).le
  have hVm : AEStronglyMeasurable V σ :=
    (integrable_Fnu (cell := cell)).aestronglyMeasurable.const_smul (-(1 / A))
  have igp : ∀ q, Integrable (fun z => ⟪gam cell z, poleGradient (cell q).x z⟫_ℝ) σ := by
    intro q
    refine (integrable_gam_pole hdisj q).mono'
      ((integrable_gam cell).aestronglyMeasurable.inner
        (poleGradient_measurable _).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (poleGradient_norm_le _ _) (norm_nonneg _))
  have igF : Integrable (fun z => ⟪gam cell z, Fpt cell z⟫_ℝ) σ := by
    simp_rw [Fpt, inner_sum]; exact integrable_finsetSum _ fun q _ => igp q
  have igV : Integrable (fun z => ⟪gam cell z, V z⟫_ℝ) σ :=
    integrable_inner_bdd (integrable_gam cell) hVm hVb
  have iVV : Integrable (fun z => ‖V z‖ ^ 2) σ := by
    refine Integrable.of_bound (hVm.norm.pow 2) ((1 / A * (m * (4 * π))) ^ 2)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hVb z) 2
  let h : Point → ℝ := fun z =>
    2 * ⟪gam cell z, Fpt cell z⟫_ℝ + 2 * ⟪gam cell z, V z⟫_ℝ - ‖V z‖ ^ 2
  have ih : Integrable h σ := ((igF.const_mul 2).add (igV.const_mul 2)).sub iVV
  have hpt : ∀ z, ‖Fpt cell z‖ ^ 2 + h z ≤ ‖omega cell z‖ ^ 2 := by
    intro z
    have e : omega cell z = Fpt cell z + gam cell z := by simp [gam]
    rw [e, norm_add_sq_real]
    have h1 := norm_sub_sq_real (gam cell z) (V z)
    have h0 := sq_nonneg ‖gam cell z - V z‖
    simp only [h]
    rw [real_inner_comm (Fpt cell z)]
    nlinarith
  have hball : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, ∀ y, dist y (cell j).x < η → y ∈ (cell j).D := by
    rw [eventually_all]; intro j
    obtain ⟨r, hr, hb⟩ := (cell j).mem_interior
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη y hy using hb y (hy.trans hη.2)
  have hineq : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∫ y in capsExterior X η, ‖Fpt cell y‖ ^ 2 ∂σ) / (2 * π) + m * log η +
        (∫ y in capsExterior X η, h y ∂σ) / (2 * π) ≤
      ∑ i, ((∫ y in (cell i).D \ ball (cell i).x η, ‖(cell i).E y‖ ^ 2 ∂σ) / (2 * π) +
        log η) := by
    filter_upwards [hball, self_mem_nhdsWithin] with η hb hη
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← cell_energy_eq hdisj hη hb]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmono : ∫ y in capsExterior X η, ‖Fpt cell y‖ ^ 2 ∂σ + ∫ y in capsExterior X η, h y ∂σ ≤
        ∫ y in capsExterior X η, ‖omega cell y‖ ^ 2 ∂σ := by
      rw [← integral_add (integrableOn_Fpt_sq hη) ih.integrableOn]
      exact integral_mono ((integrableOn_Fpt_sq hη).add ih.integrableOn)
        (integrableOn_omega_sq hdisj hη) (fun z => hpt z)
    have h2π : 0 < 2 * π := by positivity
    have := div_le_div_of_nonneg_right hmono h2π.le
    rw [add_div] at this
    linarith
  have hlim := le_of_tendsto_of_tendsto
    ((tendsto_point_energy hinj).add ((tendsto_setIntegral_exterior (cell := cell) ih).div_const
      (2 * π)))
    (tendsto_finsetSum _ fun i _ => (cell i).energy) hineq
  -- the value of `∫ h`
  have hγF : ∫ z, ⟪gam cell z, Fpt cell z⟫_ℝ ∂σ =
      ∑ q, (2 * π * m * background - 2 * π / A * ∑ i, sm (cell i).D (cell q).x) := by
    simp_rw [Fpt, inner_sum]
    rw [integral_finsetSum _ fun q _ => igp q]
    exact sum_congr rfl fun q _ => pair_gam cell _ (integrable_gam_pole hdisj q)
  have hγV : ∫ z, ⟪gam cell z, V z⟫_ℝ ∂σ = -(1 / A) * ∫ z, ⟪gam cell z, Fnu cell z⟫_ℝ ∂σ := by
    simp only [V, inner_smul_right]; rw [integral_const_mul]
  have hVV : ∫ z, ‖V z‖ ^ 2 ∂σ = (1 / A) ^ 2 * ∫ z, ‖Fnu cell z‖ ^ 2 ∂σ := by
    simp only [V, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hA), mul_pow]
    rw [integral_const_mul]
  have hint : ∫ z, h z ∂σ = 2 * ∫ z, ⟪gam cell z, Fpt cell z⟫_ℝ ∂σ +
      2 * ∫ z, ⟪gam cell z, V z⟫_ℝ ∂σ - ∫ z, ‖V z‖ ^ 2 ∂σ := by
    have i12 : Integrable (fun z => 2 * ⟪gam cell z, Fpt cell z⟫_ℝ + 2 * ⟪gam cell z, V z⟫_ℝ) σ :=
      (igF.const_mul 2).add (igV.const_mul 2)
    simp only [h]
    rw [integral_sub i12 iVV,
      integral_add (igF.const_mul 2) (igV.const_mul 2), integral_const_mul, integral_const_mul]
  rw [hint, hγF, hγV, hVV, integral_gam_Fnu hdisj, integral_Fnu_sq, orderedEnergy_eq_sum_lk] at hlim
  -- algebra
  set S1 := ∑ q, ∑ i, sm (cell i).D (cell q).x with hS1
  set S2 := ∑ j, ∑ i, ∫ y in (cell j).D, sm (cell i).D y ∂σ with hS2
  have hB : ∑ i, ∑ j, B A ((cell i).x, (cell i).D) ((cell j).x, (cell j).D) =
      ∑ i, ∑ j, lk (cell i).x (cell j).x - 2 * S1 / A + S2 / A ^ 2 := by
    simp_rw [B_expand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => sm (cell i).D (cell j).x),
      Finset.sum_comm (f := fun i j => ∫ w in (cell j).D, sm (cell i).D w ∂σ)]
    ring
  have hΛ : ∑ q, (2 * π * m * background - 2 * π / A * ∑ i, sm (cell i).D (cell q).x) =
      m * (2 * π * m * background) - 2 * π / A * S1 := by
    rw [Finset.sum_sub_distrib,
      ← Finset.mul_sum (s := univ) (f := fun q => ∑ i, sm (cell i).D (cell q).x), ← hS1]
    simp
  have hF1 : ∑ j, (A * (2 * π * m * background) -
        2 * π / A * ∑ i, ∫ y in (cell j).D, sm (cell i).D y ∂σ) =
      m * (A * (2 * π * m * background)) - 2 * π / A * S2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum (s := univ)
      (f := fun j => ∑ i, ∫ y in (cell j).D, sm (cell i).D y ∂σ), ← hS2]
    simp
  have hF2 : ∑ j, ∑ i, (2 * π * ∫ y in (cell j).D, sm (cell i).D y ∂σ -
        A * (A * (2 * π * background))) =
      2 * π * S2 - m * (m * (A * (A * (2 * π * background)))) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hS2]
    simp; ring
  rw [hΛ, hF1, hF2] at hlim
  rw [hB]
  have hπ : π ≠ 0 := pi_ne_zero
  have key : ∑ i, ∑ j, lk (cell i).x (cell j).x - background * (m : ℝ) ^ 2 +
      (2 * (m * (2 * π * m * background) - 2 * π / A * S1) +
        2 * (-(1 / A) * (m * (A * (2 * π * m * background)) - 2 * π / A * S2)) -
        (1 / A) ^ 2 * (2 * π * S2 - m * (m * (A * (A * (2 * π * background)))))) / (2 * π) =
      ∑ i, ∑ j, lk (cell i).x (cell j).x - 2 * S1 / A + S2 / A ^ 2 := by
    field_simp
    ring
  linarith

end Paper3.SqrtUpper.E
