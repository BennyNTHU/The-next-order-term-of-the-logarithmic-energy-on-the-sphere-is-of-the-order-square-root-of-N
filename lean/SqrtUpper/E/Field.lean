import SqrtUpper.E.Cell
import SqrtUpper.E.Choice

/-!
# Node E, Step 3 (part 1): the field of a family of regular cells

For regular cells `(D_i, x_i, E_i)` (`i < m`) of area `A` meeting pairwise in null sets:
* `omega` = the field `E_i` on `D_i` and `0` elsewhere; `Fpt = Σ_i ∇(−log|· − x_i|)`;
  `gam = omega − Fpt`;
* `pair_gam` (the key identity, from the weak identities of the cells and Chandler's
  `poleGradient_pairing`): if `|gam| / |· − y|` is integrable, then
  `∫ ⟨gam, ∇(−log|· − y|)⟩ = 2πmκ − (2π/A) Σ_i ∫_{D_i} lk(·, y)`;
* `integrable_gam_pole`: the hypothesis holds at every cell point `y = x_q`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

variable {A : ℝ} {m : ℕ}

theorem integrable_poleGradient (x : Point) : Integrable (poleGradient x) σ :=
  (spherical_reciprocal_integrable pole x).mono' (poleGradient_measurable x).aestronglyMeasurable
    (ae_of_all _ fun y => poleGradient_norm_le x y)

/-- The field of the cells: `E_i` on `D_i`, `0` outside the cells. -/
def omega (cell : Fin m → RegularCell A) (z : Point) : Space :=
  ∑ i, (cell i).D.indicator (cell i).E z

/-- The field of the cell points. -/
def Fpt (cell : Fin m → RegularCell A) (z : Point) : Space := ∑ i, poleGradient (cell i).x z

/-- `γ = ω − Fpt`. -/
def gam (cell : Fin m → RegularCell A) (z : Point) : Space := omega cell z - Fpt cell z

variable (cell : Fin m → RegularCell A)

theorem integrable_omega : Integrable (omega cell) σ :=
  integrable_finsetSum _ fun i _ =>
    (cell i).integrableOn_E.integrable_indicator (cell i).measurableSet_D

theorem integrable_Fpt : Integrable (Fpt cell) σ :=
  integrable_finsetSum _ fun i _ => integrable_poleGradient _

theorem integrable_gam : Integrable (gam cell) σ := (integrable_omega cell).sub (integrable_Fpt cell)

theorem measurable_Fpt : Measurable (Fpt cell) :=
  Finset.measurable_sum _ fun i _ => poleGradient_measurable _

/-- Pairing with a bounded field. -/
theorem integrable_inner_bdd {μ : Measure Point} {f g : Point → Space} (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => ⟪f z, g z⟫_ℝ) μ := by
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.inner hg) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _))

theorem integral_inner_omega (g : Point → Space)
    (hg : ∀ i, IntegrableOn (fun z => ⟪(cell i).E z, g z⟫_ℝ) (cell i).D σ) :
    ∫ z, ⟪omega cell z, g z⟫_ℝ ∂σ = ∑ i, ∫ z in (cell i).D, ⟪(cell i).E z, g z⟫_ℝ ∂σ := by
  have hp : ∀ z, ⟪omega cell z, g z⟫_ℝ =
      ∑ i, (cell i).D.indicator (fun z => ⟪(cell i).E z, g z⟫_ℝ) z := by
    intro z
    rw [omega, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : z ∈ (cell i).D
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  simp_rw [hp]
  rw [integral_finsetSum _ fun i _ => (hg i).integrable_indicator (cell i).measurableSet_D]
  exact sum_congr rfl fun i _ => integral_indicator (cell i).measurableSet_D

variable {cell}

/-- Almost every point lies in at most one cell. -/
theorem ae_unique (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    ∀ᵐ z ∂σ, ∀ i j, z ∈ (cell i).D → z ∈ (cell j).D → i = j := by
  have h : ∀ i j, ∀ᵐ z ∂σ, z ∈ (cell i).D → z ∈ (cell j).D → i = j := by
    intro i j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ _ => hij
    · rw [ae_iff]
      refine measure_mono_null (fun z hz => ?_) (hdisj i j hij)
      simp only [Classical.not_imp, Set.mem_setOf_eq] at hz
      exact ⟨hz.1, hz.2.1⟩
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h i

theorem omega_eq_of_mem (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    ∀ᵐ z ∂σ, ∀ i, z ∈ (cell i).D → omega cell z = (cell i).E z := by
  filter_upwards [ae_unique hdisj] with z hz i hi
  rw [omega, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (hz j i hj hi)) _
  · intro h; exact absurd (mem_univ i) h

/-- The cell points are distinct. -/
theorem injective_x (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) :
    Function.Injective fun i => (cell i).x := by
  intro i j hij
  by_contra hne
  obtain ⟨r, hr, hb⟩ := (cell i).mem_interior
  obtain ⟨r', hr', hb'⟩ := (cell j).mem_interior
  have hsub : ball (cell i).x (min r r') ⊆ (cell i).D ∩ (cell j).D := by
    intro y hy
    rw [mem_ball] at hy
    refine ⟨hb y (lt_of_lt_of_le hy (min_le_left _ _)), hb' y ?_⟩
    simp only at hij
    rw [← hij]; exact lt_of_lt_of_le hy (min_le_right _ _)
  have := σ_ball_pos (cell i).x (lt_min hr hr')
  exact absurd (measure_mono_null hsub (hdisj i j hne)) this.ne'

variable (cell)

/-- **The key identity.** -/
theorem pair_gam (y : Point) (hy : Integrable (fun z => ‖gam cell z‖ * (dist z y)⁻¹) σ) :
    ∫ z, ⟪gam cell z, poleGradient y z⟫_ℝ ∂σ =
      2 * π * m * background - 2 * π / A * ∑ i, sm (cell i).D y := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd' (n : ℕ) : d n ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have d0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsGb (n : ℕ) (z : Point) : ‖sG (d n) y z‖ ≤ (d n)⁻¹ := (sG_norm_bound (hd n) y z).1
  -- the identity for each smoothing
  have hn (n : ℕ) : ∫ z, ⟪gam cell z, sG (d n) y z⟫_ℝ ∂σ =
      -(2 * π / A) * ∑ i, ∫ z in (cell i).D, sK (d n) y z ∂σ +
        m * (∫ z, sK (d n) y z ∂σ) / 2 := by
    have h1 : Integrable (fun z => ⟪omega cell z, sG (d n) y z⟫_ℝ) σ :=
      integrable_inner_bdd (integrable_omega cell) (measurable_sG _ y).aestronglyMeasurable (hsGb n)
    have h2 : ∀ p, Integrable (fun z => ⟪poleGradient (cell p).x z, sG (d n) y z⟫_ℝ) σ :=
      fun p => integrable_inner_bdd (integrable_poleGradient _)
        (measurable_sG _ y).aestronglyMeasurable (hsGb n)
    simp_rw [gam, inner_sub_left]
    rw [integral_sub h1 (by simp_rw [Fpt, sum_inner]; exact integrable_finsetSum _ fun p _ => h2 p)]
    rw [integral_inner_omega cell _ fun i => integrable_inner_bdd (cell i).integrableOn_E
      (measurable_sG _ y).aestronglyMeasurable (hsGb n)]
    simp_rw [Fpt, sum_inner]
    rw [integral_finsetSum _ fun p _ => h2 p]
    simp_rw [(cell _).pair_sG (hd n) y, pairing_sK (hd n)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  -- the limit
  have hleft : Tendsto (fun n => ∫ z, ⟪gam cell z, sG (d n) y z⟫_ℝ ∂σ) atTop
      (𝓝 (∫ z, ⟪gam cell z, poleGradient y z⟫_ℝ ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖gam cell z‖ * (dist z y)⁻¹)
      (fun n => (integrable_gam cell).aestronglyMeasurable.inner
        (measurable_sG _ y).aestronglyMeasurable) hy
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (sG_norm_bound (hd n) y z).2 (norm_nonneg _))
    · filter_upwards [ae_ne y] with z hz
      exact tendsto_const_nhds.inner (sG_limit hz d0)
  have hright : Tendsto (fun n => -(2 * π / A) * ∑ i, ∫ z in (cell i).D, sK (d n) y z ∂σ +
        m * (∫ z, sK (d n) y z ∂σ) / 2) atTop
      (𝓝 (-(2 * π / A) * ∑ i, ∫ z in (cell i).D, lk y z ∂σ +
        m * (∫ z in Set.univ, lk y z ∂σ) / 2)) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_integral_sK hd hd' d0 y).const_mul _).add
      (((tendsto_integral_sK hd hd' d0 y (S := Set.univ)).const_mul (m : ℝ)).div_const 2 |>.congr ?_)
    intro n; simp
  have e := tendsto_nhds_unique hleft (hright.congr fun n => (hn n).symm)
  rw [e, Measure.restrict_univ, integral_lk]
  simp_rw [setIntegral_lk_left]
  ring

variable {cell}

/-- At a cell point, `|gam| / |· − x_q|` is integrable. -/
theorem integrable_gam_pole (hdisj : ∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) (q : Fin m) :
    Integrable (fun z => ‖gam cell z‖ * (dist z (cell q).x)⁻¹) σ := by
  obtain ⟨r, hr, M, hM⟩ := (cell q).pole_bound
  obtain ⟨r', hr', hb⟩ := (cell q).mem_interior
  set x := (cell q).x with hx
  set ρ := min r r' with hρ
  have hρ0 : 0 < ρ := lt_min hr hr'
  have hinj := injective_x hdisj
  let g : Point → ℝ := fun z => |M| * (dist z x)⁻¹ + ρ⁻¹ * ‖omega cell z‖ + ρ⁻¹ * (dist z x)⁻¹ +
    ∑ p ∈ univ.erase q, (dist z (cell p).x)⁻¹ * (dist z x)⁻¹
  have hrec : Integrable (fun z => (dist z x)⁻¹) σ := spherical_reciprocal_integrable pole x
  have hg : Integrable g σ := by
    refine (((hrec.const_mul _).add ((integrable_omega cell).norm.const_mul _)).add
      (hrec.const_mul _)).add (integrable_finsetSum _ fun p hp => ?_)
    exact spherical_gradient_product_integrable pole (fun h => (mem_erase.mp hp).1 (hinj h))
  refine hg.mono' ((integrable_gam cell).aestronglyMeasurable.norm.mul
    (measurable_dist.comp (measurable_id.prodMk measurable_const)).inv.aestronglyMeasurable) ?_
  filter_upwards [omega_eq_of_mem hdisj, ae_ne x] with z hω hzx
  have hd : 0 < dist z x := dist_pos.mpr hzx
  have hdi : 0 ≤ (dist z x)⁻¹ := inv_nonneg.mpr hd.le
  have hsplit : gam cell z = (omega cell z - poleGradient x z) -
      ∑ p ∈ univ.erase q, poleGradient (cell p).x z := by
    rw [gam, Fpt, ← Finset.add_sum_erase _ _ (mem_univ q)]; abel
  have hn : ‖gam cell z‖ ≤ ‖omega cell z - poleGradient x z‖ +
      ∑ p ∈ univ.erase q, (dist z (cell p).x)⁻¹ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => poleGradient_norm_le _ _)
  have key : ‖omega cell z - poleGradient x z‖ * (dist z x)⁻¹ ≤
      |M| * (dist z x)⁻¹ + ρ⁻¹ * ‖omega cell z‖ + ρ⁻¹ * (dist z x)⁻¹ := by
    by_cases hz : dist z x < ρ
    · have hzD : z ∈ (cell q).D := hb z (lt_of_lt_of_le hz (min_le_right _ _))
      rw [hω q hzD]
      have := hM z hzD hzx (lt_of_lt_of_le hz (min_le_left _ _))
      have h1 : ‖(cell q).E z - poleGradient x z‖ * (dist z x)⁻¹ ≤ |M| * (dist z x)⁻¹ :=
        mul_le_mul_of_nonneg_right (this.trans (le_abs_self M)) hdi
      have h2 : 0 ≤ ρ⁻¹ * ‖(cell q).E z‖ := by positivity
      have h3 : 0 ≤ ρ⁻¹ * (dist z x)⁻¹ := by positivity
      linarith
    · push Not at hz
      have hinv : (dist z x)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 hz
      have h1 : ‖omega cell z - poleGradient x z‖ ≤ ‖omega cell z‖ + (dist z x)⁻¹ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (poleGradient_norm_le _ _))
      have h2 : ‖omega cell z - poleGradient x z‖ * (dist z x)⁻¹ ≤
          (‖omega cell z‖ + (dist z x)⁻¹) * ρ⁻¹ :=
        mul_le_mul h1 hinv hdi (by positivity)
      have h3 : 0 ≤ |M| * (dist z x)⁻¹ := by positivity
      have h4 : (‖omega cell z‖ + (dist z x)⁻¹) * ρ⁻¹ =
          ρ⁻¹ * ‖omega cell z‖ + ρ⁻¹ * (dist z x)⁻¹ := by ring
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖gam cell z‖ * (dist z x)⁻¹ ≤ (‖omega cell z - poleGradient x z‖ +
        ∑ p ∈ univ.erase q, (dist z (cell p).x)⁻¹) * (dist z x)⁻¹ :=
        mul_le_mul_of_nonneg_right hn hdi
    _ = ‖omega cell z - poleGradient x z‖ * (dist z x)⁻¹ +
        ∑ p ∈ univ.erase q, (dist z (cell p).x)⁻¹ * (dist z x)⁻¹ := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ g z := by simp only [g]; linarith

/-! ## The background field -/

theorem measurable_poleGradient₂ : Measurable (fun p : Point × Point => poleGradient p.2 p.1) := by
  unfold poleGradient; fun_prop

theorem integral_reciprocal (z : Point) : ∫ y, (dist z y)⁻¹ ∂σ = 4 * π := by
  rw [← spherical_reciprocal_chord pole z]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [dist_comm])

theorem integrable_reciprocal (z : Point) : Integrable (fun y => (dist z y)⁻¹) σ := by
  have h := spherical_reciprocal_integrable pole z
  exact h.congr (ae_of_all _ fun y => by simp [dist_comm])

/-- `∫_S (|h(z)| / |z − y|) dσ(y) dσ(z)` is finite. -/
theorem integrable_prod_scalar {h : Point → Space} (hh : Integrable h σ) (S : Set Point) :
    Integrable (fun p : Point × Point => ‖h p.1‖ * (dist p.1 p.2)⁻¹) (σ.prod (σ.restrict S)) := by
  have hm : AEStronglyMeasurable (fun p : Point × Point => ‖h p.1‖ * (dist p.1 p.2)⁻¹)
      (σ.prod (σ.restrict S)) :=
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).norm.mul
      measurable_dist.inv.aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun z => by
    simpa using ((integrable_reciprocal z).restrict (s := S)).const_mul ‖h z‖, ?_⟩
  refine (hh.norm.mul_const (4 * π)).mono' hm.norm.integral_prod_right' (ae_of_all _ fun z => ?_)
  have hnn : ∀ y, 0 ≤ ‖h z‖ * (dist z y)⁻¹ := fun y => by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
  rw [abs_of_nonneg (integral_nonneg fun y => hnn y), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← integral_reciprocal z]
  exact setIntegral_le_integral (integrable_reciprocal z) (ae_of_all _ fun y => by positivity)

theorem integrable_prod_inner {h : Point → Space} (hh : Integrable h σ) (S : Set Point) :
    Integrable (fun p : Point × Point => ⟪h p.1, poleGradient p.2 p.1⟫_ℝ)
      (σ.prod (σ.restrict S)) := by
  refine (integrable_prod_scalar hh S).mono'
    ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner
      measurable_poleGradient₂.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (poleGradient_norm_le _ _) (norm_nonneg _))

/-- The (unnormalised) field of the background: `Fnu z = Σ_j ∫_{D_j} ∇(−log|z − y|) dσ(y)`. -/
def Fnu (cell : Fin m → RegularCell A) (z : Point) : Space :=
  ∑ j, ∫ y in (cell j).D, poleGradient y z ∂σ

theorem integrable_poleGradient_left (z : Point) {S : Set Point} :
    IntegrableOn (fun y => poleGradient y z) S σ :=
  ((integrable_reciprocal z).mono'
    (measurable_poleGradient₂.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => poleGradient_norm_le y z)).integrableOn

theorem norm_integral_pole_le (z : Point) (S : Set Point) :
    ‖∫ y in S, poleGradient y z ∂σ‖ ≤ 4 * π := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_reciprocal z]
  refine (setIntegral_le_integral ?_ (ae_of_all _ fun y => norm_nonneg _)).trans ?_
  · exact (integrable_reciprocal z).mono'
      (measurable_poleGradient₂.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_norm]; exact poleGradient_norm_le y z)
  · exact integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (integrable_reciprocal z)
      (ae_of_all _ fun y => poleGradient_norm_le y z)

theorem norm_Fnu_le (z : Point) : ‖Fnu cell z‖ ≤ m * (4 * π) := by
  unfold Fnu
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j _ => norm_integral_pole_le z (cell j).D).trans ?_
  simp

theorem integrable_Fnu : Integrable (Fnu cell) σ := by
  unfold Fnu
  refine integrable_finsetSum _ fun j _ => Integrable.of_bound
    (measurable_poleGradient₂.stronglyMeasurable.integral_prod_right'
      (ν := σ.restrict (cell j).D)).aestronglyMeasurable (4 * π)
    (ae_of_all _ fun z => norm_integral_pole_le z (cell j).D)

/-- Pairing with the background field, by Fubini. -/
theorem integral_inner_Fnu {h : Point → Space} (hh : Integrable h σ) :
    ∫ z, ⟪h z, Fnu cell z⟫_ℝ ∂σ =
      ∑ j, ∫ y in (cell j).D, ∫ z, ⟪h z, poleGradient y z⟫_ℝ ∂σ ∂σ := by
  have hp : ∀ z, ⟪h z, Fnu cell z⟫_ℝ =
      ∑ j, ∫ y in (cell j).D, ⟪h z, poleGradient y z⟫_ℝ ∂σ := by
    intro z
    rw [Fnu, inner_sum]
    exact sum_congr rfl fun j _ => (integral_inner (integrable_poleGradient_left z) (h z)).symm
  simp_rw [hp]
  rw [integral_finsetSum _ fun j _ => (integrable_prod_inner hh (cell j).D).integral_prod_left]
  exact sum_congr rfl fun j _ => integral_integral_swap (integrable_prod_inner hh (cell j).D)

end Paper3.SqrtUpper.E
