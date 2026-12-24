import SqrtUpper.Statements
import SphericalPoleRenormalization
import SphericalCrossInteraction
import LowerBound.S3Caps

/-!
# Node E, basic facts: the logarithmic kernel and the area measure

For node E (the energy criterion). The kernel `lk x y = −log |x − y|` (with Lean's
`log 0 = 0`, so `lk x x = 0`), its integrability against `σ` and `σ ⊗ σ`, its mean `4πκ`, and
elementary facts on `σ`: total mass `4π`, no atoms, balls have positive measure, and sums of set
integrals over sets meeting pairwise in null sets.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

/-- The logarithmic kernel `−log |x − y|`. -/
def lk (x y : Point) : ℝ := -log (dist x y)

theorem kappa_eq : Smale7.ErrorControl.RouteA.kappa = background := by
  simp [Smale7.ErrorControl.RouteA.kappa, background]

theorem lk_comm (x y : Point) : lk x y = lk y x := by simp [lk, dist_comm]

@[simp] theorem lk_self (x : Point) : lk x x = 0 := by simp [lk]

theorem dist_le_two (x y : Point) : dist x y ≤ 2 := by
  change dist (x : Space) (y : Space) ≤ 2
  have h := norm_sub_le (x : Space) (y : Space)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at h
  rw [dist_eq_norm]; linarith

theorem lk_ge (x y : Point) : -log 2 ≤ lk x y := by
  unfold lk
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h | h
  · rw [← h]; simp [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · exact neg_le_neg (log_le_log h (dist_le_two x y))

theorem abs_lk_le (x y : Point) : |lk x y| ≤ lk x y + 2 * log 2 := by
  have h := lk_ge x y
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [abs_le]; constructor <;> linarith

theorem measurable_lk : Measurable (Function.uncurry lk) := by
  unfold lk
  exact (continuous_dist.measurable.log).neg

theorem integrable_lk (x : Point) : Integrable (lk x) σ := by
  have h := sphere_log_integrable pole x
  refine h.congr (ae_of_all _ fun y => ?_)
  simp [lk, dist_comm]

theorem integrable_lk_right (y : Point) : Integrable (fun x => lk x y) σ := by
  simpa [lk_comm _ y] using integrable_lk y

theorem integral_lk (x : Point) : ∫ y, lk x y ∂σ = 4 * π * background := by
  rw [← sphere_log_mean pole x]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [lk, dist_comm])

theorem integral_lk_right (y : Point) : ∫ x, lk x y ∂σ = 4 * π * background := by
  simpa [lk_comm _ y] using integral_lk y

/-- A uniform bound for `∫ |lk x ·| dσ`. -/
def C0 : ℝ := 4 * π * background + 2 * log 2 * σ.real Set.univ

theorem integral_abs_lk_le (x : Point) : ∫ y, |lk x y| ∂σ ≤ C0 := by
  calc ∫ y, |lk x y| ∂σ ≤ ∫ y, (lk x y + 2 * log 2) ∂σ :=
        integral_mono (integrable_lk x).abs ((integrable_lk x).add (integrable_const _))
          (fun y => abs_lk_le x y)
    _ = C0 := by
        rw [integral_add (integrable_lk x) (integrable_const _), integral_lk, integral_const]
        simp [C0, smul_eq_mul, mul_comm]

theorem integral_abs_lk_le_right (y : Point) : ∫ x, |lk x y| ∂σ ≤ C0 := by
  simpa [lk_comm _ y] using integral_abs_lk_le y

theorem integrable_lk_prod : Integrable (Function.uncurry lk) (σ.prod σ) := by
  rw [integrable_prod_iff measurable_lk.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => integrable_lk x, ?_⟩
  refine Integrable.mono' (integrable_const C0) ?_ (ae_of_all _ fun x => ?_)
  · exact (measurable_lk.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa [Function.uncurry, Real.norm_eq_abs] using integral_abs_lk_le x

/-! ## The measure `σ` -/

theorem σ_univ : σ.real Set.univ = 4 * π := sphereArea_total pole

theorem σ_singleton (x : Point) : σ {x} = 0 := by
  have h := sphereArea_ae_ne pole x
  rw [ae_iff] at h
  change sphereArea pole {x} = 0
  simpa using h

instance : NullSingletonClass σ := ⟨σ_singleton⟩

theorem ae_ne (x : Point) : ∀ᵐ y ∂σ, y ≠ x := sphereArea_ae_ne pole x

theorem σ_ball_pos (x : Point) {r : ℝ} (hr : 0 < r) : 0 < σ (ball x r) := by
  have h := Strain.sphereArea_ball pole x (c := min r 2) (lt_min hr (by norm_num)) (min_le_right _ _)
  have hp : 0 < σ.real (ball x (min r 2)) := by
    change 0 < (sphereArea pole).real _
    rw [h]; have := lt_min hr (by norm_num : (0:ℝ) < 2); positivity
  have hm : σ (ball x (min r 2)) ≤ σ (ball x r) := measure_mono (ball_subset_ball (min_le_left _ _))
  rw [pos_iff_ne_zero]; intro h0
  have h1 : σ (ball x (min r 2)) = 0 := le_antisymm (h0 ▸ hm) (zero_le)
  simp [Measure.real, h1] at hp

theorem σ_finite_null (s : Set Point) (hs : s.Finite) : σ s = 0 :=
  hs.measure_zero σ

/-! ## Sums of set integrals -/

theorem sum_setIntegral_eq {ι : Type*} [Fintype ι] (S : ι → Set Point)
    (hS : ∀ i, MeasurableSet (S i)) (hd : ∀ i j, i ≠ j → σ (S i ∩ S j) = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E} (hf : Integrable f σ) :
    ∑ i, ∫ y in S i, f y ∂σ = ∫ y in ⋃ i, S i, f y ∂σ := by
  rw [integral_iUnion_ae (fun i => (hS i).nullMeasurableSet)
    (fun i j hij => (hd i j hij : σ (S i ∩ S j) = 0)) hf.integrableOn, tsum_fintype]

theorem measureReal_iUnion_eq {ι : Type*} [Fintype ι] (S : ι → Set Point)
    (hS : ∀ i, MeasurableSet (S i)) (hd : ∀ i j, i ≠ j → σ (S i ∩ S j) = 0) :
    σ.real (⋃ i, S i) = ∑ i, σ.real (S i) := by
  have h := sum_setIntegral_eq S hS hd (f := fun _ => (1:ℝ)) (integrable_const _)
  simpa [integral_const, Measure.restrict_apply MeasurableSet.univ] using h.symm

/-- If the sets fill `S²` up to a null set, set integrals add up to the full integral. -/
theorem sum_setIntegral_eq_integral {ι : Type*} [Fintype ι] (S : ι → Set Point)
    (hS : ∀ i, MeasurableSet (S i)) (hd : ∀ i j, i ≠ j → σ (S i ∩ S j) = 0)
    (hfull : ∑ i, σ.real (S i) = 4 * π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E} (hf : Integrable f σ) :
    ∑ i, ∫ y in S i, f y ∂σ = ∫ y, f y ∂σ := by
  rw [sum_setIntegral_eq S hS hd hf]
  have hU : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have hc : σ (⋃ i, S i)ᶜ = 0 := by
    have h1 := measureReal_compl (μ := σ) hU
    rw [measureReal_iUnion_eq S hS hd, hfull, σ_univ, sub_self] at h1
    rw [← ofReal_measureReal (measure_ne_top _ _), h1, ENNReal.ofReal_zero]
  calc ∫ y in ⋃ i, S i, f y ∂σ = ∫ y in Set.univ, f y ∂σ :=
        setIntegral_congr_set (by rw [ae_eq_univ]; exact hc)
    _ = _ := setIntegral_univ

end Paper3.SqrtUpper.E
