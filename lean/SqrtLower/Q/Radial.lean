import SqrtLower.Steps

/-!
# Node Q, part 1: radial profiles `Ψ = G ∘ r` and the layer formula for `∫ Ψ dν`

For `y₀ ∈ S²`, `r(x) = ∠(x, y₀)` and a measurable profile
`g : ℝ → ℝ` with `|g| ≤ 1`, put `G(ρ) = ∫_ρ^π g` and `Ψ = G ∘ r` (`radial g y₀`).

* `radial_lip`: `Ψ` is `1`-Lipschitz for the angle (`|G'| ≤ 1`, triangle inequality for angles).
* `radial_eq_of_uIcc`: `Ψ x = Ψ y` when `g = 0` on `[r x, r y]`.
* `uIcc_angle_subset`: for a face `t ∈ T`, the values of `r` on its region form an interval
  through `r(Z t.1)` (the region is a continuous image of the planar triangle; `NonDeg`).
* `nuInt_radial` (Fubini): `∫ Ψ dν = ∫_{(0,π]} g(s) ν(B(s)) ds`, `B(s) = {r < s}`,
  `ν(B(s)) = (π/3) n(s) − σ(B(s))` (`nuAt`).
-/

open Finset Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

local notation "∠" => InnerProductGeometry.angle

/-- `Ψ(x) = G(r(x)) = ∫_{r(x)}^π g`, `r(x) = ∠(x, y₀)`. -/
noncomputable def radial (g : ℝ → ℝ) (y₀ x : Space) : ℝ := ∫ s in (∠ x y₀)..π, g s

/-! ## 1. Lipschitz and constancy -/

theorem ii_of_bdd {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ 1) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hg.aestronglyMeasurable
    (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hb s)

theorem radial_sub {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ 1) (y₀ x y : Space) :
    radial g y₀ x - radial g y₀ y = ∫ s in (∠ x y₀)..(∠ y y₀), g s := by
  unfold radial
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_of_bdd hg hb (∠ x y₀) (∠ y y₀))
    (ii_of_bdd hg hb _ π), add_sub_cancel_right]

/-- Spherical triangle inequality for the distance to `y₀`. -/
theorem abs_angle_sub_le (x y y₀ : Space) : |∠ x y₀ - ∠ y y₀| ≤ ∠ x y := by
  have h1 := InnerProductGeometry.angle_le_angle_add_angle x y y₀
  have h2 := InnerProductGeometry.angle_le_angle_add_angle y x y₀
  rw [InnerProductGeometry.angle_comm y x] at h2
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- `Ψ = G ∘ r` is `1`-Lipschitz for the angle. -/
theorem radial_lip {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ 1) (y₀ x y : Space) :
    |radial g y₀ x - radial g y₀ y| ≤ ∠ x y := by
  rw [radial_sub hg hb]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ∠ x y₀) (b := ∠ y y₀)
    (C := 1) (f := g) fun s _ => by simpa [Real.norm_eq_abs] using hb s
  rw [Real.norm_eq_abs, one_mul, abs_sub_comm] at h
  exact h.trans (abs_angle_sub_le x y y₀)

/-- `Ψ x = Ψ y` when `g` vanishes on `[r x, r y]`. -/
theorem radial_eq_of_uIcc {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ 1) {y₀ x y : Space}
    (h0 : ∀ s ∈ uIcc (∠ x y₀) (∠ y y₀), g s = 0) : radial g y₀ x = radial g y₀ y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ∠ x y₀) (b := ∠ y y₀)
    (C := 0) (f := g) fun s hs => by rw [h0 s (uIoc_subset_uIcc hs), norm_zero]
  rw [zero_mul, norm_le_zero_iff, ← radial_sub hg hb] at h
  linarith


/-! ## 2. The values of `r` on a region form an interval -/

open Smale7.ErrorControl.RouteAGL (Bary bary surfTri_weak) in
/-- For a face `t ∈ T`, `[r x, r(Z t.1)] ⊆ r(t̂)` for every `x ∈ t̂`: the path
`λ ↦ π(Bary(λa, λb))`, `λ ∈ [0, 1]`, stays in `t̂` and `r` is continuous along it
(the planar triangle avoids `0`). -/
theorem uIcc_angle_subset {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) {y₀ : Space} (hy : y₀ ≠ 0) {x : Space} (hx : x ∈ region Z t) :
    uIcc (∠ x y₀) (∠ (Z t.1) y₀) ⊆ (fun p => ∠ p y₀) '' region Z t := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  have hnd := (surfTri_weak hZ1 hinj hpos hN ht).nonDeg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  set p : ℝ → Space := fun l => Bary Z t (l * a) (l * b) with hp
  have hpc : Continuous p := by
    simp only [hp, Bary, bary]; fun_prop
  have hpne : ∀ l ∈ uIcc (1 : ℝ) 0, p l ≠ 0 := by
    intro l hl
    rw [Set.uIcc_of_ge zero_le_one] at hl
    exact hnd _ _ (mul_nonneg hl.1 ha) (mul_nonneg hl.1 hb)
      (by nlinarith [hl.1, hl.2])
  have hfc : ContinuousOn (fun l => ∠ (p l) y₀) (uIcc 1 0) := by
    intro l hl
    have hca := InnerProductGeometry.continuousAt_angle (x := (p l, y₀)) (hpne l hl) hy
    exact (hca.comp (f := fun l => (p l, y₀)) (by fun_prop)).continuousWithinAt
  have hsm : ∀ l ∈ uIcc (1 : ℝ) 0, ∠ (‖p l‖⁻¹ • p l) y₀ = ∠ (p l) y₀ := fun l hl =>
    InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr (hpne l hl)))
  have h1 : ∠ (‖Bary Z t a b‖⁻¹ • Bary Z t a b) y₀ = ∠ (p 1) y₀ := by
    rw [← hsm 1 (by simp)]; simp [hp]
  have h0 : ∠ (Z t.1) y₀ = ∠ (p 0) y₀ := by
    simp [hp, Bary, bary]
  rw [h1, h0]
  refine (intermediate_value_uIcc hfc).trans ?_
  rintro _ ⟨l, hl, rfl⟩
  have hl' := hl
  rw [Set.uIcc_of_ge zero_le_one] at hl'
  exact ⟨‖p l‖⁻¹ • p l, ⟨l * a, l * b, mul_nonneg hl'.1 ha, mul_nonneg hl'.1 hb,
    by nlinarith [hl'.1, hl'.2], rfl⟩, hsm l hl⟩


/-! ## 3. The layer formula -/

/-- `σ(B(s))`, `B(s) = {x ∈ S² : ∠(x, y₀) < s}`. -/
noncomputable def capA (y₀ : Space) (s : ℝ) : ℝ := areaS.real {x : Point | ∠ (x : Space) y₀ < s}

/-- `n(s) = Σ_{x_v ∈ B(s)} q_v`. -/
noncomputable def nAt (Z : Fin N → Space) (y₀ : Space) (s : ℝ) : ℝ :=
  ∑ v, charge Z v * if ∠ (Z v) y₀ < s then 1 else 0

/-- `ν(B(s)) = (π/3) n(s) − σ(B(s))`. -/
noncomputable def nuAt (Z : Fin N → Space) (y₀ : Space) (s : ℝ) : ℝ :=
  π / 3 * nAt Z y₀ s - capA y₀ s

theorem continuous_angle_point (y₀ : Space) : Continuous fun x : Point => ∠ (x : Space) y₀ :=
  continuous_of_angle_lip fun x y _ _ => abs_angle_sub_le x y y₀

theorem capA_mono (y₀ : Space) : Monotone (capA y₀) := fun s s' h =>
  measureReal_mono fun x (hx : ∠ (x : Space) y₀ < s) => (lt_of_lt_of_le hx h : ∠ (x : Space) y₀ < s')

theorem capA_bound (y₀ : Space) (s : ℝ) : |capA y₀ s| ≤ 4 * π := by
  rw [capA, abs_of_nonneg measureReal_nonneg, ← areaS_univ]
  exact measureReal_mono (subset_univ _)

theorem measurable_nAt (Z : Fin N → Space) (y₀ : Space) : Measurable (nAt Z y₀) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem nAt_bound (Z : Fin N → Space) (y₀ : Space) (s : ℝ) :
    |nAt Z y₀ s| ≤ ∑ v, |charge Z v| := by
  unfold nAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul]; split_ifs <;> simp

theorem measurable_nuAt (Z : Fin N → Space) (y₀ : Space) : Measurable (nuAt Z y₀) :=
  (measurable_const.mul (measurable_nAt Z y₀)).sub (capA_mono y₀).measurable

theorem intOn_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ s, |f s| ≤ C) :
    IntegrableOn f (Set.Ioc 0 π) :=
  Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hf.aestronglyMeasurable
    (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using h s)

/-- `G(ρ) = ∫_{(0,π]} 1[ρ < s] g(s) ds` for `ρ ∈ [0, π]`. -/
theorem radial_eq_Ioc (g : ℝ → ℝ) (y₀ x : Space) :
    radial g y₀ x = ∫ s in Set.Ioc 0 π, (Set.Ioi (∠ x y₀)).indicator g s := by
  have hset : Set.Ioc 0 π ∩ Set.Ioi (∠ x y₀) = Set.Ioc (∠ x y₀) π := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨lt_of_le_of_lt (InnerProductGeometry.angle_nonneg x y₀) h1, h2⟩, h1⟩
  rw [setIntegral_indicator measurableSet_Ioi, hset, radial,
    intervalIntegral.integral_of_le (InnerProductGeometry.angle_le_pi x y₀)]

/-- **Layer formula** (Fubini): `∫ Ψ dν = ∫_{(0,π]} g(s) ν(B(s)) ds`. -/
theorem nuInt_radial (Z : Fin N → Space) (y₀ : Space) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ s, |g s| ≤ 1) :
    nuInt Z (radial g y₀) = ∫ s in Set.Ioc 0 π, g s * nuAt Z y₀ s := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) π)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hind : ∀ ρ s, (Set.Ioi ρ).indicator g s = (if ρ < s then 1 else 0) * g s := by
    intro ρ s; by_cases h : ρ < s <;> simp [indicator, h]
  have hindm : ∀ ρ, Measurable ((Set.Ioi ρ).indicator g) := fun ρ => hg.indicator measurableSet_Ioi
  have hindb : ∀ ρ s, |(Set.Ioi ρ).indicator g s| ≤ 1 := by
    intro ρ s; rw [hind]; split_ifs <;> simp [hb s]
  -- the area part
  have hσ : ∫ x, radial g y₀ (x : Space) ∂areaS = ∫ s in Set.Ioc 0 π, capA y₀ s * g s := by
    simp_rw [radial_eq_Ioc]
    set F : Point → ℝ → ℝ := fun x s => (Set.Ioi (∠ (x : Space) y₀)).indicator g s with hF
    have hFu : Function.uncurry F =
        {q : Point × ℝ | ∠ (q.1 : Space) y₀ < q.2}.indicator fun q => g q.2 := by
      funext q; simp [hF, indicator, Function.uncurry]
    have hFi : Integrable (Function.uncurry F) (areaS.prod (volume.restrict (Set.Ioc 0 π))) := by
      rw [hFu]
      refine Integrable.of_bound (C := 1) ?_ ?_
      · exact ((hg.comp measurable_snd).indicator (measurableSet_lt
          ((continuous_angle_point y₀).measurable.comp measurable_fst) measurable_snd)).aestronglyMeasurable
      · exact ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, ← hFu]; exact hindb _ _
    rw [integral_integral_swap hFi]
    congr 1; funext s
    have : (fun x : Point => F x s) = {x : Point | ∠ (x : Space) y₀ < s}.indicator fun _ => g s := by
      funext x; simp [hF, indicator]
    rw [this, integral_indicator_const _
      (measurableSet_lt (continuous_angle_point y₀).measurable measurable_const), smul_eq_mul]
    rfl
  -- the atom part
  have hat : ∑ v, charge Z v * radial g y₀ (Z v) = ∫ s in Set.Ioc 0 π, g s * nAt Z y₀ s := by
    simp_rw [radial_eq_Ioc, ← integral_const_mul]
    rw [← integral_finsetSum _ fun v _ =>
      ((intOn_of_bdd (hindm _) 1 (hindb _)).const_mul (charge Z v))]
    congr 1; funext s
    simp_rw [hind, nAt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hi1 : IntegrableOn (fun s => g s * nAt Z y₀ s) (Set.Ioc 0 π) :=
    intOn_of_bdd (hg.mul (measurable_nAt Z y₀)) _ fun s => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb s) |>.trans (nAt_bound Z y₀ s)
  have hi2 : IntegrableOn (fun s => capA y₀ s * g s) (Set.Ioc 0 π) :=
    intOn_of_bdd ((capA_mono y₀).measurable.mul hg) (4 * π) fun s => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb s) |>.trans (capA_bound y₀ s)
  rw [nuInt, hat, hσ, ← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2]
  congr 1; funext s
  rw [nuAt]; ring

end SphericalLogEnergy.Strain.SqrtLower
