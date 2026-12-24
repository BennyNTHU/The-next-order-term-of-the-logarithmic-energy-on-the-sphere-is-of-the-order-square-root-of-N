import SqrtLower.S.Chart
import SqrtLower.S.Area
import SqrtLower.NodeQ

/-!
# Node S: the shadow of the bad faces is short

The arc-length/boundary argument of the text is replaced by caps:
`K` = chord caps of radius `4ρ₀` around the `≤ 3b` vertices of bad faces (`capK`), and `W` is
clopen in `S² ∖ K` (`clopen_W`).

* The radii met by `K` form a set `E` of measure `≤ 3b · 4πρ₀` (`radE`).
* If `b < N/2` then `σ(S² ∖ W) ≥ 4` (`area_compl_W`). Let `R = 𝓘 ∖ E`, `ℓ = |R|`,
  `δ = min(ℓ/4, 1/4)`, and `r₁ ∈ R ∩ [δ, π − δ]`. In the chart around `y₀` the circle of `r₁` avoids
  `K` and meets `W`, so it lies in `W`; every meridian through a point of `S² ∖ W` in the annulus
  `δ/3 ≤ |z| ≤ 3/δ` therefore meets `K`, so its direction is within `ε = 48ρ₀/δ` of the direction of
  one of the `≤ 3b` caps. By polar coordinates (`area_coneP`) these directions carry area
  `≤ 18πbε`, and the rest of `S²` area `≤ 8π(δ/3)²`. Hence `δ ≤ 288π ρ₀ b` and
  `ℓ ≤ 1152π² ρ₀ b`.

`ShadowBound 12000 (1/2)`: `|𝓘| ≤ 12000 ρ₀ b` or `b ≥ N/2`.
-/

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)
open SphericalLogEnergy (chartPoint chartPoint_lipschitz exists_chartPoint sphereArea)
open NodeGAux (ei)

variable {N : ℕ}

local notation "∠" => InnerProductGeometry.angle

/-! ## 1. Helpers -/

open Smale7.ErrorControl.RouteAGL (Bary surfTri_weak) in
theorem region_norm {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) {x : Space} (hx : x ∈ region Z t) : ‖x‖ = 1 := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  have hnd := (surfTri_weak hZ1 hinj hpos hN ht).nonDeg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have h0 : 0 < ‖Bary Z t a b‖ := norm_pos_iff.mpr (hnd a b ha hb hab)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

theorem angle_chart {y₀ : Space} (hy : ‖y₀‖ = 1) (z : ℂ) :
    ∠ (chartPoint (ptOf y₀ hy) z : Space) y₀ = Real.arccos (1 - 2 / (1 + ‖z‖ ^ 2)) := by
  have h := inner_chartPoint_pole (ptOf y₀ hy) z
  have h1 : ‖(chartPoint (ptOf y₀ hy) z : Space)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (chartPoint (ptOf y₀ hy) z).2
  unfold InnerProductGeometry.angle
  rw [h1, hy, mul_one, div_one]
  exact congrArg Real.arccos h

theorem cos_angle_chart {y₀ : Space} (hy : ‖y₀‖ = 1) (z : ℂ) :
    Real.cos (∠ (chartPoint (ptOf y₀ hy) z : Space) y₀) = 1 - 2 / (1 + ‖z‖ ^ 2) := by
  rw [angle_chart hy, Real.cos_arccos]
  · have : 0 ≤ 2 / (1 + ‖z‖ ^ 2) := by positivity
    have : 2 / (1 + ‖z‖ ^ 2) ≤ 2 := div_le_self (by norm_num) (by nlinarith [norm_nonneg z])
    linarith
  · have : 0 ≤ 2 / (1 + ‖z‖ ^ 2) := by positivity
    linarith

/-- The radii within `2πρ₀` of a vertex of a bad face. -/
def radE (Z : Fin N → Space) (y₀ : Space) : Set ℝ :=
  ⋃ v ∈ badVIdx Z, Set.Icc (∠ (Z v) y₀ - 2 * π * rho0 N) (∠ (Z v) y₀ + 2 * π * rho0 N)

theorem capK_radE {Z : Fin N → Space} (hZ : HullConfig Z) (y₀ : Space) {x : Point}
    (hx : x ∈ capK Z) : ∠ (x : Space) y₀ ∈ radE Z y₀ := by
  obtain ⟨v, hv, hxv⟩ := hx
  have h1 := abs_angle_sub_le (x : Space) (Z v) y₀
  have h2 := angle_le_chord (mem_sphere_zero_iff_norm.mp x.2) (hZ.2.1 v)
  have h3 : π / 2 * ‖(x : Space) - Z v‖ ≤ π / 2 * (4 * rho0 N) :=
    mul_le_mul_of_nonneg_left hxv (by positivity)
  have h4 := abs_le.mp (h1.trans (h2.trans h3))
  exact Set.mem_biUnion hv ⟨by linarith, by linarith⟩

theorem volume_radE_le (Z : Fin N → Space) (y₀ : Space) :
    volume.real (radE Z y₀) ≤ (badTris Z).card * (12 * π * rho0 N) := by
  have hρ : 0 ≤ rho0 N := Real.sqrt_nonneg _
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have e : ∀ v ∈ badVIdx Z, volume.real (Set.Icc (∠ (Z v) y₀ - 2 * π * rho0 N)
      (∠ (Z v) y₀ + 2 * π * rho0 N)) = 4 * π * rho0 N := fun v _ => by
    rw [Real.volume_real_Icc_of_le (by nlinarith [pi_pos])]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  have hc : ((badVIdx Z).card : ℝ) ≤ 3 * (badTris Z).card := by exact_mod_cast card_badVIdx Z
  have h4 : 0 ≤ 4 * π * rho0 N := by positivity
  have := mul_le_mul_of_nonneg_right hc h4
  linarith

/-! ## 2. The radii outside `E` -/

theorem cos_le_quarter {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.cos δ ≤ 1 - δ ^ 2 / 4 := by
  have h := Real.cos_bound (x := δ) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  have hd2 : δ ^ 2 ≤ 1 := by nlinarith
  have hd4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have : δ ^ 4 * (5 / 96) ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
  linarith

open Classical in
/-- **Bad directions.** If the circle `|z| = ρ₁` (`a ≤ ρ₁ ≤ 1/a`) of the chart around `y₀` lies in
`W`, then `σ(S² ∖ W) ≤ 18πb ε + 8πa²`, `ε = 16ρ₀/a`. -/
theorem area_off_W_le {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {y₀ : Space}
    (hy : ‖y₀‖ = 1) {a ρ₁ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hρ₁a : ρ₁ ∈ Set.Icc a (1 / a))
    (hΓW : chartPoint (ptOf y₀ hy) '' Metric.sphere (0 : ℂ) ρ₁ ⊆ Wp Z) :
    areaS.real (Wp Z)ᶜ ≤
      18 * π * (badTris Z).card * (16 * rho0 N / a) + 2 * (π * (2 * a) ^ 2) := by
  set ρ := rho0 N with hρdef
  set b : ℝ := ((badTris Z).card : ℝ) with hbdef
  have hρ0 : 0 < ρ := rho0_pos (by have := hZ.1; omega)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hρ₁0 : 0 ≤ ρ₁ := ha0.le.trans hρ₁a.1
  set p := ptOf y₀ hy with hpdef
  -- witnesses: one chart point near each cap
  set ε := 16 * ρ / a with hεdef
  have hε0 : 0 ≤ ε := by positivity
  let Wit : Fin N → Prop := fun v =>
    ∃ w : ℂ, a ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / a ∧ ‖(chartPoint p w : Space) - Z v‖ ≤ 4 * ρ
  let wit : Fin N → ℂ := fun v => if h : Wit v then h.choose else 1
  let uv : Fin N → ℂ := fun v => (‖wit v‖⁻¹ : ℝ) • wit v
  have hwit : ∀ v, Wit v → a ≤ ‖wit v‖ ∧ ‖wit v‖ ≤ 1 / a ∧
      ‖(chartPoint p (wit v) : Space) - Z v‖ ≤ 4 * ρ := fun v h => by
    simp only [wit, dif_pos h]; exact h.choose_spec
  have hwit0 : ∀ v, wit v ≠ 0 := fun v => by
    by_cases h : Wit v
    · exact norm_pos_iff.mp (ha0.trans_le (hwit v h).1)
    · simp only [wit, dif_neg h]; exact one_ne_zero
  have huv : ∀ v, ‖uv v‖ = 1 := fun v => by
    simp only [uv, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwit0 v))
  -- the cone of bad directions
  set Kc : Set ℂ := {z | z ≠ 0 ∧ ∃ v ∈ badVIdx Z, ‖(‖z‖⁻¹ : ℝ) • z - uv v‖ ≤ ε} with hKc
  have hdm : Measurable fun z : ℂ => (‖z‖⁻¹ : ℝ) • z := (measurable_norm.inv).smul measurable_id
  have hKm : MeasurableSet Kc := by
    have e : Kc = {z : ℂ | z ≠ 0} ∩ ⋃ v ∈ badVIdx Z, {z | ‖(‖z‖⁻¹ : ℝ) • z - uv v‖ ≤ ε} := by
      ext z; simp [hKc]
    rw [e]
    exact (measurableSet_singleton 0).compl.inter (Finset.measurableSet_biUnion _ fun v _ =>
      measurableSet_le ((hdm.sub_const _).norm) measurable_const)
  have hdirei : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, (‖(r : ℂ) * ei θ‖⁻¹ : ℝ) • ((r : ℂ) * ei θ) = ei θ := by
    intro r hr θ
    rw [norm_mul, norm_ei, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one, one_mul]
  have hcone : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ((r : ℂ) * ei θ ∈ Kc ↔ ei θ ∈ Kc) := by
    intro r hr θ
    have h1 := hdirei r hr θ
    have h2 := hdirei 1 one_pos θ
    rw [Complex.ofReal_one, one_mul] at h2
    have hne1 : (r : ℂ) * ei θ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_mul, norm_ei, Complex.norm_real]; simp [hr.ne']
    have hne2 : ei θ ≠ 0 := by rw [← norm_ne_zero_iff, norm_ei]; norm_num
    simp only [hKc, Set.mem_setOf_eq, h1, h2, hne1, hne2, ne_eq, not_false_eq_true, true_and]
  have hang : volume.real ({θ | ei θ ∈ Kc} ∩ Set.Ioo (-π) π) ≤ 3 * b * (3 * (π * ε)) := by
    have hsub : {θ | ei θ ∈ Kc} ∩ Set.Ioo (-π) π ⊆
        ⋃ v ∈ badVIdx Z, ({θ : ℝ | ‖ei θ - uv v‖ ≤ ε} ∩ Set.Ioo (-π) π) := by
      rintro θ ⟨⟨-, v, hv, hθ⟩, hθI⟩
      have h2 := hdirei 1 one_pos θ
      rw [Complex.ofReal_one, one_mul] at h2
      rw [h2] at hθ
      exact Set.mem_biUnion hv ⟨hθ, hθI⟩
    refine (measureReal_mono hsub (measure_ne_top_of_subset (fun θ hθ => by
      obtain ⟨_, _, _, h⟩ := Set.mem_iUnion₂.mp hθ; exact h) measure_Ioo_lt_top.ne)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (3 * (π * ε)) fun v _ => volume_dirBall_le (huv v) hε0).trans ?_
    rw [nsmul_eq_mul]
    have hc : ((badVIdx Z).card : ℝ) ≤ 3 * b := by rw [hbdef]; exact_mod_cast card_badVIdx Z
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hcone_area : areaS.real (coneP p Kc) ≤ 18 * π * b * ε := by
    rw [area_coneP p hKm hcone]; nlinarith
  -- every point off `W` in the annulus has a bad direction
  have hcov : (Wp Z)ᶜ ⊆ coneP p Kc ∪ (Metric.ball p (2 * a) ∪ Metric.ball (-p) (2 * a)) := by
    intro x hx
    rcases off_annulus ha0 p x with ⟨z, hza, hzb, rfl⟩ | hball
    · left
      rw [mem_coneP]
      have hz0 : z ≠ 0 := norm_pos_iff.mp (ha0.trans_le hza)
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      set d : ℂ := (‖z‖⁻¹ : ℝ) • z with hd
      have hnd : ∀ t : ℝ, 0 ≤ t → ‖t • d‖ = t := fun t ht => by
        rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
          abs_inv, abs_norm, inv_mul_cancel₀ hzn, mul_one]
      have hdir : ∀ t : ℝ, 0 < t → (‖t • d‖⁻¹ : ℝ) • (t • d) = d := fun t ht => by
        rw [hnd t ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      set Λ := (fun t : ℝ => chartPoint p (t • d)) '' Set.Icc a (1 / a) with hΛ
      have hΛc : IsPreconnected Λ := isPreconnected_Icc.image _
        ((chartPoint_lipschitz p).continuous.comp (continuous_id.smul continuous_const)).continuousOn
      have hΛW : ∃ y ∈ Λ, y ∈ Wp Z := ⟨_, ⟨ρ₁, hρ₁a, rfl⟩,
        hΓW ⟨ρ₁ • d, mem_sphere_zero_iff_norm.mpr (hnd ρ₁ hρ₁0), rfl⟩⟩
      have hzΛ : chartPoint p z ∈ Λ := ⟨‖z‖, ⟨hza, hzb⟩, by
        simp only [hd, smul_smul, mul_inv_cancel₀ hzn, one_smul]⟩
      have hK : ∃ y ∈ Λ, y ∈ capK Z := by
        by_contra hcon
        push Not at hcon
        exact hx (clopen_W hZ hρ hΛc hcon hΛW hzΛ)
      obtain ⟨_, ⟨t, ⟨hta, htb⟩, rfl⟩, v, hv, hvK⟩ := hK
      have ht0 : 0 < t := ha0.trans_le hta
      have hWv : Wit v := ⟨t • d, by rw [hnd t ht0.le]; exact hta, by rw [hnd t ht0.le]; exact htb,
        hvK⟩
      obtain ⟨hw1, hw2, hw3⟩ := hwit v hWv
      refine ⟨hz0, v, hv, ?_⟩
      have hdc := dir_close ha0 p (z := t • d) (w := wit v)
        ⟨by rw [hnd t ht0.le]; exact hta, by rw [hnd t ht0.le]; exact htb⟩ ⟨hw1, hw2⟩
      rw [hdir t ht0] at hdc
      have h8 : ‖(chartPoint p (t • d) : Space) - chartPoint p (wit v)‖ ≤ 8 * ρ := by
        calc ‖(chartPoint p (t • d) : Space) - chartPoint p (wit v)‖
            = ‖((chartPoint p (t • d) : Space) - Z v) - ((chartPoint p (wit v) : Space) - Z v)‖ := by
              congr 1; abel
          _ ≤ ‖(chartPoint p (t • d) : Space) - Z v‖ + ‖(chartPoint p (wit v) : Space) - Z v‖ :=
              norm_sub_le _ _
          _ ≤ 4 * ρ + 4 * ρ := add_le_add hvK hw3
          _ = 8 * ρ := by ring
      calc ‖d - uv v‖ ≤ 2 / a * ‖(chartPoint p (t • d) : Space) - chartPoint p (wit v)‖ := hdc
        _ ≤ 2 / a * (8 * ρ) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = ε := by rw [hεdef]; ring
    · right; exact hball
  have hball : ∀ q : Point, areaS.real (Metric.ball q (2 * a)) = π * (2 * a) ^ 2 := fun q =>
    sphereArea_ball pole q (by positivity) (by linarith)
  have hA1 := measureReal_mono (μ := areaS) hcov (measure_ne_top _ _)
  have hA2 := measureReal_union_le (μ := areaS) (coneP p Kc)
    (Metric.ball p (2 * a) ∪ Metric.ball (-p) (2 * a))
  have hA3 := measureReal_union_le (μ := areaS) (Metric.ball p (2 * a)) (Metric.ball (-p) (2 * a))
  rw [hball, hball] at hA3
  linarith

open Classical in
/-- **The main estimate**: `|𝓘 ∖ E| ≤ 1152 π² ρ₀ b` when `σ(S² ∖ W) ≥ 4`. -/
theorem R_bound {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {y₀ : Space}
    (hy : ‖y₀‖ = 1) (hM : 4 ≤ areaS.real (Wp Z)ᶜ) :
    volume.real (shadow Z y₀ \ radE Z y₀) ≤ 1152 * π ^ 2 * rho0 N * (badTris Z).card := by
  set ρ := rho0 N with hρdef
  set b : ℝ := ((badTris Z).card : ℝ) with hbdef
  have hρ0 : 0 < ρ := rho0_pos (by have := hZ.1; omega)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hp3 := pi_gt_three
  have hp4 := pi_lt_four
  set R := shadow Z y₀ \ radE Z y₀ with hRdef
  set ℓ := volume.real R with hℓdef
  have hRsub : R ⊆ Set.Icc 0 π := by
    rintro s ⟨⟨x, -, rfl⟩, -⟩
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hℓπ : ℓ ≤ π := by
    have := measureReal_mono (μ := volume) hRsub measure_Icc_lt_top.ne
    rwa [Real.volume_real_Icc_of_le pi_pos.le, sub_zero] at this
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · exact hℓ.trans (by positivity)
  set δ := min (ℓ / 4) (1 / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδℓ : δ ≤ ℓ / 4 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  -- a radius of `R` in `[δ, π − δ]`
  obtain ⟨r₁, hr₁R, hr₁a, hr₁b⟩ : ∃ r₁ ∈ R, δ ≤ r₁ ∧ r₁ ≤ π - δ := by
    by_contra hcon
    push Not at hcon
    have hsub : R ⊆ Set.Icc 0 δ ∪ Set.Icc (π - δ) π := by
      intro s hs
      obtain ⟨h0, hπ⟩ := hRsub hs
      by_cases h : δ ≤ s
      · exact Or.inr ⟨(hcon s hs h).le, hπ⟩
      · exact Or.inl ⟨h0, (not_le.mp h).le⟩
    have h1 := measureReal_mono (μ := volume) hsub
      (measure_union_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
    have h2 := measureReal_union_le (μ := volume) (Set.Icc 0 δ) (Set.Icc (π - δ) π)
    rw [Real.volume_real_Icc_of_le hδ0.le, Real.volume_real_Icc_of_le (by linarith)] at h2
    linarith
  obtain ⟨⟨x₁, hx₁W, hx₁r⟩, hr₁E⟩ := hr₁R
  change ∠ x₁ y₀ = r₁ at hx₁r
  obtain ⟨t₁, ht₁, hx₁t⟩ := Set.mem_iUnion₂.mp hx₁W
  have hx₁1 : ‖x₁‖ = 1 := region_norm hZ (Finset.mem_filter.mp ht₁).1 hx₁t
  set p := ptOf y₀ hy with hpdef
  set X₁ : Point := ⟨x₁, mem_sphere_zero_iff_norm.mpr hx₁1⟩ with hX₁def
  have hX₁W : X₁ ∈ Wp Z := hx₁W
  have hy0 : y₀ ≠ 0 := by rintro rfl; simp at hy
  have hX₁p : X₁ ≠ p := by
    intro h
    have : x₁ = y₀ := congrArg Subtype.val h
    rw [this, InnerProductGeometry.angle_self hy0] at hx₁r
    linarith
  obtain ⟨z₁, hz₁⟩ := exists_chartPoint p X₁ hX₁p
  set ρ₁ := ‖z₁‖ with hρ₁def
  set a := δ / 3 with hadef
  have ha0 : 0 < a := by positivity
  -- `a ≤ ρ₁ ≤ 1/a`
  have hcos₁ : Real.cos r₁ = 1 - 2 / (1 + ρ₁ ^ 2) := by
    rw [← hx₁r, ← cos_angle_chart hy z₁, hz₁]
  have hcδ := cos_le_quarter hδ0.le (by linarith)
  have hc1 : Real.cos r₁ ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith) hr₁a
  have hc2 : -Real.cos δ ≤ Real.cos r₁ := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ r₁) (by linarith : π - δ ≤ π) hr₁b
    rwa [Real.cos_pi_sub] at this
  have hq : 0 < 1 + ρ₁ ^ 2 := by positivity
  set w := 2 / (1 + ρ₁ ^ 2) with hwdef
  have hwq : w * (1 + ρ₁ ^ 2) = 2 := by rw [hwdef]; field_simp
  have hw1 : δ ^ 2 ≤ 4 * w := by linarith
  have hw2 : w ≤ 2 - δ ^ 2 / 4 := by linarith
  have hA : δ ^ 2 * (1 + ρ₁ ^ 2) ≤ 8 := by
    have := mul_le_mul_of_nonneg_right hw1 hq.le
    linarith
  have hB : 2 ≤ (2 - δ ^ 2 / 4) * (1 + ρ₁ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hw2 hq.le
    linarith
  have hρ₁0 : 0 ≤ ρ₁ := norm_nonneg _
  have hdr : 0 ≤ δ ^ 2 * ρ₁ ^ 2 := by positivity
  have hρ₁a : a ≤ ρ₁ ∧ ρ₁ ≤ 1 / a := by
    constructor
    · have h8 : δ ^ 2 / 4 ≤ 2 * ρ₁ ^ 2 := by
        have e : (2 - δ ^ 2 / 4) * (1 + ρ₁ ^ 2) = 2 + 2 * ρ₁ ^ 2 - δ ^ 2 / 4 - δ ^ 2 * ρ₁ ^ 2 / 4 := by
          ring
        linarith
      have : a ^ 2 ≤ ρ₁ ^ 2 := by
        have e : a ^ 2 = δ ^ 2 / 9 := by rw [hadef]; ring
        nlinarith [sq_nonneg δ]
      exact (le_abs_self a).trans (abs_le_of_sq_le_sq this hρ₁0)
    · have h9 : (ρ₁ * δ) ^ 2 ≤ 3 ^ 2 := by
        have e : (ρ₁ * δ) ^ 2 = δ ^ 2 * ρ₁ ^ 2 := by ring
        have e2 : δ ^ 2 * (1 + ρ₁ ^ 2) = δ ^ 2 + δ ^ 2 * ρ₁ ^ 2 := by ring
        nlinarith [sq_nonneg δ]
      have h3 : ρ₁ * δ ≤ 3 := (le_abs_self _).trans (abs_le_of_sq_le_sq h9 (by norm_num))
      rw [hadef, one_div_div, le_div_iff₀ hδ0]; exact h3
  -- the circle of `r₁` lies in `W`
  have hrad : ∀ z : ℂ, ‖z‖ = ρ₁ → ∠ (chartPoint p z : Space) y₀ = r₁ := fun z hz => by
    rw [← hx₁r, angle_chart hy, hz, ← angle_chart hy z₁, hz₁]
  have hΓK : ∀ x ∈ chartPoint p '' Metric.sphere (0 : ℂ) ρ₁, x ∉ capK Z := by
    rintro _ ⟨z, hz, rfl⟩ hK
    have h := capK_radE hZ y₀ hK
    rw [hrad z (mem_sphere_zero_iff_norm.mp hz)] at h
    exact hr₁E h
  have hΓW : chartPoint p '' Metric.sphere (0 : ℂ) ρ₁ ⊆ Wp Z :=
    clopen_W hZ hρ ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
      hρ₁0).isPreconnected.image _ (chartPoint_lipschitz p).continuous.continuousOn) hΓK
      ⟨X₁, ⟨z₁, mem_sphere_zero_iff_norm.mpr rfl, hz₁⟩, hX₁W⟩
  have hoff := area_off_W_le hZ hρ hy ha0 (by linarith) hρ₁a hΓW
  set ε := 16 * ρ / a with hεdef
  have ha12 : a ≤ 1 / 12 := by rw [hadef]; linarith
  have hsmall : 2 * (π * (2 * a) ^ 2) ≤ 1 := by
    have h1 : a ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ ha0.le ha12 2
    have h2 : π * a ^ 2 ≤ 4 * (1 / 12) ^ 2 :=
      mul_le_mul hp4.le h1 (sq_nonneg a) (by norm_num)
    have e : 2 * (π * (2 * a) ^ 2) = 8 * (π * a ^ 2) := by ring
    linarith
  have hkey : 3 ≤ 18 * π * b * ε := by linarith
  have hεδ : ε * δ = 48 * ρ := by rw [hεdef, hadef]; field_simp; ring
  have hδb : 3 * δ ≤ 864 * π * ρ * b := by
    have := mul_le_mul_of_nonneg_right hkey hδ0.le
    have e : 18 * π * b * ε * δ = 864 * π * ρ * b := by
      rw [mul_assoc, hεδ]; ring
    linarith
  have hπρb : 0 ≤ π * ρ * b := by positivity
  have e2 : π ^ 2 * ρ * b = π * (π * ρ * b) := by ring
  rcases le_total (ℓ / 4) (1 / 4) with h | h
  · have hδe : δ = ℓ / 4 := min_eq_left h
    rw [hδe] at hδb
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ π by linarith) hπρb
    linarith
  · have hδe : δ = 1 / 4 := min_eq_right h
    rw [hδe] at hδb
    have h1 : 1 ≤ 1152 * (π * ρ * b) := by linarith
    have := mul_le_mul_of_nonneg_left h1 pi_pos.le
    linarith

/-! ## 3. Node S -/

theorem shadowBound : ShadowBound 12000 (1 / 2) := by
  intro N Z hZ hρ y₀ hy
  by_cases hb : (1 / 2 : ℝ) * N ≤ (badTris Z).card
  · exact Or.inr hb
  left
  have hR := R_bound hZ hρ hy (area_compl_W hZ hρ hb)
  have hE := volume_radE_le Z y₀
  have hρ0 : 0 ≤ rho0 N := Real.sqrt_nonneg _
  have hb0 : (0 : ℝ) ≤ (badTris Z).card := Nat.cast_nonneg _
  have hsub : shadow Z y₀ ⊆ radE Z y₀ ∪ (shadow Z y₀ \ radE Z y₀) := by
    intro s hs
    by_cases h : s ∈ radE Z y₀
    · exact Or.inl h
    · exact Or.inr ⟨hs, h⟩
  have hEfin : volume (radE Z y₀) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_Icc_lt_top (μ := volume))).ne
  have hRfin : volume (shadow Z y₀ \ radE Z y₀) ≠ ⊤ := by
    have hs : shadow Z y₀ \ radE Z y₀ ⊆ Set.Icc (0 : ℝ) π := by
      rintro s ⟨⟨x, -, rfl⟩, -⟩
      exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    exact measure_ne_top_of_subset hs (measure_Icc_lt_top (μ := volume)).ne
  have h1 := measureReal_mono (μ := volume) hsub (measure_union_ne_top hEfin hRfin)
  have h2 := measureReal_union_le (μ := volume) (radE Z y₀) (shadow Z y₀ \ radE Z y₀)
  have hp4 := pi_lt_four
  have hpb : 0 ≤ rho0 N * (badTris Z).card := mul_nonneg hρ0 hb0
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith [pi_pos, Real.pi_lt_d2]
  have e1 : (badTris Z).card * (12 * π * rho0 N) = 12 * π * (rho0 N * (badTris Z).card) := by ring
  have e2 : 1152 * π ^ 2 * rho0 N * (badTris Z).card =
      1152 * π ^ 2 * (rho0 N * (badTris Z).card) := by ring
  have e3 : 12000 * rho0 N * (badTris Z).card = 12000 * (rho0 N * (badTris Z).card) := by ring
  have k1 := mul_le_mul_of_nonneg_right hp4.le hpb
  have k2 := mul_le_mul_of_nonneg_right hπ2 hpb
  linarith

/-- **Node S**, with `c_S = 12000`, `c_B = 1/2`. -/
theorem nodeS : NodeS := ⟨12000, 1 / 2, by norm_num, by norm_num, shadowBound⟩

end SphericalLogEnergy.Strain.SqrtLower
