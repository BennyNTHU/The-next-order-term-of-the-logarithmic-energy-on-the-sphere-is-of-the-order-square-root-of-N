/-
Node C, planar part 9: the limit `η → 0` and `PlanarEnergyBound`.

With `T_η(θ) = Σ_k (ray k) − Λ(θ)(log rIn − log η)` we have `∫ T_η = ∫_hex fEta η` (since
`∫ Λ = 0`) and `|T_η − S| ≤ 6Mη` on the sector; `S` is a pointwise limit of the `T_η`, hence
integrable, and `planarEnergy η = hexEnergyAt η + (∫_hex fEta η)/2π → eHex + (∫ S)/2π`,
with `|∫ S| ≤ (π/3) C_S |β|²`.
-/
import SqrtUpper.C.Energy3
import SqrtUpper.NodeH

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Real MeasureTheory Filter Topology Metric Set
open scoped Interval
open Paper3.SqrtUpper.H

variable {α : ℝ} {β : ℂ}

theorem tendsto_hexEnergy : Tendsto hexEnergyAt (𝓝[>] 0) (𝓝 eHex) := by
  have h := nodeH
  unfold NodeH at h
  unfold eHex
  rw [h.limUnder_eq]
  exact h

def Rfun (α : ℝ) (β : ℂ) (η θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, ∫ r in (0 : ℝ)..sectorLength inradius θ,
    r * fEta α β η (tau ^ k * polarPoint r θ)

def Tfun (α : ℝ) (β : ℂ) (η θ : ℝ) : ℝ := Rfun α β η θ - Lam α β θ * (Real.log rIn - Real.log η)

theorem measurable_fEta_ind (α : ℝ) (β : ℂ) (η : ℝ) :
    Measurable (referenceHexagon.indicator (fEta α β η)) :=
  (measurable_fEta α β η).indicator referenceHexagon_closed.measurableSet

theorem Rfun_ii (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    IntervalIntegrable (Rfun α β η) volume (-(π / 6)) (π / 6) := by
  have hk := fun k => hex_polar_ii (measurable_fEta_ind α β η) (integrableOn_fEta h hη) k
  unfold Rfun
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact (((((hk 0).add (hk 1)).add (hk 2)).add (hk 3)).add (hk 4)).add (hk 5)

theorem integral_Rfun (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    (∫ u in referenceHexagon, fEta α β η u) = ∫ θ in (-(π / 6))..(π / 6), Rfun α β η θ := by
  rw [hex_polar_sum (measurable_fEta_ind α β η) (integrableOn_fEta h hη)]
  unfold Rfun
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    hex_polar_ii (measurable_fEta_ind α β η) (integrableOn_fEta h hη) k)]

theorem Tfun_ii (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    IntervalIntegrable (Tfun α β η) volume (-(π / 6)) (π / 6) :=
  (Rfun_ii h hη).sub (((continuous_Lam h).intervalIntegrable _ _).mul_const _)

theorem integral_Tfun (h : Adm α β) {η : ℝ} (hη : 0 < η) :
    (∫ θ in (-(π / 6))..(π / 6), Tfun α β η θ) = ∫ u in referenceHexagon, fEta α β η u := by
  unfold Tfun
  rw [intervalIntegral.integral_sub (Rfun_ii h hη)
    (((continuous_Lam h).intervalIntegrable _ _).mul_const _), intervalIntegral.integral_mul_const,
    integral_Lam h, zero_mul, sub_zero, integral_Rfun h hη]

theorem Tfun_close {M : ℝ}
    (hM : ∀ α β, Adm α β → ∀ η, 0 < η → η ≤ rIn / 2 → ∀ φ, |eRay α β η φ| ≤ M * η)
    (h : Adm α β) {η : ℝ} (hη : 0 < η) (hηr : η ≤ rIn / 2) {θ : ℝ}
    (ht : θ ∈ Icc (-(π / 6)) (π / 6)) : |Tfun α β η θ - Sfun α β θ| ≤ 6 * (M * η) := by
  have e : Tfun α β η θ - Sfun α β θ = Efun α β η θ := by
    unfold Tfun Rfun; rw [ray_sum h hη hηr ht]; ring
  rw [e, Efun]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hM α β h η hη hηr _).trans ?_
  simp

/-- **The planar energy expansion.** -/
theorem planarEnergyBound : PlanarEnergyBound := by
  obtain ⟨M, hM0, hM⟩ := exists_eRay_bound
  obtain ⟨Cs, hCs0, hCs⟩ := exists_S_bound
  have hab : -(π / 6) ≤ π / 6 := by linarith [pi_pos]
  refine ⟨Cs / 6, by positivity, fun α β h =>
    ⟨(∫ θ in (-(π / 6))..(π / 6), Sfun α β θ) / (2 * π), ?_, ?_⟩⟩
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := Cs * ‖β‖ ^ 2)
      (f := Sfun α β) (a := -(π / 6)) (b := π / 6) (fun θ hθ => by
        rw [uIoc_of_le hab] at hθ
        rw [Real.norm_eq_abs]; exact hCs α β h θ ⟨hθ.1.le, hθ.2⟩)
    rw [Real.norm_eq_abs, show π / 6 - -(π / 6) = π / 3 by ring,
      abs_of_pos (by positivity : (0 : ℝ) < π / 3)] at this
    calc _ ≤ Cs * ‖β‖ ^ 2 * (π / 3) := this
      _ = _ := by ring
  · set a := -(π / 6) with ha
    set b := π / 6 with hb
    have hclose : ∀ η, 0 < η → η ≤ rIn / 2 → ∀ θ ∈ Icc a b,
        |Tfun α β η θ - Sfun α β θ| ≤ 6 * (M * η) :=
      fun η hη hηr θ ht => Tfun_close hM h hη hηr ht
    set ηs : ℕ → ℝ := fun n => rIn / 2 * (1 / ((n : ℝ) + 1)) with hηs
    have hηs0 : ∀ n, 0 < ηs n := fun n => by
      have := rIn_pos; simp only [hηs]; positivity
    have hηs1 : ∀ n, ηs n ≤ rIn / 2 := fun n => by
      have := rIn_pos
      simp only [hηs]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hηt : Tendsto ηs atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (rIn / 2)
      simpa [hηs] using this
    have hSm : AEStronglyMeasurable (Sfun α β) (volume.restrict (Ι a b)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => Tfun α β (ηs n))
        (fun n => (Tfun_ii h (hηs0 n)).def'.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hab] at hθ
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (?_ : Tendsto
        (fun n => 6 * (M * ηs n)) atTop (𝓝 0))
      · rw [Real.norm_eq_abs]; exact hclose _ (hηs0 n) (hηs1 n) θ ⟨hθ.1.le, hθ.2⟩
      · simpa using (hηt.const_mul M).const_mul 6
    have hSi : IntervalIntegrable (Sfun α β) volume a b := by
      refine (intervalIntegrable_const (c := Cs * ‖β‖ ^ 2)).mono_fun' hSm ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hab] at hθ
      rw [Real.norm_eq_abs]; exact hCs α β h θ ⟨hθ.1.le, hθ.2⟩
    have hD : Tendsto (fun η => ∫ u in referenceHexagon, fEta α β η u) (𝓝[>] 0)
        (𝓝 (∫ θ in a..b, Sfun α β θ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖(∫ u in referenceHexagon, fEta α β η u) -
          ∫ θ in a..b, Sfun α β θ‖ ≤ 6 * (M * η) * (b - a) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < rIn / 2 by linarith [rIn_pos])] with η hη
        rw [← integral_Tfun h hη.1, ← intervalIntegral.integral_sub (Tfun_ii h hη.1) hSi]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (C := 6 * (M * η)) (f := fun θ => Tfun α β η θ - Sfun α β θ) (fun θ hθ => by
            rw [uIoc_of_le hab] at hθ
            rw [Real.norm_eq_abs]; exact hclose η hη.1 hη.2.le θ ⟨hθ.1.le, hθ.2⟩)
        rwa [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
      have hlim : Tendsto (fun η : ℝ => 6 * (M * η) * (b - a)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun η : ℝ => 6 * (M * η) * (b - a)) (𝓝 0) (𝓝 (6 * (M * 0) * (b - a))) :=
          ((continuous_const.mul (continuous_const.mul continuous_id)).mul
            continuous_const).tendsto 0
        rw [mul_zero, mul_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim
    have hEq : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        hexEnergyAt η + (∫ u in referenceHexagon, fEta α β η u) / (2 * π) = planarEnergy α β η := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have := diff_eq h (show 0 < η from hη)
      linarith
    exact (tendsto_hexEnergy.add (hD.div_const _)).congr' hEq

end Paper3.SqrtUpper.C
