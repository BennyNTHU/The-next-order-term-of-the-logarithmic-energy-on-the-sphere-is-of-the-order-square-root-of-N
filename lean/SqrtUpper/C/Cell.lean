/-
Node C from the planar energy bound: `nodeC_of_planar : PlanarEnergyBound → NodeC`.

For a chart `c` with `s ≤ 1/40` the cell is `D = c.image`, `x = Ψ(p)`,
`E = pushField c (cellF c)`, and
`W = eHex + Δ + log √A + (∫_{hex} ee)/(2π)`, where `Δ` is the planar defect of `(α, β)`
(`|Δ| ≤ C_P ‖β‖² ≤ 9 C_P s²`) and `|∫_{hex} ee| ≤ o C_f² J`.
-/
import SqrtUpper.C.CellEnergy

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace ComplexConjugate

variable {A : ℝ}

theorem tendsto_scaled {M a : ℝ} (ha : 0 < a) (σ : ℝ) :
    Tendsto (fun η => η * (1 + σ * M * η) / a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous fun η : ℝ => η * (1 + σ * M * η) / a := by fun_prop
    exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < 1 + σ * M * η := by
      have h : Continuous fun η : ℝ => 1 + σ * M * η := by fun_prop
      exact continuousAt_const.eventually_lt h.continuousAt (by simp)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with η h hη
    exact div_pos (mul_pos hη h) ha

theorem tendsto_log_one {M : ℝ} (σ : ℝ) :
    Tendsto (fun η => log (1 + σ * M * η)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun η : ℝ => log (1 + σ * M * η)) 0 :=
    (Real.continuousAt_log (by simp)).comp (by fun_prop)
  have : Tendsto (fun η => log (1 + σ * M * η)) (𝓝[>] 0) (𝓝 (log (1 + σ * M * 0))) :=
    h.tendsto.mono_left nhdsWithin_le_nhds
  simpa using this

/-- **The `qq`-part of the energy.** -/
theorem tendsto_qq (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40)
    (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
    {P : ℝ} (hP : Tendsto (planarEnergy (alphaOf c) (betaOf c)) (𝓝[>] 0) (𝓝 P)) :
    Tendsto (fun η => (∫ z in Xs c η, qq c z) / (2 * π) + log η) (𝓝[>] 0) (𝓝 (P + log √A)) := by
  have hsA := Real.sqrt_pos.mpr hA
  obtain ⟨η₀, hη₀, M, hM, hsw⟩ := sandwich hA c hadm
  have hlim : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Tendsto (fun η => planarEnergy (alphaOf c) (betaOf c) (η * (1 + σ * M * η) / √A) + log √A -
        log (1 + σ * M * η)) (𝓝[>] 0) (𝓝 (P + log √A)) := by
    intro σ hσ
    have := ((hP.comp (tendsto_scaled (M := M) hsA σ)).add_const (log √A)).sub (tendsto_log_one (M := M) σ)
    simpa using this
  have hbase : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ η, 0 < η → η < η₀ →
      planarEnergy (alphaOf c) (betaOf c) (η * (1 + σ * M * η) / √A) + log √A -
        log (1 + σ * M * η) = (∫ z in Ys c (η * (1 + σ * M * η)), qq c z) / (2 * π) + log η := by
    intro σ hσ η hη hηη₀
    have hpos : 0 < 1 + σ * M * η := by
      rcases hσ with rfl | rfl
      · positivity
      · have := (hsw η hη hηη₀).1; linarith
    rw [← Ys_planar hA c (mul_pos hη hpos), Real.log_mul hη.ne' hpos.ne']
    ring
  have hev := Ioo_mem_nhdsGT hη₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 1 (Or.inl rfl)) (hlim (-1) (Or.inr rfl))
    ?_ ?_
  · filter_upwards [hev] with η hη
    rw [hbase 1 (Or.inl rfl) η hη.1 hη.2]
    have hsub := (hsw η hη.1 hη.2).2.1
    simp only [one_mul] at hsub ⊢
    have hi := setIntegral_mono_set (integrableOn_Xs hA c hs hadm hCf hfb hη.1).1
      (Eventually.of_forall fun z => qq_nonneg c z) hsub.eventuallyLE
    have := div_le_div_of_nonneg_right hi (le_of_lt two_pi_pos)
    linarith
  · filter_upwards [hev] with η hη
    rw [hbase (-1) (Or.inr rfl) η hη.1 hη.2]
    have hsub := (hsw η hη.1 hη.2).2.2
    have hpos := (hsw η hη.1 hη.2).1
    have he : η * (1 + -1 * M * η) = η * (1 - M * η) := by ring
    rw [he]
    have hi := setIntegral_mono_set (integrableOn_Ys hA c hs hadm hCf hfb (mul_pos hη.1 hpos))
      (Eventually.of_forall fun z => qq_nonneg c z) hsub.eventuallyLE
    have := div_le_div_of_nonneg_right hi (le_of_lt two_pi_pos)
    linarith

/-- **The energy limit of the cell.** -/
theorem cell_energy (hA : 0 < A) (c : CellChart A) (hs : c.s ≤ 1 / 40)
    (hadm : Adm (alphaOf c) (betaOf c)) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ α β, Adm α β → ∀ u ∈ referenceHexagon, u ≠ 0 → ‖field α β u‖ ≤ Cf / ‖u‖)
    {P : ℝ} (hP : Tendsto (planarEnergy (alphaOf c) (betaOf c)) (𝓝[>] 0) (𝓝 P)) :
    Tendsto (fun η => (∫ y in c.image \ ball (toPoint c c.p) η, ‖pushField c (cellF c) y‖ ^ 2 ∂σ) /
      (2 * π) + log η) (𝓝[>] 0)
      (𝓝 (P + log √A + (∫ z in hexAt A c.p, ee c z) / (2 * π))) := by
  have h := (tendsto_qq hA c hs hadm hCf hfb hP).add ((tendsto_ee hA c hadm hfb).div_const (2 * π))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [energy_split hA c hs hadm hCf hfb hη]
  ring

/-- **Node C from the planar energy bound.** -/
theorem nodeC_of_planar (hP : PlanarEnergyBound) : NodeC := by
  obtain ⟨Cp, hCp, hP⟩ := hP
  obtain ⟨Cf, hCf, hfb⟩ := exists_field_bound
  set J := ∫ u in referenceHexagon, ‖u‖⁻¹ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg referenceHexagon_closed.measurableSet
    (fun u _ => inv_nonneg.mpr (norm_nonneg u))
  refine ⟨1 / 40, 9 * Cp + Cf ^ 2 * J / (2 * π), by norm_num, by positivity,
    fun A hA c hs => ?_⟩
  obtain ⟨hadm, hβ⟩ := adm_of c hs
  obtain ⟨Δ, hΔ, hlim⟩ := hP _ _ hadm
  refine ⟨{ D := c.image
            x := toPoint c c.p
            E := pushField c (cellF c)
            W := eHex + Δ + log √A + (∫ z in hexAt A c.p, ee c z) / (2 * π)
            measurableSet_D := measurableSet_image hA c
            area := area hA c
            mem_interior := C.mem_interior hA c
            aestronglyMeasurable_E :=
              (measurable_pushField hA c (measurable_cellF c)).aestronglyMeasurable
            sq_integrable := cell_sq_integrable hA c hs hadm hCf hfb
            pole_bound := cell_pole hA c hs hadm
            weak_div := fun φ hφ => cell_weak hA c hadm φ hφ
            energy := cell_energy hA c hs hadm hCf hfb hlim }, rfl, ?_⟩
  show eHex + Δ + log √A + (∫ z in hexAt A c.p, ee c z) / (2 * π) ≤
    eHex + log A / 2 + (9 * Cp + Cf ^ 2 * J / (2 * π)) * (c.s ^ 2 + c.o)
  have hs0 := c.s_nonneg
  have ho0 := c.o_nonneg
  have hΔ' : Δ ≤ 9 * Cp * c.s ^ 2 := by
    have h1 : ‖betaOf c‖ ^ 2 ≤ (3 * c.s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    have h2 := (abs_le.mp hΔ).2
    nlinarith
  have hlog : log √A = log A / 2 := Real.log_sqrt hA.le
  have he : (∫ z in hexAt A c.p, ee c z) / (2 * π) ≤ Cf ^ 2 * J / (2 * π) * c.o := by
    have := integral_ee_le hA c hadm hfb
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ c.o * Cf ^ 2 * J := this
      _ = _ := by field_simp
  have h3 : 0 ≤ Cf ^ 2 * J / (2 * π) * c.s ^ 2 := by positivity
  have h4 : 0 ≤ 9 * Cp * c.o := by positivity
  nlinarith

end Paper3.SqrtUpper.C
