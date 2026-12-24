import SqrtLimit.B.Mollify

/-!
# Node B (aligned ⇒ bicrystal)

By contradiction and compactness. If Node B fails for `η`, `T`, there are functions `u k` that satisfy the hypotheses
with `ε₁ → 0`, `n → ∞`. By `B.approx` they are `L¹`-close to functions `A k` with increments on the rays of a linear
map, up to `1/(k+1)`; by `B.compactness` a subsequence of `A k` converges in `L¹` to a function with two values
separated by a line.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace Paper3.SqrtLimit

open B

theorem nodeB : NodeB := by
  intro η T hη hT
  by_contra hcon
  push Not at hcon
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ0 : ∀ k, 0 < δ k := fun k => by positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε₁ n₀ hε₁ hn₀ happ using fun k => approx T hT (δ k) (hδ0 k)
  choose n hn u hu huT hu1 hh1 hh2 hbad using fun k => hcon (min (ε₁ k) (δ k)) (n₀ k) (lt_min (hε₁ k) (hδ0 k)) (hn₀ k)
  choose p q A hpq hA hAT hclose hcone using fun k => happ k (min (ε₁ k) (δ k)) (n k)
    (lt_min (hε₁ k) (hδ0 k)).le (min_le_left _ _) (hn k) (u k) (hu k) (huT k) (hh1 k) (hh2 k)
  have hfin : volume unitQ < ⊤ := isCompact_unitQ.measure_lt_top
  have iu : ∀ k, IntegrableOn (u k) unitQ := fun k =>
    (hu k).continuous.continuousOn.integrableOn_compact isCompact_unitQ
  have iA : ∀ k, IntegrableOn (A k) unitQ := fun k =>
    Measure.integrableOn_of_bounded hfin.ne (hA k).aestronglyMeasurable (Eventually.of_forall (hAT k))
  have i1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) unitQ := integrableOn_const hfin.ne
  -- `|A k| → 1`
  have h1 : Tendsto (fun k => ∫ z in unitQ, |‖A k z‖ - 1|) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => 2 * δ k) (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_)
      (by simpa using hδ.const_mul 2)
    have iu1 : IntegrableOn (fun z => |‖u k z‖ - 1|) unitQ := ((iu k).norm.sub i1).abs
    calc ∫ z in unitQ, |‖A k z‖ - 1| ≤ ∫ z in unitQ, (‖u k z - A k z‖ + |‖u k z‖ - 1|) := by
          refine integral_mono ((iA k).norm.sub i1).abs (((iu k).sub (iA k)).norm.add iu1) fun z => ?_
          have h2 := abs_norm_sub_norm_le (A k z) (u k z)
          rw [norm_sub_rev] at h2
          calc |‖A k z‖ - 1| = |(‖A k z‖ - ‖u k z‖) + (‖u k z‖ - 1)| := by congr 1; ring
            _ ≤ _ := (abs_add_le _ _).trans (by simpa using h2)
      _ = (∫ z in unitQ, ‖u k z - A k z‖) + ∫ z in unitQ, |‖u k z‖ - 1| :=
          integral_add ((iu k).sub (iA k)).norm iu1
      _ ≤ 2 * δ k := by linarith [hclose k, (hu1 k).trans (min_le_right _ _)]
  obtain ⟨ν, w₁, w₂, s, hν, hw₁, hw₂, φ, hφ, hlim⟩ := compactness hpq hδ hA hAT hcone h1
  have h2 : Tendsto (fun k => δ (φ k) + ∫ z in unitQ, ‖A (φ k) z - bicrystal ν s w₁ w₂ z‖) atTop (𝓝 0) := by
    simpa using (hδ.comp hφ.tendsto_atTop).add hlim
  obtain ⟨k, hk⟩ := (h2.eventually_lt_const hη).exists
  have ib : IntegrableOn (bicrystal ν s w₁ w₂) unitQ := Measure.integrableOn_of_bounded hfin.ne
    (measurable_bicrystal ν s w₁ w₂).aestronglyMeasurable (Eventually.of_forall fun z => (norm_bicrystal hw₁ hw₂ z).le)
  refine absurd (hbad (φ k) ν w₁ w₂ s hν hw₁ hw₂) (not_lt.2 ?_)
  calc ∫ z in unitQ, ‖u (φ k) z - bicrystal ν s w₁ w₂ z‖
      ≤ ∫ z in unitQ, (‖u (φ k) z - A (φ k) z‖ + ‖A (φ k) z - bicrystal ν s w₁ w₂ z‖) :=
        integral_mono ((iu _).sub ib).norm (((iu _).sub (iA _)).norm.add ((iA _).sub ib).norm)
          fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∫ z in unitQ, ‖u (φ k) z - A (φ k) z‖) + ∫ z in unitQ, ‖A (φ k) z - bicrystal ν s w₁ w₂ z‖ :=
        integral_add ((iu _).sub (iA _)).norm ((iA _).sub ib).norm
    _ ≤ η := by linarith [hclose (φ k)]

end Paper3.SqrtLimit
