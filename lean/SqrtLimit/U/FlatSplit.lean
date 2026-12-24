import SqrtUpper.C.Energy4
import SqrtUpper.C.Cell

/-!
# Node U, (B₀) and (T), part 1: splitting an excised energy into pole cells

`Split μ s x D K f g h W`: a set `D` contains cells `K i` (`i ∈ s`, overlapping in null sets) around the points `x i`;
on `K i` the density is `f = g i + h i`, where `h i` is integrable and `g i` has the excised limit `W i`. Then `f` is
integrable off the poles (`Split.integrable`) and its excised energy converges (`Split.tendsto`) to
`(∫_{D ∖ ⋃ K} f)/2π + Σ (W i + (∫_{K i} h i)/2π)`. Used in the plane and on the sphere.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace Paper3.SqrtLimit.U.Flat

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- The data of a splitting (module doc). -/
structure Split (μ : Measure X) (s : Finset ι) (x : ι → X) (D : Set X) (K : ι → Set X) (f : X → ℝ)
    (g h : ι → X → ℝ) (W : ι → ℝ) : Prop where
  meas : ∀ i ∈ s, MeasurableSet (K i)
  sub : ∀ i ∈ s, K i ⊆ D
  disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (K i ∩ K j) = 0
  nhd : ∃ r > 0, ∀ i ∈ s, ball (x i) r ⊆ K i
  rest : IntegrableOn f (D \ ⋃ i ∈ s, K i) μ
  eq : ∀ i ∈ s, ∀ᵐ z ∂(μ.restrict (K i)), f z = g i z + h i z
  int_g : ∀ i ∈ s, ∀ η > 0, IntegrableOn (g i) (K i \ ball (x i) η) μ
  int_h : ∀ i ∈ s, IntegrableOn (h i) (K i) μ
  null : ∀ i ∈ s, μ {x i} = 0
  lim : ∀ i ∈ s, Tendsto (fun η => (∫ z in K i \ ball (x i) η, g i z ∂μ) / (2 * π) + log η) (𝓝[>] 0) (𝓝 (W i))

namespace Split

variable {s : Finset ι} {x : ι → X} {D : Set X} {K : ι → Set X} {f : X → ℝ} {g h : ι → X → ℝ} {W : ι → ℝ}
  (S : Split μ s x D K f g h W)
include S

omit [OpensMeasurableSpace X] in
theorem int_f {i : ι} (hi : i ∈ s) {η : ℝ} (hη : 0 < η) : IntegrableOn f (K i \ ball (x i) η) μ := by
  refine ((S.int_g i hi η hη).add ((S.int_h i hi).mono_set sdiff_subset)).congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset (S.eq i hi)] with z hz
  exact hz.symm

omit [OpensMeasurableSpace X] in
theorem ae_cell {r η : ℝ} (hr : ∀ i ∈ s, ball (x i) r ⊆ K i) (hη : η ≤ r) {i : ι} (hi : i ∈ s) :
    (K i \ ⋃ j ∈ s, ball (x j) η : Set X) =ᵐ[μ] (K i \ ball (x i) η : Set X) := by
  classical
  have hN : μ (⋃ j ∈ s.filter (· ≠ i), K i ∩ K j) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj => ?_
    have hj' := Finset.mem_filter.mp hj
    exact S.disj i hi j hj'.1 (Ne.symm hj'.2)
  have h0 : ∀ᵐ z ∂μ, z ∉ ⋃ j ∈ s.filter (· ≠ i), K i ∩ K j := measure_eq_zero_iff_ae_notMem.mp hN
  filter_upwards [h0] with z hz
  refine propext ⟨fun h => ⟨h.1, fun hb => h.2 (mem_biUnion hi hb)⟩, fun h => ⟨h.1, fun hb => ?_⟩⟩
  obtain ⟨j, hj, hb⟩ := mem_iUnion₂.mp hb
  by_cases hji : j = i
  · subst hji; exact h.2 hb
  · exact hz (mem_biUnion (Finset.mem_filter.mpr ⟨hj, hji⟩) ⟨h.1, hr j hj (ball_subset_ball hη hb)⟩)

omit [OpensMeasurableSpace X] in
theorem set_eq {r η : ℝ} (hr : ∀ i ∈ s, ball (x i) r ⊆ K i) (hη : η ≤ r) :
    (D \ ⋃ i ∈ s, ball (x i) η) =
      (D \ ⋃ i ∈ s, K i) ∪ ⋃ i : s, (K i \ ⋃ j ∈ s, ball (x j) η) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hz : z ∈ ⋃ i ∈ s, K i
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hz, h2⟩)
    · exact Or.inl ⟨h1, hz⟩
  · rintro (⟨h1, h2⟩ | h)
    · refine ⟨h1, fun hb => h2 ?_⟩
      obtain ⟨i, hi, hb⟩ := mem_iUnion₂.mp hb
      exact mem_biUnion hi (hr i hi (ball_subset_ball hη hb))
    · obtain ⟨⟨i, hi⟩, h1, h2⟩ := mem_iUnion.mp h
      exact ⟨S.sub i hi h1, h2⟩

theorem meas_cell {η : ℝ} (i : s) : MeasurableSet (K i \ ⋃ j ∈ s, ball (x j) η) :=
  (S.meas i i.2).diff (Finset.measurableSet_biUnion s fun _ _ => measurableSet_ball)

theorem int_cells {r η : ℝ} (hr : ∀ i ∈ s, ball (x i) r ⊆ K i) (hη : η ≤ r) (h0 : 0 < η) :
    IntegrableOn f (⋃ i : s, (K i \ ⋃ j ∈ s, ball (x j) η)) μ := by
  refine (integrableOn_finite_iUnion).mpr fun i => ?_
  exact (S.int_f i.2 h0).congr_set_ae (S.ae_cell hr hη i.2)

/-- Integrability off the poles. -/
theorem integrable {η : ℝ} (hη : 0 < η) : IntegrableOn f (D \ ⋃ i ∈ s, ball (x i) η) μ := by
  obtain ⟨r, hr0, hr⟩ := S.nhd
  have h1 : IntegrableOn f (D \ ⋃ i ∈ s, ball (x i) (min η r)) μ := by
    rw [S.set_eq hr (min_le_right _ _)]
    exact S.rest.union (S.int_cells hr (min_le_right _ _) (lt_min hη hr0))
  exact h1.mono_set (sdiff_subset_sdiff_right (iUnion₂_mono fun i _ => ball_subset_ball (min_le_left _ _)))

theorem integral_eq {r η : ℝ} (hr : ∀ i ∈ s, ball (x i) r ⊆ K i) (hη : η ≤ r) (h0 : 0 < η) :
    ∫ z in D \ ⋃ i ∈ s, ball (x i) η, f z ∂μ = (∫ z in D \ ⋃ i ∈ s, K i, f z ∂μ) +
      ∑ i ∈ s, ((∫ z in K i \ ball (x i) η, g i z ∂μ) + ∫ z in K i \ ball (x i) η, h i z ∂μ) := by
  rw [S.set_eq hr hη, setIntegral_union ?_ (MeasurableSet.iUnion S.meas_cell) S.rest (S.int_cells hr hη h0),
    integral_iUnion_ae (fun i => (S.meas_cell i).nullMeasurableSet) ?_ (S.int_cells hr hη h0), tsum_fintype]
  · congr 1
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_set (S.ae_cell hr hη i.2),
      ← integral_add (S.int_g i i.2 η h0) ((S.int_h i i.2).mono_set sdiff_subset)]
    refine integral_congr_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset sdiff_subset (S.eq i i.2)
  · intro i j hij
    have := S.disj i i.2 j j.2 fun h => hij (Subtype.ext h)
    exact measure_mono_null (inter_subset_inter sdiff_subset sdiff_subset) this
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i, h1, -⟩ := mem_iUnion.mp hz'
    exact hz.2 (mem_biUnion i.2 h1)

theorem tendsto_h {i : ι} (hi : i ∈ s) :
    Tendsto (fun η => ∫ z in K i \ ball (x i) η, h i z ∂μ) (𝓝[>] 0) (𝓝 (∫ z in K i, h i z ∂μ)) := by
  have e : ∀ η, ∫ z in K i \ ball (x i) η, h i z ∂μ = ∫ z in K i, (ball (x i) η)ᶜ.indicator (h i) z ∂μ := by
    intro η
    rw [setIntegral_indicator measurableSet_ball.compl]; rfl
  simp_rw [e]
  have hne : ∀ᵐ z ∂(μ.restrict (K i)), z ≠ x i := by
    refine ae_restrict_of_ae ?_
    exact measure_eq_zero_iff_ae_notMem.mp (S.null i hi)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖h i z‖) (Eventually.of_forall fun η => ?_)
    (Eventually.of_forall fun η => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _)
    (S.int_h i hi).norm ?_
  · exact (S.int_h i hi).aestronglyMeasurable.indicator measurableSet_ball.compl
  · filter_upwards [hne] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (dist_pos.mpr hz))] with η hη
    rw [indicator_of_mem]
    simp only [mem_compl_iff, mem_ball, not_lt]; exact hη.le

/-- **The excised energy converges.** -/
theorem tendsto : Tendsto (fun η => (∫ z in D \ ⋃ i ∈ s, ball (x i) η, f z ∂μ) / (2 * π) + s.card * log η) (𝓝[>] 0)
    (𝓝 ((∫ z in D \ ⋃ i ∈ s, K i, f z ∂μ) / (2 * π) + ∑ i ∈ s, (W i + (∫ z in K i, h i z ∂μ) / (2 * π)))) := by
  obtain ⟨r, hr0, hr⟩ := S.nhd
  have h1 := (tendsto_const_nhds (x := (∫ z in D \ ⋃ i ∈ s, K i, f z ∂μ) / (2 * π)) (f := 𝓝[>] (0 : ℝ))).add
    (tendsto_finsetSum s fun i hi => (S.lim i hi).add ((S.tendsto_h hi).div_const (2 * π)))
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr0] with η hη
  rw [S.integral_eq hr hη.2.le hη.1, add_div, Finset.sum_div, add_assoc]
  congr 1
  rw [show (s.card : ℝ) * log η = ∑ _i ∈ s, log η by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Split

/-- Uniform radius and bound over a finite set. -/
theorem uniform {ι : Type*} (s : Finset ι) {Q : ι → ℝ → ℝ → Prop}
    (hQ : ∀ i r r' M M', Q i r M → r' ≤ r → M ≤ M' → Q i r' M') (h : ∀ i ∈ s, ∃ r > 0, ∃ M, Q i r M) :
    ∃ r > 0, ∃ M, ∀ i ∈ s, Q i r M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, M, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨r', hr', M', h2⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min r r', lt_min hr hr', max M M', fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hQ _ _ _ _ _ h2 (min_le_right _ _) (le_max_right _ _)
    · exact hQ _ _ _ _ _ (h1 i hi) (min_le_left _ _) (le_max_left _ _)

end Paper3.SqrtLimit.U.Flat
