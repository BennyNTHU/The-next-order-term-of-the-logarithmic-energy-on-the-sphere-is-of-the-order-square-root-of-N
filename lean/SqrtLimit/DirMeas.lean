import SqrtLimit.Statements

/-!
# Measurability of the lattice direction

`latDir X x` is chosen by `Exists.choose` from a predicate that depends on `x` only through the set
`{t | x ∈ region t}` of triples. Equal predicates give the same choice, so `latDir X` is a function of this set
(`dirOf`); the set takes finitely many values and `region t` is a Borel set for every triple `t`
(`measurableSet_region`, no hypothesis on the configuration). Hence `latDir X` and `dir6 X F` are measurable and
bounded, for every configuration `X`.

Without this the integrals of `‖dir6 X F (gnomF F z) − c‖` in `CutStatement` and `CutsStatement` would be void.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace

namespace Paper3.SqrtLimit

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)
open Smale7.ErrorControl.RouteAGL (region Bary)

/-- The closed radial projection of a planar triangle is a Borel set (no hypothesis: also for degenerate triangles). -/
theorem measurableSet_region {ι : Type*} (V : ι → Space) (t : ι × ι × ι) : MeasurableSet (region V t) := by
  let B : ℝ × ℝ → Space := fun p => Bary V t p.1 p.2
  have hB : Continuous B := by
    simp only [B, Bary, Smale7.ErrorControl.RouteAGL.bary]
    fun_prop
  let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hΔ : IsCompact Δ := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, ⟨by dsimp at *; linarith, by dsimp at *; linarith⟩⟩
  let g : ℝ × ℝ → Space := fun p => ‖B p‖⁻¹ • B p
  -- the part of the simplex where the radial projection is continuous, exhausted by compact sets
  let K : ℕ → Set (ℝ × ℝ) := fun n => Δ ∩ {p | 1 / ((n : ℝ) + 1) ≤ ‖B p‖}
  have hK (n) : IsCompact (g '' K n) := by
    refine (hΔ.inter_right (isClosed_le continuous_const hB.norm)).image_of_continuousOn ?_
    refine ContinuousOn.smul (hB.norm.continuousOn.inv₀ fun p hp => ?_) hB.continuousOn
    have h1 : 1 / ((n : ℝ) + 1) ≤ ‖B p‖ := hp.2
    have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact (h2.trans_le h1).ne'
  have h0 : (g '' (Δ ∩ {p | B p = 0})).Countable :=
    (countable_singleton (0 : Space)).mono (by rintro _ ⟨p, hp, rfl⟩; simp [g, show B p = 0 from hp.2])
  have e : region V t = (⋃ n, g '' K n) ∪ g '' (Δ ∩ {p | B p = 0}) := by
    ext x
    constructor
    · rintro ⟨a, b, h1, h2, h3, h4⟩
      by_cases h : B (a, b) = 0
      · exact Or.inr ⟨(a, b), ⟨⟨h1, h2, h3⟩, h⟩, h4.symm⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 h)
        exact Or.inl (mem_iUnion.2 ⟨n, (a, b), ⟨⟨h1, h2, h3⟩, hn.le⟩, h4.symm⟩)
    · rintro (h | ⟨p, ⟨⟨h1, h2, h3⟩, -⟩, h4⟩)
      · obtain ⟨n, p, ⟨⟨h1, h2, h3⟩, -⟩, h4⟩ := mem_iUnion.1 h
        exact ⟨p.1, p.2, h1, h2, h3, h4.symm⟩
      · exact ⟨p.1, p.2, h1, h2, h3, h4.symm⟩
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hK n).measurableSet).union h0.measurableSet

variable {N : ℕ}

open Classical in
/-- `latDir` as a function of the set of triples whose region contains the point. -/
def dirOf (X : Configuration N) (s : Set (Fin N × Fin N × Fin N)) : Space :=
  if h : ∃ t ∈ Strain.T (fun i => (X i : Space)), Strain.triSq (fun i => (X i : Space)) t ≤ Strain.etaS ^ 2 ∧ t ∈ s
  then (Paper3.SqrtUpper.rhoN N)⁻¹ • ((X h.choose.2.1 : Space) - X h.choose.1) else 0

/-- **The lattice direction is measurable.** -/
theorem measurable_latDir (X : Configuration N) : Measurable (latDir X) := by
  have h1 : Measurable fun x : Space => {t | x ∈ region (fun i => (X i : Space)) t} :=
    measurable_set_iff.2 fun t => (measurableSet_region _ t).mem
  have h2 : Measurable (dirOf X) := Measurable.of_discrete
  exact h2.comp h1

/-- **Its sixth power in a frame is measurable.** -/
theorem measurable_dir6 (X : Configuration N) (F : Frame) : Measurable (dir6 X F) := by
  have h (c : Space) : Measurable fun x => ((⟪latDir X x, c⟫_ℝ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_latDir X).inner measurable_const)
  exact ((h F.v).add ((h F.w).mul_const _)).pow_const 6

theorem continuous_gnomF (F : Frame) : Continuous (gnomF F) := by
  have h : Continuous fun p : ℂ => (√(1 + ‖p‖ ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p => (Real.sqrt_pos.2 (by positivity)).ne'
  unfold gnomF
  exact ((h.smul continuous_const).add ((h.mul Complex.continuous_re).smul continuous_const)).add
    ((h.mul Complex.continuous_im).smul continuous_const)

/-- **The direction in the gnomonic chart is measurable**, as it occurs in `CutStatement`. -/
theorem measurable_dir6_gnomF (X : Configuration N) (F : Frame) : Measurable fun z : ℂ => dir6 X F (gnomF F z) :=
  (measurable_dir6 X F).comp (continuous_gnomF F).measurable

/-- `dir6` takes finitely many values, hence is bounded. -/
theorem exists_norm_dir6_le (X : Configuration N) (F : Frame) : ∃ M : ℝ, ∀ x, ‖dir6 X F x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (finite_range fun s => ‖((⟪dirOf X s, F.v⟫_ℝ : ℂ) + (⟪dirOf X s, F.w⟫_ℝ : ℂ) * Complex.I) ^ 6‖).bddAbove
  exact ⟨M, fun x => hM ⟨{t | x ∈ region (fun i => (X i : Space)) t}, rfl⟩⟩

/-- The integrand of the orientation defect is integrable on every set of finite measure. -/
theorem integrableOn_dir6_sub (X : Configuration N) (F : Frame) (c : ℂ) {S : Set ℂ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun z => ‖dir6 X F (gnomF F z) - c‖) S := by
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F
  refine Measure.integrableOn_of_bounded (M := M + ‖c‖) hS
    ((measurable_dir6_gnomF X F).sub_const c).norm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (by gcongr; exact hM _)

end Paper3.SqrtLimit
