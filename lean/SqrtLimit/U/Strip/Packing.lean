import SqrtUpper.A.Atlas

/-!
# Strips, part 2: packings

* `exists_packing_keep`: `Atlas.exists_packing` for the cells that satisfy a predicate `Keep`; it also says that the
  images of the cells are the kept admissible cells, and that all of them occur.
* `exists_union`: the union of two packings that meet in null sets.
* `hex_inter_null`: images of two different hexagons of one lattice meet in a null set.
-/

noncomputable section

open Real MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A

/-- An atlas gives a packing by the kept admissible cells. -/
theorem exists_packing_keep {A : ℝ} (𝒜 : Atlas A) (hA : 0 < A) (Keep : 𝒜.ι → ℂ → Prop) :
    ∃ pk : CellPacking A,
      (∀ j, ∃ κ p, 𝒜.Adm κ p ∧ Keep κ p ∧ (pk.chart j).s = 𝒜.s κ p ∧
        (pk.chart j).image = 𝒜.cell κ p) ∧
      (∀ κ p, 𝒜.Adm κ p → Keep κ p → ∃ j, (pk.chart j).image = 𝒜.cell κ p) ∧
      ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤
        ∑ κ, ∑ p ∈ 𝒜.pts κ, (𝒜.s κ p ^ 2 + 𝒜.o κ p) := by
  classical
  set P : Finset (Σ _ : 𝒜.ι, ℂ) :=
    (Finset.univ.sigma 𝒜.pts).filter (fun x => 𝒜.Adm x.1 x.2 ∧ Keep x.1 x.2)
  set Cs : Finset (Set Point) := P.image (fun x => 𝒜.cell x.1 x.2)
  have hrep : ∀ c : Cs, ∃ x ∈ P, 𝒜.cell x.1 x.2 = c.1 := fun c => Finset.mem_image.mp c.2
  choose rep hrepP hrepc using hrep
  have hadm : ∀ c : Cs, 𝒜.Adm (rep c).1 (rep c).2 := fun c => (Finset.mem_filter.mp (hrepP c)).2.1
  have hkeep : ∀ c : Cs, Keep (rep c).1 (rep c).2 := fun c => (Finset.mem_filter.mp (hrepP c)).2.2
  set e := Cs.equivFin
  let ch : Fin Cs.card → CellChart A := fun j =>
    𝒜.chartOf hA (rep (e.symm j)).1 (rep (e.symm j)).2 (hadm _)
  have hch : ∀ j, (ch j).image = (e.symm j).1 := fun j => hrepc _
  have hnull : ∀ i j, i ≠ j → σ ((ch i).image ∩ (ch j).image) = 0 := by
    intro i j hij
    rw [hch, hch]
    have hc : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
    rw [← hrepc (e.symm i), ← hrepc (e.symm j)] at hc ⊢
    rcases (𝒜.cell (rep (e.symm i)).1 (rep (e.symm i)).2 ∩
        𝒜.cell (rep (e.symm j)).1 (rep (e.symm j)).2).eq_empty_or_nonempty with h0 | hne
    · rw [h0, measure_empty]
    obtain ⟨q, hq, hqW, hqc⟩ := 𝒜.overlap hA (hadm _) (hadm _) hne
    rw [hqc] at hc ⊢
    have hqp : q ≠ (rep (e.symm i)).2 := by
      rintro rfl; exact hc rfl
    exact 𝒜.inter_null hA (hadm _) hq hqW hqp
  refine ⟨⟨Cs.card, ch, hnull⟩, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(rep (e.symm j)).1, (rep (e.symm j)).2, hadm _, hkeep _, rfl, rfl⟩
  · intro κ p h1 h2
    have hmem : 𝒜.cell κ p ∈ Cs :=
      Finset.mem_image.mpr ⟨⟨κ, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, 𝒜.mem_pts κ p h1.1 h1.2.1⟩, h1, h2⟩, rfl⟩
    refine ⟨e ⟨_, hmem⟩, ?_⟩
    show (ch (e ⟨_, hmem⟩)).image = _
    rw [hch, Equiv.symm_apply_apply]
  · set f : (Σ _ : 𝒜.ι, ℂ) → ℝ := fun x => 𝒜.s x.1 x.2 ^ 2 + 𝒜.o x.1 x.2
    have hf : ∀ x, 0 ≤ f x := fun x => add_nonneg (sq_nonneg _) (𝒜.o_nonneg _ _)
    have h1 : ∑ j, ((ch j).s ^ 2 + (ch j).o) = ∑ c : Cs, f (rep c) :=
      e.symm.sum_comp (fun c => f (rep c))
    have hinj : Set.InjOn rep (Finset.univ : Finset Cs) := by
      intro c _ c' _ h
      have h' := hrepc c
      rw [h, hrepc c'] at h'
      exact Subtype.ext h'.symm
    have h2 : ∑ c : Cs, f (rep c) = ∑ x ∈ Finset.univ.image rep, f x :=
      (Finset.sum_image hinj).symm
    have h3 : ∑ x ∈ Finset.univ.image rep, f x ≤ ∑ x ∈ P, f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        exact hrepP c
      · intro x _ _; exact hf x
    have h4 : ∑ x ∈ P, f x ≤ ∑ x ∈ Finset.univ.sigma 𝒜.pts, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hf x)
    have h5 : ∑ x ∈ Finset.univ.sigma 𝒜.pts, f x =
        ∑ κ, ∑ p ∈ 𝒜.pts κ, (𝒜.s κ p ^ 2 + 𝒜.o κ p) := Finset.sum_sigma _ _ _
    show ∑ j, ((ch j).s ^ 2 + (ch j).o) ≤ _
    linarith

/-- The union of two packings. -/
theorem exists_union {A : ℝ} (pk pk' : CellPacking A)
    (h : ∀ i j, σ ((pk.chart i).image ∩ (pk'.chart j).image) = 0) :
    ∃ pk'' : CellPacking A, (∀ j, (∃ i, pk''.chart j = pk.chart i) ∨ ∃ i, pk''.chart j = pk'.chart i) ∧
      (∀ i, ∃ j, pk''.chart j = pk.chart i) ∧ (∀ i, ∃ j, pk''.chart j = pk'.chart i) ∧
      ∑ j, ((pk''.chart j).s ^ 2 + (pk''.chart j).o) =
        ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) + ∑ j, ((pk'.chart j).s ^ 2 + (pk'.chart j).o) := by
  refine ⟨⟨pk.m + pk'.m, Fin.append pk.chart pk'.chart, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact pk.null_inter i j fun e => hij (by rw [e])
      | right j => rw [Fin.append_left, Fin.append_right]; exact h i j
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_right, inter_comm]; exact h j i
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        exact pk'.null_inter i j fun e => hij (by rw [e])
  · intro j
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, Fin.append_left _ _ _⟩
    | right j => exact Or.inr ⟨j, Fin.append_right _ _ _⟩
  · exact fun i => ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩
  · exact fun i => ⟨Fin.natAdd _ i, Fin.append_right _ _ _⟩
  · show ∑ j, ((Fin.append pk.chart pk'.chart j).s ^ 2 + (Fin.append pk.chart pk'.chart j).o) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- Two different hexagons of one lattice have images that meet in a null set (`g` is Lipschitz near `p`). -/
theorem hex_inter_null {A : ℝ} (hA : 0 < A) (g : ℂ → Space) {p q : ℂ} (hp : IsLat A p) (hq : IsLat A q)
    (hne : q ≠ p) (h1 : ∀ z ∈ ball p (2 * rhoOf A), ‖g z‖ = 1)
    (hL : ∀ z ∈ ball p (2 * rhoOf A), ∀ z' ∈ ball p (2 * rhoOf A), ‖g z - g z'‖ ≤ 6 / 5 * ‖z - z'‖) :
    σ {y : Point | ∃ z ∈ hexAt A p ∩ hexAt A q, g z = y} = 0 := by
  obtain ⟨k, l, hp⟩ := hp
  obtain ⟨k', l', hq'⟩ := hq
  have hkl : ¬ (k = k' ∧ l = l') := by
    rintro ⟨rfl, rfl⟩; exact hne (hq'.trans hp.symm)
  set ρ := rhoOf A
  have hρ : 0 < ρ := P1.rhoOf_pos hA
  let c : Fin 6 → ℝ → ℂ := fun j t =>
    p + ((ρ / 2 : ℝ) : ℂ) * P1.nrm j + (t : ℂ) * (Complex.I * P1.nrm j)
  have hcb : ∀ j, ∀ t ∈ Icc (-(4 / 5 * ρ)) (4 / 5 * ρ), c j t ∈ ball p (2 * ρ) := by
    intro j t ht
    have ht' : |t| ≤ 4 / 5 * ρ := abs_le.mpr ht
    have hn := P1.norm_nrm j
    rw [mem_ball, dist_eq_norm]
    have e : c j t - p = ((ρ / 2 : ℝ) : ℂ) * P1.nrm j + (t : ℂ) * (Complex.I * P1.nrm j) := by
      simp only [c]; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    linarith
  have hsub : {y : Point | ∃ z ∈ hexAt A p ∩ hexAt A q, g z = y} ⊆
      ⋃ j : Fin 6, {y : Point | ∃ t ∈ Icc (-(4 / 5 * ρ)) (4 / 5 * ρ), g (c j t) = y} := by
    rintro y ⟨z, ⟨hz, hz'⟩, hzy⟩
    rw [hp] at hz; rw [hq'] at hz'
    obtain ⟨j, t, ht, hzt⟩ := P1.hexAt_inter hA hz hz' hkl
    refine mem_iUnion.mpr ⟨j, t, abs_le.mp ht, ?_⟩
    rw [← hzy, hzt]
    simp only [c]; rw [hp]
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  refine P1.null_curve (fun t => g (c j t)) (by positivity) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (fun t ht => h1 _ (hcb j t ht)) ?_
  intro t ht t' ht'
  refine (hL _ (hcb j t ht) _ (hcb j t' ht')).trans (le_of_eq ?_)
  have e : c j t - c j t' = ((t - t' : ℝ) : ℂ) * (Complex.I * P1.nrm j) := by
    simp only [c]; push_cast; ring
  rw [e, norm_mul, norm_mul, Complex.norm_I, P1.norm_nrm, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- The lattice points are countable. -/
theorem countable_lat (A : ℝ) : {q : ℂ | IsLat A q}.Countable := by
  have : {q : ℂ | IsLat A q} = Set.range fun x : ℤ × ℤ => P1.latPt A x.1 x.2 := by
    ext q; simp only [IsLat, mem_setOf_eq, mem_range, Prod.exists]
    exact ⟨fun ⟨k, l, h⟩ => ⟨k, l, h.symm⟩, fun ⟨k, l, h⟩ => ⟨k, l, h.symm⟩⟩
  rw [this]; exact countable_range _

end Paper3.SqrtLimit.U.StripAux
