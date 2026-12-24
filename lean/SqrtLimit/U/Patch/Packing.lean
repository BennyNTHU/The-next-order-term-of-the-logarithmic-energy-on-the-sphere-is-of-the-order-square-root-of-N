import SqrtUpper.A.Atlas

/-!
# Node G (`PatchProp`), part 2: an atlas gives a packing, with full information on the cells

`Atlas.exists_packing` of `SqrtUpper/A/Atlas.lean` with more output: every cell of the packing is the cell of an
admissible pair `(κ, p)`, every admissible pair occurs, and the strain sum over a set `T` of cells is bounded by the
sum over any set `K` of charts that contains all charts of the cells in `T`.
-/

noncomputable section

open Real MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A

theorem exists_packing {A : ℝ} (𝒜 : Atlas A) (hA : 0 < A) :
    ∃ pk : CellPacking A,
      (∀ j, ∃ κ p, 𝒜.Adm κ p ∧ (pk.chart j).image = 𝒜.cell κ p ∧ (pk.chart j).s = 𝒜.s κ p) ∧
      (∀ κ p, 𝒜.Adm κ p → ∃ j, (pk.chart j).image = 𝒜.cell κ p) ∧
      pk.rest ⊆ 𝒜.bad ∧
      ∀ (T : Finset (Fin pk.m)) (K : Finset 𝒜.ι),
        (∀ j ∈ T, ∀ κ p, 𝒜.Adm κ p → (pk.chart j).image = 𝒜.cell κ p → κ ∈ K) →
        ∑ j ∈ T, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤
          ∑ κ ∈ K, ∑ p ∈ 𝒜.pts κ, (𝒜.s κ p ^ 2 + 𝒜.o κ p) := by
  classical
  set P : Finset (Σ _ : 𝒜.ι, ℂ) := (Finset.univ.sigma 𝒜.pts).filter (fun x => 𝒜.Adm x.1 x.2)
  set Cs : Finset (Set Point) := P.image (fun x => 𝒜.cell x.1 x.2)
  have hrep : ∀ c : Cs, ∃ x ∈ P, 𝒜.cell x.1 x.2 = c.1 := fun c => Finset.mem_image.mp c.2
  choose rep hrepP hrepc using hrep
  have hadm : ∀ c : Cs, 𝒜.Adm (rep c).1 (rep c).2 := fun c => (Finset.mem_filter.mp (hrepP c)).2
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
  have hall : ∀ κ p, 𝒜.Adm κ p → ∃ j, (ch j).image = 𝒜.cell κ p := by
    intro κ p h
    have hmem : 𝒜.cell κ p ∈ Cs :=
      Finset.mem_image.mpr ⟨⟨κ, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, 𝒜.mem_pts κ p h.1 h.2.1⟩, h⟩, rfl⟩
    exact ⟨e ⟨_, hmem⟩, by rw [hch, Equiv.symm_apply_apply]⟩
  refine ⟨⟨Cs.card, ch, hnull⟩, ?_, hall, ?_, ?_⟩
  · intro j
    exact ⟨(rep (e.symm j)).1, (rep (e.symm j)).2, hadm _, rfl, rfl⟩
  · intro y hy
    by_contra hb
    obtain ⟨κ, p, hadm', hp, hyc⟩ := 𝒜.exists_cell hA hb
    obtain ⟨j, hj⟩ := hall κ p hadm'
    exact hy (mem_iUnion.mpr ⟨j, hj.symm ▸ hyc⟩)
  · intro T K hK
    set f : (Σ _ : 𝒜.ι, ℂ) → ℝ := fun x => 𝒜.s x.1 x.2 ^ 2 + 𝒜.o x.1 x.2
    have hf : ∀ x, 0 ≤ f x := fun x => add_nonneg (sq_nonneg _) (𝒜.o_nonneg _ _)
    have hinj : Function.Injective fun j => rep (e.symm j) := by
      intro j j' h
      have h1 := hrepc (e.symm j)
      have h' : rep (e.symm j) = rep (e.symm j') := h
      rw [h', hrepc (e.symm j')] at h1
      exact (e.symm.injective (Subtype.ext h1)).symm
    have h2 : ∑ j ∈ T, f (rep (e.symm j)) = ∑ x ∈ T.image fun j => rep (e.symm j), f x :=
      (Finset.sum_image fun _ _ _ _ h => hinj h).symm
    have h3 : ∑ x ∈ T.image (fun j => rep (e.symm j)), f x ≤ ∑ x ∈ K.sigma 𝒜.pts, f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_sigma.mpr ⟨hK j hj _ _ (hadm _) rfl,
          (Finset.mem_sigma.mp (Finset.mem_filter.mp (hrepP (e.symm j))).1).2⟩
      · intro x _ _; exact hf x
    exact (h2.trans_le h3).trans_eq (Finset.sum_sigma _ _ _)

end Paper3.SqrtLimit.U.Patch'
