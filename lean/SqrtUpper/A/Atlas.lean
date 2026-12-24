import SqrtUpper.P1.Packing

/-!
# Node A: an atlas gives a packing

An `Atlas A` is a finite family of inverse charts `Ψ κ : ℂ → S²`, nice (`C²`, injective, area
preserving, `‖DΨ‖ ≤ 6/5`) on open sets `U κ`, with domains `W κ` (`ball z (2ρ) ⊆ U κ` for `z ∈ W κ`)
such that two charts differ by a lattice vector wherever both are defined (`compat`). This is
the structure of the atlas in the paper ("any two charts differ by a constant vector of `Λ`").

The cells are the sets `Ψ κ (𝓗_p)` with `p` a lattice point, `𝓗_p ⊆ W κ`, and the `3ρ`-ball about
`Ψ κ p` inside `Ψ κ (W κ)`; duplicates are removed by set equality. Two cells are equal or meet
in a null set, and every point whose `5ρ`-ball lies in one chart domain
lies in a cell.
-/

noncomputable section

open Real MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A

open SphericalLogEnergy SphericalLogEnergy.Triangular

/-- `μ` is a vector of the lattice `ρ(Z + τZ)` of `hexAt A`. -/
def IsLat (A : ℝ) (μ : ℂ) : Prop := ∃ k l : ℤ, μ = P1.latPt A k l

theorem IsLat.add {A : ℝ} {μ ν : ℂ} (h : IsLat A μ) (h' : IsLat A ν) : IsLat A (μ + ν) := by
  obtain ⟨k, l, rfl⟩ := h
  obtain ⟨k', l', rfl⟩ := h'
  exact ⟨k + k', l + l', by simp only [P1.latPt]; push_cast; ring⟩

theorem mem_hexAt_add {A : ℝ} {p z : ℂ} (μ : ℂ) :
    z + μ ∈ hexAt A (p + μ) ↔ z ∈ hexAt A p := by
  simp only [hexAt, mem_setOf_eq, add_sub_add_right_eq_sub]

theorem dist_point (y y' : Point) : dist y' y = ‖(y' : Space) - y‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

/-- An atlas of inverse charts which agree modulo the lattice on overlaps. -/
structure Atlas (A : ℝ) where
  ι : Type
  fintype : Fintype ι
  Ψ : ι → ℂ → Space
  U : ι → Set ℂ
  W : ι → Set ℂ
  s : ι → ℂ → ℝ
  o : ι → ℂ → ℝ
  pts : ι → Finset ℂ
  isOpen_U : ∀ κ, IsOpen (U κ)
  contDiffOn : ∀ κ, ContDiffOn ℝ 2 (Ψ κ) (U κ)
  injOn : ∀ κ, InjOn (Ψ κ) (U κ)
  norm_eq_one : ∀ κ, ∀ z ∈ U κ, ‖Ψ κ z‖ = 1
  area_preserving : ∀ κ, ∀ z ∈ U κ,
    tripleProduct (Ψ κ z) (fderiv ℝ (Ψ κ) z 1) (fderiv ℝ (Ψ κ) z Complex.I) = 1
  norm_fderiv_le : ∀ κ, ∀ z ∈ U κ, ‖fderiv ℝ (Ψ κ) z‖ ≤ 6 / 5
  ball_subset : ∀ κ, ∀ z ∈ W κ, ball z (2 * rhoOf A) ⊆ U κ
  compat : ∀ κ κ', ∃ μ, IsLat A μ ∧
    ∀ z ∈ W κ', Ψ κ' z ∈ Ψ κ '' W κ → z + μ ∈ W κ ∧ Ψ κ (z + μ) = Ψ κ' z
  mem_pts : ∀ κ p, IsLat A p → hexAt A p ⊆ W κ → p ∈ pts κ
  s_nonneg : ∀ κ p, 0 ≤ s κ p
  o_nonneg : ∀ κ p, 0 ≤ o κ p
  strain : ∀ κ p, IsLat A p → hexAt A p ⊆ W κ → ∀ z ∈ hexAt A p, ∀ v : ℂ,
    |‖fderiv ℝ (Ψ κ) z v‖ ^ 2 - ‖v‖ ^ 2| ≤ s κ p * ‖v‖ ^ 2
  strain_lip : ∀ κ p, IsLat A p → hexAt A p ⊆ W κ → ∀ z ∈ hexAt A p, ∀ z' ∈ hexAt A p, ∀ v : ℂ,
    |‖fderiv ℝ (Ψ κ) z v‖ ^ 2 - ‖fderiv ℝ (Ψ κ) z' v‖ ^ 2| ≤ o κ p / rhoOf A * ‖z - z'‖ * ‖v‖ ^ 2

attribute [instance] Atlas.fintype

namespace Atlas

variable {A : ℝ} (𝒜 : Atlas A)

/-- The points none of whose `5ρ`-balls lies in a chart domain. -/
def bad : Set Point :=
  {y | ∀ κ, ¬ ∀ y' : Point, dist y' y < 5 * rhoOf A → (y' : Space) ∈ 𝒜.Ψ κ '' 𝒜.W κ}

/-- The cell `Ψ κ (𝓗_p)`. -/
def cell (κ : 𝒜.ι) (p : ℂ) : Set Point := {y | ∃ z ∈ hexAt A p, 𝒜.Ψ κ z = y}

/-- Admissible pairs: the hexagon lies in the domain and the `3ρ`-ball about its centre lies in
the image of the domain. -/
def Adm (κ : 𝒜.ι) (p : ℂ) : Prop :=
  IsLat A p ∧ hexAt A p ⊆ 𝒜.W κ ∧
    ∀ y : Point, ‖(y : Space) - 𝒜.Ψ κ p‖ < 3 * rhoOf A → (y : Space) ∈ 𝒜.Ψ κ '' 𝒜.W κ

theorem W_subset_U (hA : 0 < A) (κ : 𝒜.ι) : 𝒜.W κ ⊆ 𝒜.U κ := fun z hz =>
  𝒜.ball_subset κ z hz (mem_ball_self (by linarith [P1.rhoOf_pos hA]))

theorem lip {κ : 𝒜.ι} {z ζ ζ' : ℂ} (hz : z ∈ 𝒜.W κ) (hζ : ζ ∈ ball z (2 * rhoOf A))
    (hζ' : ζ' ∈ ball z (2 * rhoOf A)) : ‖𝒜.Ψ κ ζ - 𝒜.Ψ κ ζ'‖ ≤ 6 / 5 * ‖ζ - ζ'‖ := by
  have hU := 𝒜.ball_subset κ z hz
  have hd : ∀ x ∈ ball z (2 * rhoOf A), DifferentiableAt ℝ (𝒜.Ψ κ) x := fun x hx =>
    ((𝒜.contDiffOn κ).contDiffAt ((𝒜.isOpen_U κ).mem_nhds (hU hx))).differentiableAt
      (by norm_num)
  exact (convex_ball z _).norm_image_sub_le_of_norm_fderiv_le hd
    (fun x hx => 𝒜.norm_fderiv_le κ x (hU hx)) hζ' hζ

theorem mem_ball_of_hex (hA : 0 < A) {p z : ℂ} (hz : z ∈ hexAt A p) :
    z ∈ ball p (2 * rhoOf A) := by
  have h1 := P1.norm_sub_le_of_mem_hexAt hA hz
  have h2 := P1.rhoOf_pos hA
  rw [mem_ball, dist_eq_norm]; linarith

theorem cell_near (hA : 0 < A) {κ : 𝒜.ι} {p : ℂ} (h : 𝒜.Adm κ p) {y : Point}
    (hy : y ∈ 𝒜.cell κ p) : ‖(y : Space) - 𝒜.Ψ κ p‖ ≤ 24 / 25 * rhoOf A := by
  obtain ⟨z, hz, hzy⟩ := hy
  rw [← hzy]
  have hp : p ∈ 𝒜.W κ := h.2.1 (P1.self_mem_hexAt A p)
  have h1 := 𝒜.lip hp (mem_ball_of_hex hA hz) (mem_ball_of_hex hA (P1.self_mem_hexAt A p))
  have h2 := P1.norm_sub_le_of_mem_hexAt hA hz
  have h3 := P1.rhoOf_pos hA
  nlinarith

/-- If two admissible cells meet, the second is a cell of the first chart. -/
theorem overlap (hA : 0 < A) {κ κ' : 𝒜.ι} {p p' : ℂ} (h : 𝒜.Adm κ p) (h' : 𝒜.Adm κ' p')
    (hne : (𝒜.cell κ p ∩ 𝒜.cell κ' p').Nonempty) :
    ∃ q, IsLat A q ∧ hexAt A q ⊆ 𝒜.W κ ∧ 𝒜.cell κ' p' = 𝒜.cell κ q := by
  obtain ⟨y, hy, hy'⟩ := hne
  have hρ := P1.rhoOf_pos hA
  have hin : ∀ y' ∈ 𝒜.cell κ' p', (y' : Space) ∈ 𝒜.Ψ κ '' 𝒜.W κ := by
    intro y' hy''
    apply h.2.2
    have e1 := 𝒜.cell_near hA h' hy''
    have e2 := 𝒜.cell_near hA h' hy'
    have e3 := 𝒜.cell_near hA h hy
    calc ‖(y' : Space) - 𝒜.Ψ κ p‖
        ≤ ‖(y' : Space) - 𝒜.Ψ κ' p'‖ + ‖(y : Space) - 𝒜.Ψ κ' p'‖ +
            ‖(y : Space) - 𝒜.Ψ κ p‖ := by
          have := norm_sub_le ((y' : Space) - 𝒜.Ψ κ' p') ((y : Space) - 𝒜.Ψ κ' p')
          have := norm_add_le ((y' : Space) - 𝒜.Ψ κ' p' - ((y : Space) - 𝒜.Ψ κ' p'))
            ((y : Space) - 𝒜.Ψ κ p)
          have e : (y' : Space) - 𝒜.Ψ κ p = (y' : Space) - 𝒜.Ψ κ' p' -
            ((y : Space) - 𝒜.Ψ κ' p') + ((y : Space) - 𝒜.Ψ κ p) := by abel
          rw [e]; linarith
      _ < 3 * rhoOf A := by linarith
  obtain ⟨μ, hμ, hc⟩ := 𝒜.compat κ κ'
  have hU' := 𝒜.W_subset_U hA κ'
  -- the points of the second hexagon
  have key : ∀ z ∈ hexAt A p', z + μ ∈ 𝒜.W κ ∧ 𝒜.Ψ κ (z + μ) = 𝒜.Ψ κ' z := by
    intro z hz
    have hzW := h'.2.1 hz
    apply hc z hzW
    exact hin ⟨𝒜.Ψ κ' z, by simpa using 𝒜.norm_eq_one κ' z (hU' hzW)⟩ ⟨z, hz, rfl⟩
  refine ⟨p' + μ, h'.1.add hμ, ?_, ?_⟩
  · intro ζ hζ
    have : ζ - μ ∈ hexAt A p' := by
      rw [← mem_hexAt_add μ]; simpa using hζ
    simpa using (key _ this).1
  · ext y'
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z + μ, (mem_hexAt_add μ).mpr hz, (key z hz).2.trans hzy⟩
    · rintro ⟨ζ, hζ, hζy⟩
      have : ζ - μ ∈ hexAt A p' := by
        rw [← mem_hexAt_add μ]; simpa using hζ
      refine ⟨ζ - μ, this, ?_⟩
      rw [← hζy, ← (key _ this).2]; simp

/-- Two cells of one chart at distinct lattice points meet in a null set. -/
theorem inter_null (hA : 0 < A) {κ : 𝒜.ι} {p q : ℂ} (h : 𝒜.Adm κ p) (hq : IsLat A q)
    (hqW : hexAt A q ⊆ 𝒜.W κ) (hne : q ≠ p) : σ (𝒜.cell κ p ∩ 𝒜.cell κ q) = 0 := by
  obtain ⟨k, l, hp⟩ := h.1
  obtain ⟨k', l', hq'⟩ := hq
  have hkl : ¬ (k = k' ∧ l = l') := by
    rintro ⟨rfl, rfl⟩; exact hne (hq'.trans hp.symm)
  set ρ := rhoOf A
  have hρ := P1.rhoOf_pos hA
  have hpW : p ∈ 𝒜.W κ := h.2.1 (P1.self_mem_hexAt A p)
  have hU := 𝒜.ball_subset κ p hpW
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
  have hsub : 𝒜.cell κ p ∩ 𝒜.cell κ q ⊆
      ⋃ j : Fin 6, {y : Point | ∃ t ∈ Icc (-(4 / 5 * ρ)) (4 / 5 * ρ), 𝒜.Ψ κ (c j t) = y} := by
    rintro y ⟨⟨z, hz, hzy⟩, ⟨z', hz', hz'y⟩⟩
    have hzz : z = z' := 𝒜.injOn κ (𝒜.W_subset_U hA κ (h.2.1 hz))
      (𝒜.W_subset_U hA κ (hqW hz')) (hzy.trans hz'y.symm)
    subst hzz
    rw [hp] at hz; rw [hq'] at hz'
    obtain ⟨j, t, ht, hzt⟩ := P1.hexAt_inter hA hz hz' hkl
    refine mem_iUnion.mpr ⟨j, t, abs_le.mp ht, ?_⟩
    rw [← hzy, hzt]
    simp only [c]; rw [hp]
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  refine P1.null_curve (fun t => 𝒜.Ψ κ (c j t)) (by positivity) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (fun t ht => 𝒜.norm_eq_one κ _ (hU (hcb j t ht))) ?_
  intro t ht t' ht'
  refine (𝒜.lip hpW (hcb j t ht) (hcb j t' ht')).trans (le_of_eq ?_)
  have e : c j t - c j t' = ((t - t' : ℝ) : ℂ) * (Complex.I * P1.nrm j) := by
    simp only [c]; push_cast; ring
  rw [e, norm_mul, norm_mul, Complex.norm_I, P1.norm_nrm, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- The cell chart of an admissible pair. -/
def chartOf (hA : 0 < A) (κ : 𝒜.ι) (p : ℂ) (h : 𝒜.Adm κ p) : CellChart A where
  p := p
  Ψ := 𝒜.Ψ κ
  U := 𝒜.U κ
  s := 𝒜.s κ p
  o := 𝒜.o κ p
  s_nonneg := 𝒜.s_nonneg κ p
  o_nonneg := 𝒜.o_nonneg κ p
  isOpen_U := 𝒜.isOpen_U κ
  hex_subset := h.2.1.trans (𝒜.W_subset_U hA κ)
  contDiffOn := 𝒜.contDiffOn κ
  injOn := 𝒜.injOn κ
  norm_eq_one := 𝒜.norm_eq_one κ
  area_preserving := 𝒜.area_preserving κ
  strain := 𝒜.strain κ p h.1 h.2.1
  strain_lip := 𝒜.strain_lip κ p h.1 h.2.1

/-- A point whose `5ρ`-ball lies in a chart domain lies in an admissible cell. -/
theorem exists_cell (hA : 0 < A) {y : Point} (hy : y ∉ 𝒜.bad) :
    ∃ κ p, 𝒜.Adm κ p ∧ p ∈ 𝒜.pts κ ∧ y ∈ 𝒜.cell κ p := by
  simp only [bad, mem_setOf_eq] at hy
  push Not at hy
  obtain ⟨κ, hκ⟩ := hy
  have hρ := P1.rhoOf_pos hA
  obtain ⟨z, hzW, hzy⟩ := hκ y (by rw [dist_self]; positivity)
  obtain ⟨k, l, hz⟩ := P1.exists_hexAt hA z
  set p := P1.latPt A k l
  have hpz := P1.norm_sub_le_of_mem_hexAt hA hz
  have hU := 𝒜.ball_subset κ z hzW
  have hball : ∀ ζ ∈ hexAt A p, ζ ∈ ball z (2 * rhoOf A) := by
    intro ζ hζ
    have := P1.norm_sub_le_of_mem_hexAt hA hζ
    rw [mem_ball, dist_eq_norm]
    have e : ζ - z = (ζ - p) - (z - p) := by ring
    rw [e]; linarith [norm_sub_le (ζ - p) (z - p)]
  have hnear : ∀ ζ ∈ hexAt A p, ‖𝒜.Ψ κ ζ - y‖ ≤ 6 / 5 * (8 / 5 * rhoOf A) := by
    intro ζ hζ
    rw [← hzy]
    refine (𝒜.lip hzW (hball ζ hζ) (mem_ball_self (by positivity))).trans ?_
    have := P1.norm_sub_le_of_mem_hexAt hA hζ
    have e : ζ - z = (ζ - p) - (z - p) := by ring
    rw [e]; nlinarith [norm_sub_le (ζ - p) (z - p)]
  have hhex : hexAt A p ⊆ 𝒜.W κ := by
    intro ζ hζ
    have hζU := hU (hball ζ hζ)
    obtain ⟨ζ', hζ'W, hζ'⟩ := hκ ⟨𝒜.Ψ κ ζ, by simpa using 𝒜.norm_eq_one κ ζ hζU⟩ (by
      rw [dist_point]; have := hnear ζ hζ; simp only; linarith)
    have := 𝒜.injOn κ (𝒜.W_subset_U hA κ hζ'W) hζU hζ'
    rw [← this]; exact hζ'W
  have hlat : IsLat A p := ⟨k, l, rfl⟩
  have hadm : 𝒜.Adm κ p := by
    refine ⟨hlat, hhex, fun y' hy' => ?_⟩
    apply hκ y'
    rw [dist_point]
    have h1 := hnear p (P1.self_mem_hexAt A p)
    calc ‖(y' : Space) - y‖ ≤ ‖(y' : Space) - 𝒜.Ψ κ p‖ + ‖𝒜.Ψ κ p - y‖ := by
          have e : (y' : Space) - y = ((y' : Space) - 𝒜.Ψ κ p) + (𝒜.Ψ κ p - y) := by abel
          rw [e]; exact norm_add_le _ _
      _ < 5 * rhoOf A := by linarith
  exact ⟨κ, p, hadm, 𝒜.mem_pts κ p hlat hhex, z, hz, hzy⟩

/-- **Milestone A1.** An atlas gives a packing whose strain sum is at most the sum over all
charts and their admissible lattice points, and whose leftover region lies in `bad`. -/
theorem exists_packing (hA : 0 < A) :
    ∃ pk : CellPacking A,
      (∀ j, ∃ κ p, IsLat A p ∧ hexAt A p ⊆ 𝒜.W κ ∧ (pk.chart j).s = 𝒜.s κ p) ∧
      ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤
        ∑ κ, ∑ p ∈ 𝒜.pts κ, (𝒜.s κ p ^ 2 + 𝒜.o κ p) ∧
      pk.rest ⊆ 𝒜.bad := by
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
  refine ⟨⟨Cs.card, ch, hnull⟩, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(rep (e.symm j)).1, (rep (e.symm j)).2, (hadm _).1, (hadm _).2.1, rfl⟩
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
  · intro y hy
    by_contra hb
    obtain ⟨κ, p, hadm', hp, hyc⟩ := 𝒜.exists_cell hA hb
    have hmem : 𝒜.cell κ p ∈ Cs :=
      Finset.mem_image.mpr ⟨⟨κ, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, hp⟩, hadm'⟩, rfl⟩
    apply hy
    refine mem_iUnion.mpr ⟨e ⟨_, hmem⟩, ?_⟩
    show y ∈ (ch (e ⟨_, hmem⟩)).image
    rw [hch, Equiv.symm_apply_apply]
    exact hyc

end Atlas

/-- One chart of an atlas (the per-chart fields of `Atlas`). -/
structure ChartData (A : ℝ) where
  Ψ : ℂ → Space
  U : Set ℂ
  W : Set ℂ
  s : ℂ → ℝ
  o : ℂ → ℝ
  isOpen_U : IsOpen U
  contDiffOn : ContDiffOn ℝ 2 Ψ U
  injOn : InjOn Ψ U
  norm_eq_one : ∀ z ∈ U, ‖Ψ z‖ = 1
  area_preserving : ∀ z ∈ U,
    tripleProduct (Ψ z) (fderiv ℝ Ψ z 1) (fderiv ℝ Ψ z Complex.I) = 1
  norm_fderiv_le : ∀ z ∈ U, ‖fderiv ℝ Ψ z‖ ≤ 6 / 5
  ball_subset : ∀ z ∈ W, ball z (2 * rhoOf A) ⊆ U
  s_nonneg : ∀ p, 0 ≤ s p
  o_nonneg : ∀ p, 0 ≤ o p
  strain : ∀ p, IsLat A p → hexAt A p ⊆ W → ∀ z ∈ hexAt A p, ∀ v : ℂ,
    |‖fderiv ℝ Ψ z v‖ ^ 2 - ‖v‖ ^ 2| ≤ s p * ‖v‖ ^ 2
  strain_lip : ∀ p, IsLat A p → hexAt A p ⊆ W → ∀ z ∈ hexAt A p, ∀ z' ∈ hexAt A p, ∀ v : ℂ,
    |‖fderiv ℝ Ψ z v‖ ^ 2 - ‖fderiv ℝ Ψ z' v‖ ^ 2| ≤ o p / rhoOf A * ‖z - z'‖ * ‖v‖ ^ 2

/-- An atlas from a finite family of charts that agree modulo the lattice. -/
def Atlas.ofCharts {A : ℝ} {ι : Type} [Fintype ι] (c : ι → ChartData A) (pts : ι → Finset ℂ)
    (compat : ∀ κ κ', ∃ μ, IsLat A μ ∧ ∀ z ∈ (c κ').W, (c κ').Ψ z ∈ (c κ).Ψ '' (c κ).W →
      z + μ ∈ (c κ).W ∧ (c κ).Ψ (z + μ) = (c κ').Ψ z)
    (mem_pts : ∀ κ p, IsLat A p → hexAt A p ⊆ (c κ).W → p ∈ pts κ) : Atlas A where
  ι := ι
  fintype := inferInstance
  Ψ κ := (c κ).Ψ
  U κ := (c κ).U
  W κ := (c κ).W
  s κ := (c κ).s
  o κ := (c κ).o
  pts := pts
  isOpen_U κ := (c κ).isOpen_U
  contDiffOn κ := (c κ).contDiffOn
  injOn κ := (c κ).injOn
  norm_eq_one κ := (c κ).norm_eq_one
  area_preserving κ := (c κ).area_preserving
  norm_fderiv_le κ := (c κ).norm_fderiv_le
  ball_subset κ := (c κ).ball_subset
  compat := compat
  mem_pts := mem_pts
  s_nonneg κ := (c κ).s_nonneg
  o_nonneg κ := (c κ).o_nonneg
  strain κ := (c κ).strain
  strain_lip κ := (c κ).strain_lip

end Paper3.SqrtUpper.A
