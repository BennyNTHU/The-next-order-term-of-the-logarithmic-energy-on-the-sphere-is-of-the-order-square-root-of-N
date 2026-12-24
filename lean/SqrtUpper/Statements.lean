import Foundations.Smale7Problem
import HullGeometry.RouteARate
import SphericalDirichletPole
import SphericalAreaIntrinsic
import ReferenceHexagonGeometry

/-!
# Paper 3, upper bound: the node statements

The upper bound `D_N ≤ C√N` (paper 3, Theorem 1, upper half) is proved by
packing the sphere with strained hexagons. Each `Node… : Prop` below is **one lemma of this proof**,
stated with the definitions of Chandler's library (`Point`, `sphereArea`, `poleGradient`,
`thetaPotential`, `referenceHexagon`, `Triangular.lattice`) and of paper 2 (`Smale7.Vstar`,
`RouteA.kappa`, `RouteA.CBHS`, `RouteA.AN`). Nothing is assumed: the props are definitions.
`SqrtUpper/Assembly.lean` proves `Paper3.UpperTarget` from them.

| Node | Content |
|---|---|
| `NodeH` | energy of the reference hexagon: `e_hex + ½ log 4π = C_BHS` |
| `NodeC` | a strained hexagon is a regular cell, `W ≤ e_hex + ½ log A + C(s² + o)` |
| `NodeE` | energy criterion with random points in the lumps |
| `NodeF` | filling the leftover region scale by scale |
| `NodeW` | a low-angle wall between two area-preserving maps |
| `NodeA` | the atlas: packing with `Σ (s² + o) ≤ C/ρ` |

## Conventions (where the Lean formulation differs from the paper)

* The plane `R²` is `ℂ` (`x = re`, `y = im`). The reference lattice is Chandler's
  `Triangular.lattice` (unit covolume, spacing `Triangular.spacing`) and its Voronoi cell
  `Triangular.referenceHexagon`; for a cell area `A` the hexagon is `p + √A · referenceHexagon`
  (`hexAt`) and the spacing is `ρ = √(2A/√3)` (`rhoOf`).
* Fields are vector fields, not flux 1-forms. A regular cell carries `E : Point → Space` with
  `E ≈ poleGradient x_D` near `x_D` (so `E = ∇H` with `H ≈ −log d(·, x_D)`; `|E| = |ω|`).
  Conditions (a) and (b) of the paper are replaced by **one weak (Neumann) identity**
  `∫_D ⟨E, ∇φ⟩ dσ = 2π φ(x_D) − (2π/A) ∫_D φ dσ` for every `C¹` function `φ` on `R³`; this is
  exactly what Step 3 of the energy criterion uses (`dω = 2πμ_g` in the sense of distributions), and it needs
  no regularity of `∂D`.
* Distances on `S²` are chordal (the metric of `Point`); the energy `W(D)` excises chordal balls.
  This does not change `W(D)` (the radii differ by a factor `1 + O(η²)`).
* A cell is described by the **inverse** chart `Ψ = Ξ⁻¹ : ℂ → R³` (structure `CellChart`). The
  strain `|Q_Ξ − I| ≤ s` is stated for the Gram matrix `G = DΨᵀDΨ = Q_Ξ⁻¹` as a quadratic form,
  `|‖DΨ v‖² − ‖v‖²| ≤ s‖v‖²`; the bound `ρ|∇Q_Ξ| ≤ o` is replaced by the Lipschitz bound
  `|‖DΨ(z)v‖² − ‖DΨ(z')v‖²| ≤ (o/ρ)|z − z'|‖v‖²` on the hexagon, which is all that the proof of
  the cell lemma uses (`|Q(z) − Q(0)| ≤ C o |z|/ρ`). Area and orientation preservation is
  `det[Ψ, ∂₁Ψ, ∂₂Ψ] = 1` (`tripleProduct`).
* The leftover region is described by **covering numbers** (`CoveredBy`) instead of the numbers
  `𝓝_i` of grid cubes; a set of diameter `≤ c₀ 2^i ρ` meets at most `C(c₀)` cubes of `𝒢_i`.
* The filling lemma is stated with `Σ_k (log diam E_k − log ρ)` in place of `Σ_k log⁺(diam E_k/ρ)` (weaker,
  and the form used in the assembly).
* Constants are existential; where a lemma of the paper fixes `s_*` first (the wall lemma and the atlas), the Lean
  node is stated for every `s₀ > 0`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace Paper3.SqrtUpper

open SphericalLogEnergy SphericalLogEnergy.Triangular

/-! ## The sphere -/

/-- A fixed point of `S²` (the pole of Chandler's chart; `sphereArea` does not depend on it). -/
def pole : Point := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The area measure `σ` on `S²` (Chandler's `sphereArea`, total mass `4π`). -/
def σ : Measure Point := sphereArea pole

instance : IsFiniteMeasure σ := sphereArea_isFinite pole

/-- Cell area `A = 4π/N`. -/
def cellArea (N : ℕ) : ℝ := 4 * π / N

/-- Lattice spacing `ρ = (2A/√3)^{1/2}` of the triangular lattice with cell area `A`. -/
def rhoOf (A : ℝ) : ℝ := √(2 * A / √3)

/-- `ρ_N = rhoOf (4π/N)`, so `ρ_N² = 8π/(√3 N)`. -/
def rhoN (N : ℕ) : ℝ := rhoOf (cellArea N)

/-! ## The plane: hexagons, the reference field, the lattices -/

/-- The closed Voronoi hexagon `𝓗_p = p + √A · 𝓗` of the lattice with cell area `A`. -/
def hexAt (A : ℝ) (p : ℂ) : Set ℂ := {z | (z - p) / (√A : ℂ) ∈ referenceHexagon}

/-- The excised Dirichlet integral of the reference field, in unit cell area:
`(1/2π) ∫_{𝓗 ∖ B(0,η)} |∇H_Λ|² + log η`, with `H_Λ = thetaPotential` (`−ΔH_Λ = 2π(Σδ_p − 1)`,
mean `0` on `𝓗`). -/
def hexEnergyAt (η : ℝ) : ℝ :=
  (∫ z in referenceHexagon \ ball (0 : ℂ) η, ‖fderiv ℝ thetaPotential z‖ ^ 2) / (2 * π) + log η

/-- `e_hex`: the energy of the reference cell `(𝓗, 0, ω_Λ)` of unit area. It is a genuine
limit by `NodeH`. -/
def eHex : ℝ := limUnder (𝓝[>] (0 : ℝ)) hexEnergyAt

/-- The triangular lattice of spacing `ρ`, rotated by `α` (a group: `0 ∈ triLattice ρ α`). -/
def triLattice (ρ α : ℝ) : Set ℂ :=
  {z | ∃ k m : ℤ, z = (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * ((k : ℂ) + (m : ℂ) * tau)}

/-! ## Regular cells -/

/-- A regular cell of area `A`, in the weak form described in the module doc:
a measurable set `D ⊂ S²` of area `A`, a point `x ∈ int D`, a field `E` with
* (a)+(b) `∫_D ⟨E, ∇φ⟩ dσ = 2π φ(x) − (2π/A) ∫_D φ dσ` for every `C¹` function `φ` on `R³`;
* (c) `E − poleGradient x` bounded near `x`;
and its energy `W = lim_{η→0} [(1/2π) ∫_{D∖B(x,η)} |E|² dσ + log η]`. -/
structure RegularCell (A : ℝ) where
  /-- the cell -/
  D : Set Point
  /-- its point `x_D` -/
  x : Point
  /-- the field (`E = ∇H`, `H ≈ −log d(·, x)`) -/
  E : Point → Space
  /-- the energy `W(D)` -/
  W : ℝ
  measurableSet_D : MeasurableSet D
  area : σ.real D = A
  mem_interior : ∃ r > 0, ∀ y : Point, dist y x < r → y ∈ D
  aestronglyMeasurable_E : AEStronglyMeasurable E (σ.restrict D)
  sq_integrable : ∀ η > 0, IntegrableOn (fun y => ‖E y‖ ^ 2) (D \ ball x η) σ
  pole_bound : ∃ r > 0, ∃ M : ℝ, ∀ y : Point, y ∈ D → y ≠ x → dist y x < r →
    ‖E y - poleGradient x y‖ ≤ M
  weak_div : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
    ∫ y in D, ⟪E y, gradient φ (y : Space)⟫_ℝ ∂σ =
      2 * π * φ x - 2 * π / A * ∫ y in D, φ y ∂σ
  energy : Tendsto (fun η => (∫ y in D \ ball x η, ‖E y‖ ^ 2 ∂σ) / (2 * π) + log η)
    (𝓝[>] 0) (𝓝 W)

/-! ## Strained hexagons (charts) and packings -/

/-- `det[a, b, c] = ⟨a, b × c⟩` in `R³`. -/
def tripleProduct (a b c : Space) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The data of the cell lemma: a strained hexagon `D = Ξ⁻¹(𝓗_p)`, given by the inverse chart
`Ψ = Ξ⁻¹`, a `C²` injective map from an open neighbourhood `U` of `𝓗_p` into `S²`, area and
orientation preserving (`det[Ψ, ∂₁Ψ, ∂₂Ψ] = 1`), with strain `s` and strain gradient `o`
(see the module doc). -/
structure CellChart (A : ℝ) where
  p : ℂ
  Ψ : ℂ → Space
  U : Set ℂ
  s : ℝ
  o : ℝ
  s_nonneg : 0 ≤ s
  o_nonneg : 0 ≤ o
  isOpen_U : IsOpen U
  hex_subset : hexAt A p ⊆ U
  contDiffOn : ContDiffOn ℝ 2 Ψ U
  injOn : Set.InjOn Ψ U
  norm_eq_one : ∀ z ∈ U, ‖Ψ z‖ = 1
  area_preserving : ∀ z ∈ U,
    tripleProduct (Ψ z) (fderiv ℝ Ψ z 1) (fderiv ℝ Ψ z Complex.I) = 1
  strain : ∀ z ∈ hexAt A p, ∀ v : ℂ, |‖fderiv ℝ Ψ z v‖ ^ 2 - ‖v‖ ^ 2| ≤ s * ‖v‖ ^ 2
  strain_lip : ∀ z ∈ hexAt A p, ∀ z' ∈ hexAt A p, ∀ v : ℂ,
    |‖fderiv ℝ Ψ z v‖ ^ 2 - ‖fderiv ℝ Ψ z' v‖ ^ 2| ≤ o / rhoOf A * ‖z - z'‖ * ‖v‖ ^ 2

/-- The cell `Ψ(𝓗_p) ⊂ S²` of a chart. -/
def CellChart.image {A : ℝ} (c : CellChart A) : Set Point :=
  {y | ∃ z ∈ hexAt A c.p, c.Ψ z = (y : Space)}

/-- A finite family of strained hexagons whose cells overlap only in null sets. -/
structure CellPacking (A : ℝ) where
  m : ℕ
  chart : Fin m → CellChart A
  null_inter : ∀ i j, i ≠ j → σ ((chart i).image ∩ (chart j).image) = 0

/-- The leftover region `P = S² ∖ ⋃ cells`. -/
def CellPacking.rest {A : ℝ} (pk : CellPacking A) : Set Point :=
  (⋃ j, (pk.chart j).image)ᶜ

/-- `P` is covered by at most `n` sets of diameter at most `r`. -/
def CoveredBy (P : Set Point) (r n : ℝ) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Set Point), P ⊆ ⋃ j, S j ∧ (∀ j, diam (S j) ≤ r) ∧ (k : ℝ) ≤ n

/-! ## Cells, energy criterion and filling -/

/-- **Node H** (the reference hexagon). The excised Dirichlet
integral of the reference field converges, and its limit `e_hex` satisfies
`e_hex + ½ log 4π = C_BHS`. (By scaling, the cell of area `A` has energy `e_hex + ½ log A`.) -/
def NodeH : Prop :=
  Tendsto hexEnergyAt (𝓝[>] 0) (𝓝 (Smale7.ErrorControl.RouteA.CBHS - log (4 * π) / 2))

/-- **Node C** (the cell lemma). There are `s_* > 0` and `C` such
that every strained hexagon with `s ≤ s_*` is a regular cell with
`W(D) ≤ e_hex + ½ log A + C(s² + o)`. -/
def NodeC : Prop :=
  ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ A : ℝ, 0 < A → ∀ c : CellChart A, c.s ≤ s₀ →
    ∃ cell : RegularCell A, cell.D = c.image ∧
      cell.W ≤ eHex + log A / 2 + C * (c.s ^ 2 + c.o)

/-- **Node E** (the energy criterion). If `S²` is, up to null sets, the disjoint union
of `m` regular cells and `K` measurable lumps of area `A = 4π/N` each (`m + K = N`), then
`2 V*_N ≤ κ N² + Σ W(D_p) + Σ_k log diam E_k`. -/
def NodeE : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (m K : ℕ) (cell : Fin m → RegularCell (cellArea N))
    (E : Fin K → Set Point), m + K = N →
    (∀ i j, i ≠ j → σ ((cell i).D ∩ (cell j).D) = 0) →
    (∀ k, MeasurableSet (E k) ∧ σ.real (E k) = cellArea N) →
    (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) →
    (∀ i k, σ ((cell i).D ∩ E k) = 0) →
    2 * Smale7.Vstar N ≤ Smale7.ErrorControl.RouteA.kappa * (N : ℝ) ^ 2 +
      ∑ i, (cell i).W + ∑ k, log (diam (E k))

/-- **Node F** (the filling lemma). For every `c₀ ≥ 1` there is `C` such that: if
`P ⊂ S²` has area `K A` and, for every level `i ≤ I` (where `2^I ρ > 1`), is covered by at most
`n_i` sets of diameter `≤ c₀ 2^i ρ`, then `P` contains `K` measurable lumps of area `A`
overlapping in null sets, with `K ≤ C n_0` and `Σ_k (log diam E_k − log ρ) ≤ C Σ_{i≤I} (i+1) n_i`. -/
def NodeF : Prop :=
  ∀ c₀ : ℝ, 1 ≤ c₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ P : Set Point, MeasurableSet P →
    ∀ K : ℕ, σ.real P = K * cellArea N → ∀ I : ℕ, 1 < 2 ^ I * rhoN N → ∀ n : ℕ → ℝ,
    (∀ i ≤ I, CoveredBy P (c₀ * 2 ^ i * rhoN N) (n i)) →
    ∃ E : Fin K → Set Point,
      (∀ k, MeasurableSet (E k) ∧ E k ⊆ P ∧ σ.real (E k) = cellArea N) ∧
      (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) ∧
      (K : ℝ) ≤ C * n 0 ∧
      ∑ k, (log (diam (E k)) - log (rhoN N)) ≤
        C * ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * n i

/-! ## The wall and the atlas -/

/-- The rectangle `𝓡 = [−a, a] × [−a, L + a]`. -/
def wallRect (a L : ℝ) : Set ℂ := {z | |z.re| ≤ a ∧ -a ≤ z.im ∧ z.im ≤ L + a}

/-- `m_i(y) = min(y − y_{i−1}, y_i − y)`. -/
def gapDist (y₀ y₁ t : ℝ) : ℝ := min (t - y₀) (y₁ - t)

/-- **Node W** (the wall lemma, for walls on great circles). For every `s_* > 0` there are
`θ_* > 0`, `C₃, C₄ ≥ 1` such that: for a triangular lattice `Λ'` of spacing `ρ`,
`0 < θ ≤ θ_*`, `D = ρ/θ`, `L ≥ 0`, `a ≥ 100D`, and `C²` area- and orientation-preserving maps
`T₋, T₊` near `𝓡` with `|DT₋ − I| ≤ δ ≤ θ/20`, `|D²T₋| ≤ δ'`, `|DT₊ − I| ≤ 4θ`,
`|∂_y T₊,₁| ≥ θ/2`, `|D²T₊| ≤ θ²/ρ` on `𝓡` (and `δ' ≤ θ²/ρ`), there are cores
`0 = y_0 < … < y_n ≤ L`, lattice vectors `λ_i`, open sets `V_i`, maps `T_i` and widths `w_i` with
properties 1–5 of the lemma. -/
def NodeW : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ θs C₃ C₄ : ℝ, 0 < θs ∧ 1 ≤ C₃ ∧ 1 ≤ C₄ ∧
    ∀ (ρ α θ L a δ δ' : ℝ) (Tm Tp : ℂ → ℂ), 0 < ρ → 0 < θ → θ ≤ θs → 0 ≤ L →
    100 * (ρ / θ) ≤ a → 0 ≤ δ → δ ≤ θ / 20 → δ' ≤ θ ^ 2 / ρ →
    (∃ O : Set ℂ, IsOpen O ∧ wallRect a L ⊆ O ∧ ContDiffOn ℝ 2 Tm O ∧ ContDiffOn ℝ 2 Tp O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ Tm z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ Tp z).toLinearMap = 1) →
    (∀ z ∈ wallRect a L,
      ‖fderiv ℝ Tm z - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ ∧ ‖fderiv ℝ (fderiv ℝ Tm) z‖ ≤ δ' ∧
      ‖fderiv ℝ Tp z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 4 * θ ∧
      θ / 2 ≤ |(fderiv ℝ Tp z Complex.I).re| ∧ ‖fderiv ℝ (fderiv ℝ Tp) z‖ ≤ θ ^ 2 / ρ) →
    ∃ (n : ℕ) (y : ℕ → ℝ) (lam : ℕ → ℂ) (V : ℕ → Set ℂ) (T : ℕ → ℂ → ℂ) (w : ℕ → ℂ → ℝ),
      y 0 = 0 ∧ y n ≤ L ∧ L - 16 * (ρ / θ) ≤ y n ∧
      ∀ i, 1 ≤ i → i ≤ n →
        -- 1. spacing of the cores
        0.35 * (ρ / θ) ≤ y i - y (i - 1) ∧ y i - y (i - 1) ≤ 16 * (ρ / θ) ∧
        lam i ∈ triLattice ρ α ∧
        -- 2. the domain of the lens map
        IsOpen (V i) ∧
        {z : ℂ | |z.re| < 4 * (ρ / θ) ∧ C₃ * ρ < gapDist (y (i - 1)) (y i) z.im} ⊆ V i ∧
        V i ⊆ {z : ℂ | |z.re| < 4 * (ρ / θ) ∧ 0 < gapDist (y (i - 1)) (y i) z.im} ∧
        ContDiffOn ℝ 2 (T i) (V i) ∧ ContDiffOn ℝ 1 (w i) (V i) ∧
        ∀ z ∈ V i,
          LinearMap.det (fderiv ℝ (T i) z).toLinearMap = 1 ∧
          -- 3. gluing
          (z.re ≤ -(w i z) / 8 → T i z = Tm z) ∧
          (w i z / 8 ≤ z.re → T i z = Tp z - lam i) ∧
          -- 4. the width
          gapDist (y (i - 1)) (y i) z.im / 3 ≤ w i z ∧
          w i z ≤ 2 * gapDist (y (i - 1)) (y i) z.im ∧
          ‖fderiv ℝ (w i) z‖ ≤ 3 ∧
          -- 5. strain of the lens map
          ‖fderiv ℝ (T i) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C₄ * (ρ / w i z + δ) ∧
          C₄ * (ρ / w i z + δ) ≤ s₀ / 10 ∧
          ‖fderiv ℝ (fderiv ℝ (T i)) z‖ ≤ C₄ * (ρ / w i z ^ 2 + δ')

/-- **Node A** (the atlas, with walls on great circles): holonomy, defect set, strain sum and
covering of the defect set, **given the wall lemma** (`NodeW`). For every `s_* > 0` and all large `N`: a packing with all
`s ≤ s_*`, `Σ (s² + o) ≤ C/ρ`, and the leftover region covered at every level `2^i ρ ≤ 2` by
`C 2^{−i/2}/ρ` sets of diameter `≤ c₀ 2^i ρ`. -/
def NodeA : Prop :=
  NodeW → ∀ s₀ : ℝ, 0 < s₀ → ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ pk : CellPacking (cellArea N),
      (∀ j, (pk.chart j).s ≤ s₀) ∧
      ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤ C / rhoN N ∧
      ∀ i : ℕ, 2 ^ i * rhoN N ≤ 2 →
        CoveredBy pk.rest (c₀ * 2 ^ i * rhoN N) (C / (√2 ^ i * rhoN N))

end Paper3.SqrtUpper
