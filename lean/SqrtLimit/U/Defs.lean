import SqrtLimit.Statements
import SqrtUpper.A.Lens

/-!
# Node U (upper side): definitions and the eight sub-props

`U/Assembly.lean` proves `NodeU` from the sub-props.

**Idea.** A pattern is turned into a `Skeleton`, which does not know `N`: finitely many open regions of `S²`, each with
one target frame, separated by great-circle arcs; an arc either carries a block or is a lump arc (price `K` per length).
For large `N` every region is filled with a *rotated copy of one fine-grid packing* (`Patch`); the fine grids of
different regions have nothing to do with each other. Along every arc with a block, tubes of width `O(ρ)` are cut out and
filled with a `Strip`: copies of the block, glued on both sides to the lattices of the two fine squares by low-angle
walls. A side between two squares of the pattern with small misorientation is an arc with a perfect-lattice block, so
all walls of the skeleton are of one kind, and neither the edges of the cube nor the grid of the pattern need an atlas.

| Sub-prop | Content |
|---|---|
| `EnergyPieces` | `NodeE` with several points per cell |
| `FillSharp` | `NodeF` with the bound `C Σ n_i` |
| `BlockTransfer` | the image of a block on `S²` is a `Piece` with energy `≤ W + #P·½ log A + κ` |
| `FlatBlocks` | perfect-lattice blocks |
| `SkeletonProp` | pattern → skeleton (no `N`) |
| `PatchProp` | the fine grid: a packing of `S²` with small cost near one point |
| `StripProp` | gluing the copies of one block to two lattices |
| `GlueProp` | `PatchProp → StripProp → RealiseProp` |

Conventions: the arc of a frame `F` is `t ↦ arc F t = cos t · F.u + sin t · F.v`; around it `wallChart F (x + i t)` is
used (area preserving, `⟨·, F.w⟩ = −x`; right side `x > 0`). The block coordinate `z` goes to `wallChart F (√A z + i t)`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoN rhoOf cellArea eHex hexAt CellChart CellPacking CoveredBy)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (transport IsLat)
open Paper3.SqrtUpper.A3 (wallChart)

/-! ## Energy: pieces with several points -/

/-- A cell with finitely many points: `RegularCell` with `pts` instead of one point; `σ(D) = #pts · A`. -/
structure Piece (A : ℝ) where
  D : Set Point
  pts : Finset Point
  E : Point → Space
  W : ℝ
  measurableSet_D : MeasurableSet D
  area : σ.real D = pts.card * A
  mem_interior : ∀ x ∈ pts, ∃ r > 0, ∀ y : Point, dist y x < r → y ∈ D
  aestronglyMeasurable_E : AEStronglyMeasurable E (σ.restrict D)
  sq_integrable : ∀ η > 0, IntegrableOn (fun y => ‖E y‖ ^ 2) (D \ ⋃ x ∈ pts, ball x η) σ
  pole_bound : ∃ r > 0, ∃ M : ℝ, ∀ x ∈ pts, ∀ y : Point, y ∈ D → y ≠ x → dist y x < r →
    ‖E y - poleGradient x y‖ ≤ M
  weak_div : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
    ∫ y in D, ⟪E y, gradient φ (y : Space)⟫_ℝ ∂σ =
      2 * π * ∑ x ∈ pts, φ x - 2 * π / A * ∫ y in D, φ y ∂σ
  energy : Tendsto (fun η => (∫ y in D \ ⋃ x ∈ pts, ball x η, ‖E y‖ ^ 2 ∂σ) / (2 * π) + pts.card * log η)
    (𝓝[>] 0) (𝓝 W)

/-- **(E) Energy criterion with pieces** (`NodeE` with several points per cell). -/
def EnergyPieces : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (ι : Type) [Fintype ι] (K : ℕ) (pc : ι → Piece (cellArea N)) (E : Fin K → Set Point),
    ∑ i, (pc i).pts.card + K = N →
    (∀ i j, i ≠ j → σ ((pc i).D ∩ (pc j).D) = 0) →
    (∀ k, MeasurableSet (E k) ∧ σ.real (E k) = cellArea N) →
    (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) →
    (∀ i k, σ ((pc i).D ∩ E k) = 0) →
    2 * Smale7.Vstar N ≤ Smale7.ErrorControl.RouteA.kappa * (N : ℝ) ^ 2 +
      ∑ i, (pc i).W + ∑ k, log (diam (E k))

/-- **(F) Sharp filling** (`NodeF` with `Σ n_i` instead of `Σ (i+1) n_i`). -/
def FillSharp : Prop :=
  ∀ c₀ : ℝ, 1 ≤ c₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ P : Set Point, MeasurableSet P →
    ∀ K : ℕ, σ.real P = K * cellArea N → ∀ I : ℕ, 1 < 2 ^ I * rhoN N → ∀ n : ℕ → ℝ,
    (∀ i ≤ I, CoveredBy P (c₀ * 2 ^ i * rhoN N) (n i)) →
    ∃ E : Fin K → Set Point,
      (∀ k, MeasurableSet (E k) ∧ E k ⊆ P ∧ σ.real (E k) = cellArea N) ∧
      (∀ k l, k ≠ l → σ (E k ∩ E l) = 0) ∧
      (K : ℝ) ≤ C * n 0 ∧
      ∑ k, (log (diam (E k)) - log (rhoN N)) ≤ C * ∑ i ∈ Finset.range (I + 1), n i

/-- `P` is covered at every level `2^i ρ ≤ 2` by `n i` sets of diameter `≤ c₀ 2^i ρ`, with `Σ_i n i ≤ B`. By
`FillSharp`, `P` can be filled with lumps at cost `C(c₀) B`. -/
def Spread (c₀ ρ : ℝ) (P : Set Point) (B : ℝ) : Prop :=
  ∃ n : ℕ → ℝ, (∀ i, 0 ≤ n i) ∧ (∀ i : ℕ, 2 ^ i * ρ ≤ 2 → CoveredBy P (c₀ * 2 ^ i * ρ) (n i)) ∧
    ∀ I : ℕ, 2 ^ I * ρ ≤ 2 → ∑ i ∈ Finset.range (I + 1), n i ≤ B

/-! ## Blocks on the sphere -/

/-- The arc `t ↦ cos t · F.u + sin t · F.v`. -/
def arc (F : Frame) (t : ℝ) : Space := wallChart F ((t : ℂ) * Complex.I)

/-- The image of the block `b` along the arc of `F`, starting at the parameter `t`, contracted by `√A`. -/
def blockImg (b : Block) (F : Frame) (A t : ℝ) : Set Point :=
  {P | ∃ z ∈ b.S, wallChart F ((√A : ℂ) * z + (t : ℂ) * Complex.I) = (P : Space)}

/-- **(T) Transfer of blocks.** -/
def BlockTransfer : Prop :=
  ∀ b : Block, ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, 0 < A → A < η → ∀ (F : Frame) (t : ℝ),
    ∃ pc : Piece A, pc.D = blockImg b F A t ∧ pc.pts.card = b.pts.card ∧
      pc.W ≤ b.W + b.pts.card * (log A / 2) + κ

/-- **(B₀) Perfect-lattice blocks**: excess `0`, tolerance `h(m)` up to `κ`. -/
def FlatBlocks : Prop :=
  ∀ β m κ : ℝ, 0 < m → m ≤ 1 → 0 < κ →
    ∃ b : Block, b.βl = β ∧ b.βr = β ∧ b.m = m ∧ b.eLen ≤ κ ∧ b.tol ≤ hRS m + κ

/-! ## The skeleton -/

/-- The angle of the lattice of the frame `G` (direction `G.v`) in the coordinates of a block laid along the arc of `F`
(measured from the normal `−F.w`, which points to the right side). -/
def relAng (F G : Frame) : ℝ := -angleIn G (-F.w)

/-- Regions with target frames, block arcs, lump arcs. -/
structure Skeleton where
  nR : ℕ
  nB : ℕ
  nL : ℕ
  /-- the regions -/
  Ω : Fin nR → Set Point
  H : Fin nR → Frame
  /-- the block arcs `arc (F j) t`, `a j ≤ t ≤ b j` -/
  F : Fin nB → Frame
  a : Fin nB → ℝ
  b : Fin nB → ℝ
  l : Fin nB → Fin nR
  r : Fin nB → Fin nR
  blk : Fin nB → Block
  /-- the lump arcs -/
  F' : Fin nL → Frame
  a' : Fin nL → ℝ
  b' : Fin nL → ℝ

/-- The conditions on a skeleton of a pattern of level `J`; `m₁` bounds the tolerances, `Λ` fixes their size against
the twist `4^{−J}` of a square. -/
structure Skeleton.Good (sk : Skeleton) (J : ℕ) (m₁ Λ : ℝ) : Prop where
  isOpen_Ω : ∀ i, IsOpen (sk.Ω i)
  disj : ∀ i i', i ≠ i' → Disjoint (sk.Ω i) (sk.Ω i')
  near : ∀ i, ∀ P ∈ sk.Ω i, ‖(P : Space) - (sk.H i).u‖ ≤ 3 / 2 * (1 / 2) ^ J
  ab : ∀ j, -1 ≤ sk.a j ∧ sk.a j ≤ sk.b j ∧ sk.b j ≤ 1
  ab' : ∀ j, -1 ≤ sk.a' j ∧ sk.a' j ≤ sk.b' j ∧ sk.b' j ≤ 1
  /-- the two sides of a block arc, and disjointness of the tubes -/
  tube : ∃ w₀ > 0, (∀ j, ∀ z : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j →
      (z.re < 0 → ∃ P ∈ sk.Ω (sk.l j), (P : Space) = wallChart (sk.F j) z) ∧
      (0 < z.re → ∃ P ∈ sk.Ω (sk.r j), (P : Space) = wallChart (sk.F j) z)) ∧
    ∀ j j', j ≠ j' → ∀ z z' : ℂ, |z.re| < w₀ → sk.a j ≤ z.im → z.im ≤ sk.b j →
      |z'.re| < w₀ → sk.a j' ≤ z'.im → z'.im ≤ sk.b j' → wallChart (sk.F j) z ≠ wallChart (sk.F j') z'
  cover : ∀ P : Point, (∃ i, P ∈ sk.Ω i) ∨
    (∃ j t, sk.a j ≤ t ∧ t ≤ sk.b j ∧ (P : Space) = arc (sk.F j) t) ∨
    ∃ j t, sk.a' j ≤ t ∧ t ≤ sk.b' j ∧ (P : Space) = arc (sk.F' j) t
  /-- the target lattices are turned by `3m ± 1.05m` against the sides of the block -/
  fit_r : ∀ j, misor (relAng (sk.F j) (sk.H (sk.r j)) - (sk.blk j).βr - 3 * (sk.blk j).m) ≤ 21 / 20 * (sk.blk j).m
  fit_l : ∀ j, misor (relAng (sk.F j) (sk.H (sk.l j)) - (sk.blk j).βl - 3 * (sk.blk j).m) ≤ 21 / 20 * (sk.blk j).m
  m_le : ∀ j, (sk.blk j).m ≤ m₁
  m_ge : ∀ j, Λ * (1 / 4) ^ J ≤ (sk.blk j).m

/-- The price of the arcs. -/
def Skeleton.price (sk : Skeleton) (K : ℝ) : ℝ :=
  ∑ j, (sk.b j - sk.a j) * max 0 ((sk.blk j).eLen + K * (sk.blk j).tol) + K * ∑ j, (sk.b' j - sk.a' j)

/-- **(K) Skeleton of a pattern.** No `N`. The last term of the price pays the fine grids of the regions. -/
def SkeletonProp : Prop :=
  FlatBlocks → ∀ K₁ Λ m₁ : ℝ, 0 ≤ K₁ → 0 ≤ Λ → 0 < m₁ → ∃ K m₀ : ℝ, 0 ≤ K ∧ 0 < m₀ ∧
    ∀ P : Pattern, P.Fine m₀ → ∀ ε : ℝ, 0 < ε → ∃ sk : Skeleton, sk.Good P.J m₁ Λ ∧
      sk.price K₁ + K₁ * (sk.nR * ((P.J + 1) * (1 / 8) ^ P.J)) ≤ P.cost K + ε

/-! ## The fine grid -/

/-- The cell of the lattice point `p` in Archimedes' chart of the frame `G`. -/
def latCell (A : ℝ) (G : Frame) (p : ℂ) : Set Point := {y | ∃ z ∈ hexAt A p, G.Ψ z = (y : Space)}

/-- A packing with fine squares: `pure q` is the part of the square `q` where all cells are lattice cells of the frame
`fr q`. -/
structure Patch (A : ℝ) where
  pk : CellPacking A
  Q : ℕ
  fr : Fin Q → Frame
  pure : Fin Q → Set Point

/-- The conditions on a patch, near the centre `H.u` (radius `2·2^{−J}`). `r` (in units of `ρ`) is the depth of the pure
parts, `κ` a small error, `B` the cost bound. -/
structure Patch.Good {A : ℝ} (pt : Patch A) (J : ℕ) (H : Frame) (s₀ c₀ C κ r B : ℝ) : Prop where
  s_le : ∀ j, (pt.pk.chart j).s ≤ s₀
  isOpen_pure : ∀ q, IsOpen (pt.pure q)
  pure_disj : ∀ q q', q ≠ q' → Disjoint (pt.pure q) (pt.pure q')
  /-- a great circle meets a pure part in an interval -/
  pure_conv : ∀ q, ∀ F : Frame, OrdConnected {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ ∃ P ∈ pt.pure q, (P : Space) = arc F t}
  near : ∀ q, ∀ P ∈ pt.pure q, ‖(P : Space) - (pt.fr q).u‖ ≤ κ
  cells_mem : ∀ q, ∀ P ∈ pt.pure q, ∀ p, IsLat A p → ‖p‖ ≤ 1 → ‖(pt.fr q).Ψ p - P‖ ≤ r * rhoOf A →
    ∃ j, (pt.pk.chart j).image = latCell A (pt.fr q) p
  cells_only : ∀ q, ∀ P ∈ pt.pure q, ∀ j, (∃ y ∈ (pt.pk.chart j).image, dist y P ≤ r * rhoOf A) →
    ∃ p, IsLat A p ∧ ‖p‖ ≤ 1 ∧ (pt.pk.chart j).image = latCell A (pt.fr q) p
  card : pt.Q * (1 + log (1 / rhoOf A)) * rhoOf A ≤ κ
  area : σ.real (⋃ q, pt.pure q)ᶜ ≤ κ
  /-- all fine frames near the centre have nearly the direction of `H` -/
  turn : ∀ q, (∃ P ∈ pt.pure q, ‖(P : Space) - H.u‖ ≤ 2 * (1 / 2) ^ J) →
    ‖(transport H (pt.fr q).u).v - (pt.fr q).v‖ ≤ C * (1 / 4) ^ J
  rest : Spread c₀ (rhoOf A) (pt.pk.rest ∩ {P | ‖(P : Space) - H.u‖ ≤ 2 * (1 / 2) ^ J}) (B / rhoOf A)
  strain : ∀ T : Finset (Fin pt.pk.m),
    (∀ j ∈ T, ∃ y ∈ (pt.pk.chart j).image, ‖(y : Space) - H.u‖ ≤ 2 * (1 / 2) ^ J) →
    ∑ j ∈ T, ((pt.pk.chart j).s ^ 2 + (pt.pk.chart j).o) ≤ B / rhoOf A

/-- **(G) The fine grid.** Only the levels `> J − 4` of the grid pass near the centre, so the cost is `C J 8^{−J}/ρ`. -/
def PatchProp : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ (J : ℕ) (κ r : ℝ), 0 < κ → 0 < r →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (pt : Patch (cellArea N)) (H : Frame),
      pt.Good J H s₀ c₀ C κ r (C * ((J + 1) * (1 / 8) ^ J) + κ)

/-! ## Strips -/

/-- The tube `|x| ≤ w`, `t₀ ≤ t ≤ t₁` around the arc of `F`. -/
def tube (F : Frame) (w t₀ t₁ : ℝ) : Set Point :=
  {P | ∃ z : ℂ, |z.re| ≤ w ∧ t₀ ≤ z.im ∧ z.im ≤ t₁ ∧ wallChart F z = (P : Space)}

/-- The contents of a tube: cells, and copies of one block at the parameters `τ`. -/
structure Strip (A : ℝ) where
  pk : CellPacking A
  k : ℕ
  τ : Fin k → ℝ

/-- What the strip leaves over in the tube of width `w − 2ρ`. (Not in the full tube: beyond `w − 5ρ` the strip has only
lattice cells with centre at `|x| ≤ w`, so points next to `|x| = w` in cells with centre outside are not its business;
`GlueProp` covers `w − 2ρ < |x|` by `complete_l`, `complete_r` and the cells of the patches.) -/
def Strip.rest {A : ℝ} (st : Strip A) (b : Block) (F : Frame) (w t₀ t₁ : ℝ) : Set Point :=
  (tube F (w - 2 * rhoOf A) t₀ t₁ ∩ st.pk.rest) \ ⋃ i, blockImg b F A (st.τ i)

/-- The lattice cell of `G` at `p` has its centre at `wallChart F z`. -/
def CentreAt (A : ℝ) (F G : Frame) (p z : ℂ) : Prop := IsLat A p ∧ ‖p‖ ≤ 1 ∧ G.Ψ p = wallChart F z

/-- The conditions on a strip in the tube `|x| ≤ w` between the lattices of `Gl` (left) and `Gr` (right). `C₁` depends
on the block, `C` does not. -/
structure Strip.Good {A : ℝ} (st : Strip A) (b : Block) (F Gl Gr : Frame) (w t₀ t₁ s₀ c₀ C C₁ κ : ℝ) : Prop where
  s_le : ∀ j, (st.pk.chart j).s ≤ s₀
  null_blocks : ∀ i i', i ≠ i' → σ (blockImg b F A (st.τ i) ∩ blockImg b F A (st.τ i')) = 0
  null_mix : ∀ j i, σ ((st.pk.chart j).image ∩ blockImg b F A (st.τ i)) = 0
  blocks_in : ∀ i, blockImg b F A (st.τ i) ⊆
    tube F (w - 5 * rhoOf A) (t₀ + 5 * rhoOf A) (t₁ - 5 * rhoOf A)
  /-- near the long sides of the tube there are only lattice cells of `Gl`, `Gr` with centre in the tube … -/
  cells_in : ∀ j, (st.pk.chart j).image ⊆ tube F (w - 5 * rhoOf A) (t₀ + 5 * rhoOf A) (t₁ - 5 * rhoOf A) ∨
    ∃ p z, t₀ + 5 * rhoOf A ≤ z.im ∧ z.im ≤ t₁ - 5 * rhoOf A ∧
      ((-w ≤ z.re ∧ z.re < 0 ∧ CentreAt A F Gl p z ∧ (st.pk.chart j).image = latCell A Gl p) ∨
        (0 < z.re ∧ z.re ≤ w ∧ CentreAt A F Gr p z ∧ (st.pk.chart j).image = latCell A Gr p))
  /-- … and all of them -/
  complete_l : ∀ p z, CentreAt A F Gl p z → -w ≤ z.re → z.re ≤ -w + 5 * rhoOf A →
    t₀ + 10 * rhoOf A ≤ z.im → z.im ≤ t₁ - 10 * rhoOf A → ∃ j, (st.pk.chart j).image = latCell A Gl p
  complete_r : ∀ p z, CentreAt A F Gr p z → w - 5 * rhoOf A ≤ z.re → z.re ≤ w →
    t₀ + 10 * rhoOf A ≤ z.im → z.im ≤ t₁ - 10 * rhoOf A → ∃ j, (st.pk.chart j).image = latCell A Gr p
  count_le : st.k * (b.len * √A) ≤ t₁ - t₀
  count_ge : t₁ - t₀ ≤ st.k * (b.len * √A) + C₁ * rhoOf A
  rest : Spread c₀ (rhoOf A) (st.rest b F w t₀ t₁)
    ((t₁ - t₀) / rhoOf A * (C * b.tol + κ) + C₁ * (1 + log (1 / rhoOf A)))
  strain : ∑ j, ((st.pk.chart j).s ^ 2 + (st.pk.chart j).o) ≤ (t₁ - t₀) / rhoOf A * (C * b.tol + κ) + C₁

/-- **(S) Strips.** `NodeW` glues every good window of every copy to the lattice of `Gl`, `Gr`; the rest are lumps. -/
def StripProp : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ C c₀ m₁ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ 0 < m₁ ∧ ∀ b : Block, b.m ≤ m₁ → ∀ κ : ℝ, 0 < κ →
    ∃ w C₁ η : ℝ, 10 ≤ w ∧ 0 ≤ C₁ ∧ 0 < η ∧ ∀ N : ℕ, 2 ≤ N → rhoN N < η →
      ∀ (F Gl Gr : Frame) (t₀ t₁ : ℝ), -1 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 →
      (∀ t, t₀ ≤ t → t ≤ t₁ → ‖arc F t - Gl.u‖ ≤ η ∧ ‖arc F t - Gr.u‖ ≤ η) →
      misor (relAng F Gr - b.βr - 3 * b.m) ≤ 11 / 10 * b.m →
      misor (relAng F Gl - b.βl - 3 * b.m) ≤ 11 / 10 * b.m →
      ∃ st : Strip (cellArea N), st.Good b F Gl Gr (w * rhoN N) t₀ t₁ s₀ c₀ C C₁ κ

/-! ## Realisation of a skeleton -/

/-- Cells, and copies of the blocks of a skeleton: copy `x` belongs to the arc `j x` and starts at `τ x`. -/
structure MixPack (A : ℝ) (sk : Skeleton) where
  pk : CellPacking A
  k : ℕ
  j : Fin k → Fin sk.nB
  τ : Fin k → ℝ

namespace MixPack

variable {A : ℝ} {sk : Skeleton} (mp : MixPack A sk)

/-- The copy `x`. -/
def img (x : Fin mp.k) : Set Point := blockImg (sk.blk (mp.j x)) (sk.F (mp.j x)) A (mp.τ x)

/-- The number of copies on the arc `i`. -/
def num (i : Fin sk.nB) : ℕ := (Finset.univ.filter fun x => mp.j x = i).card

/-- The leftover region. -/
def rest : Set Point := mp.pk.rest \ ⋃ x, mp.img x

/-- The conditions on a mixed packing; `B` bounds `ρ ×` strain sum and `ρ ×` lumps. -/
structure Good (s₀ c₀ κ B : ℝ) : Prop where
  s_le : ∀ j, (mp.pk.chart j).s ≤ s₀
  null_blocks : ∀ x x', x ≠ x' → σ (mp.img x ∩ mp.img x') = 0
  null_mix : ∀ j x, σ ((mp.pk.chart j).image ∩ mp.img x) = 0
  count : ∀ i, |mp.num i * ((sk.blk i).len * √A) - (sk.b i - sk.a i)| ≤ κ
  spread : Spread c₀ (rhoOf A) mp.rest (B / rhoOf A)
  strain : ∑ j, ((mp.pk.chart j).s ^ 2 + (mp.pk.chart j).o) ≤ B / rhoOf A

end MixPack

/-- The cost of a skeleton apart from the energy of the blocks. -/
def Skeleton.side (sk : Skeleton) (J : ℕ) : ℝ :=
  ∑ j, (sk.b j - sk.a j) * (sk.blk j).tol + ∑ j, (sk.b' j - sk.a' j) + sk.nR * ((J + 1) * (1 / 8) ^ J)

/-- **Realisation of a skeleton with `N` points**, `N` large. -/
def RealiseProp : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ C c₀ Λ m₁ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ 0 ≤ Λ ∧ 0 < m₁ ∧
    ∀ (J : ℕ) (sk : Skeleton), sk.Good J m₁ Λ → ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ mp : MixPack (cellArea N) sk, mp.Good s₀ c₀ κ (C * sk.side J + κ)

/-- **(R) Gluing**: a rotated patch in every region, strips along the block arcs, lumps elsewhere. -/
def GlueProp : Prop := PatchProp → StripProp → RealiseProp

end Paper3.SqrtLimit.U
