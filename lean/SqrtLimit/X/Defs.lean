import SqrtLimit.Statements

/-!
# Node X (cutting out a block): the sub-nodes

The box of the minimiser is flattened once and for all to a planar
object, a `Piece` (points, field, trial potential, clipped cells, excess measure at unit density on the rectangle
`[−A,A] × [0,L]`); only the first three sub-nodes know the sphere.

| Sub-node | Content |
|---|---|
| `PieceStatement` | X1: flattening, and the localised energy identity cell by cell, with the charge `q = 6 − deg` |
| `ChargeStatement` | X2: `Σ q` over the points of a rectangle with excellent vertical sides |
| `ExcellentStatement` | X3: a disk with small excess is close to an exact lattice |
| `CutsStatement` | X4: choice of the columns, rows, windows (pigeonhole); uses X2, X3 through their statements |
| `CorrectionStatement` | X5: `div V = f` on a rectangle without flux through the boundary, explicit |
| `IdentityStatement` | X6: energy of a field without boundary flux through a trial potential |
| `GlueStatement` | X7: the block before the correction (`Pre`), with its energy budget |

`SqrtLimit/X/Assembly.lean` proves `NodeX` from them. Nothing is assumed: the props are definitions.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoOf eHex hexAt triLattice tripleProduct)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)

variable {N : ℕ}

/-! ## Planar notation -/

/-- The closed rectangle `[x₀,x₁] × [y₀,y₁]`. -/
def recC (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}

/-- The open rectangle `(x₀,x₁) × (y₀,y₁)`. -/
def boxC (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | x₀ < z.re ∧ z.re < x₁ ∧ y₀ < z.im ∧ z.im < y₁}

/-- `−Σ_p log |w − p| + Z(w)`. -/
def logPot (P : Finset ℂ) (Z : ℂ → ℝ) (w : ℂ) : ℝ := Z w - ∑ p ∈ P, log ‖w - p‖

/-- The regular part of `logPot P Z` at `p ∈ P`. -/
def regAt (P : Finset ℂ) (Z : ℂ → ℝ) (p : ℂ) : ℝ := Z p - ∑ p' ∈ P.erase p, log ‖p - p'‖

/-- The energy of `z = logPot P Z` as a trial potential for the points `I ⊆ P` in `S`:
`τ = lim_η [2 Σ_I z_reg(p) − 2∫_S z − (1/2π)∫_{S∖∪B_η(p)} |∇z|² − #I log η]`. -/
def HasTrial (S : Set ℂ) (I P : Finset ℂ) (Z : ℂ → ℝ) (τ : ℝ) : Prop :=
  Tendsto (fun η => 2 * (∑ p ∈ I, regAt P Z p) - 2 * (∫ w in S, logPot P Z w) -
    (∫ w in S \ ⋃ p ∈ I, ball p η, ‖gradient (logPot P Z) w‖ ^ 2) / (2 * π) - I.card * log η) (𝓝[>] 0) (𝓝 τ)

/-- `|γ|` and `|α|`, Chandler's coefficients of the number of facets and of the area. -/
def gam : ℝ := -Sector.facetCoefficient
def alp : ℝ := -Sector.edgePressure

/-! ## Lattices -/

/-- The unit-density lattice rotated by `α`, offset `o`. -/
def Lat (α : ℝ) (o : ℂ) : Set ℂ :=
  {l | ∃ p ∈ triLattice (rhoOf 1) 0, l = o + Complex.exp (α * Complex.I) * p}

/-- Its field `∇H_Λ`. -/
def latE (α : ℝ) (o w : ℂ) : ℂ :=
  Complex.exp (α * Complex.I) * gradient Triangular.thetaPotential (Complex.exp (-(α * Complex.I)) * (w - o))

/-- Its potential, normalised to be `0` at the vertices of the hexagons (as Chandler's trial potential). -/
def latZ (α : ℝ) (o w : ℂ) : ℝ :=
  Triangular.thetaPotential (Complex.exp (-(α * Complex.I)) * (w - o)) - Sector.vertexValue

/-- The hexagon of the lattice point `l`. -/
def hexCell (α : ℝ) (l : ℂ) : Set ℂ := {w | Complex.exp (-(α * Complex.I)) * (w - l) ∈ hexAt 1 0}

/-! ## Flattening: the raw objects -/

/-- The length of one lattice unit (unit density) on `S²`: `√(4π/N)`. -/
def tN (N : ℕ) : ℝ := √(4 * π / N)

/-- Archimedes' equal-area chart of the frame `F` in units of unit density. -/
def sph (F : Frame) (N : ℕ) (w : ℂ) : Space := F.Ψ ((tN N : ℂ) * w)

open Classical in
/-- `sph` as a point of `S²` (it is one for `tN N · |im w| < 1`). -/
def sphPt (F : Frame) (N : ℕ) (w : ℂ) : Point :=
  if h : ‖sph F N w‖ = 1 then ⟨sph F N w, mem_sphere_zero_iff_norm.2 h⟩ else Paper3.SqrtUpper.pole

/-- `∇h_X` as a flux field of the plane: `tN · (DΨ)⁻¹ ∇h_X`. -/
def rawE (X : Configuration N) (F : Frame) (w : ℂ) : ℂ :=
  let u : ℂ := (tN N : ℂ) * w
  let v : Space := Excess.poleField X (sphPt F N w)
  (tN N : ℂ) * ⟨tripleProduct (F.Ψ u) v (F.dΨ u Complex.I), tripleProduct (F.Ψ u) (F.dΨ u 1) v⟩

/-- Chandler's trial potential in the plane. -/
def rawZ (X : Configuration N) (F : Frame) (w : ℂ) : ℝ := Excess.trialPot X (sphPt F N w)

/-- The clipped spherical Voronoi cell of the point over `p`, in the plane. -/
def rawK (X : Configuration N) (F : Frame) (p : ℂ) : Set ℂ :=
  {w | ‖w - p‖ ≤ 1 ∧ ∃ i, sph F N p = X i ∧ sphPt F N w ∈ voronoiCell X i ∧
    sphPt F N w ∈ sphericalClip (X i) (densityScale N) clipRadius}

/-! ## Pieces -/

/-- The rectangle without a margin of width `2`. -/
def inner (A L : ℝ) : Set ℂ := recC (-A + 2) (A - 2) 2 (L - 2)

/-- A flat piece of a configuration on `[−A,A] × [0,L]`, unit density. `C₀` is absolute; `δ` is the error of the
flattening. -/
structure Piece (C₀ δ A L : ℝ) where
  P : Finset ℂ
  E : ℂ → ℂ
  /-- the trial potential is `logPot P Z` -/
  Z : ℂ → ℝ
  /-- the clipped cells -/
  K : ℂ → Set ℂ
  /-- the margin of a cell: `Σ f + |γ| (deg − #facets)`, up to the error of the flattening -/
  a : ℂ → ℝ
  /-- the charge `6 − deg` -/
  q : ℂ → ℝ
  /-- the excess measure -/
  e : Measure ℂ
  /-- the error of the flattening per point and per unit area -/
  s : ℝ
  finite_e : IsFiniteMeasure e
  s_nonneg : 0 ≤ s
  s_le : s ≤ δ
  s_mul_le : s * A ≤ δ
  mem_P : ∀ p ∈ P, p ∈ recC (-A) A 0 L
  sep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / 2 ≤ ‖p - p'‖
  measurable_E : Measurable E
  /-- `div E = 2π(Σ δ_p − 1)` in the interior -/
  weak : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ boxC (-A) A 0 L →
    ∫ w, ⟪E w, gradient φ w⟫_ℝ = 2 * π * ∑ p ∈ P, φ p - 2 * π * ∫ w, φ w
  field_bound : ∃ M : ℝ, ∀ w ∈ recC (-A) A 0 L, w ∉ P →
    ‖E w + ∑ p ∈ P, (w - p) / ((‖w - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M
  lipschitz_Z : ∃ M, LipschitzWith M Z
  z_bound : ∀ w ∈ inner A L, (∀ p ∈ P, 1 / 10 ≤ ‖w - p‖) → |logPot P Z w| ≤ C₀
  z_pole : ∀ p ∈ P, p ∈ inner A L → ∀ w, w ≠ p → ‖w - p‖ ≤ 1 / 10 → |logPot P Z w + log ‖w - p‖| ≤ C₀
  measurable_K : ∀ p ∈ P, MeasurableSet (K p)
  K_sub : ∀ p ∈ P, K p ⊆ closedBall p (3 / 4)
  ball_sub_K : ∀ p ∈ P, p ∈ inner A L → ball p (1 / 5) ⊆ K p
  null_K : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → volume (K p ∩ K p') = 0
  /-- the trial potential vanishes outside the clipped cells (an open set) -/
  z_off : ∀ w ∈ inner A L, (∀ p ∈ P, w ∉ K p) → logPot P Z w = 0 ∧ gradient (logPot P Z) w = 0
  dir_bound : ∀ p ∈ P, p ∈ inner A L → ∫ w in K p \ ball p (1 / 10), ‖gradient (logPot P Z) w‖ ^ 2 ≤ C₀
  a_nonneg : ∀ p ∈ P, 0 ≤ a p
  /-- the energy of a cell (Chandler's calibration, with the charge term) -/
  cell : ∀ p ∈ P, p ∈ inner A L → ∃ τ, HasTrial (K p) {p} P Z τ ∧
    τ ≤ eHex + a p + gam * q p + alp * (1 - volume.real (K p))
  /-- margins, field mismatch and uncovered area are paid by the excess -/
  excess : ∀ Ω ⊆ inner A L, MeasurableSet Ω →
    (∫ w in Ω, ‖E w - gradient (logPot P Z) w‖ ^ 2) / (4 * π) + (∑ p ∈ P, Ω.indicator a p) / 2 +
      alp / 2 * volume.real (Ω \ ⋃ p ∈ P, K p) ≤
        (1 + δ) * e.real Ω + s * (volume.real Ω + ∑ p ∈ P, Ω.indicator (fun _ => (1 : ℝ)) p)
  q_le : ∀ p ∈ P, q p ≤ 6
  /-- `deg ≤ #facets + lost ≤ C(1 + a)` -/
  deg_bound : ∀ p ∈ P, p ∈ inner A L → -q p ≤ C₀ * (1 + a p)

/-- The piece `D` is cut out of the configuration `X` in the frame `F`. -/
structure Fits (X : Configuration N) (F : Frame) {C₀ δ A L : ℝ} (D : Piece C₀ δ A L) : Prop where
  points : ∀ w ∈ recC (-A) A 0 L, w ∈ D.P ↔ ∃ i, sph F N w = X i
  cells : ∀ p ∈ D.P, D.K p = rawK X F p
  excess_eq : ∀ Ω ⊆ recC (-A) A 0 L, MeasurableSet Ω →
    D.e.real Ω = (Excess.excessMeasure X).real {y | ∃ w ∈ Ω, sph F N w = (y : Space)}
  field : ∫ w in inner A L \ ⋃ p ∈ D.P, ball p (1 / 10), ‖D.E w - rawE X F w‖ ^ 2 ≤ δ
  pot : ∀ w ∈ inner A L, (∀ p ∈ D.P, 1 / 10 ≤ ‖w - p‖) → |logPot D.P D.Z w - rawZ X F w| ≤ δ
  charge : ∀ p ∈ D.P, ∀ i, sph F N p = X i → D.q p = 6 - Strain.deg (fun k => (X k : Space)) i

/-- On `ball w₀ R` the piece is `η`-close to the lattice `(α, o)`: points, field, potential, cells. -/
structure Piece.Close {C₀ δ A L : ℝ} (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (η : ℝ) : Prop where
  near_lattice : ∀ p ∈ D.P, ‖p - w₀‖ < R → ∃ l ∈ Lat α o, ‖p - l‖ ≤ η
  near_point : ∀ l ∈ Lat α o, ‖l - w₀‖ < R → ∃ p ∈ D.P, ‖p - l‖ ≤ η
  field : ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), ‖D.E w - latE α o w‖ ^ 2 ≤ η
  pot : ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), (logPot D.P D.Z w - latZ α o w) ^ 2 ≤ η
  cells : ∀ p ∈ D.P, ‖p - w₀‖ < R → ∀ l ∈ Lat α o, ‖p - l‖ ≤ 1 / 10 →
    volume.real (symmDiff (D.K p) (hexCell α l)) ≤ η

/-! ## The sub-nodes on the sphere -/

/-- The size of the pieces: the box is flat, `(tN L)³ ≪ tN`. -/
def Admissible (N : ℕ) (A L : ℝ) : Prop := 0 < A ∧ A ≤ L ∧ 1 ≤ L ∧ tN N * L ≤ rhoN N ^ (2 / 5 : ℝ)

/-- **X1 (flattening and the localised energy identity).** -/
def PieceStatement : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X →
    ∀ (F : Frame) (A L : ℝ), Admissible N A L → ∃ D : Piece C₀ δ A L, Fits X F D

/-- **X2 (the charge).** The charge of the points in a rectangle whose vertical sides run through excellent columns is
at most a small multiple of the height plus the number of faces cut by the horizontal sides, `r y₀ + r y₁`; in the mean
over the height this number is of the order of the width. -/
def ChargeStatement : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ η : ℝ, 0 < η → ∃ (ε R₁ C : ℝ) (N₀ : ℕ), 0 < ε ∧ 1 ≤ R₁ ∧ 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (F : Frame) (δ A L : ℝ), Admissible N A L → δ ≤ 1 →
    ∀ D : Piece C₀ δ A L, Fits X F D → ∀ xl xr : ℝ, -A + R₁ ≤ xl → xl < xr → xr ≤ A - R₁ →
      (∀ y, R₁ ≤ y → y ≤ L - R₁ → D.e.real (ball ⟨xl, y⟩ R₁) ≤ ε ∧ D.e.real (ball ⟨xr, y⟩ R₁) ≤ ε) →
      ∃ r : ℝ → ℝ, (∀ y, 0 ≤ r y) ∧
        (∀ Y : Finset ℝ, (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 1 ≤ |y - y'|) →
          (∀ y ∈ Y, 4 * (xr - xl) + 2 * R₁ ≤ y ∧ y ≤ L - 4 * (xr - xl) - 2 * R₁) →
          ∑ y ∈ Y, r y ≤ C * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1)) ∧
        ∀ y₀ y₁ : ℝ, 4 * (xr - xl) + 2 * R₁ ≤ y₀ → y₀ < y₁ → y₁ ≤ L - 4 * (xr - xl) - 2 * R₁ →
          ∑ p ∈ D.P, (recC xl xr y₀ y₁).indicator D.q p ≤ r y₀ + r y₁ + η * L + C

/-- **X3 (excellent disks).** Little excess on a disk: the piece is close to an exact lattice on a smaller one, and
the lattice direction of `X` is that of this lattice. -/
def ExcellentStatement : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ R η : ℝ, 1 ≤ R → 0 < η → ∃ (ε δ₀ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < δ₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (F : Frame) (δ A L : ℝ), Admissible N A L → δ ≤ δ₀ →
    ∀ D : Piece C₀ δ A L, Fits X F D → ∀ w₀ : ℂ, ball w₀ (3 * R + 10) ⊆ inner A L →
      D.e.real (ball w₀ (3 * R + 10)) ≤ ε →
      ∃ (α : ℝ) (o : ℂ), D.Close w₀ R α o η ∧ ∀ w z : ℂ, ‖w - w₀‖ < R → gnomF F z = sph F N w →
        ‖dir6 X F (gnomF F z) - Complex.exp ((6 * α : ℝ) * Complex.I)‖ ≤ η

/-! ## The cuts -/

/-- A choice of the cuts of a piece: the points in `[xl,xr] × [y₀,y₁]`, `y₁ = y₀ + win R − 2Y`, are kept; at the two
vertical sides every window of length `R` is `η`-close to a lattice. -/
structure Cut {C₀ δ A L : ℝ} (D : Piece C₀ δ A L) (κ T m Y R η βl βr : ℝ) where
  win : ℕ
  xl : ℝ
  xr : ℝ
  y₀ : ℝ
  αl : Fin win → ℝ
  αr : Fin win → ℝ
  ol : Fin win → ℂ
  or : Fin win → ℂ
  bad : Finset (Fin win)
  win_pos : 0 < win
  long : (1 - κ) * L ≤ win * R
  left_room : -A + 2 * R ≤ xl
  right_room : xr ≤ A - 2 * R
  wide : xl + 2 * R ≤ xr
  low_room : 8 * R ≤ y₀
  high_room : y₀ + win * R ≤ L - 8 * R
  closeL : ∀ i : Fin win, D.Close ⟨xl, y₀ - Y + ((i : ℝ) + 1 / 2) * R⟩ (2 * R) (αl i) (ol i) η
  closeR : ∀ i : Fin win, D.Close ⟨xr, y₀ - Y + ((i : ℝ) + 1 / 2) * R⟩ (2 * R) (αr i) (or i) η
  aligned : ∀ i, i ∉ bad → |αl i - βl| ≤ m ∧ |αr i - βr| ≤ m
  bad_small : (bad.card + 2) * R ≤ κ * m * L
  /-- the two rows cross the wall where it costs no more than on average -/
  row : D.e.real (recC (-A) A (y₀ - 2 * Y) (y₀ + 2 * Y)) +
    D.e.real (recC (-A) A (y₀ + win * R - 4 * Y) (y₀ + win * R)) ≤ 1000 * T * Y / κ
  col : D.e.real (recC (xl - R) (xl + R) 0 L) + D.e.real (recC (xr - R) (xr + R) 0 L) ≤ η
  charge : ∑ p ∈ D.P, (recC xl xr y₀ (y₀ + win * R - 2 * Y)).indicator D.q p ≤ κ * L

/-- **X4 (choice of the cuts).** In terms of the hypotheses of `CutStatement`; the piece has `L = l/tN − 1`,
`A = (3/2) a L`. -/
def CutsStatement : Prop :=
  ∀ C₀ κ T m Y R η a₀ : ℝ, 1 ≤ C₀ → 0 < κ → κ < 1 → 1 ≤ T → 0 < m → m ≤ 1 → 1 ≤ Y → 4 * Y ≤ R → 16 ≤ R →
    0 < η → 0 < a₀ → ∃ (a ε₄ δ₁ L₀ : ℝ) (N₀ : ℕ), 0 < a ∧ a ≤ a₀ ∧ 0 < ε₄ ∧ 0 < δ₁ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (F : Frame) (l L δ βl βr : ℝ), L = l / tN N - 1 → L₀ ≤ L →
      l ≤ rhoN N ^ (2 / 5 : ℝ) →
      rhoN N * (Excess.excessMeasure X).real (boxS F 0 (2 * a * l) l) ≤ T * l →
      rhoN N * (Excess.excessMeasure X).real (boxS F (a * l / 4) (2 * a * l) l) ≤ ε₄ * l →
      ∫ z in rectC (a * l / 4) (2 * a * l) l, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * βr : ℝ) * Complex.I)‖
        ≤ ε₄ * l ^ 2 →
      ∫ z in rectC (-(2 * a * l)) (-(a * l / 4)) l, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * βl : ℝ) * Complex.I)‖
        ≤ ε₄ * l ^ 2 →
      δ ≤ δ₁ → ∀ D : Piece C₀ δ (3 / 2 * a * L) L, Fits X F D → Nonempty (Cut D κ T m Y R η βl βr)

/-- X4 uses X2 and X3 only through their statements. -/
def NodeCuts : Prop := ChargeStatement → ExcellentStatement → CutsStatement

/-! ## The planar tools -/

/-- **X5 (correction of the flux).** For a bounded `f` of mean `0` on a rectangle there is a bounded field `V` with
`div V = f`, no flux through the boundary, and `‖V‖₂ ≤ 2 diam ‖f‖₂` (explicit, no Neumann problem, no Riesz). -/
def CorrectionStatement : Prop :=
  ∀ (x₀ x₁ y₀ y₁ M : ℝ) (f : ℂ → ℝ), x₀ < x₁ → y₀ < y₁ → Measurable f → (∀ w, |f w| ≤ M) →
    (∀ w, w ∉ boxC x₀ x₁ y₀ y₁ → f w = 0) → ∫ w, f w = 0 →
    ∃ V : ℂ → ℂ, Measurable V ∧ (∃ M', ∀ w, ‖V w‖ ≤ M') ∧ (∀ w, w ∉ boxC x₀ x₁ y₀ y₁ → V w = 0) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → ∫ w, ⟪V w, gradient φ w⟫_ℝ = -∫ w, f w * φ w) ∧
      ∫ w, ‖V w‖ ^ 2 ≤ 4 * ((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) * ∫ w, f w ^ 2

/-- **X6 (energy identity).** For a field `E` without flux through `∂S` and any trial potential `z = logPot pts Z`:
`W(E; S) = τ(z) + (1/2π) ∫_S |E − ∇z|²`. No boundary term, because the flux is zero. -/
def IdentityStatement : Prop :=
  ∀ (S : Set ℂ) (pts : Finset ℂ) (E : ℂ → ℂ) (Z : ℂ → ℝ) (M : NNReal) (τ : ℝ), MeasurableSet S →
    Bornology.IsBounded S → (∀ p ∈ pts, ∃ r > 0, ball p r ⊆ S) → AEStronglyMeasurable E (volume.restrict S) →
    (∀ η > 0, IntegrableOn (fun z => ‖E z‖ ^ 2) (S \ ⋃ p ∈ pts, ball p η)) →
    (∃ r > 0, ∃ M : ℝ, ∀ p ∈ pts, ∀ z ∈ S, z ≠ p → ‖z - p‖ < r →
      ‖E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M) →
    (∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
      ∫ z in S, ⟪E z, gradient φ z⟫_ℝ = 2 * π * ∑ p ∈ pts, φ p - 2 * π * ∫ z in S, φ z) →
    LipschitzWith M Z → HasTrial S pts pts Z τ →
    Tendsto (fun η => (∫ z in S \ ⋃ p ∈ pts, ball p η, ‖E z‖ ^ 2) / (2 * π) + pts.card * log η) (𝓝[>] 0)
      (𝓝 (τ + (∫ z in S, ‖E z - gradient (logPot pts Z) z‖ ^ 2) / (2 * π)))

/-! ## The block before the correction -/

/-- The part of a `Block` that does not mention the field. -/
structure Shape where
  pts : Finset ℂ
  S : Set ℂ
  win : ℕ
  R : ℝ
  m : ℝ
  xl : ℝ
  xr : ℝ
  βl : ℝ
  βr : ℝ
  αl : Fin win → ℝ
  αr : Fin win → ℝ
  ol : Fin win → ℂ
  or : Fin win → ℂ
  bad : Finset (Fin win)
  win_pos : 0 < win
  R_ge : 16 ≤ R
  m_pos : 0 < m
  m_le : m ≤ 1
  xl_lt : xl + 4 ≤ xr
  measurableSet_S : MeasurableSet S
  S_subset : ∀ z ∈ S, xl - 2 ≤ z.re ∧ z.re ≤ xr + 2 ∧ 0 ≤ z.im ∧ z.im ≤ win * R
  S_core : ∀ z : ℂ, xl + 2 ≤ z.re → z.re ≤ xr - 2 → 4 ≤ z.im → z.im ≤ win * R - 4 → z ∈ S
  pts_interior : ∀ p ∈ pts, ∃ r > 0, ball p r ⊆ S
  right : ∀ i, i ∉ bad → |αr i - βr| ≤ m ∧ ∀ z : ℂ, xr - 2 ≤ z.re →
    (i : ℝ) * R + 4 ≤ z.im → z.im ≤ ((i : ℝ) + 1) * R - 4 → (z ∈ S ↔ z ∈ hexLeft (αr i) (or i) xr)
  left : ∀ i, i ∉ bad → |αl i - βl| ≤ m ∧ ∀ z : ℂ, z.re ≤ xl + 2 →
    (i : ℝ) * R + 4 ≤ z.im → z.im ≤ ((i : ℝ) + 1) * R - 4 → (z ∈ S ↔ z ∈ hexRight (αl i) (ol i) xl)

/-- A block whose field `E₁` still has the wrong divergence: the error `Σ f_j` lives on rectangles `B_j ⊆ S` and has
mean `0` on each of them. `Z` gives a trial potential. -/
structure Pre extends Shape where
  E₁ : ℂ → ℂ
  Z : ℂ → ℝ
  M : NNReal
  τ : ℝ
  k : ℕ
  x₀ : Fin k → ℝ
  x₁ : Fin k → ℝ
  y₀ : Fin k → ℝ
  y₁ : Fin k → ℝ
  f : Fin k → ℂ → ℝ
  lipschitz_Z : LipschitzWith M Z
  hasTrial : HasTrial S pts pts Z τ
  aesm : AEStronglyMeasurable E₁ (volume.restrict S)
  sq_integrable : ∀ η > 0, IntegrableOn (fun z => ‖E₁ z‖ ^ 2) (S \ ⋃ p ∈ pts, ball p η)
  sq_mismatch : IntegrableOn (fun z => ‖E₁ z - gradient (logPot pts Z) z‖ ^ 2) S
  aesm_mismatch : AEStronglyMeasurable (fun z => E₁ z - gradient (logPot pts Z) z) (volume.restrict S)
  pole_bound : ∃ r > 0, ∃ M : ℝ, ∀ p ∈ pts, ∀ z ∈ S, z ≠ p → ‖z - p‖ < r →
    ‖E₁ z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M
  integrable : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → IntegrableOn (fun z => ⟪E₁ z, gradient φ z⟫_ℝ) S
  hx : ∀ j, x₀ j < x₁ j
  hy : ∀ j, y₀ j < y₁ j
  box_sub : ∀ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j) ⊆ S
  /-- at most four rectangles overlap -/
  overlap : ∀ w, ∑ j, (boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j)).indicator (fun _ => (1 : ℝ)) w ≤ 4
  measurable_f : ∀ j, Measurable (f j)
  bounded_f : ∃ M : ℝ, ∀ j w, |f j w| ≤ M
  f_off : ∀ j w, w ∉ boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j) → f j w = 0
  neutral : ∀ j, ∫ w, f j w = 0
  weak : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → ∫ z in S, ⟪E₁ z, gradient φ z⟫_ℝ =
    2 * π * (∑ p ∈ pts, φ p) - 2 * π * (∫ z in S, φ z) + ∑ j, ∫ w, f j w * φ w

namespace Pre

variable (G : Pre)

/-- The union of the rectangles. -/
def boxes : Set ℂ := ⋃ j, boxC (G.x₀ j) (G.x₁ j) (G.y₀ j) (G.y₁ j)

/-- `|E₁ − ∇z|²`. -/
def mis (z : ℂ) : ℝ := ‖G.E₁ z - gradient (logPot G.pts G.Z) z‖ ^ 2

/-- An upper bound for the energy of the corrected block (X5 and X6; `E = E₁ + ΣV_j`). -/
def budget : ℝ :=
  G.τ + (∫ z in G.S \ G.boxes, G.mis z) / (2 * π) + (∫ z in G.boxes, G.mis z) / π +
    16 / π * ∑ j, ((G.x₁ j - G.x₀ j) ^ 2 + (G.y₁ j - G.y₀ j) ^ 2) * ∫ w, G.f j w ^ 2

end Pre

/-- **X7 (gluing).** From the cuts to a block before the correction: keep the points and the field of the piece between
the cuts, continue with the exact hexagons of the windows, fill the rest near the cuts with new points, and choose the
free sides of `S` so that every rectangle is neutral. -/
def GlueStatement : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ κ T : ℝ, 0 < κ → κ < 1 → 1 ≤ T → ∃ Y R₀ : ℝ, 1 ≤ Y ∧ 4 * Y ≤ R₀ ∧
    ∀ R m : ℝ, R₀ ≤ R → 16 ≤ R → 0 < m → m ≤ 1 → ∃ a₀ η L₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < η ∧ 0 < δ₀ ∧
    ∀ δ A L βl βr : ℝ, 0 < δ → δ ≤ δ₀ → 0 < A → A ≤ a₀ * L → L₀ ≤ L → ∀ D : Piece C₀ δ A L,
      D.e.real (recC (-A) A 0 L) ≤ T * L → ∀ c : Cut D κ T m Y R η βl βr,
      ∃ G : Pre, G.win = c.win ∧ G.R = R ∧ G.m = m ∧ G.βl = βl ∧ G.βr = βr ∧
        G.bad.card ≤ c.bad.card + 2 ∧ G.xr - G.xl ≤ 2 * A ∧
        G.budget ≤ G.pts.card * eHex + 2 * D.e.real (recC (-A) A 0 L) + C₁ * κ * L

end Paper3.SqrtLimit.X
