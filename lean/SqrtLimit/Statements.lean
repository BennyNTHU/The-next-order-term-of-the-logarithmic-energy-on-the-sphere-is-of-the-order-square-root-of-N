import SqrtLimit.StatementsPlane
import SqrtLimit.Excess
import SqrtUpper.A.Grid
import SqrtUpper.W.Lattice

/-!
# Limit theorem: blocks, patterns, and the nodes on the sphere

A `Pattern` is a finite object that mentions neither `N` nor
`M`. `NodeU` (upper side): every pattern bounds `limsup ρ_M D_M` by its `cost`. `LowerPatterns` (lower side): every
minimiser with many points gives a pattern of cost `≤ ρ_N D_N + ε`. `SqrtLimit/Assembly.lean` proves `Theorem_1` from
the nodes.

| Node | Content |
|---|---|
| `NodeP`, `NodeI`, `NodeG`, `NodeB` | planar, in `StatementsPlane.lean` |
| `NodeO` | the lattice direction of a minimiser satisfies `OField` |
| `NodeX` | a flat box of a minimiser gives a block |
| `NodeS` | choice of the scale, labels, bookkeeping: patterns from minimisers |
| `NodeU` | realisation of a pattern with `M` points |

Units: a `Block` lives in the plane at unit density (cell area `1`, lattice spacing `rhoOf 1`); its wall runs along the
imaginary axis, the right side is `re > 0`, lattice angles are measured from the real axis (the normal of the wall).
Nothing is assumed: the props are definitions.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoN rhoOf eHex hexAt triLattice)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom gnomF centre sqBox transport)

/-! ## Read–Shockley weight and misorientation -/

/-- `h(t) = t (1 + log (1/t))`, `h(0) = 0`. -/
def hRS (t : ℝ) : ℝ := t * (1 + log (1 / t))

/-- Distance of an angle to `(π/3)ℤ`. -/
def misor (t : ℝ) : ℝ := |t - π / 3 * round (t / (π / 3))|

/-! ## Blocks -/

/-- Union of the closed hexagons with centre in `re < x` of the unit-density lattice rotated by `α`, offset `o`. -/
def hexLeft (α : ℝ) (o : ℂ) (x : ℝ) : Set ℂ :=
  {z | ∃ p ∈ triLattice (rhoOf 1) 0, (o + Complex.exp (α * Complex.I) * p).re < x ∧
    Complex.exp (-(α * Complex.I)) * (z - o) ∈ hexAt 1 p}

/-- The same with `re > x`. -/
def hexRight (α : ℝ) (o : ℂ) (x : ℝ) : Set ℂ :=
  {z | ∃ p ∈ triLattice (rhoOf 1) 0, x < (o + Complex.exp (α * Complex.I) * p).re ∧
    Complex.exp (-(α * Complex.I)) * (z - o) ∈ hexAt 1 p}

/-- A block: a finite point set in a planar set `S ⊆ [xl−2,xr+2] × [0,ℓ]` with a field without flux through `∂S`, whose
two long sides are, window by window (length `R`), sides of exact lattices with angles within `m` of `βl`, `βr`,
except in the windows of `bad`. -/
structure Block where
  pts : Finset ℂ
  S : Set ℂ
  E : ℂ → ℂ
  /-- the renormalised energy -/
  W : ℝ
  /-- length `ℓ = win · R` -/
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
  /-- the middle of the block is filled -/
  S_core : ∀ z : ℂ, xl + 2 ≤ z.re → z.re ≤ xr - 2 → 4 ≤ z.im → z.im ≤ win * R - 4 → z ∈ S
  /-- every point is an interior point of `S` -/
  pts_interior : ∀ p ∈ pts, ∃ r > 0, ball p r ⊆ S
  aestronglyMeasurable_E : AEStronglyMeasurable E (volume.restrict S)
  sq_integrable : ∀ η > 0, IntegrableOn (fun z => ‖E z‖ ^ 2) (S \ ⋃ p ∈ pts, ball p η)
  /-- `E = ∇H`, `H ≈ −log |z − p|` near `p` -/
  pole_bound : ∃ r > 0, ∃ M : ℝ, ∀ p ∈ pts, ∀ z ∈ S, z ≠ p → ‖z - p‖ < r →
    ‖E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M
  /-- the weak Neumann identity; with `φ = 1`: `|S| = #pts` -/
  weak_div : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
    ∫ z in S, ⟪E z, gradient φ z⟫_ℝ = 2 * π * ∑ p ∈ pts, φ p - 2 * π * ∫ z in S, φ z
  energy : Tendsto (fun η => (∫ z in S \ ⋃ p ∈ pts, ball p η, ‖E z‖ ^ 2) / (2 * π) + pts.card * log η)
    (𝓝[>] 0) (𝓝 W)
  /-- the right side -/
  right : ∀ i, i ∉ bad → |αr i - βr| ≤ m ∧ ∀ z : ℂ, xr - 2 ≤ z.re →
    (i : ℝ) * R + 4 ≤ z.im → z.im ≤ ((i : ℝ) + 1) * R - 4 → (z ∈ S ↔ z ∈ hexLeft (αr i) (or i) xr)
  /-- the left side -/
  left : ∀ i, i ∉ bad → |αl i - βl| ≤ m ∧ ∀ z : ℂ, z.re ≤ xl + 2 →
    (i : ℝ) * R + 4 ≤ z.im → z.im ≤ ((i : ℝ) + 1) * R - 4 → (z ∈ S ↔ z ∈ hexRight (αl i) (ol i) xl)

/-- The length `ℓ`. -/
def Block.len (b : Block) : ℝ := b.win * b.R

/-- `e(𝔟) = (a₁/2) δ(𝔟)/ℓ`, `δ = W − #P · e_hex` the excess: `ρ_M ×` the contribution to `D_M` per unit length of
the wall on `S²`. -/
def Block.eLen (b : Block) : ℝ := rhoOf 1 * (b.W - b.pts.card * eHex) / (2 * b.len)

/-- The price per unit length for gluing the block to its surroundings, up to a constant. -/
def Block.tol (b : Block) : ℝ :=
  hRS b.m + 1 / (b.m ^ 4 * √b.R) + (b.bad.card * b.R + (b.xr - b.xl)) / (b.m * b.len)

/-! ## Patterns -/

/-- The frame of the square `q` (its `u` is the centre of `q`): the hierarchical frame with twist constant `1`. -/
def frameQ {J : ℕ} (q : Sq J) : Frame := Paper3.SqrtUpper.A.frameOf 1 J q

/-- The closed square on the sphere. -/
def cellS {J : ℕ} (q : Sq J) : Set Space := {x | ∃ z ∈ sqBox q, gnom q.1 z = x}

/-- The angle of a vector in a frame, seen from the point `F.u`. -/
def angleIn (F : Frame) (n : Space) : ℝ := Complex.arg ((⟪n, F.v⟫_ℝ : ℂ) + (⟪n, F.w⟫_ℝ : ℂ) * Complex.I)

/-- A chord of the square `q`: an arc of the great circle `n^⊥` of length `≤ len` that contains `q ∩ n^⊥`, and the
block that is laid along it. -/
structure Chord {J : ℕ} (q : Sq J) where
  n : Space
  len : ℝ
  block : Block
  norm_n : ‖n‖ = 1
  len_nonneg : 0 ≤ len
  arc : ∃ x₀ x₁ : Space, ‖x₀‖ = 1 ∧ ‖x₁‖ = 1 ∧ ∀ x ∈ cellS q, ⟪x, n⟫_ℝ = 0 →
    InnerProductGeometry.angle x₀ x + InnerProductGeometry.angle x x₁ ≤ len

/-- A pattern: a level `J`, on every square two angles (left and right of its chord; equal if there
is no chord), measured in the frame of the square. -/
structure Pattern where
  J : ℕ
  chord : (q : Sq J) → Option (Chord q)
  θl : Sq J → ℝ
  θr : Sq J → ℝ
  same : ∀ q, chord q = none → θl q = θr q
  /-- the grains beside a chord are turned by `3m ± m` against the sides `βl, βr` of the block, hence by an angle in
  `[m, 5m]` against its windows: one low-angle wall (`NodeW`) glues them -/
  fit : ∀ q, ∀ c ∈ chord q,
    misor (θr q - angleIn (frameQ q) c.n - c.block.βr - 3 * c.block.m) ≤ c.block.m ∧
    misor (θl q - angleIn (frameQ q) c.n - c.block.βl - 3 * c.block.m) ≤ c.block.m

namespace Pattern

variable (P : Pattern)

open Classical in
/-- The angle of the lattice at the point `x` of the square `q`, in the frame of `q`. -/
def angleAt (q : Sq P.J) (x : Space) : ℝ :=
  match P.chord q with
  | none => P.θr q
  | some c => if ⟪x, c.n⟫_ℝ < 0 then P.θl q else P.θr q

/-- Misorientation at `x` of the lattices of `q` and `q'` (the frame of `q` is transported to the centre of `q'`). -/
def mis (q q' : Sq P.J) (x : Space) : ℝ :=
  misor (angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v + P.angleAt q x - P.angleAt q' x)

/-- The point with parameter `t ∈ [−1,1]` on the side `k` of `q`. -/
def sidePt (q : Sq P.J) (k : Fin 4) (t : ℝ) : Space :=
  gnom q.1 (centre q + (((1 / 2 : ℝ) ^ P.J : ℝ) : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k)

open Classical in
/-- The crude cost: `h(misorientation)` integrated over all sides (the faces have coordinates in `[−1,1]²`). -/
def crude : ℝ :=
  ∑ q : Sq P.J, ∑ k : Fin 4, ∑ q' ∈ Finset.univ.erase q,
    (1 / 2) ^ P.J * ∫ t in (-1 : ℝ)..1, if P.sidePt q k t ∈ cellS q' then hRS (P.mis q q' (P.sidePt q k t)) else 0

/-- The cost of the chord of `q` (`max 0`: `len` is only an upper bound for the length of the arc). -/
def chordCost (K : ℝ) (q : Sq P.J) : ℝ :=
  match P.chord q with
  | none => 0
  | some c => c.len * max 0 (c.block.eLen + K * c.block.tol)

/-- The cost of a pattern. -/
def cost (K : ℝ) : ℝ := ∑ q, P.chordCost K q + K * P.crude + K * ((P.J + 1) / 2 ^ P.J)

/-- All blocks have small tolerance `m ≤ m₀`, and the squares are small compared with it. -/
def Fine (m₀ : ℝ) : Prop := ∀ q, ∀ c ∈ P.chord q, c.block.m ≤ m₀ ∧ (1 / 4 : ℝ) ^ P.J ≤ c.block.m ^ 2

end Pattern

/-! ## The two sides -/

/-- The body of Node U with its constants. -/
def UpperPatterns (K m₀ : ℝ) : Prop :=
  ∀ P : Pattern, P.Fine m₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, rhoN M * (Vstar M - AN M) ≤ P.cost K + ε

/-- **Node U (realisation).** -/
def NodeU : Prop := ∃ K m₀ : ℝ, 0 ≤ K ∧ 0 < m₀ ∧ UpperPatterns K m₀

/-- The lower side: patterns from minimisers. -/
def LowerPatterns (K m₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ P : Pattern, P.Fine m₀ ∧ P.cost K ≤ rhoN N * (Vstar N - AN N) + ε

/-! ## The lattice direction of a configuration -/

variable {N : ℕ}

open Classical in
/-- The direction of the lattice of `X` at `x`: a scaled edge of the good face of paper 2's triangulation that
contains `x`; `0` on the bad faces. Only its sixth power (`dir6`) is independent of the choice of the edge, up to the strain. -/
def latDir (X : Configuration N) (x : Space) : Space :=
  if h : ∃ t ∈ Strain.T (fun i => (X i : Space)), Strain.triSq (fun i => (X i : Space)) t ≤ Strain.etaS ^ 2 ∧
      x ∈ Smale7.ErrorControl.RouteAGL.region (fun i => (X i : Space)) t
  then (rhoN N)⁻¹ • ((X h.choose.2.1 : Space) - X h.choose.1) else 0

/-- `(⟨g,v⟩ + i⟨g,w⟩)⁶` for the lattice direction `g` at `x`, in the frame `F`. -/
def dir6 (X : Configuration N) (F : Frame) (x : Space) : ℂ :=
  ((⟪latDir X x, F.v⟫_ℝ : ℂ) + (⟪latDir X x, F.w⟫_ℝ : ℂ) * Complex.I) ^ 6

/-- The point of `S²` with lattice coordinate `z` in the gnomonic chart of `F`. -/
def chartPt (N : ℕ) (F : Frame) (z : ℂ) : Space := gnomF F ((rhoN N : ℂ) * z)

/-- The excess of `X` in a chordal ball. -/
def excessBall (X : Configuration N) (y : Space) (r : ℝ) : ℝ :=
  (Excess.excessMeasure X).real {x : Point | ‖(x : Space) - y‖ ≤ r}

/-- **Node O (the field of a minimiser).** -/
def FieldStatement : Prop :=
  ∃ (Λ : ℝ) (κ₀ : ℝ → ℝ) (N₀ : ℕ), 1 ≤ Λ ∧ (∀ τ, 0 < κ₀ τ) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X →
    ∀ (F : Frame) (R : ℝ), 1 ≤ R → rhoN N * R ≤ 1 / Λ → ∃ O : OField Λ κ₀ R,
      (∀ S ⊆ ball (0 : ℂ) R, MeasurableSet S →
        ∫ z in S, ‖O.W z - dir6 X F (chartPt N F z)‖ ^ 2 ≤ Λ * O.e.real S) ∧
      ∀ (z : ℂ) (s : ℝ), 1 ≤ s → ball z s ⊆ ball (0 : ℂ) R →
        O.e.real (ball z s) ≤ Λ * (excessBall X (chartPt N F z) (rhoN N * (2 * s + Λ)) + (rhoN N * R) ^ 4 * s ^ 2)

/-- Node O uses Node P for `weakτ`. -/
def NodeO : Prop := NodeP → FieldStatement

/-! ## Cutting out a block -/

/-- The part `x₀ ≤ |re z| ≤ x₁`, `0 ≤ im z ≤ λ` of a box, on the sphere (gnomonic chart of `F`). -/
def boxS (F : Frame) (x₀ x₁ l : ℝ) : Set Point :=
  {y | ∃ z : ℂ, x₀ ≤ |z.re| ∧ |z.re| ≤ x₁ ∧ 0 ≤ z.im ∧ z.im ≤ l ∧ gnomF F z = (y : Space)}

/-- The planar rectangle `x₀ ≤ re z ≤ x₁`, `0 ≤ im z ≤ λ`. -/
def rectC (x₀ x₁ l : ℝ) : Set ℂ := {z | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ 0 ≤ z.im ∧ z.im ≤ l}

/-- **Node X (cutting out a block).** A box of a minimiser with bounded excess per length, little
excess off its middle strip and nearly constant lattice direction on the two sides gives a block with the same
excess per length, up to `κ`. -/
def CutStatement : Prop :=
  ∀ κ T : ℝ, 0 < κ → κ < 1 → 1 ≤ T → ∃ (a ε₄ Λ₀ : ℝ) (N₀ : ℕ), 0 < a ∧ a < κ ∧ 0 < ε₄ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (F : Frame) (l βl βr : ℝ),
      Λ₀ * rhoN N ≤ l → l ≤ rhoN N ^ (2 / 5 : ℝ) →
      rhoN N * (Excess.excessMeasure X).real (boxS F 0 (2 * a * l) l) ≤ T * l →
      rhoN N * (Excess.excessMeasure X).real (boxS F (a * l / 4) (2 * a * l) l) ≤ ε₄ * l →
      ∫ z in rectC (a * l / 4) (2 * a * l) l, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * βr : ℝ) * Complex.I)‖
        ≤ ε₄ * l ^ 2 →
      ∫ z in rectC (-(2 * a * l)) (-(a * l / 4)) l, ‖dir6 X F (gnomF F z) - Complex.exp ((6 * βl : ℝ) * Complex.I)‖
        ≤ ε₄ * l ^ 2 →
      ∃ b : Block, b.βl = βl ∧ b.βr = βr ∧ b.m ≤ κ ∧ b.tol ≤ κ ∧
        l * b.eLen ≤ rhoN N * (Excess.excessMeasure X).real (boxS F 0 (2 * a * l) l) + κ * l

/-- Node X uses the field equation of Node O only through its statement. -/
def NodeX : Prop := FieldStatement → CutStatement

/-- **Node S (selection).** The lower side from the statements of the other nodes. -/
def NodeS : Prop :=
  NodeP → GainStatement → NodeB → FieldStatement → CutStatement → ∀ K m₀ : ℝ, 0 ≤ K → 0 < m₀ → LowerPatterns K m₀

end Paper3.SqrtLimit
