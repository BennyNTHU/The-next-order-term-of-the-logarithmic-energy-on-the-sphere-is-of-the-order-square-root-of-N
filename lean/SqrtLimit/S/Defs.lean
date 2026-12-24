import SqrtLimit.Statements

/-!
# Node S (lower side): definitions and the sub-nodes

`S/Assembly.lean` proves `NodeS` from the sub-nodes.

**Idea.** `X` is a minimiser, `R` a rotation (given by the frame `R` = image of the standard basis); everything is written in
the coordinates of the pattern, i.e. the point `x` of the pattern is the point `act R x` of the configuration. At a good
level `J` (`rho^(21/50) ≤ 2^{−J} ≤ rho^(2/5)`) every square carries a function with two values separated by a great circle
(`Bi`), close to the direction field `dir6` in `L¹`. The angles are rounded to multiples of `m = π/(3M)` with a random
offset `ω`. A square whose jump `G` is not comparable to `m` carries a *fan*: one chord if `G ≫ m`, and
`⌊m/G⌋` chords with probability `G/m` if `G ≪ m`, all with the same block of `CutStatement`. Everything else is crude.

| Sub-node | Content |
|---|---|
| `WindowStatement` | the scales `m_i`, with disjoint windows and `Σ 1/l_i` large |
| `RoundStatement` | expected crude cost after rounding |
| `RotStatement` | a rotation for which finitely many sums of ball masses are not much larger than their means |
| `GridStatement` | squares have boundedly many neighbours; sides counted from both sides; the open cells are disjoint |
| `FrameStatement` | the frames of neighbouring squares: total crude cost `≤ C √m log(1/m)` |
| `LightStatement` | little energy in a square: `dir6` is close to a constant, with gain |
| `BVStatement` | a `C¹` function close to `dir6` whose gradient is bounded in `L¹` by the energy |
| `AlignStatement` | at most levels of a long list almost all squares carry a `Bi` |
| `TraceStatement` | misorientation on the common side of two squares; bound of the jump by the energy |
| `BlockStatement` | the block of a square with a wall |
| `FanStatement` | geometry of a fan of great circles in a square |
| `WriteStatement` | fans on the squares of level `J` give a `Pattern` of a deeper level |

Nothing is assumed: the props are definitions.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame inner3)
open Paper3.SqrtUpper.A (Sq gnom gnomF centre sqBox transport)

/-! ## Rotations and energies -/

/-- The rotation that maps the standard basis to the frame `R`. -/
def act (R : Frame) (x : Space) : Space := x 0 • R.u + x 1 • R.v + x 2 • R.w

theorem inner_act (R : Frame) (x y : Space) : ⟪act R x, act R y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [act, act, Paper3.SqrtUpper.A.Frame.inner_comb2, inner3]

/-- The rotated frame. -/
def rot (R F : Frame) : Frame :=
  Paper3.SqrtUpper.P1.frameOf (act R F.u) (act R F.w) (by rw [inner_act, F.uu]) (by rw [inner_act, F.ww])
    (by rw [inner_act, F.uw])

variable {N : ℕ}

/-- `ρ_N ×` the excess in a chordal ball. -/
def enB (X : Configuration N) (y : Space) (r : ℝ) : ℝ := rhoN N * excessBall X y r

/-- The energy near the square `q` (ball of radius `100 · 2^{−J}`), seen in the rotated grid. -/
def enQ (X : Configuration N) (R : Frame) {J : ℕ} (q : Sq J) : ℝ :=
  enB X (act R (frameQ q).u) (100 * (1 / 2) ^ J)

/-- The energy in the open square `q`. -/
def enI (X : Configuration N) (R : Frame) {J : ℕ} (q : Sq J) : ℝ :=
  rhoN N * (Excess.excessMeasure X).real {p : Point | ∃ z : ℂ, |z.re - (centre q).re| < 1 / 2 ^ J ∧
    |z.im - (centre q).im| < 1 / 2 ^ J ∧ act R (gnom q.1 z) = (p : Space)}

/-- The points of a net in the collar of width `2/n` of `[−1,1]²`. -/
def netPt (n : ℕ) (a : Fin 4 × Fin 3 × Fin (2 * n + 1)) : ℂ :=
  let y : ℝ := ((a.2.2 : ℝ) - n) / n
  let d : ℝ := 1 - (a.2.1 : ℝ) / n
  (![⟨d, y⟩, ⟨-d, y⟩, ⟨y, d⟩, ⟨y, -d⟩] : Fin 4 → ℂ) a.1

/-- The energy in the collar of width `2 · 2^{−J}/n` of `q`, up to a constant factor. -/
def coll (X : Configuration N) (R : Frame) (n : ℕ) {J : ℕ} (q : Sq J) : ℝ :=
  ∑ a, enB X (act R (gnom q.1 (centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * netPt n a))) (10 * (1 / 2) ^ J / n)

/-- The levels that are used. -/
def InR (N J : ℕ) : Prop := rhoN N ^ (21 / 50 : ℝ) ≤ (1 / 2 : ℝ) ^ J ∧ (1 / 2 : ℝ) ^ J ≤ rhoN N ^ (2 / 5 : ℝ)

/-! ## Functions with two values -/

/-- Two lattice angles, separated by the great circle `(E.v)^⊥`: `αl` where `⟨x, E.v⟩ < 0`, `αr` elsewhere. The circle is
`φ ↦ cos φ · E.u + sin φ · E.w`. A constant is the case `αl = αr`. -/
structure Bi where
  E : Frame
  αl : ℝ
  αr : ℝ

/-- The angle at the point `x`. -/
def Bi.ang (b : Bi) (x : Space) : ℝ := if ⟪x, b.E.v⟫_ℝ < 0 then b.αl else b.αr

/-- `L¹` distance on `q` (in face coordinates) of the direction field to `b`; angles in the frame of `q`. -/
def dev (X : Configuration N) (R : Frame) {J : ℕ} (q : Sq J) (b : Bi) : ℝ :=
  ∫ z in sqBox q, ‖dir6 X (rot R (frameQ q)) (act R (gnom q.1 z)) -
    Complex.exp ((6 * b.ang (gnom q.1 z) : ℝ) * Complex.I)‖

/-- The square `(1 − 1/n) q`, in face coordinates. -/
def inner (n : ℕ) {J : ℕ} (q : Sq J) : Set ℂ :=
  {z | |z.re - (centre q).re| ≤ (1 - 1 / n) * (1 / 2) ^ J ∧ |z.im - (centre q).im| ≤ (1 - 1 / n) * (1 / 2) ^ J}

/-- The circle of `E` meets the square `(1 − 1/n) q`. -/
def Deep (n : ℕ) {J : ℕ} (q : Sq J) (E : Frame) : Prop := ∃ z ∈ inner n q, ⟪gnom q.1 z, E.v⟫_ℝ = 0

/-- The length of the part of the circle of `E` in `q`. -/
def arcLen (E : Frame) {J : ℕ} (q : Sq J) : ℝ :=
  volume.real {φ : ℝ | φ ∈ Ioc (-π) π ∧ cos φ • E.u + sin φ • E.w ∈ cellS q}

/-! ## Sides -/

/-- `Pattern.sidePt` without a pattern. -/
def sPt {J : ℕ} (q : Sq J) (k : Fin 4) (t : ℝ) : Space :=
  gnom q.1 (centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * (![⟨1, t⟩, ⟨-1, t⟩, ⟨t, 1⟩, ⟨t, -1⟩] : Fin 4 → ℂ) k)

open Classical in
/-- `∫ f` over the part of the sides of `q` that lies in `q'`. -/
def bdP {J : ℕ} (q q' : Sq J) (f : Space → ℝ) : ℝ :=
  ∑ k : Fin 4, (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, if sPt q k t ∈ cellS q' then f (sPt q k t) else 0

/-- `∫ f` over the sides of `q`. -/
def bdI {J : ℕ} (q : Sq J) (f : Space → ℝ) : ℝ := ∑ k : Fin 4, (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, f (sPt q k t)

/-- The length of the part of the sides of `q` in `A`. -/
def bdM {J : ℕ} (q : Sq J) (A : Set Space) : ℝ := bdI q (A.indicator 1)

/-- The shorter of the two parts of the boundary of `q` cut by the circle of `E`. -/
def small {J : ℕ} (q : Sq J) (E : Frame) : ℝ := min (bdM q {x | ⟪x, E.v⟫_ℝ < 0}) (bdM q {x | 0 ≤ ⟪x, E.v⟫_ℝ})

/-- The angle of the frame of `q`, transported to `q'`, in the frame of `q'`: `P.mis q q' x = misor (turn q q' + …)`. -/
def turn {J : ℕ} (q q' : Sq J) : ℝ := angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v

/-! ## Fans -/

/-- `k` great circles in `q` that do not meet in `q`, with blocks, and the `k + 1` angles between them. -/
structure Fan {J : ℕ} (q : Sq J) where
  k : ℕ
  E : ℕ → Frame
  b : Fin k → Block
  θ : ℕ → ℝ
  c : ℕ → ℝ
  gap : ℝ
  c_pos : ∀ i, 0 < c i
  gap_pos : 0 < gap
  order : ∀ i, i + 1 < k → ∀ x ∈ cellS q, c (i + 1) * ⟪x, (E (i + 1)).v⟫_ℝ + gap ≤ c i * ⟪x, (E i).v⟫_ℝ
  fit : ∀ i : Fin k,
    misor (θ (i + 1) - angleIn (frameQ q) (E i).v - (b i).βr - 3 * (b i).m) ≤ (b i).m / 2 ∧
    misor (θ i - angleIn (frameQ q) (E i).v - (b i).βl - 3 * (b i).m) ≤ (b i).m / 2

open Classical in
/-- The number of circles that `x` has passed. -/
def Fan.idx {J : ℕ} {q : Sq J} (Φ : Fan q) (x : Space) : ℕ :=
  ((Finset.range Φ.k).filter fun i => 0 ≤ ⟪x, (Φ.E i).v⟫_ℝ).card

/-- The lattice angle at `x`. -/
def Fan.ang {J : ℕ} {q : Sq J} (Φ : Fan q) (x : Space) : ℝ := Φ.θ (Φ.idx x)

/-- The cost of the chords of a fan. -/
def Fan.cost {J : ℕ} {q : Sq J} (Φ : Fan q) (K : ℝ) : ℝ :=
  ∑ i : Fin Φ.k, arcLen (Φ.E i) q * max 0 ((Φ.b i).eLen + K * (Φ.b i).tol)

/-! ## Rounding -/

/-- The largest element `≤ a` of `ω + mℤ`. -/
def rnd (m ω a : ℝ) : ℝ := ω + m * ⌊(a - ω) / m⌋

/-- `l(m) = 1 + log (1/m)`. -/
def lg (m : ℝ) : ℝ := 1 + log (1 / m)

/-- The expected cost per length on a side whose two frames differ by the angle `t`. -/
def PhiM (m t : ℝ) : ℝ := lg m * min t m + hRS (min t m)

/-- `π/(3M)`: rounding commutes with rotations by `π/3`. -/
def mOf (M : ℕ) : ℝ := π / (3 * M)

/-! ## The sub-nodes -/

/-- **(W) Scales.** -/
def WindowStatement : Prop :=
  ∀ ε₀ B : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ (I : ℕ) (M n : ℕ → ℕ),
    (∀ i < I, 0 < M i ∧ mOf (M i) ≤ 1 / 2 ∧ 8 ≤ n i ∧ lg (mOf (M i)) * 2 ^ i ≤ ε₀ * n i ∧
      (n i : ℝ) ^ 2 * (mOf (M i) * lg (mOf (M i))) ≤ ε₀ ∧ √(mOf (M i)) * lg (mOf (M i)) ≤ ε₀) ∧
    (∀ i j, i < j → j < I →
      mOf (M j) * lg (mOf (M j)) / ε₀ ≤ ε₀ ^ 2 * mOf (M i) / lg (mOf (M i))) ∧
    B ≤ ∑ i ∈ Finset.range I, 1 / lg (mOf (M i))

open Classical in
/-- **(Ro) Rounding.** -/
def RoundStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, 0 < M → mOf M ≤ 1 / 2 →
    (∀ a a' : ℝ, ∫ ω in (0 : ℝ)..mOf M, (if rnd (mOf M) ω a = rnd (mOf M) ω a' then (0 : ℝ) else 1) ≤ |a - a'|) ∧
    ∀ (a a' : ℝ → ℝ) (ψ : ℝ) (S : Set ℝ), Measurable a → Measurable a' → MeasurableSet S →
      IntervalIntegrable (fun ω => ∫ t in (-1 : ℝ)..1, if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) volume 0 (mOf M) ∧
      ∫ ω in (0 : ℝ)..mOf M, (∫ t in (-1 : ℝ)..1, if t ∈ S then
        hRS (misor (ψ + rnd (mOf M) ω (a t) - rnd (mOf M) ω (a' t))) else 0) ≤
      mOf M * (C * (lg (mOf M) * (∫ t in (-1 : ℝ)..1, if t ∈ S then misor (ψ + a t - a' t) else 0) +
        ∫ t in (-1 : ℝ)..1, if t ∈ S then PhiM (mOf M) (misor ψ) else 0))

open Classical in
/-- **(H) Choice of the rotation** (Haar measure on `SO(3)` and Markov's inequality). -/
def RotStatement : Prop :=
  ∀ (μ : Measure Point) [IsFiniteMeasure μ] (ι₀ : Type) [Fintype ι₀] (y₀ : ι₀ → Space) (a₀ : ℝ)
    (𝒥 : Finset ℕ) (n : ℕ) (ι : ℕ → ℕ → Type) [∀ J k, Fintype (ι J k)] (y : ∀ J k, ι J k → Space) (a : ℕ → ℕ → ℝ),
    (∀ i, ‖y₀ i‖ = 1) → (∀ J k i, ‖y J k i‖ = 1) → 0 ≤ a₀ → (∀ J k, 0 ≤ a J k) →
    ∃ R : Frame, ∑ i, μ.real {p : Point | ‖(p : Space) - act R (y₀ i)‖ ≤ a₀} ≤
        8 * (Fintype.card ι₀ * a₀ ^ 2 * μ.real univ) ∧
      2 * (𝒥.filter fun J => ∃ k < n, 2 ^ (k + 3) * (Fintype.card (ι J k) * a J k ^ 2 * μ.real univ) <
        ∑ i, μ.real {p : Point | ‖(p : Space) - act R (y J k i)‖ ≤ a J k}).card ≤ 𝒥.card

/-- **(Gr) The grid.** -/
def GridStatement : Prop :=
  (∃ C : ℕ, 1 ≤ C ∧ (∀ (J : ℕ) (q : Sq J), Nat.card {q' : Sq J // (cellS q ∩ cellS q').Nonempty} ≤ C) ∧
    ∀ (J : ℕ) (q q' : Sq J), q ≠ q' → ∀ f : Space → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      bdP q q' f ≤ C * bdI q' f) ∧
  ∀ (N : ℕ) (X : Configuration N), 3 ≤ N → IsMinimizer X → ∀ (R : Frame) (J : ℕ),
    ∑ q : Sq J, enI X R q ≤ rhoN N * (Excess.excessMeasure X).real univ

/-- **(Fr) The frames of the squares.** -/
def FrameStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : ℕ) (m : ℝ), 0 < m → m ≤ 1 / 2 →
    ∑ q : Sq J, ∑ q' ∈ Finset.univ.erase q, bdP q q' (fun _ => PhiM m (misor (turn q q'))) ≤ C * (√m * lg m)

/-- **(L) Squares with little energy.** From `FieldStatement` and `GainStatement`. -/
def LightStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J : ℕ), InR N J → ∀ q : Sq J,
      enQ X R q ≤ t * (1 / 2) ^ J → ∃ b : Bi, b.αl = b.αr ∧
        dev X R q b ≤ (1 / 2) ^ J * (η * enQ X R q + δ * ((1 / 2) ^ J) ^ 2)

/-- **(V) The mollified direction field** in the gnomonic chart of any frame: close to `dir6`, of modulus nearly `1`, with a
gradient bounded in `L¹` by the energy. From `FieldStatement`. -/
def BVStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X →
    ∀ F : Frame, ∃ U : ℂ → ℂ, ContDiff ℝ 1 U ∧ (∀ z, ‖U z‖ ≤ C) ∧
      ∀ (z : ℂ) (a : ℝ), rhoN N ^ (17 / 40 : ℝ) ≤ a → ‖z‖ + a ≤ 10 * rhoN N ^ (2 / 5 : ℝ) →
        ∫ w in ball z a, ‖U w - dir6 X F (gnomF F w)‖ ≤ δ * a * (enB X (gnomF F z) (20 * a) + a ^ 2) ∧
        ∫ w in ball z a, |‖U w‖ - 1| ≤ δ * a * (enB X (gnomF F z) (20 * a) + a ^ 2) ∧
        ∫ w in ball z a, ‖fderiv ℝ U w‖ ≤ C * (enB X (gnomF F z) (4 * a) + δ * a ^ 2)

/-- At level `J` all squares of energy `≤ T₀ 2^{−J}`, but `θ 2^J` of them, carry a `Bi`. -/
def GoodLevel (X : Configuration N) (R : Frame) (η₂ T₀ θ : ℝ) (J : ℕ) : Prop :=
  ∃ 𝒳 : Finset (Sq J), 𝒳.card * (1 / 2 : ℝ) ^ J ≤ θ ∧ ∀ q ∉ 𝒳, enQ X R q ≤ T₀ * (1 / 2) ^ J →
    ∃ b : Bi, |b.αr - b.αl| ≤ π / 6 ∧ dev X R q b ≤ η₂ * ((1 / 2) ^ J) ^ 2

open Classical in
/-- **(A) Alignment.** From `BVStatement` and `NodeB`. -/
def AlignStatement : Prop :=
  ∀ η₂ T₀ C₃ θ : ℝ, 0 < η₂ → 0 < T₀ → 0 < C₃ → 0 < θ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (J₀ : ℕ) (𝒥 : Finset ℕ), InR N J₀ ∧ 𝒥.Nonempty ∧ (∀ J ∈ 𝒥, InR N J) ∧
      ∀ X : Configuration N, IsMinimizer X → ∀ R : Frame, ∑ q : Sq J₀, enQ X R q ≤ C₃ →
        4 * (𝒥.filter fun J => ¬GoodLevel X R η₂ T₀ θ J).card ≤ 𝒥.card

/-- What `TraceStatement` needs to know about the function `b` of a square; `e` bounds the error on its sides.
Either nothing, or `b` is a constant and equal to some `b'` on `(1 − 1/n) q`, or the circle of `b` meets `(1 − 1/n) q`. -/
def TrB (X : Configuration N) (R : Frame) (n n' : ℕ) {J : ℕ} (q : Sq J) (b : Bi) (e : ℝ) : Prop :=
  (1 / 2) ^ J ≤ e ∨
  (b.αl = b.αr ∧ ∃ b' : Bi, (∀ z ∈ inner n q, b'.ang (gnom q.1 z) = b.αr) ∧
    coll X R n q + n / (1 / 2) ^ J * dev X R q b' ≤ e) ∨
  (Deep n q b.E ∧ coll X R n' q + n' / (1 / 2) ^ J * dev X R q b + n / n' * (1 / 2) ^ J ≤ e)

/-- **(T) Traces.** From `BVStatement`. -/
def TraceStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n n' : ℕ) (δ : ℝ), 8 ≤ n → 8 * n ≤ n' → 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J : ℕ), InR N J →
      (∀ (q q' : Sq J) (b b' : Bi) (e e' : ℝ), q ≠ q' → TrB X R n n' q b e → TrB X R n n' q' b' e' →
        bdP q q' (fun x => misor (turn q q' + b.ang x - b'.ang x)) ≤
          C * (e + e' + δ * (enQ X R q + enQ X R q' + ((1 / 2) ^ J) ^ 2))) ∧
      ∀ (q : Sq J) (b : Bi), Deep n q b.E → |b.αr - b.αl| ≤ π / 6 → |b.αr - b.αl| * small q b.E ≤
        C * (enQ X R q + n' / (1 / 2) ^ J * dev X R q b + n / n' * (1 / 2) ^ J + δ * ((1 / 2) ^ J) ^ 2)

/-- **(B) The block of a square with a wall.** From `CutStatement`. The lower bound of `𝔟.m` does not depend on `N`. -/
def BlockStatement : Prop :=
  ∀ (K κ T₀ : ℝ) (n : ℕ), 0 ≤ K → 0 < κ → κ < 1 → 0 < T₀ → 8 ≤ n → ∃ (m₁ η₂ : ℝ) (N₀ : ℕ), 0 < m₁ ∧ 0 < η₂ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J : ℕ), InR N J →
      ∀ (q : Sq J) (b : Bi), Deep n q b.E → enQ X R q ≤ T₀ * (1 / 2) ^ J →
        dev X R q b ≤ η₂ * ((1 / 2) ^ J) ^ 2 →
        ∃ 𝔟 : Block, 𝔟.βl = b.αl - angleIn (frameQ q) b.E.v ∧ 𝔟.βr = b.αr - angleIn (frameQ q) b.E.v ∧
          m₁ ≤ 𝔟.m ∧ 𝔟.m ≤ κ ∧
          arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol) ≤ (1 + κ) * enI X R q + κ * (1 / 2) ^ J

/-- **(Fa) Fans.** `k` great circles through a point outside `q`, turned by `τ + i g` against the circle of `E`. -/
def FanStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (m μ : ℝ) (J : ℕ) (q : Sq J) (E : Frame) (τ g : ℝ) (k : ℕ),
    8 ≤ n → 0 < m → C * (n * m) ≤ 1 → 0 < μ → μ ≤ m → C * (1 / 4) ^ J ≤ μ → Deep n q E → |τ| ≤ 4 * m → 1 ≤ k →
    ((k : ℝ) - 1) * |g| ≤ m → (2 ≤ k → g ≠ 0) →
    (1 / 2) ^ J ≤ C * n * small q E ∧ ∃ (E' : ℕ → Frame) (c : ℕ → ℝ) (gap : ℝ), 0 < gap ∧ (∀ i, 0 < c i) ∧
      (∀ i, i + 1 < k → ∀ x ∈ cellS q, c (i + 1) * ⟪x, (E' (i + 1)).v⟫_ℝ + gap ≤ c i * ⟪x, (E' i).v⟫_ℝ) ∧
      (∀ i < k, misor (angleIn (frameQ q) (E' i).v - (angleIn (frameQ q) E.v + τ + i * g)) ≤ μ / 4) ∧
      (∀ i < k, arcLen (E' i) q ≤ (1 + C * (n * m)) * arcLen E q) ∧
      bdM q {x | ¬((⟪x, E.v⟫_ℝ < 0 → ∀ i < k, ⟪x, (E' i).v⟫_ℝ < 0) ∧
        (0 ≤ ⟪x, E.v⟫_ℝ → ∀ i < k, 0 ≤ ⟪x, (E' i).v⟫_ℝ))} ≤ C * (n * m) * (1 / 2) ^ J

/-- **(Wr) Writing the pattern.** No configuration. -/
def WriteStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (K m₀ : ℝ) (J : ℕ) (Φ : (q : Sq J) → Fan q), 0 ≤ K → 0 < m₀ →
    (∀ q i, ((Φ q).b i).m ≤ m₀ ∧ C * (1 / 4) ^ J ≤ ((Φ q).b i).m) → ∀ ε : ℝ, 0 < ε →
    ∃ P : Pattern, P.Fine m₀ ∧ P.cost K ≤ ∑ q, (Φ q).cost K +
      K * ∑ q, ∑ q' ∈ Finset.univ.erase q, bdP q q' (fun x => hRS (misor (turn q q' + (Φ q).ang x - (Φ q').ang x))) +
      C * K * ((J + 1) / 2 ^ J) + ε

end Paper3.SqrtLimit.S
