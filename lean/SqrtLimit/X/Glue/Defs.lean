import SqrtLimit.X.Glue.Lat

/-!
# Node X7, part 5: the construction

Definitions for a cut `c` of a piece `D`: outward coordinates `uu`, heights
`vv`, kept points `P1`, dropped points `P0`, the zone `ZZ` of the window lattices with hexagons `hx`, the used hexagons
`US`, the cut-offs `chi`, `th`, the field `E1`, the trial function `AA`. The new points `Q` are a parameter.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

variable {C₀ δ A L κ T m Y R η βl βr : ℝ} {D : Piece C₀ δ A L}

/-- The size conditions used by the geometry. -/
structure Fine (c : Cut D κ T m Y R η βl βr) : Prop where
  hY : 20 ≤ Y
  hR : 4 * Y + 40 ≤ R
  hη0 : 0 < η
  hη : η ≤ 1 / 1000
  hwin : 4 ≤ c.win

variable (c : Cut D κ T m Y R η βl βr)

/-! ## Coordinates -/

def sg (s : Bool) : ℝ := cond s 1 (-1)

def xs (s : Bool) : ℝ := cond s c.xr c.xl

/-- The coordinate of side `s` (`true` = right), positive outside. -/
def uu (s : Bool) (w : ℂ) : ℝ := sg s * (w.re - xs c s)

/-- The bottom and the height of the block. -/
def bb : ℝ := c.y₀ - Y
def hh : ℝ := c.win * R

/-- The distance to end `e` (`false` = bottom). -/
def vv (e : Bool) (w : ℂ) : ℝ := cond e (bb c + hh c - w.im) (w.im - bb c)

/-- Depth in the rectangle of the kept points. -/
def dep (w : ℂ) : ℝ := min (min (-uu c true w) (-uu c false w)) (min (vv c false w - Y) (vv c true w - Y))

def al (s : Bool) (i : Fin c.win) : ℝ := cond s (c.αr i) (c.αl i)
def oo (s : Bool) (i : Fin c.win) : ℂ := cond s (c.or i) (c.ol i)

/-- The window of a point. -/
def iw (w : ℂ) : Fin c.win := ⟨min ⌊vv c false w / R⌋₊ (c.win - 1), by have := c.win_pos; omega⟩

open Classical in
/-- The lattice point of window `i` on side `s` next to `p`. -/
def lamW (s : Bool) (i : Fin c.win) (p : ℂ) : ℂ :=
  if h : ∃ l ∈ Lat (al c s i) (oo c s i), ‖p - l‖ ≤ η then h.choose else p

/-- Centre, angle, offset and hexagon of `t = (s, p)`. -/
def ct (t : Bool × ℂ) : ℂ := lamW c t.1 (iw c t.2) t.2
def an (t : Bool × ℂ) : ℝ := al c t.1 (iw c t.2)
def ot (t : Bool × ℂ) : ℂ := oo c t.1 (iw c t.2)
def hx (t : Bool × ℂ) : Set ℂ := hexCell (an c t) (ct c t)

/-! ## Points -/

open Classical in
def P1 : Finset ℂ := D.P.filter fun p => 0 ≤ dep c p

open Classical in
def P0 : Finset ℂ := D.P.filter fun p => ¬ 0 ≤ dep c p

open Classical in
/-- The zone of the window lattices. -/
def ZZ : Finset (Bool × ℂ) := (Finset.univ ×ˢ D.P).filter fun t =>
  (∀ e, Y ≤ vv c e t.2) ∧ -3 ≤ uu c t.1 t.2 ∧ uu c t.1 (ct c t) < 5

open Classical in
/-- The used hexagons. -/
def US : Finset (Bool × ℂ) := (ZZ c).filter fun t => 0 < uu c t.1 t.2

/-! ## Cut-offs -/

/-- `1` at distance `≤ 0.15`, `0` at distance `≥ 0.25`. -/
def tent (p w : ℂ) : ℝ := max 0 (min 1 (10 * (1 / 4 - ‖w - p‖)))

/-- The largest tent over a finite set. -/
def tents (P : Finset ℂ) (w : ℂ) : ℝ := P.fold max 0 fun p => tent p w

/-- **The cut-off of the field.** -/
def chi (w : ℂ) : ℝ := min (max (max 0 (min 1 (2 * dep c w))) (tents (P1 c) w)) (1 - tents (P0 c) w)

/-- **The cut-off of the trial function.** -/
def th (w : ℂ) : ℝ := max 0 (min 1 (1 + min (min (2 - uu c true w) (2 - uu c false w))
  (min (vv c false w - Y + 1) (vv c true w - Y + 1))))

/-- `1` at distance `≤ 0.12`, `0` at distance `≥ 0.18`. -/
def psi (p w : ℂ) : ℝ := max 0 (min 1 (3 - ‖w - p‖ / 0.06))

/-! ## Fields -/

/-- The lattice field of `t` on the whole plane, and its potential. -/
def Et (t : Bool × ℂ) (w : ℂ) : ℂ := latE (an c t) (ot c t) w
def Zt (t : Bool × ℂ) (w : ℂ) : ℝ := latZ (an c t) (ot c t) w

/-- The field of the hexagon of `t`. -/
def Fx (t : Bool × ℂ) (w : ℂ) : ℂ := hexE (an c t) (ct c t) w

def FF (w : ℂ) : ℂ := ∑ t ∈ ZZ c, Fx c t w

/-- The number of hexagons over `w`. -/
def NN (w : ℂ) : ℝ := ∑ t ∈ ZZ c, (hx c t).indicator (fun _ => (1 : ℝ)) w

/-- **The field before the correction.** -/
def E1 (Q : Finset ℂ) (w : ℂ) : ℂ :=
  chi c w • D.E w + (1 - chi c w) • FF c w + ∑ q ∈ Q, epol (1 / 20) q w

/-- The density of `−div E1 + 2πΣδ`. -/
def rho (Q : Finset ℂ) (w : ℂ) : ℝ :=
  2 * π * (chi c w + (1 - chi c w) * NN c w) + ⟪D.E w - FF c w, gradient (chi c) w⟫_ℝ +
    ∑ q ∈ Q, (ball q (1 / 20)).indicator (fun _ => 2 / (1 / 20 : ℝ) ^ 2) w

open Classical in
/-- All points of the block. -/
def pt (Q : Finset ℂ) : Finset ℂ := P1 c ∪ (US c).image (ct c) ∪ Q

open Classical in
/-- Radii of the pole bumps. -/
def rr (Q : Finset ℂ) (p : ℂ) : ℝ := if p ∈ Q then 1 / 20 else 1 / 10

/-! ## The trial function -/

variable (D) in
/-- The regular part of the trial potential of the piece. -/
def Zh (w : ℂ) : ℝ := D.Z w - ∑ p ∈ D.P, ell (1 / 10) (w - p)

/-- The Lipschitz constant and bound of `exists_local`. -/
def CL : ℝ≥0 := exists_local.choose

open Classical in
/-- The local form of the potential at the centre of `t`. -/
def Bt (t : Bool × ℂ) : ℂ → ℝ :=
  if h : ct c t ∈ Lat (an c t) (ot c t) then (exists_local.choose_spec (an c t) (ot c t) (ct c t) h).choose else fun _ => 0

/-- The inner part of the trial function. -/
def AI (w : ℂ) : ℝ := Zh D w * (1 - ∑ p ∈ P0 c, psi p w) + ∑ t ∈ US c, psi t.2 w * Bt c t w

/-- **The trial function without its poles.** -/
def AA (w : ℂ) : ℝ := th c w * AI c w

/-! ## Rectangles -/

/-- `x`-interval of `uu ∈ (a, b)` on side `s`. -/
def xlo (s : Bool) (a b : ℝ) : ℝ := cond s (c.xr + a) (c.xl - b)
def xhi (s : Bool) (a b : ℝ) : ℝ := cond s (c.xr + b) (c.xl - a)

/-- The box `uu s ∈ (a, b)`, `vv false ∈ (h₀, h₁)`. -/
def sbox (s : Bool) (a b h₀ h₁ : ℝ) : Set ℂ := {w | a < uu c s w ∧ uu c s w < b ∧ h₀ < vv c false w ∧ vv c false w < h₁}

/-- Heights of the main rectangle `j` (`j = 0, …, win − 2`, at the gap `(j+1) R`). -/
def mlo (j : ℕ) : ℝ := if j = 0 then Y + 3 else ((j : ℝ) + 1) * R
def mhi (j : ℕ) : ℝ := if j + 2 = c.win then hh c - Y - 3 else ((j : ℝ) + 2) * R

/-- The main rectangles, the gap rectangles with free side `6 + t`, and the part they share. -/
def Mb (s : Bool) (j : ℕ) : Set ℂ := sbox c s (-2) 2 (mlo (Y := Y) (R := R) j) (mhi c j)
def Tb (s : Bool) (j : ℕ) (t : ℝ) : Set ℂ := sbox c s 1 (6 + t) (((j : ℝ) + 1) * R - 3.9) (((j : ℝ) + 1) * R + 3.9)
def Db (s : Bool) (j : ℕ) : Set ℂ := sbox c s 1 2 (((j : ℝ) + 1) * R) (((j : ℝ) + 1) * R + 3.9)

/-- Number and width of the columns of the end zones. -/
def nc : ℕ := ⌊(c.xr - c.xl + 12) / R⌋₊
def wc : ℝ := (c.xr - c.xl + 12) / nc c

/-- The end rectangle `k` at end `e` with free side at height `4 − t`. -/
def Bb (e : Bool) (k : ℕ) (t : ℝ) : Set ℂ := {w | c.xl - 6 + k * wc c < w.re ∧ w.re < c.xl - 6 + (k + 1) * wc c ∧
  4 - t < vv c e w ∧ vv c e w < Y + 3}

/-- The part of the block that is always filled. -/
def core : Set ℂ := {w | (∀ s, uu c s w ≤ 3) ∧ ∀ e, 4 ≤ vv c e w}

/-- **The set of the block.** -/
def SS (tT : Bool → ℕ → ℝ) (tB : Bool → ℕ → ℝ) : Set ℂ :=
  core c ∪ (⋃ t ∈ US c, hx c t) ∪ (⋃ s, ⋃ j ∈ Finset.range (c.win - 1), Tb c s j (tT s j)) ∪
    ⋃ e, ⋃ k ∈ Finset.range (nc c), Bb c e k (tB e k)

/-! ## The choice of the new points -/

/-- Where new points may lie: off the hexagons, the cells and the cut-offs. -/
def Free (w : ℂ) : Prop := (∃ s, 5.86 < uu c s w) ∨ ∃ e, vv c e w < Y - 2

/-- New points and free sides. -/
structure Choice where
  Q : Finset ℂ
  tT : Bool → ℕ → ℝ
  tB : Bool → ℕ → ℝ
  tT_mem : ∀ s j, 0 ≤ tT s j ∧ tT s j < 1
  tB_mem : ∀ e k, 0 ≤ tB e k ∧ tB e k < 1
  free : ∀ q ∈ Q, ∀ w ∈ closedBall q (1 / 20), Free c w
  sep : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 1 / 10 ≤ ‖q - q'‖
  place : ∀ q ∈ Q, (∃ s, ∃ j < c.win - 1, ball q (1 / 20) ⊆ Tb c s j 0) ∨
    ∃ e, ∃ k < nc c, ball q (1 / 20) ⊆ Bb c e k 0

end Paper3.SqrtLimit.X.GlueAux
