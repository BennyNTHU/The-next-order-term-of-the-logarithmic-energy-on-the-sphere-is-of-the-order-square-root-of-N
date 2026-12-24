import Mathlib

/-!
# Limit theorem, lower side: the planar nodes (Mathlib only)

These nodes know nothing of the sphere, of points or of
lattices. The interface to the lattice is `OField`: a bounded function `W : ℂ → ℂ` (the sixth power of the conjugate
lattice map, so its argument is six times the lattice direction), bounded functions `H i j` (linear in the strain) and
an excess measure `e` with `∇W = div H + defect`, the defect being bounded by `e` (`weak1`), and by `e/τ` when it is
tested at scale `τ` in a region of small excess (`weakτ`). Lengths are in lattice units.

* `NodeP` (telescoping): `∫_{B_L} ‖W − c‖ ≤ C L (e + (1 + log L)²)`; this replaces the rigidity theorems.
* `NodeI` (interpolation by overwriting): a test function that is constant near given points.
* `GainStatement`, `NodeG : NodeP → NodeI → GainStatement` (logarithmic gain, qualitative): if `e ≤ t₁ L`, then
  `∫_{B_L} ‖W − c‖ ≤ L (η e + C (1 + log L)²)`; this replaces the ball construction.
* `NodeB` (alignment): a `C¹` function on the unit square with `|u| ≈ 1` whose gradient does not cancel between two
  scales is close to a function with two values separated by a line.

Nothing is assumed: the props are definitions.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped ComplexConjugate

namespace Paper3.SqrtLimit

/-- Directions: `dirV 0 = 1`, `dirV 1 = i`. -/
def dirV (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

/-- `∂_i f` at `z`, for `f : ℂ → E`. -/
def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 2) (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z (dirV i)

/-- The defect of the equation `∂_i W = Σ_j ∂_j H_ij`, tested with `φ` (up to the sign). -/
def defect (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (i : Fin 2) (φ : ℂ → ℝ) : ℂ :=
  ∫ z, (((pd i φ z : ℝ) : ℂ) * W z - ∑ j, ((pd j φ z : ℝ) : ℂ) * H i j z)

/-- The axioms of the orientation field on the disk `ball 0 R`. -/
structure OField (Λ : ℝ) (κ₀ : ℝ → ℝ) (R : ℝ) where
  W : ℂ → ℂ
  H : Fin 2 → Fin 2 → ℂ → ℂ
  /-- the excess measure -/
  e : Measure ℂ
  finite_e : IsFiniteMeasure e
  measurable_W : Measurable W
  measurable_H : ∀ i j, Measurable (H i j)
  norm_W : ∀ z, ‖W z‖ ≤ Λ
  norm_H : ∀ i j z, ‖H i j z‖ ≤ Λ
  /-- (sq) `H` is controlled by the excess in `L²` -/
  sq_H : ∀ S ⊆ ball (0 : ℂ) R, MeasurableSet S → ∫ z in S, ∑ i, ∑ j, ‖H i j z‖ ^ 2 ≤ Λ * e.real S
  /-- (sq) `|W| = 1` up to the excess -/
  sq_W : ∀ S ⊆ ball (0 : ℂ) R, MeasurableSet S → ∫ z in S, (‖W z‖ - 1) ^ 2 ≤ Λ * e.real S
  /-- (osc) oscillation at scale `1` -/
  osc : ∀ x, ball x 4 ⊆ ball (0 : ℂ) R → ∃ c : ℂ, ∫ z in ball x 1, ‖W z - c‖ ^ 2 ≤ Λ * e.real (ball x 4)
  /-- (weak1) the equation at scale `1`, everywhere -/
  weak1 : ∀ x, ball x 4 ⊆ ball (0 : ℂ) R → ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball x 1 →
    ∀ ℓ : ℝ, (∀ z, ‖fderiv ℝ φ z‖ ≤ ℓ) → ∀ i, ‖defect W H i φ‖ ≤ Λ * ℓ * e.real (ball x 4)
  /-- (weakτ) the equation at scale `τ`, where the excess is small -/
  weakτ : ∀ τ : ℝ, 1 ≤ τ → ∀ x, ball x (4 * τ) ⊆ ball (0 : ℂ) R → e.real (ball x (4 * τ)) ≤ κ₀ τ →
    ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball x τ → ∀ ℓ : ℝ, (∀ z, ‖fderiv ℝ φ z‖ ≤ ℓ) →
    ∀ i, ‖defect W H i φ‖ ≤ Λ * (1 + log τ) ^ 2 * ℓ * e.real (ball x (4 * τ))

/-- **Node P (telescoping).** `L¹` and `L²` distance of `W` to a constant on `ball z L`. -/
def NodeP : Prop :=
  ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ₀ : ℝ → ℝ) (R : ℝ) (O : OField Λ κ₀ R) (z : ℂ) (L : ℝ), 1 ≤ L →
    ball z (8 * L) ⊆ ball (0 : ℂ) R → ∃ c : ℂ, ‖c‖ ≤ Λ ∧
      ∫ w in ball z L, ‖O.W w - c‖ ≤ C * L * (O.e.real (ball z (8 * L)) + (1 + log L) ^ 2) ∧
      ∫ w in ball z L, ‖O.W w - c‖ ^ 2 ≤
        C * (1 + log L) ^ 2 * (O.e.real (ball z (8 * L)) + O.e.real (ball z (8 * L)) ^ 2)

/-- **Node I (interpolation by overwriting).** `φ` a normalised test function, `Y` finitely many
points with `(#Y + 1) r` small: there is `F` close to `φ`, constant near every point of `Y`, with
`∫ |D²F|² ≤ C (#Y + 1)`. -/
def NodeI : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ → tsupport φ ⊆ ball 0 2 → (∀ z, ‖fderiv ℝ φ z‖ ≤ 1) →
    (∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ 1) → ∀ (Y : Finset ℂ) (r η : ℝ), (∀ y ∈ Y, ‖y‖ < 4) → 0 < r → η ≤ 1 →
    C₁ * (Y.card + 1) * r ≤ η →
    ∃ F : ℂ → ℝ, ContDiff ℝ 2 F ∧ tsupport F ⊆ ball 0 3 ∧ (∀ z, |F z - φ z| ≤ C₁ * η) ∧
      (∀ z, ‖fderiv ℝ F z‖ ≤ C₁) ∧ (∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C₁ / r) ∧
      ∫ z, ‖iteratedFDeriv ℝ 2 F z‖ ^ 2 ≤ C₁ * (Y.card + 1) ∧
      ∀ y ∈ Y, ∀ z ∈ ball y r, fderiv ℝ F z = 0

/-- **The logarithmic gain** (qualitative form): in a disk of radius `L` with excess `≤ t₁ L`, the
field `W` is much closer to a constant than Node P says. -/
def GainStatement : Prop :=
  ∀ (Λ : ℝ) (κ₀ : ℝ → ℝ), 1 ≤ Λ → (∀ τ, 0 < κ₀ τ) → ∀ η : ℝ, 0 < η → ∃ t₁ C : ℝ, 0 < t₁ ∧ 0 ≤ C ∧
    ∀ (R : ℝ) (O : OField Λ κ₀ R) (z : ℂ) (L : ℝ), 1 ≤ L → ball z (16 * L) ⊆ ball (0 : ℂ) R →
      O.e.real (ball z (16 * L)) ≤ t₁ * L → ∃ c : ℂ, ‖c‖ ≤ Λ ∧
        ∫ w in ball z L, ‖O.W w - c‖ ≤ L * (η * O.e.real (ball z (16 * L)) + C * (1 + log L) ^ 2)

/-- **Node G**: the gain, from Nodes P and I. -/
def NodeG : Prop := NodeP → NodeI → GainStatement

/-! ## Alignment -/

/-- The cell `[a/n,(a+1)/n] × [b/n,(b+1)/n]` of the unit square. -/
def cellQ (n : ℕ) (a b : Fin n) : Set ℂ :=
  {z | (a : ℝ) / n ≤ z.re ∧ z.re ≤ ((a : ℝ) + 1) / n ∧ (b : ℝ) / n ≤ z.im ∧ z.im ≤ ((b : ℝ) + 1) / n}

/-- The unit square. -/
def unitQ : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1}

/-- `|D(Q)|`, the Euclidean norm of `∫_Q ∇u ∈ ℂ²`. -/
def gradNorm (u : ℂ → ℂ) (Q : Set ℂ) : ℝ := √(‖∫ z in Q, pd 0 u z‖ ^ 2 + ‖∫ z in Q, pd 1 u z‖ ^ 2)

/-- `∮_{∂Q_ab} |u − c|`, written as an integral over the parameter of the four sides. -/
def bdryDist (u : ℂ → ℂ) (n : ℕ) (a b : Fin n) (c : ℂ) : ℝ :=
  (∫ t in (a : ℝ) / n..((a : ℝ) + 1) / n, (‖u ⟨t, (b : ℝ) / n⟩ - c‖ + ‖u ⟨t, ((b : ℝ) + 1) / n⟩ - c‖)) +
    ∫ t in (b : ℝ) / n..((b : ℝ) + 1) / n, (‖u ⟨(a : ℝ) / n, t⟩ - c‖ + ‖u ⟨((a : ℝ) + 1) / n, t⟩ - c‖)

open Classical in
/-- The function with the values `w₁` on `{⟨z,ν⟩ < s}` and `w₂` on `{⟨z,ν⟩ ≥ s}`. -/
def bicrystal (ν : ℂ) (s : ℝ) (w₁ w₂ : ℂ) (z : ℂ) : ℂ := if (z * conj ν).re < s then w₁ else w₂

/-- **Node B (aligned ⇒ bicrystal).** -/
def NodeB : Prop :=
  ∀ η T : ℝ, 0 < η → 1 ≤ T → ∃ (ε₁ : ℝ) (n₀ : ℕ), 0 < ε₁ ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ u : ℂ → ℂ,
    ContDiff ℝ 1 u → (∀ z ∈ unitQ, ‖u z‖ ≤ T) → ∫ z in unitQ, |‖u z‖ - 1| ≤ ε₁ →
    ∑ a : Fin n, ∑ b : Fin n, gradNorm u (cellQ n a b) ≤ gradNorm u unitQ + ε₁ →
    (∃ c : Fin n → Fin n → ℂ,
      ∑ a : Fin n, ∑ b : Fin n, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) ≤ T) →
    ∃ (ν w₁ w₂ : ℂ) (s : ℝ), ‖ν‖ = 1 ∧ ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧
      ∫ z in unitQ, ‖u z - bicrystal ν s w₁ w₂ z‖ ≤ η

end Paper3.SqrtLimit
