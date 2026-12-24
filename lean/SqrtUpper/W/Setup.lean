/-
Node W, shared setup: the data of the wall lemma (`WallData`), the generating pairs of `T₋, T₊`
(`PairOf`, from W4), the coefficients `P_λ, Q_λ` of the closed form `dS_λ`, and one step of the
core recursion (`CoreStep`), which is what the lens construction (W9) consumes.

Coordinates: `u = x + iY'`, `x = re`, `Y' = im`. For the pair `(p₋, q₋)` of `T₋` and `(p₊, q₊)` of
`T₊`, `S_λ(x, Y') = S₊(x, Y' + λ₂) − λ₁Y' + λ₂x − S₋(x, Y')` has
`∂_x S_λ = P_λ = p₊(u + iλ₂) + λ₂ − p₋(u)` and `∂_{Y'} S_λ = Q_λ = q₊(u + iλ₂) − λ₁ − q₋(u)`.
-/
import SqrtUpper.W.Pair

noncomputable section
open Complex

namespace Paper3.SqrtUpper.W

/-- The generating pair of a near-identity area-preserving map `T` on `wallRect a L`
(the conclusion of `exists_pair`, as a structure). -/
structure PairOf (T : ℂ → ℂ) (a L η κ : ℝ) where
  Ψ : ℂ → ℂ
  p : ℂ → ℝ
  q : ℂ → ℝ
  W : Set ℂ
  isOpen : IsOpen W
  mem_of : ∀ z ∈ wallRectInt a L, vertMap T z ∈ W ∧ Ψ (vertMap T z) = z
  inv : ∀ u ∈ W, Ψ u ∈ wallRectInt a L ∧ vertMap T (Ψ u) = u
  gen : ∀ u ∈ W, genΦ p u = Ψ u ∧ genΨ q u = T (Ψ u)
  cp : ContDiffOn ℝ 2 p W
  cq : ContDiffOn ℝ 2 q W
  closed : ∀ u ∈ W, fderiv ℝ p u I = fderiv ℝ q u 1
  bounds : ∀ u ∈ W, ‖fderiv ℝ p u‖ ≤ 2 * η ∧ ‖fderiv ℝ q u‖ ≤ 4 * η ∧
    ‖fderiv ℝ (fderiv ℝ p) u‖ ≤ 8 * κ ∧ ‖fderiv ℝ (fderiv ℝ q) u‖ ≤ 13 * κ
  dYq : ∀ u ∈ W, fderiv ℝ q u I * (fderiv ℝ T (Ψ u) I).im = (fderiv ℝ T (Ψ u) I).re
  dom : ∀ x Y : ℝ, |x| ≤ a / 2 → (T ⟨0, -(a / 2)⟩).im ≤ Y → Y ≤ (T ⟨0, L + a / 2⟩).im →
    (⟨x, Y⟩ : ℂ) ∈ W

theorem PairOf.nonempty {a L η κ : ℝ} {T : ℂ → ℂ} (ha : 0 < a) (hL : 0 ≤ L) (hη : η ≤ 1 / 10)
    (hT : ∃ O : Set ℂ, IsOpen O ∧ wallRect a L ⊆ O ∧ ContDiffOn ℝ 2 T O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ T z).toLinearMap = 1)
    (hD : ∀ z ∈ wallRect a L, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η ∧
      ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ κ) : Nonempty (PairOf T a L η κ) := by
  obtain ⟨Ψ, p, q, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_pair ha hL hη hT hD
  exact ⟨⟨Ψ, p, q, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- The data and hypotheses of the wall lemma (with `θ ≤ 1/1000`), the sign `ς` of `∂_y T_{+,1}`, and
the generating pairs of `T₋` and `T₊`. -/
structure WallData where
  ρ : ℝ
  α : ℝ
  θ : ℝ
  L : ℝ
  a : ℝ
  δ : ℝ
  δ' : ℝ
  Tm : ℂ → ℂ
  Tp : ℂ → ℂ
  hρ : 0 < ρ
  hθ : 0 < θ
  hθ1 : θ ≤ 1 / 1000
  hL : 0 ≤ L
  ha : 100 * (ρ / θ) ≤ a
  hδ0 : 0 ≤ δ
  hδ : δ ≤ θ / 20
  hδ' : δ' ≤ θ ^ 2 / ρ
  O : Set ℂ
  hO : IsOpen O
  hRO : wallRect a L ⊆ O
  hCm : ContDiffOn ℝ 2 Tm O
  hCp : ContDiffOn ℝ 2 Tp O
  hdet : ∀ z ∈ O, LinearMap.det (fderiv ℝ Tm z).toLinearMap = 1 ∧
    LinearMap.det (fderiv ℝ Tp z).toLinearMap = 1
  hbd : ∀ z ∈ wallRect a L,
    ‖fderiv ℝ Tm z - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ ∧ ‖fderiv ℝ (fderiv ℝ Tm) z‖ ≤ δ' ∧
    ‖fderiv ℝ Tp z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 4 * θ ∧
    θ / 2 ≤ |(fderiv ℝ Tp z I).re| ∧ ‖fderiv ℝ (fderiv ℝ Tp) z‖ ≤ θ ^ 2 / ρ
  ς : ℝ
  hς : ς = 1 ∨ ς = -1
  hςbd : ∀ z ∈ wallRect a L, θ / 2 ≤ ς * (fderiv ℝ Tp z I).re
  PM : PairOf Tm a L δ δ'
  PP : PairOf Tp a L (4 * θ) (θ ^ 2 / ρ)

namespace WallData

variable (S : WallData)

/-- `D = ρ/θ`. -/
def D : ℝ := S.ρ / S.θ

/-- `P_λ = ∂_x S_λ`. -/
def Pl (l : ℂ) (u : ℂ) : ℝ := S.PP.p (u + (l.im : ℂ) * I) + l.im - S.PM.p u

/-- `Q_λ = ∂_{Y'} S_λ`. -/
def Ql (l : ℂ) (u : ℂ) : ℝ := S.PP.q (u + (l.im : ℂ) * I) - l.re - S.PM.q u

/-- The `Y'`-coordinate `T₋,₂(0, y)` of the point `(0, y)` of the wall. -/
def Yc (y : ℝ) : ℝ := (S.Tm ⟨0, y⟩).im

/-- **One step of the core recursion** from the core `y₀` to the core `y₁` with lattice vector `l`:
the data that the lens between them needs. -/
def CoreStep (y₀ y₁ : ℝ) (l : ℂ) : Prop :=
  0 ≤ y₀ ∧ y₁ ≤ S.L ∧
  0.39 * S.D ≤ S.Yc y₁ - S.Yc y₀ ∧ S.Yc y₁ - S.Yc y₀ ≤ 15 * S.D ∧
  |l.im - (S.Tp ⟨0, y₀⟩ - S.Tm ⟨0, y₀⟩).im| ≤ S.ρ ∧
  (∫ t in S.Yc y₀..S.Yc y₁, S.Ql l ⟨0, t⟩) = 0 ∧
  ∀ t ∈ Set.Icc (S.Yc y₀) (S.Yc y₁), |S.Ql l ⟨0, t⟩| ≤ 80 * S.ρ

end WallData

end Paper3.SqrtUpper.W
