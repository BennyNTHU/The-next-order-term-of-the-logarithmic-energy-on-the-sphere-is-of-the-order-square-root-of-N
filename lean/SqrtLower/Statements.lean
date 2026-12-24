import LowerBound.S3Caps

/-!
# Paper 3, lower bound: the node statements

The lower bound `D_N ≥ c√N − C` (paper 3, Theorem 1, lower half) is proved from an exact
identity between charge and strain, a shadow lemma, a quantised radial function, interpolation by
overwriting and a rhombus lemma. Each `Node… : Prop` below is **one of these lemmas**, stated
with the definitions of the frozen paper-2 code where they exist (`LowerBound/StrainDefs.lean`: `T`, `deg`, `eps`, `triSq`, `Stilde`,
`chordAngleAt`, `sphAngleAt`, `linA`, `HullConfig`, `rho0`, `etaS`; `HullGeometry`: `region`,
`MemT`, `third`; Chandler's `sphereArea`). Nothing is assumed here: the props are definitions.
`SqrtLower/Assembly.lean` proves `Paper3.LowerTarget` from them and from the frozen paper-2 results
(chain: `AssemblyBasic` elementary lemmas → `Steps` Steps 1–4 → `TheoremL` → `Assembly`).

| Node | Content |
|---|---|
| `NodeG` | Girard's formula `σ(t̂) = Σ A_t(v) − π`, regions measurable, regions tile `S²` |
| `NodeD` | the exact identity between charge and strain |
| `NodeS` | the shadow of the bad faces is short, or there are `≥ cN` bad faces |
| `NodeQ` | the quantised radial test function |
| `NodeX` | interpolation by overwriting |
| `NodeR` | the rhombus coefficient |
| `NodeK` | good faces are small, and few of them lie in a ball |

Conventions: `s_k = 2^{−k}` (`sk`); bad face = `η₁² < |ε_t|²` with `η₁ = 1/20` (`etaS`), so the
truncated strain of a bad face is `η₁² = 1/400`; the clamped strain `ε̃ = max(−η₁, min(ε, η₁))`
(`epsC`); `q_v = 6 − deg v` (`charge`); the area measure `σ` is Chandler's `sphereArea` with a fixed
pole (`areaS`; independent of the pole by `sphereArea_eq`). Distances on `S²` are
`InnerProductGeometry.angle`. Constants are existential unless a number is natural.
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

/-! ## Notation -/

/-- `s_k = 2^{−k}`. -/
def sk (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

/-- Sum over the three vertices of a triple `t`. -/
def vsum (t : Fin N × Fin N × Fin N) (g : Fin N → ℝ) : ℝ := g t.1 + g t.2.1 + g t.2.2

/-- Mean `ϕ̄_t` of a weight over the vertices of `t`. -/
def vmean (ϕ : Fin N → ℝ) (t : Fin N × Fin N × Fin N) : ℝ := vsum t ϕ / 3

/-- Disclination charge `q_v = 6 − deg v` (an integer). -/
def charge (Z : Fin N → Space) (v : Fin N) : ℝ := 6 - (deg Z v : ℝ)

/-- Spherical excess `Σ_{v∈t} A_t(v) − π` of the face `t`. -/
def excess (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) : ℝ := vsum t (sphAngleAt Z t) - π

open Classical in
/-- The bad faces: `|ε_t|² > η₁²`. -/
def badTris (Z : Fin N → Space) : Finset (Fin N × Fin N × Fin N) :=
  (T Z).filter fun t => etaS ^ 2 < triSq Z t

/-- `W`: the union of the closed regions of the bad faces. -/
def badSet (Z : Fin N → Space) : Set Space := ⋃ t ∈ badTris Z, region Z t

/-- The shadow `𝓘 = r(W) ⊆ [0, π]` of the bad faces seen from `y₀`, `r = d(y₀, ·)`. -/
def shadow (Z : Fin N → Space) (y₀ : Space) : Set ℝ :=
  (fun x => InnerProductGeometry.angle x y₀) '' badSet Z

/-- Clamped strain `ε̃ = max(−η₁, min(ε, η₁))` of the pair `i j`. -/
def epsC (Z : Fin N → Space) (i j : Fin N) : ℝ := max (-etaS) (min (eps Z i j) etaS)

open Classical in
/-- Edges of `T`: pairs `i < j` that are two vertices of a face. -/
def edges (Z : Fin N → Space) : Finset (Fin N × Fin N) :=
  univ.filter fun e => e.1 < e.2 ∧ ∃ t ∈ T Z, MemT e.1 t ∧ MemT e.2 t

open Classical in
/-- The faces at the edge `e` (two of them, `card_edge_tri`). -/
def trisAt (Z : Fin N → Space) (e : Fin N × Fin N) : Finset (Fin N × Fin N × Fin N) :=
  (T Z).filter fun t => MemT e.1 t ∧ MemT e.2 t

open Classical in
/-- Edges whose faces are all good (both faces good). -/
def goodEdges (Z : Fin N → Space) : Finset (Fin N × Fin N) :=
  (edges Z).filter fun e => ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2

/-- Midpoint `(x_u + x_w)/2` of the chord of the edge `e`. -/
def mid (Z : Fin N → Space) (e : Fin N × Fin N) : Space := (1 / 2 : ℝ) • (Z e.1 + Z e.2)

/-- The rhombus coefficient `(Hϕ)_e = (1/√3) Σ_{t ∋ e} (2ϕ_{p_t} − ϕ_u − ϕ_w)`, `p_t` the apex of `t`
(`= (2/√3)(ϕ_p + ϕ_{p'} − ϕ_u − ϕ_w)` since `e` lies in two faces). -/
def rhomb (Z : Fin N → Space) (ϕ : Fin N → ℝ) (e : Fin N × Fin N) : ℝ :=
  (1 / √3) * ∑ t ∈ trisAt Z e, (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)

/-- `L_v(ε̃|_t)`: the linearised angle deviation at the vertex `v` of `t`, clamped strains. -/
def linAt (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) (v : Fin N) : ℝ :=
  linA (epsC Z (oppPair t v).1 (oppPair t v).2) (epsC Z v (oppPair t v).1)
    (epsC Z v (oppPair t v).2)

/-- `r_t = Σ_{v∈t} ϕ_v (α_t(v) − π/3 − L_v(ε̃|_t))`. -/
def remLin (Z : Fin N → Space) (ϕ : Fin N → ℝ) (t : Fin N × Fin N × Fin N) : ℝ :=
  vsum t fun v => ϕ v * (chordAngleAt Z t v - π / 3 - linAt Z t v)

/-- `r'_t = Σ_{v∈t} (ϕ_v − ϕ̄_t)(A_t(v) − α_t(v))`. -/
def remCurv (Z : Fin N → Space) (ϕ : Fin N → ℝ) (t : Fin N × Fin N × Fin N) : ℝ :=
  vsum t fun v => (ϕ v - vmean ϕ t) * (sphAngleAt Z t v - chordAngleAt Z t v)

/-- A fixed pole of `S²`. -/
def pole : Point := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The area measure `σ` on `S²` (Chandler's `sphereArea`, total mass `4π`). -/
def areaS : Measure Point := sphereArea pole

/-- The region `t̂` of a face as a subset of `S²`. -/
def regionP (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) : Set Point :=
  Subtype.val ⁻¹' region Z t

/-- `∫ Ψ dν`, `ν = (π/3) Σ_v q_v δ_{x_v} − σ`. -/
def nuInt (Z : Fin N → Space) (Ψ : Space → ℝ) : ℝ :=
  π / 3 * ∑ v, charge Z v * Ψ (Z v) - ∫ x, Ψ (x : Space) ∂areaS

/-! ## The nodes -/

/-- **Node G (Girard and tiling).** Used in Step 1.
For a hull configuration, every region of a face is
measurable and has area equal to its spherical excess `Σ_v A_t(v) − π`, and the regions tile the
sphere: the integral of a continuous function is the sum of its integrals over the regions. -/
def NodeG : Prop :=
  ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z →
    (∀ t ∈ T Z, MeasurableSet (regionP Z t) ∧ areaS.real (regionP Z t) = excess Z t) ∧
    ∀ g : Point → ℝ, Continuous g → ∫ x, g x ∂areaS = ∑ t ∈ T Z, ∫ x in regionP Z t, g x ∂areaS

/-- **Node D (the identity).**
For a hull configuration and any weight `ϕ` on the vertices,
`(π/3) Σ_v ϕ_v q_v − Σ_t ϕ̄_t (Σ_v A_t(v) − π) = Σ_e ε̃_e (Hϕ)_e + Σ_t (r_t + r'_t)`. -/
def NodeD : Prop :=
  ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z → ∀ ϕ : Fin N → ℝ,
    π / 3 * ∑ v, ϕ v * charge Z v - ∑ t ∈ T Z, vmean ϕ t * excess Z t =
      ∑ e ∈ edges Z, epsC Z e.1 e.2 * rhomb Z ϕ e + ∑ t ∈ T Z, (remLin Z ϕ t + remCurv Z ϕ t)

/-- The body of `NodeS` with its constants. -/
def ShadowBound (cS cB : ℝ) : Prop :=
    ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z → rho0 N ≤ 1 / 100 →
      ∀ y₀ : Space, ‖y₀‖ = 1 →
        volume.real (shadow Z y₀) ≤ cS * rho0 N * (badTris Z).card ∨
          cB * N ≤ (badTris Z).card

/-- **Node S (the shadow is short).** If `ρ₀ ≤ 1/100`, then for every
centre `y₀` either `|𝓘| ≤ c_S ρ₀ b` or `b ≥ c_B N`, where `b` is the number of bad faces
(paper: `c_S = 58`, `c_B = 0.733`). -/
def NodeS : Prop :=
  ∃ cS cB : ℝ, 0 < cS ∧ 0 < cB ∧ ShadowBound cS cB

/-- The body of `NodeQ` with its constants. -/
def QuantBound (cQ cI : ℝ) : Prop :=
    ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z → ∀ y₀ : Space, ‖y₀‖ = 1 →
      ∃ Ψ : Space → ℝ,
        (∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → |Ψ x - Ψ y| ≤ InnerProductGeometry.angle x y) ∧
        (∀ t ∈ badTris Z, ∀ x ∈ region Z t, Ψ x = Ψ (Z t.1)) ∧
        cQ - cI * volume.real (shadow Z y₀) ≤ nuInt Z Ψ

/-- **Node Q (the quantised radial function).** For every centre
`y₀` there is `Ψ = G ∘ d(y₀, ·)` that is 1-Lipschitz for the great-circle distance, constant on the
region of every bad face, and satisfies `∫ Ψ dν ≥ c_Q − c_I |𝓘|` (paper: `∫ Ψ dν ≥ (π/6)(1 − |𝓘|)`;
any `c_Q > 0`, `c_I ≥ 0` is enough: with `d(s) = dist(σ(B(s)), (π/3)ℤ) ≤ π/6` one may take
`c_Q = ∫_0^π d`, `c_I = π/6`). -/
def NodeQ : Prop :=
  ∃ cQ cI : ℝ, 0 < cQ ∧ 0 ≤ cI ∧ QuantBound cQ cI

/-- The body of `NodeX` with its constants. -/
def InterpBound (C₁ C₂ C₃ : ℝ) : Prop :=
    ∀ k₀ : ℕ, 2 ≤ k₀ → ∀ Y : Finset Space, (∀ y ∈ Y, ‖y‖ = 1) →
      (∀ x : Space, ‖x‖ = 1 → ∃ y ∈ Y, ‖x - y‖ < sk k₀) →
      ∀ L : ℝ, 0 < L → ∀ f : Space → ℝ, (∀ y ∈ Y, ∀ y' ∈ Y, |f y - f y'| ≤ L * ‖y - y'‖) →
        ∃ (F : Space → ℝ) (K : ℕ) (k : Space → ℕ) (P : ℕ → Finset Space),
          ContDiff ℝ 2 F ∧ (∀ y ∈ Y, F y = f y) ∧ (∀ j, P j ⊆ Y) ∧
          ((∑ j ∈ Icc k₀ K, (P j).card : ℕ) : ℝ) ≤ C₃ * Y.card ∧
          ∀ x : Space, |‖x‖ - 1| ≤ sk k₀ →
            k₀ ≤ k x ∧ k x ≤ K ∧
            (∃ z₁ ∈ Y, ∃ z₂ ∈ Y, ‖z₁ - x‖ ≤ 4 * sk k₀ ∧ ‖z₂ - x‖ ≤ 4 * sk k₀ ∧
              f z₁ ≤ F x ∧ F x ≤ f z₂) ∧
            ‖fderiv ℝ F x‖ ≤ C₁ * L ∧
            (∃ y ∈ Y, ‖x - y‖ ≤ 4 * sk (k x)) ∧
            ‖iteratedFDeriv ℝ 2 F x‖ ≤ C₂ * L / sk (k x) ∧
            (iteratedFDeriv ℝ 2 F x ≠ 0 → ∃ z ∈ P (k x), ‖x - z‖ ≤ 8 * sk (k x))

/-- **Node X (interpolation by overwriting).** Absolute constants
`C₁, C₂, C₃`. Let `k₀ ≥ 2`, `Y ⊂ S²` finite with every point of `S²` at distance `< s_{k₀}` from `Y`,
and `f` `L`-Lipschitz on `Y`. On `Ω = {x : |‖x‖ − 1| ≤ s_{k₀}}` there are a `C²` function `F`,
levels `k(x) ∈ [k₀, K]` and finite sets `P_k ⊆ Y` with: `F = f` on `Y`; `F(x)` lies between two values
`f(z)`, `|z − x| ≤ 4s_{k₀}` (a convex combination in the paper); `|DF| ≤ C₁L`; `x` is within
`4s_{k(x)}` of `Y`; `|D²F(x)| ≤ C₂L/s_{k(x)}`; if `D²F(x) ≠ 0` then `x` is within `8s_{k(x)}` of
`P_{k(x)}`; `Σ_k #P_k ≤ C₃ #Y`. -/
def NodeX : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ InterpBound C₁ C₂ C₃

/-- The body of `NodeR` with its constants. -/
def RhombusBound (cR₁ cR₂ cR₃ cR₄ : ℝ) : Prop :=
    ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z → rho0 N ≤ 1 / 100 →
      ∀ t ∈ T Z, ∀ t' ∈ T Z, t ≠ t' → triSq Z t ≤ etaS ^ 2 → triSq Z t' ≤ etaS ^ 2 →
      ∀ u w : Fin N, u < w → MemT u t → MemT w t → MemT u t' → MemT w t' →
        (∀ x ∈ convexHull ℝ ({Z u, Z w, Z (third u w t), Z (third u w t')} : Set Space),
            ‖x - mid Z (u, w)‖ ≤ cR₄ * rho0 N ∧ 1 - rho0 N ^ 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1) ∧
        ∀ (F : Space → ℝ) (M : ℝ), ContDiff ℝ 2 F →
          (∀ x ∈ convexHull ℝ ({Z u, Z w, Z (third u w t), Z (third u w t')} : Set Space),
            ‖iteratedFDeriv ℝ 2 F x‖ ≤ M) →
          |F (Z (third u w t)) + F (Z (third u w t')) - F (Z u) - F (Z w)| ≤
            (cR₁ * rho0 N * max √(triSq Z t) √(triSq Z t') + cR₂ * rho0 N ^ 2) *
                ‖fderiv ℝ F (mid Z (u, w))‖ + cR₃ * rho0 N ^ 2 * M

/-- **Node R (the rhombus).** Let `ρ₀ ≤ 1/100` and let the two faces
`t ≠ t'` at the edge `{u, w}` be good, with apices `p`, `p'`, `E = max(|ε_t|, |ε_{t'}|)` (so every strain
of the five edges is `≤ E`), `m = (x_u + x_w)/2` and `H_e` the convex hull of the four points. Then `H_e`
lies within `c_{R4} ρ₀` of `m` and in the shell `1 − ρ₀² ≤ |x| ≤ 1`, and for every `C²` function `F` with
`|D²F| ≤ M` on `H_e`,
`|F(x_p) + F(x_{p'}) − F(x_u) − F(x_w)| ≤ (c_{R1} ρ₀ E + c_{R2} ρ₀²)|DF(m)| + c_{R3} ρ₀² M`
(paper: `5.4, 0.66, 1.11, 0.94`). -/
def NodeR : Prop :=
  ∃ cR₁ cR₂ cR₃ cR₄ : ℝ, 0 < cR₁ ∧ 0 < cR₂ ∧ 0 < cR₃ ∧ 0 < cR₄ ∧ RhombusBound cR₁ cR₂ cR₃ cR₄

/-- The body of `NodeK` with its constants. -/
def GoodFaceBound (cD cK : ℝ) : Prop :=
    ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z → rho0 N ≤ 1 / 100 →
      (∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ x ∈ region Z t, ∀ v, MemT v t →
          InnerProductGeometry.angle x (Z v) ≤ cD * rho0 N) ∧
      ∀ y : Space, ‖y‖ = 1 → ∀ R : ℝ, rho0 N ≤ R →
        (((goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ R).card : ℝ) ≤ cK * (R / rho0 N) ^ 2

/-- **Node K (facts (G1) and (G3) on good faces).** Let `ρ₀ ≤ 1/100`.
(G1) The region of a good face lies within great-circle distance `c_D ρ₀` of each of its vertices
(paper: `1.06ρ₀`). (G3) For a unit vector `y` and `R ≥ ρ₀`, at most `c_K (R/ρ₀)²` edges with two good
faces have their chord midpoint within `R` of `y` (paper: by area, `(G2)`, `#faces ≤ πR²/(0.342ρ₀²)`). -/
def NodeK : Prop :=
  ∃ cD cK : ℝ, 0 < cD ∧ 0 < cK ∧ GoodFaceBound cD cK

end SphericalLogEnergy.Strain.SqrtLower
