import SqrtUpper.P1.Archimedes
import SqrtUpper.P1.Hexagon

/-!
# Tools for the atlas: the cell chart of one hexagon

For a frame `F` and a hexagon `hexAt A p` inside the square `|x|, |y| < 1/4` on which `|y| ≤ η`
(`η ≤ 1/4`), Archimedes' map `F.Ψ` is a `CellChart` with strain `s = 2η²` and `o = 4ηρ`, on the
open set `U = {|x| < 1, |y| < 1/2}`.
-/

noncomputable section

open Real

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy

/-- The open set of the charts. -/
def chartU : Set ℂ := {z | |z.re| < 1 ∧ |z.im| < 1 / 2}

/-- The square into which the hexagons of a chart must fit. -/
def chartV : Set ℂ := {z | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4}

theorem isOpen_chartU : IsOpen chartU :=
  (isOpen_lt (f := fun z : ℂ => |z.re|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const)

theorem chartV_subset : chartV ⊆ chartU := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩

namespace Frame

variable (F : Frame)

/-- The chart of the hexagon `hexAt A p` in the frame `F`. -/
def chart {A : ℝ} (hA : 0 < A) (p : ℂ) (hV : hexAt A p ⊆ chartV) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 4) (hη : ∀ z ∈ hexAt A p, |z.im| ≤ η) : CellChart A where
  p := p
  Ψ := F.Ψ
  U := chartU
  s := 2 * η ^ 2
  o := 4 * η * rhoOf A
  s_nonneg := by positivity
  o_nonneg := by have := rhoOf_pos hA; positivity
  isOpen_U := isOpen_chartU
  hex_subset := hV.trans chartV_subset
  contDiffOn := fun z hz => (F.contDiffAt_Ψ (by linarith [hz.2])).contDiffWithinAt
  injOn := fun z hz z' hz' h => F.injective_Ψ (by linarith [hz.2])
    (by
      have := abs_sub (z.re) (z'.re)
      have := pi_gt_three
      linarith [hz.1, hz'.1]) h
  norm_eq_one := fun z hz => F.norm_Ψ (by linarith [hz.2])
  area_preserving := fun z hz => F.triple_Ψ (by linarith [hz.2])
  strain := by
    intro z hz v
    have hy := hη z hz
    have hy2 : z.im ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [F.fderiv_Ψ (by linarith)]
    refine (F.strain_Ψ (by nlinarith) v).trans ?_
    have := sq_nonneg ‖v‖
    nlinarith
  strain_lip := by
    intro z hz z' hz' v
    have hy := hη z hz
    have hy' := hη z' hz'
    have hρ := rhoOf_pos hA
    rw [F.fderiv_Ψ (by linarith), F.fderiv_Ψ (by linarith)]
    have h1 : z.im ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have h2 : z'.im ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z'.im]
    refine (F.strain_lip_Ψ h1 h2 v).trans ?_
    have e1 : |z.im - z'.im| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have e2 : |z.im + z'.im| ≤ 2 * η := (abs_add_le _ _).trans (by linarith)
    rw [show 4 * η * rhoOf A / rhoOf A = 4 * η by field_simp]
    have := sq_nonneg ‖v‖
    have := abs_nonneg (z.im + z'.im)
    have := abs_nonneg (z.im - z'.im)
    calc 2 * |z.im - z'.im| * |z.im + z'.im| * ‖v‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (2 * η) * ‖v‖ ^ 2 := by gcongr
      _ = 4 * η * ‖z - z'‖ * ‖v‖ ^ 2 := by ring

end Frame

end Paper3.SqrtUpper.P1
