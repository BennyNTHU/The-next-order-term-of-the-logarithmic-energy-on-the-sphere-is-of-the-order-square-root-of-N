import SqrtLower.R.Core
import SqrtLower.R.OppositeSides

/-!
# Paper 3, lower bound: Node R (the rhombus)

`nodeR : NodeR` with `c_{R1} = 32`, `c_{R2} = 2`, `c_{R3} = 16`, `c_{R4} = 2`
(paper: `5.4, 0.66, 1.11, 0.94`).

* Hull (`hull_props`): the four points are within `(21/20)ρ₀` of `m` and have `⟪x_u, ·⟫ ≥ 1 − ρ₀²`;
  both are convex conditions, and `‖x‖ ≤ 1` too.
* Taylor (`taylor2`): `|F(x) − F(m) − DF(m)(x − m)| ≤ M‖x − m‖²` on the hull, by the mean value
  inequality applied twice.
* Rhombus (`rhombus_core` with `opposite_sides`): `‖x_p + x_{p'} − x_u − x_w‖ ≤ 32ρ₀E + 2ρ₀²`. The
  five chords satisfy `|‖·‖² − ρ₀²| ≤ 3Eρ₀²` (`chord_sq`).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (MemT third)

variable {N : ℕ}

/-- The squared chords of a face with `√|ε_t|² ≤ E ≤ 1/20` are within `3Eρ₀²` of `ρ₀²`. -/
theorem chord_sq {Z : Fin N → Space} (hN : 0 < N) {t : Fin N × Fin N × Fin N} {i j : Fin N}
    (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) {E : ℝ} (hE : √(triSq Z t) ≤ E)
    (hE1 : E ≤ 1 / 20) :
    |‖Z i - Z j‖ ^ 2 - rho0 N ^ 2| ≤ 3 * E * rho0 N ^ 2 := by
  have hρ := rho0_pos hN
  set ε := eps Z i j with hε
  have h1 : |ε| ≤ E := by
    have := eps_sq_le_triSq Z hi hj hij
    exact (Real.abs_le_sqrt this).trans hE
  have h2 : ‖Z i - Z j‖ = rho0 N * (1 + ε) := by
    rw [hε, eps]; field_simp; ring
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  have h3 : |2 * ε + ε ^ 2| ≤ 3 * E := by
    have a := abs_add_le (2 * ε) (ε ^ 2)
    rw [abs_mul, abs_two, abs_pow] at a
    have b : |ε| ^ 2 ≤ E * (1 / 20) := by
      rw [sq]; exact mul_le_mul h1 (h1.trans hE1) (abs_nonneg _) hE0
    linarith
  have e : ‖Z i - Z j‖ ^ 2 - rho0 N ^ 2 = rho0 N ^ 2 * (2 * ε + ε ^ 2) := by rw [h2]; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ rho0 N ^ 2)
  linarith

/-- Second-order Taylor bound on a convex set. -/
theorem taylor2 {F : Space → ℝ} (hF : ContDiff ℝ 2 F) {H : Set Space} (hH : Convex ℝ H) {M : ℝ}
    (hM : ∀ x ∈ H, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M) {m x : Space} (hm : m ∈ H) (hx : x ∈ H) :
    |F x - F m - fderiv ℝ F m (x - m)| ≤ M * ‖x - m‖ ^ 2 := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hDF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hM2 : ∀ z ∈ H, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := by
    intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM z hz
  have hseg : segment ℝ m x ⊆ H := hH.segment_subset hm hx
  set L := fderiv ℝ F m
  have hder : ∀ z ∈ segment ℝ m x,
      HasFDerivWithinAt (fun y => F y - L y) (fderiv ℝ F z - L) (segment ℝ m x) z := by
    intro z _
    exact ((hFd z).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ m x, ‖fderiv ℝ F z - L‖ ≤ M * ‖x - m‖ := by
    intro z hz
    have h1 := (convex_segment m x).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hDF y) (fun y hy => hM2 y (hseg hy)) (left_mem_segment ℝ m x) hz
    have h2 : ‖z - m‖ ≤ ‖x - m‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have e : a • m + b • x - m = b • (x - m) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [e, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 2 F m)).trans (hM m hm)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
  have h := (convex_segment m x).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (left_mem_segment ℝ m x) (right_mem_segment ℝ m x)
  have e : F x - L x - (F m - L m) = F x - F m - L (x - m) := by rw [map_sub]; ring
  rw [e, Real.norm_eq_abs] at h
  calc |F x - F m - L (x - m)| ≤ M * ‖x - m‖ * ‖x - m‖ := h
    _ = M * ‖x - m‖ ^ 2 := by ring

/-- The convex hull of four points within `r` of `m`, of norm `≤ 1`, and with `⟪a, ·⟫ ≥ c`. -/
theorem hull_props {S : Set Space} {m a : Space} {r c : ℝ} (ha : ‖a‖ = 1)
    (h1 : ∀ y ∈ S, ‖y - m‖ ≤ r) (h2 : ∀ y ∈ S, ‖y‖ ≤ 1) (h3 : ∀ y ∈ S, c ≤ ⟪a, y⟫) :
    ∀ x ∈ convexHull ℝ S, ‖x - m‖ ≤ r ∧ c ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  intro x hx
  have k1 : convexHull ℝ S ⊆ Metric.closedBall m r :=
    convexHull_min (fun y hy => by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1 y hy)
      (convex_closedBall m r)
  have k2 : convexHull ℝ S ⊆ Metric.closedBall 0 1 :=
    convexHull_min (fun y hy => by rw [Metric.mem_closedBall, dist_zero_right]; exact h2 y hy)
      (convex_closedBall 0 1)
  have hconv : Convex ℝ {y : Space | c ≤ ⟪a, y⟫} := by
    intro y hy z hz s t hs ht hst
    simp only [Set.mem_setOf_eq, inner_add_right, real_inner_smul_right] at hy hz ⊢
    have k1 := mul_le_mul_of_nonneg_left hy hs
    have k2 := mul_le_mul_of_nonneg_left hz ht
    have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith
  have k3 : convexHull ℝ S ⊆ {y : Space | c ≤ ⟪a, y⟫} := convexHull_min h3 hconv
  have x1 := k1 hx
  have x2 := k2 hx
  have x3 : c ≤ ⟪a, x⟫ := k3 hx
  rw [Metric.mem_closedBall, dist_eq_norm] at x1
  rw [Metric.mem_closedBall, dist_zero_right] at x2
  refine ⟨x1, ?_, x2⟩
  have := real_inner_le_norm a x
  rw [ha, one_mul] at this
  linarith

set_option maxHeartbeats 400000 in
/-- **Node R.** -/
theorem rhombusBound : RhombusBound 32 2 16 2 := by
  intro N Z hZ hρ t ht t' ht' hne hgt hgt' u w huw hu hw hu' hw'
  have hN : 0 < N := by have := hZ.1; omega
  have hZ1 := hZ.2.1
  set ρ := rho0 N with hρdef
  have hρ0 : 0 < ρ := rho0_pos hN
  set p := third u w t with hpdef
  set q := third u w t' with hqdef
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  obtain ⟨h1', h2'⟩ := mem_T_lt ht'
  obtain ⟨hqt', hqu, hqw, -⟩ := third_spec h1 h2 h1' h2' hne huw.ne hu hw hu' hw'
  obtain ⟨hpt, hpu, hpw, -⟩ := third_spec h1' h2' h1 h2 (Ne.symm hne) huw.ne hu' hw' hu hw
  -- chords
  have c_uw := chord_le_of_good hN hgt hu hw
  have c_pu := chord_le_of_good hN hgt hpt hu
  have c_pw := chord_le_of_good hN hgt hpt hw
  have c_qu := chord_le_of_good hN hgt' hqt' hu'
  have c_qw := chord_le_of_good hN hgt' hqt' hw'
  set S : Set Space := {Z u, Z w, Z p, Z q} with hS
  set m := mid Z (u, w) with hm
  have hmid : ∀ y : Space, y - m = (1 / 2 : ℝ) • (y - Z u) + (1 / 2 : ℝ) • (y - Z w) := by
    intro y; rw [hm, mid]; simp only; module
  have hnear : ∀ y : Space, ‖y - Z u‖ ≤ 21 / 20 * ρ → ‖y - Z w‖ ≤ 21 / 20 * ρ →
      ‖y - m‖ ≤ 2 * ρ := by
    intro y a b
    rw [hmid y]
    have := norm_add_le ((1 / 2 : ℝ) • (y - Z u)) ((1 / 2 : ℝ) • (y - Z w))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at this
    linarith
  have huw' : ‖Z w - Z u‖ ≤ 21 / 20 * ρ := by rw [norm_sub_rev]; exact c_uw
  have hρ2 : (21 / 20 * ρ) ^ 2 / 2 ≤ ρ ^ 2 := by nlinarith
  have hin : ∀ y : Space, ‖y‖ = 1 → ‖y - Z u‖ ≤ 21 / 20 * ρ → 1 - ρ ^ 2 ≤ ⟪Z u, y⟫ := by
    intro y hy hyu
    rw [inner_unit (hZ1 u) hy, norm_sub_rev]
    have := pow_le_pow_left₀ (norm_nonneg _) hyu 2
    linarith
  have hSprops : ∀ y ∈ S, ‖y - m‖ ≤ 2 * ρ ∧ ‖y‖ ≤ 1 ∧ 1 - ρ ^ 2 ≤ ⟪Z u, y⟫ := by
    intro y hy
    simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    have z0 : ‖Z u - Z u‖ ≤ 21 / 20 * ρ := by simp; positivity
    have z1 : ‖Z w - Z w‖ ≤ 21 / 20 * ρ := by simp; positivity
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hnear _ z0 c_uw, (hZ1 u).le, hin _ (hZ1 u) z0⟩
    · exact ⟨hnear _ huw' z1, (hZ1 w).le, hin _ (hZ1 w) huw'⟩
    · exact ⟨hnear _ c_pu c_pw, (hZ1 p).le, hin _ (hZ1 p) c_pu⟩
    · exact ⟨hnear _ c_qu c_qw, (hZ1 q).le, hin _ (hZ1 q) c_qu⟩
  have hH := hull_props (hZ1 u) (fun y hy => (hSprops y hy).1) (fun y hy => (hSprops y hy).2.1)
    (fun y hy => (hSprops y hy).2.2)
  refine ⟨hH, fun F M hF hM => ?_⟩
  -- Taylor at the midpoint
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hmem : ∀ y ∈ S, y ∈ convexHull ℝ S := fun y hy => subset_convexHull ℝ S hy
  have hmH : m ∈ convexHull ℝ S := by
    have h := hconv (hmem (Z u) (by simp [hS])) (hmem (Z w) (by simp [hS]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hm, mid, smul_add]; exact h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM m hmH)
  have tay : ∀ y ∈ S, |F y - F m - fderiv ℝ F m (y - m)| ≤ 4 * M * ρ ^ 2 := by
    intro y hy
    have h := taylor2 hF hconv hM hmH (hmem y hy)
    have hy2 : ‖y - m‖ ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hSprops y hy).1 2
    have := mul_le_mul_of_nonneg_left hy2 hM0
    nlinarith
  have tu := tay (Z u) (by simp [hS])
  have tw := tay (Z w) (by simp [hS])
  have tp := tay (Z p) (by simp [hS])
  have tq := tay (Z q) (by simp [hS])
  -- the rhombus vector
  set E := max √(triSq Z t) √(triSq Z t') with hE
  have hEt : √(triSq Z t) ≤ E := le_max_left _ _
  have hEt' : √(triSq Z t') ≤ E := le_max_right _ _
  have hE1 : E ≤ 1 / 20 := by
    rw [← sqrt_etaS_sq]
    exact max_le (Real.sqrt_le_sqrt hgt) (Real.sqrt_le_sqrt hgt')
  have hE0 : 0 ≤ E := (Real.sqrt_nonneg _).trans hEt
  obtain ⟨n, hna, hnb, hnp, hnq⟩ := opposite_sides hZ ht ht' hne huw.ne hu hw hu' hw'
  have hv := rhombus_core (hZ1 u) (hZ1 w) (hZ1 p) (hZ1 q) hna hnb hnp hnq hρ0 hρ hE0 hE1
    (chord_sq hN hu hw huw.ne hEt hE1)
    (chord_sq hN hpt hu hpu hEt hE1) (chord_sq hN hpt hw hpw hEt hE1)
    (chord_sq hN hqt' hu' hqu hEt' hE1) (chord_sq hN hqt' hw' hqw hEt' hE1)
  set L := fderiv ℝ F m
  have hlin : L (Z p - m) + L (Z q - m) - L (Z u - m) - L (Z w - m) = L (Z p + Z q - Z u - Z w) := by
    rw [← map_add, ← map_sub, ← map_sub]; congr 1; abel
  have hLv : |L (Z p + Z q - Z u - Z w)| ≤ ‖L‖ * (32 * ρ * E + 2 * ρ ^ 2) := by
    have := L.le_opNorm (Z p + Z q - Z u - Z w)
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have e : F (Z p) + F (Z q) - F (Z u) - F (Z w) =
      (F (Z p) - F m - L (Z p - m)) + (F (Z q) - F m - L (Z q - m)) -
        (F (Z u) - F m - L (Z u - m)) - (F (Z w) - F m - L (Z w - m)) +
        L (Z p + Z q - Z u - Z w) := by
    rw [← hlin]; ring
  rw [e]
  have k := abs_add_le ((F (Z p) - F m - L (Z p - m)) + (F (Z q) - F m - L (Z q - m)) -
      (F (Z u) - F m - L (Z u - m)) - (F (Z w) - F m - L (Z w - m))) (L (Z p + Z q - Z u - Z w))
  have k2 : |(F (Z p) - F m - L (Z p - m)) + (F (Z q) - F m - L (Z q - m)) -
      (F (Z u) - F m - L (Z u - m)) - (F (Z w) - F m - L (Z w - m))| ≤ 16 * ρ ^ 2 * M := by
    obtain ⟨p1, p2⟩ := abs_le.mp tp
    obtain ⟨q1, q2⟩ := abs_le.mp tq
    obtain ⟨u1, u2⟩ := abs_le.mp tu
    obtain ⟨w1, w2⟩ := abs_le.mp tw
    rw [abs_le]; constructor <;> linarith
  have e2 : (32 * ρ * E + 2 * ρ ^ 2) * ‖L‖ = ‖L‖ * (32 * ρ * E + 2 * ρ ^ 2) := by ring
  linarith

/-- **Node R.** -/
theorem nodeR : NodeR :=
  ⟨32, 2, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num, rhombusBound⟩

end SphericalLogEnergy.Strain.SqrtLower
