import SqrtLimit.X.Defs
import SqrtUpper.H.Gradient

/-!
# X3, part 1: the trial potential of a nearly regular cell

* `compact_modulus`: qualitative continuity on a compact set.
* `Hc r c`: the lattice potential at a point at distance `r` from the origin that makes an angle of cosine `c` with a
  lattice neighbour (`theta_eq_Hc`); uniformly continuous (`Hc_uc`).
* `trial_close`: the profile `trial d m w r θ` is close to the lattice potential if `(d, m, w)` is close to the regular
  values.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Triangular
open SphericalLogEnergy.Sector.Stationarity

theorem spacing_pos : 0 < spacing := by unfold spacing; positivity
theorem inr_pos : 0 < inradius := by have := spacing_pos; unfold inradius; positivity
theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity
theorem clip_lt : clipRadius < spacing := clip_below_spacing

theorem spacing_sq : spacing ^ 2 = 3 * clipRadius ^ 2 := by
  rw [spacing, Real.sq_sqrt (by positivity), clipRadius_sq, radiusSq]
  field_simp

theorem inr_sq : inradius ^ 2 = 3 / 4 * clipRadius ^ 2 := by
  have := spacing_sq
  unfold inradius; rw [div_pow, this]; ring

theorem clip_bds : 0.6204 ≤ clipRadius ∧ clipRadius ≤ 0.62041 := by
  have := radius_enclosure; constructor <;> linarith

theorem inr_bds : 0.5372 ≤ inradius ∧ inradius ≤ 0.5374 := by
  have h := clip_bds
  have h1 := inr_sq
  have h0 := inr_pos
  constructor <;> nlinarith

theorem spacing_eq : spacing = 2 * inradius := by unfold inradius; ring

theorem spacing_bds : 1.0744 ≤ spacing ∧ spacing ≤ 1.0748 := by
  have := inr_bds; rw [spacing_eq]; constructor <;> linarith

/-! ## Compactness -/

theorem compact_modulus {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) {f h : E → ℝ}
    (hf : ContinuousOn f K) (hh : ContinuousOn h K) (h0 : ∀ x ∈ K, h x ≤ 0 → f x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ x ∈ K, h x ≤ κ → |f x| < η := by
  by_cases hne : (K ∩ (fun x => |f x|) ⁻¹' Ici η).Nonempty
  · have hf' : ContinuousOn (fun x => |f x|) K := hf.abs
    have hc : IsCompact (K ∩ (fun x => |f x|) ⁻¹' Ici η) := by
      obtain ⟨u, hu, he⟩ := (continuousOn_iff_isClosed.1 hf') (Ici η) isClosed_Ici
      rw [inter_comm, he, inter_comm]
      exact hK.inter_right hu
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne (hh.mono inter_subset_left)
    have hpos : 0 < h x := by
      by_contra hc
      have h1 := h0 x hx.1 (not_lt.1 hc)
      have h2 : η ≤ |f x| := hx.2
      rw [h1, abs_zero] at h2; linarith
    refine ⟨h x / 2, by positivity, fun y hy hyh => ?_⟩
    by_contra hc
    have : h x ≤ h y := hmin ⟨hy, not_lt.1 hc⟩
    linarith
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    by_contra hc
    exact hne ⟨y, hy, not_lt.1 hc⟩

/-! ## The lattice potential near the pole -/

/-- `H + log |z|`, without the pole. -/
def Hr (z : ℂ) : ℝ := etaConstant + π * ‖z‖ ^ 2 / 2 + (harmonicField z).re

theorem theta_eq_Hr {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < spacing) : thetaPotential z = Hr z - log ‖z‖ := by
  rw [stationarity_potential_series hz h0, Hr]; ring

theorem not_lattice {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < spacing) : z ∉ Triangular.lattice := fun h =>
  absurd (spacing_le_norm_of_lattice h h0) (not_le.2 hz)

theorem lattice_mul_tau {z : ℂ} (hz : z ∈ Triangular.lattice) : tau * z ∈ Triangular.lattice := by
  obtain ⟨i, j, rfl⟩ := hz
  refine ⟨-j, i + j, ?_⟩
  push_cast
  linear_combination ((spacing : ℂ) * j) * tau_sq

theorem theta_conj {z : ℂ} (hz : z ∉ Triangular.lattice) : thetaPotential (conj z) = thetaPotential z := by
  have ht6 : tau ^ 3 = -1 := by linear_combination (tau + 1) * tau_sq
  have r1 : ∀ {w : ℂ}, w ∉ Triangular.lattice → tau * w ∉ Triangular.lattice := fun {w} hw h => hw (by
    have h1 := lattice_mul_tau (lattice_mul_tau (lattice_mul_tau (lattice_mul_tau (lattice_mul_tau h))))
    have e : tau * (tau * (tau * (tau * (tau * (tau * w))))) = w := by linear_combination (tau ^ 3 - 1) * w * ht6
    rwa [e] at h1)
  have h1 := thetaPotential_rotate hz
  have h2 := thetaPotential_rotate (r1 hz)
  have h3 := thetaPotential_rotate (r1 (r1 hz))
  have e : tau * (tau * (tau * z)) = -z := by linear_combination z * ht6
  rw [e, h2, h1] at h3
  rw [← h3, ← thetaPotential_reflect_vertical]
  simp

/-- The potential in terms of the distance `r` and the cosine `c`. -/
def Hc (r c : ℝ) : ℝ := thetaPotential ((r : ℂ) * ((c : ℂ) + (√(1 - c ^ 2) : ℂ) * Complex.I))

theorem norm_dir {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : ‖(c : ℂ) + (√(1 - c ^ 2) : ℂ) * Complex.I‖ = 1 := by
  have h : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  rw [Complex.norm_add_mul_I, Real.sq_sqrt h]; simp

theorem theta_eq_Hc {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < spacing) : thetaPotential z = Hc ‖z‖ (z.re / ‖z‖) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hs : √(1 - (z.re / ‖z‖) ^ 2) = |z.im| / ‖z‖ := by
    have e : 1 - (z.re / ‖z‖) ^ 2 = (|z.im| / ‖z‖) ^ 2 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      rw [div_pow, div_pow, sq_abs]; field_simp; linarith
    rw [e, Real.sqrt_sq (by positivity)]
  unfold Hc
  rw [hs]
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]
    congr 1
    push_cast; field_simp
    exact (Complex.re_add_im z).symm
  · rw [abs_of_nonpos h, ← theta_conj (not_lattice h0 hz)]
    congr 1
    push_cast; field_simp
    apply Complex.ext <;> simp

theorem hf_cont : ContinuousOn harmonicField (ball 0 spacing) := fun _ hz =>
  (stationarity_field_analytic (mem_ball_zero_iff.1 hz)).continuousAt.continuousWithinAt

theorem theta_cont {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < spacing) : ContinuousAt thetaPotential z :=
  (Paper3.SqrtUpper.H.hasFDerivAt_thetaPotential h0 hz).continuousAt

theorem Hc_cont : ContinuousOn (fun p : ℝ × ℝ => Hc p.1 p.2) (Icc (1 / 100) 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨r, c⟩ ⟨hr, hc⟩
  have hs := spacing_bds
  have hn : ‖(r : ℂ) * ((c : ℂ) + (√(1 - c ^ 2) : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, norm_dir hc, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  refine ContinuousAt.continuousWithinAt ?_
  unfold Hc
  refine ContinuousAt.comp (g := thetaPotential)
    (f := fun p : ℝ × ℝ => (p.1 : ℂ) * ((p.2 : ℂ) + (√(1 - p.2 ^ 2) : ℂ) * Complex.I)) (x := (r, c)) (theta_cont ?_ ?_) ?_
  · rw [← norm_pos_iff, hn]; linarith [hr.1]
  · rw [hn]; linarith [hr.2]
  · fun_prop

/-- Uniform continuity of `Hc`. -/
theorem Hc_uc {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∀ r r' c c' : ℝ, r ∈ Icc (1 / 100 : ℝ) 1 → r' ∈ Icc (1 / 100 : ℝ) 1 →
    c ∈ Icc (-1 : ℝ) 1 → c' ∈ Icc (-1 : ℝ) 1 → |r - r'| ≤ κ → |c - c'| ≤ κ → |Hc r c - Hc r' c'| < η := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous Hc_cont
  obtain ⟨κ, hκ, h⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  refine ⟨κ / 2, by positivity, fun r r' c c' hr hr' hc hc' h1 h2 => ?_⟩
  have := h (r, c) ⟨hr, hc⟩ (r', c') ⟨hr', hc'⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith))
  rwa [Real.dist_eq] at this

theorem theta_polar {r θ : ℝ} (hr : 0 < r) (hs : r < spacing) : thetaPotential (polarPoint r θ) = Hc r (cos θ) := by
  have hn : ‖polarPoint r θ‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr)
  have h0 : polarPoint r θ ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hr)
  rw [theta_eq_Hc h0 (by rwa [hn]), hn]
  congr 1
  have : (polarPoint r θ).re = r * cos θ := by
    unfold polarPoint
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [this]; field_simp

theorem vertexValue_eq : vertexValue = Hc clipRadius (√3 / 2) := by
  unfold vertexValue
  rw [← vertex_polar, ← Real.cos_pi_div_six]
  exact theta_polar clip_pos clip_lt

theorem vertexTrace_eq {r : ℝ} (hr : 0 < r) (hs : r < spacing) : vertexTrace r = Hc r (√3 / 2) - vertexValue := by
  rw [← Real.cos_pi_div_six, ← theta_polar hr hs]; rfl

/-! ## The trial profile -/

/-- The domain of the profile near the regular values. -/
def KT : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | |p.1 - inradius| ≤ 1 / 100 ∧ |p.2.1| ≤ 1 / 100 ∧ |p.2.2.1 - π / 6| ≤ 1 / 100 ∧
    p.2.1 - p.2.2.1 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ p.2.1 + p.2.2.1 ∧ 1 / 100 ≤ p.2.2.2.1 ∧ p.2.2.2.1 ≤ 1 ∧
    p.2.2.2.1 * cos p.2.2.2.2 ≤ p.1 ∧ p.1 ≤ clipRadius * cos p.2.2.2.2}

theorem KT_compact : IsCompact KT := by
  have hc : IsClosed KT := by
    unfold KT
    simp only [setOf_and]
    refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_le (by fun_prop) (by fun_prop)))))))))
  refine IsCompact.of_isClosed_subset (s := Icc (-5) 5 ×ˢ Icc (-5) 5 ×ˢ Icc (-5) 5 ×ˢ Icc (-5) 5 ×ˢ Icc (-5) 5)
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))) hc ?_
  rintro ⟨d, m, w, r, θ⟩ ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
  have hi := inr_bds
  have hp := pi_lt_d2
  have hp' := pi_gt_d2
  dsimp only at *
  rw [abs_le] at h1 h2 h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

theorem harmonicField_polar_cont {E : Type*} [TopologicalSpace E] {K : Set E} {r t : E → ℝ} (hr : ContinuousOn r K)
    (ht : ContinuousOn t K) (h0 : ∀ x ∈ K, 0 ≤ r x) (hs : ∀ x ∈ K, r x < spacing) :
    ContinuousOn (fun x => (harmonicField (polarPoint (r x) (t x))).re) K := by
  refine Complex.continuous_re.comp_continuousOn (hf_cont.comp ?_ fun x hx => ?_)
  · unfold polarPoint; fun_prop
  · rw [mem_ball_zero_iff, polarPoint_norm, abs_of_nonneg (h0 x hx)]; exact hs x hx

theorem trial_close {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∀ d m w r θ : ℝ, |d - inradius| ≤ κ → |m| ≤ κ →
    |w - π / 6| ≤ κ → θ ∈ Icc (m - w) (m + w) → 1 / 100 ≤ r → 0 < cos θ → r ≤ sectorLength d θ →
    sectorLength d θ ≤ clipRadius → |trial d m w r θ - (Hc r (cos θ) - vertexValue)| < η := by
  let L : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p => p.1 / cos p.2.2.2.2
  let hm : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ → ℝ := fun p r => (1 - (6 * p.2.2.1 / π) ^ 2) * (harmonicField (polarPoint r (π / 6))).re +
      (6 * p.2.2.1 / π) ^ 2 * (harmonicField (polarPoint r (π * ((p.2.2.2.2 - p.2.1) / p.2.2.1) / 6))).re
  let G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p => singularRadial p.2.2.2.1 + (coreShift + hm p p.2.2.2.1 +
    (p.2.2.2.1 / L p) ^ 2 * (edgeTrace (L p) - singularRadial (L p) - coreShift - hm p (L p)))
  have hi := inr_bds
  have hcl := clip_bds
  have hsp := spacing_bds
  have hKT : ∀ p ∈ KT, 0 < cos p.2.2.2.2 ∧ p.2.2.2.1 ≤ L p ∧ L p ≤ clipRadius ∧ 1 / 2 ≤ p.2.2.1 ∧ 0 < p.2.2.2.1 := by
    rintro ⟨d, m, w, r, θ⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    dsimp only at *
    rw [abs_le] at h1 h3
    have hc : 0 < cos θ := by
      have : 0 < clipRadius * cos θ := by linarith
      exact (pos_iff_pos_of_mul_pos this).1 clip_pos
    refine ⟨hc, (le_div_iff₀ hc).2 h8, (div_le_iff₀ hc).2 h9, by linarith [pi_gt_d2], by linarith⟩
  have hcos : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => cos p.2.2.2.2) KT := by fun_prop
  have hL : ContinuousOn L KT := continuousOn_fst.div hcos fun p hp => (hKT p hp).1.ne'
  have hr : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1) KT := by fun_prop
  have hu : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => π * ((p.2.2.2.2 - p.2.1) / p.2.2.1) / 6) KT := by
    have h : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.2.2.2.2 - p.2.1) / p.2.2.1) KT :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => by have := (hKT p hp).2.2.2.1; linarith
    exact (continuousOn_const.mul h).div_const 6
  have hhm : ∀ ρ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ, ContinuousOn ρ KT → (∀ p ∈ KT, 0 ≤ ρ p) → (∀ p ∈ KT, ρ p < spacing) →
      ContinuousOn (fun p => hm p (ρ p)) KT := fun ρ hρ h0 h1 => by
    refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) (ContinuousOn.mul (by fun_prop) ?_)
    · exact harmonicField_polar_cont hρ continuousOn_const h0 h1
    · exact harmonicField_polar_cont hρ hu h0 h1
  have hsing : ∀ ρ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ, ContinuousOn ρ KT → (∀ p ∈ KT, 0 < ρ p) →
      ContinuousOn (fun p => singularRadial (ρ p)) KT := fun ρ hρ h0 => by
    unfold singularRadial
    exact ((hρ.log fun p hp => (h0 p hp).ne').neg).add ((continuousOn_const.mul (hρ.pow 2)).div_const 2)
  have hG : ContinuousOn G KT := by
    have hLp : ∀ p ∈ KT, 0 < L p := fun p hp => (hKT p hp).2.2.2.2.trans_le (hKT p hp).2.1
    refine (hsing _ hr fun p hp => (hKT p hp).2.2.2.2).add ((continuousOn_const.add
      (hhm _ hr (fun p hp => (hKT p hp).2.2.2.2.le) fun p hp => ?_)).add (((hr.div hL fun p hp => (hLp p hp).ne').pow 2).mul
      (((ContinuousOn.sub ?_ (hsing _ hL hLp)).sub continuousOn_const).sub
        (hhm _ hL (fun p hp => (hLp p hp).le) fun p hp => (hKT p hp).2.2.1.trans_lt clip_lt))))
    · exact ((hKT p hp).2.1.trans (hKT p hp).2.2.1).trans_lt clip_lt
    · exact fun p hp => ((edgeTrace_smoothAt (hLp p hp) ((hKT p hp).2.2.1.trans_lt clip_lt)).continuousAt).comp_continuousWithinAt
        (hL p hp)
  have hGt : ∀ p ∈ KT, G p = trial p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hKT p hp
    have e : ∀ ρ, 0 ≤ ρ → ρ ≤ clipRadius → hm p ρ = harmonics ρ ((p.2.2.2.2 - p.2.1) / p.2.2.1) p.2.2.1 := fun ρ h0 h1 => by
      rw [harmonics_polar (by rwa [abs_of_nonneg h0])]
    simp only [G, trial, trialRegular]
    rw [e _ h5.le (h2.trans h3), e _ (h5.le.trans h2) h3]
    rfl
  have hD : ContinuousOn (fun p => G p - (Hc p.2.2.2.1 (cos p.2.2.2.2) - vertexValue)) KT := by
    refine hG.sub (ContinuousOn.sub ?_ continuousOn_const)
    refine Hc_cont.comp (f := fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.2.2.2.1, cos p.2.2.2.2)) (hr.prodMk hcos) ?_
    rintro ⟨d, m, w, r, θ⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h6, h7⟩, neg_one_le_cos _, cos_le_one _⟩
  obtain ⟨κ, hκ, h⟩ := compact_modulus KT_compact hD
    (h := fun p => |p.1 - inradius| + |p.2.1| + |p.2.2.1 - π / 6|) (by fun_prop) (by
      rintro ⟨d, m, w, r, θ⟩ hp h0
      obtain ⟨g1, g2, g3, g4, g5⟩ := hKT _ hp
      have a1 := abs_nonneg (d - inradius)
      have a2 := abs_nonneg m
      have a3 := abs_nonneg (w - π / 6)
      dsimp only at h0 g1 g2 g3 g4 g5 ⊢
      have b1 : d = inradius := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
      have b2 : m = 0 := abs_eq_zero.1 (by linarith)
      have b3 : w = π / 6 := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
      rw [hGt _ hp]
      dsimp only
      subst b1 b2 b3
      obtain ⟨-, -, -, h4, h5, -⟩ := hp
      dsimp only at h4 h5
      rw [reference_trial_eq_lattice ⟨by linarith, by linarith⟩ g5 g2, theta_polar g5 ((g2.trans g3).trans_lt clip_lt), sub_self]) hη
  refine ⟨min (κ / 3) (1 / 100), by positivity, fun d m w r θ h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  have k1 := min_le_left (κ / 3) (1 / 100)
  have k2 := min_le_right (κ / 3) (1 / 100)
  have hp : (d, m, w, r, θ) ∈ KT := ⟨h1.trans k2, h2.trans k2, h3.trans k2, h4.1, h4.2, h5,
    (h7.trans h8).trans (by linarith), (le_div_iff₀ h6).1 h7, (div_le_iff₀ h6).1 h8⟩
  have := h _ hp (by dsimp only; linarith)
  rwa [hGt _ hp] at this

end Paper3.SqrtLimit.X.ExcAux
