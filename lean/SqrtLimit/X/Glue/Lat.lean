import SqrtLimit.X.Glue.Trial
import SqrtLimit.X.CutsTurn
import SqrtLimit.U.FlatBlocks

/-!
# Node X7, part 4: hexagons of a turned lattice

The hexagon `hexCell α l` with the field `Ef (rot α) l` of node U: covering, null overlaps, bounds, the weak identity
(`hex_wk`), the energy identity for an arbitrary Lipschitz trial potential (`hex_energy`), and the local form
`latZ = B + pol (1/10) (· − l)` with `B` Lipschitz (`exists_local`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open Real hiding lattice
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

open SphericalLogEnergy SphericalLogEnergy.Triangular
open SphericalLogEnergy.Sector
open SphericalLogEnergy.Sector.Stationarity
open Paper3.SqrtUpper (rhoOf hexAt triLattice eHex)
open Paper3.SqrtUpper.H (gradH hasFDerivAt_thetaPotential norm_lt_spacing_of_mem_hex exists_gradH_bound)
open Paper3.SqrtUpper.P1 (latPt)
open Paper3.SqrtUpper.C (inradius_pos spacing_pos)
open U.Flat

theorem spacing_le : spacing ≤ 1.075 := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have h1 : 1.732 ≤ √3 := by nlinarith
  unfold spacing
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ h3']
  nlinarith

theorem spacing_ge : 1 ≤ spacing := by
  have := rhoOf_one_bounds.1; rwa [X.rhoOf_one] at this

theorem hexCell_eq (α : ℝ) (l : ℂ) : hexCell α l = Hx (rot α) l := by
  ext z
  have h : (Complex.exp (-(α * Complex.I)) * (z - l) - 0) / ((√1 : ℝ) : ℂ) = (z - l) / rot α := by
    rw [Real.sqrt_one, Complex.ofReal_one, div_one, sub_zero, Complex.exp_neg, rot, div_eq_inv_mul]
  change _ ∈ referenceHexagon ↔ _ ∈ referenceHexagon
  rw [h]

theorem mem_Lat {α : ℝ} {o l : ℂ} : l ∈ Lat α o ↔ ∃ k m : ℤ, l = o + rot α * latPt 1 k m := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, m, rfl⟩ := (triLattice_iff p).1 hp
    exact ⟨k, m, rfl⟩
  · rintro ⟨k, m, rfl⟩
    exact ⟨_, (triLattice_iff _).2 ⟨k, m, rfl⟩, rfl⟩

theorem hexCell_shift (α : ℝ) (o l w : ℂ) : w ∈ hexCell α (o + l) ↔ w - o ∈ Hx (rot α) l := by
  rw [hexCell_eq]; change (w - (o + l)) / rot α ∈ referenceHexagon ↔ (w - o - l) / rot α ∈ referenceHexagon
  rw [sub_add_eq_sub_sub]

theorem measurableSet_hexCell (α : ℝ) (l : ℂ) : MeasurableSet (hexCell α l) := by rw [hexCell_eq]; exact Hx_meas _ _

theorem isCompact_hexCell (α : ℝ) (l : ℂ) : IsCompact (hexCell α l) := by rw [hexCell_eq]; exact Hx_compact (rot_ne α)

theorem hexCell_norm {α : ℝ} {l w : ℂ} (h : w ∈ hexCell α l) : ‖w - l‖ ≤ 0.86 := by
  rw [hexCell_eq] at h
  have h1 := Hx_norm (rot_ne α) h
  rw [norm_rot, mul_one] at h1
  have := spacing_le
  linarith

theorem ball_sub_hexCell (α : ℝ) (l : ℂ) : ball l (1 / 2) ⊆ hexCell α l := by
  rw [hexCell_eq]
  refine (ball_subset_ball ?_).trans (Hx_ball (rot_ne α))
  rw [norm_rot, one_mul]; unfold inradius
  have := spacing_ge; linarith

theorem volume_hexCell (α : ℝ) (l : ℂ) : volume.real (hexCell α l) = 1 := by
  have h := integral_Hx (rot_ne α) (q := l) fun _ => (1 : ℝ)
  rw [← hexCell_eq] at h
  simpa [norm_rot, Paper3.SqrtUpper.C.volume_referenceHexagon] using h

/-- The hexagons cover the plane. -/
theorem exists_hexCell (α : ℝ) (o w : ℂ) : ∃ l ∈ Lat α o, w ∈ hexCell α l := by
  obtain ⟨k, m, h⟩ := exists_cell α (w - o)
  exact ⟨_, mem_Lat.2 ⟨k, m, rfl⟩, (hexCell_shift _ _ _ _).2 h⟩

theorem hexCell_near {α : ℝ} {o l l' w : ℂ} (hl : l ∈ Lat α o) (hl' : l' ∈ Lat α o) (h : ‖w - l‖ < 1 / 2)
    (hw : w ∈ hexCell α l') : l = l' := by
  obtain ⟨k, m, rfl⟩ := mem_Lat.1 hl
  obtain ⟨k', m', rfl⟩ := mem_Lat.1 hl'
  rw [hexCell_shift] at hw
  have h1 : ‖w - o - rot α * latPt 1 k m‖ < inradius := by
    rw [← sub_add_eq_sub_sub]; unfold inradius
    have := spacing_ge; linarith
  rw [cell_near h1 hw]

theorem lat_sep {α : ℝ} {o l l' : ℂ} (hl : l ∈ Lat α o) (hl' : l' ∈ Lat α o) (h : ‖l - l'‖ < 1 / 2) : l = l' :=
  (hexCell_near hl' hl h (ball_sub_hexCell α l (mem_ball_self (by norm_num)))).symm

theorem hexCell_null {α : ℝ} {o l l' : ℂ} (hl : l ∈ Lat α o) (hl' : l' ∈ Lat α o) (h : l ≠ l') :
    volume (hexCell α l ∩ hexCell α l') = 0 := by
  obtain ⟨k, m, rfl⟩ := mem_Lat.1 hl
  obtain ⟨k', m', rfl⟩ := mem_Lat.1 hl'
  have h1 := cell_null (β := α) (k := k) (l := m) (k' := k') (l' := m') fun h' => h (by rw [h'])
  have e : hexCell α (o + rot α * latPt 1 k m) ∩ hexCell α (o + rot α * latPt 1 k' m') =
      (fun w => w - o) ⁻¹' (Hx (rot α) (rot α * latPt 1 k m) ∩ Hx (rot α) (rot α * latPt 1 k' m')) := by
    ext w; simp only [mem_inter_iff, hexCell_shift, mem_preimage]
  rw [e, (measurePreserving_sub_right volume o).measure_preimage]
  · exact h1
  · exact ((Hx_meas _ _).inter (Hx_meas _ _)).nullMeasurableSet

/-! ## The potential -/

theorem theta_period {p z : ℂ} (hp : p ∈ lattice) (hz : z ∉ lattice) : thetaPotential (z + p) = thetaPotential z := by
  have hU : IsOpen latticeᶜ := CutsAux.isClosed_lattice.isOpen_compl
  have hadd {x : ℂ} (hx : x ∉ lattice) : x + p ∉ lattice := by
    rintro ⟨k, m, h⟩
    obtain ⟨k', m', h'⟩ := hp
    exact hx ⟨k - k', m - m', by push_cast; linear_combination h - h'⟩
  have hc : ContinuousOn thetaPotential latticeᶜ := by
    intro x hx
    have h0 : thetaRatio x ≠ 0 := fun h => hx ((thetaRatio_zero_iff x).1 h)
    refine ContinuousAt.continuousWithinAt ?_
    unfold thetaPotential
    exact ((thetaRatio_differentiable.continuous.continuousAt.norm).log (norm_ne_zero_iff.2 h0)).neg.add
      (by fun_prop)
  have h1 : ContinuousOn (fun z => thetaPotential (z + p)) latticeᶜ :=
    hc.comp (by fun_prop) fun x hx => hadd hx
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae (thetaPotential_ae_period hp)) hU h1 hc hz

theorem not_mem_lattice {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < spacing) : z ∉ lattice := by
  intro hz
  have h1 : (0 : ℂ) ∈ lattice := ⟨0, 0, by simp⟩
  have key : ∀ x : ℂ, x ∈ lattice → x ∈ Lat 0 0 := fun x hx =>
    ⟨x, by rwa [CutsAux.triLattice_eq], by simp⟩
  obtain ⟨k, m, rfl⟩ := hz
  have h2 : ‖(spacing : ℂ) * ((k : ℂ) + (m : ℂ) * tau)‖ ^ 2 = spacing ^ 2 * (k ^ 2 + k * m + m ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Paper3.SqrtUpper.P1.latU_re, Paper3.SqrtUpper.P1.latU_im]
    have := Paper3.SqrtUpper.P1.sqrt3_sq
    nlinarith [this]
  have hs := spacing_pos
  have h3 : (1 : ℤ) ≤ k ^ 2 + k * m + m ^ 2 := by
    by_contra hc
    have h4 : k ^ 2 + k * m + m ^ 2 = 0 := by
      have : 0 ≤ k ^ 2 + k * m + m ^ 2 := by nlinarith [sq_nonneg (k + m), sq_nonneg k, sq_nonneg m]
      omega
    have hk : k = 0 := by nlinarith [sq_nonneg (k + 2 * m), sq_nonneg k]
    have hm : m = 0 := by rw [hk] at h4; nlinarith
    exact h0 (by rw [hk, hm]; simp)
  have h4 : (1 : ℝ) ≤ k ^ 2 + k * m + m ^ 2 := by exact_mod_cast h3
  have h5 : ‖(spacing : ℂ) * ((k : ℂ) + (m : ℂ) * tau)‖ ^ 2 < spacing ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [h2] at h5
  nlinarith [sq_nonneg spacing, mul_le_mul_of_nonneg_left h4 (sq_nonneg spacing)]

/-- The coordinate of `w` relative to the lattice point `l`. -/
theorem coord_eq {α : ℝ} {o l : ℂ} (hl : l ∈ Lat α o) (w : ℂ) : ∃ p ∈ lattice,
    Complex.exp (-(α * Complex.I)) * (w - o) = (w - l) / rot α + p := by
  obtain ⟨p, hp, rfl⟩ := hl
  refine ⟨p, by rwa [CutsAux.triLattice_eq] at hp, ?_⟩
  have h := rot_ne α
  rw [Complex.exp_neg]
  change (rot α)⁻¹ * _ = (w - (o + rot α * p)) / rot α + p
  field_simp; ring

theorem norm_coord (α : ℝ) (x : ℂ) : ‖x / rot α‖ = ‖x‖ := by rw [norm_div, norm_rot, div_one]

theorem latZ_eq {α : ℝ} {o l w : ℂ} (hl : l ∈ Lat α o) (hw : w ≠ l) (h : ‖w - l‖ < spacing) :
    latZ α o w = thetaPotential ((w - l) / rot α) - Sector.vertexValue := by
  obtain ⟨p, hp, e⟩ := coord_eq hl w
  rw [latZ, e, theta_period hp]
  exact not_mem_lattice (div_ne_zero (sub_ne_zero.2 hw) (rot_ne α)) (by rwa [norm_coord])

theorem gradient_theta {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < spacing) : gradient thetaPotential z = gradH z := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_thetaPotential h0 h

/-- `latE` is the field `Ef` of the hexagon. -/
theorem latE_eq {α : ℝ} {o l w : ℂ} (hl : l ∈ Lat α o) (hw : w ≠ l) (h : ‖w - l‖ < spacing) :
    latE α o w = Ef (rot α) l w := by
  obtain ⟨p, hp, e⟩ := coord_eq hl w
  have hx0 : (w - l) / rot α ≠ 0 := div_ne_zero (sub_ne_zero.2 hw) (rot_ne α)
  have hx1 : ‖(w - l) / rot α‖ < spacing := by rwa [norm_coord]
  have hxl := not_mem_lattice hx0 hx1
  have h1 : gradient thetaPotential ((w - l) / rot α + p) = gradH ((w - l) / rot α) := by
    rw [← gradient_theta hx0 hx1]
    have h2 : (fun z => thetaPotential (z + p)) =ᶠ[𝓝 ((w - l) / rot α)] thetaPotential := by
      filter_upwards [CutsAux.isClosed_lattice.isOpen_compl.mem_nhds hxl] with z hz using theta_period hp hz
    rw [← gradient_congr_nhds h2]
    unfold gradient
    rw [fderiv_comp_add_right]
  rw [latE, e, h1, Ef]
  have h3 : conj (rot α) = (rot α)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_rot]; simp
  rw [h3, div_inv_eq_mul, mul_comm]; rfl

theorem latE_eq_of_mem {α : ℝ} {o l w : ℂ} (hl : l ∈ Lat α o) (hw : w ≠ l) (h : w ∈ hexCell α l) :
    latE α o w = Ef (rot α) l w := latE_eq hl hw ((hexCell_norm h).trans_lt (by linarith [spacing_ge]))

/-- `|∇H| ≤ C/|w − l|` on the hexagon of `l`. -/
theorem exists_Ef_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (l w : ℂ), w ∈ hexCell α l → w ≠ l →
    ‖Ef (rot α) l w‖ ≤ C / ‖w - l‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  exact ⟨C, hC0, fun α l w hw hne => Ef_bound (rot_ne α) hC (by rwa [← hexCell_eq]) hne⟩

/-- `|∇H| ≤ C` off the balls around the lattice points. -/
theorem exists_latE_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (o w : ℂ), (∀ l ∈ Lat α o, 1 / 10 ≤ ‖w - l‖) →
    ‖latE α o w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_Ef_bound
  refine ⟨C / (1 / 10), by positivity, fun α o w h => ?_⟩
  obtain ⟨l, hl, hw⟩ := exists_hexCell α o w
  have h1 := h l hl
  have hne : w ≠ l := fun h' => by rw [h', sub_self, norm_zero] at h1; norm_num at h1
  rw [latE_eq_of_mem hl hne hw]
  exact (hC α l w hw hne).trans (div_le_div_of_nonneg_left hC0 (by norm_num) h1)

/-- **The local form of the potential.** -/
theorem exists_local : ∃ C : ℝ≥0, ∀ (α : ℝ) (o : ℂ), ∀ l ∈ Lat α o, ∃ B : ℂ → ℝ, LipschitzWith C B ∧ (∀ w, |B w| ≤ C) ∧
    ∀ w, w ≠ l → ‖w - l‖ < 3 / 10 → latZ α o w = B w + pol (1 / 10) (w - l) := by
  -- the smooth part
  set S : ℂ → ℝ := fun y => π / 2 * ‖y‖ ^ 2 + (harmonicField y).re with hS
  have hs1 := spacing_ge
  have hSd : ∀ y ∈ closedBall (0 : ℂ) (3 / 10), ContDiffAt ℝ 1 S y := by
    intro y hy
    have hy1 : ‖y‖ < spacing := by rw [mem_closedBall_zero_iff] at hy; linarith
    have h1 : ContDiffAt ℝ 1 harmonicField y := ((stationarity_field_analytic hy1).contDiffAt (n := 1)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun y => (harmonicField y).re) y := Complex.reCLM.contDiff.contDiffAt.comp y h1
    exact (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).add h2
  have hcomp : IsCompact (closedBall (0 : ℂ) (3 / 10)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fderiv ℝ S) fun y hy =>
    ((hSd y hy).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hSL : LipschitzOnWith M.toNNReal S (closedBall 0 (3 / 10)) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (hSd y hy).differentiableAt one_ne_zero) fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (hM y hy).trans (Real.le_coe_toNNReal M)
  obtain ⟨g, hg, hgS⟩ := hSL.extend_real
  obtain ⟨M', hM'⟩ := hcomp.exists_bound_of_continuousOn (f := g) hg.continuous.continuousOn
  set c : ℝ := etaConstant - Sector.vertexValue
  -- cut off at infinity
  set k : ℂ → ℝ := fun y => c - ell (1 / 10) y + g y with hk
  have hkL : LipschitzWith (0 + ((1 / 10 : ℝ)⁻¹).toNNReal + M.toNNReal) k := by
    have h1 : LipschitzWith ((1 / 10 : ℝ)⁻¹).toNNReal fun y : ℂ => ell (1 / 10) y := by
      simpa using ell_lipschitz (a := 1 / 10) (by norm_num) 0
    exact ((LipschitzWith.const c).sub h1).add hg
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn (f := k) hkL.continuous.continuousOn
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 (mem_closedBall_self (by norm_num)))
  set K : ℝ≥0 := 0 + ((1 / 10 : ℝ)⁻¹).toNNReal + M.toNNReal + M2.toNNReal
  have hKM : M2 ≤ K := (Real.le_coe_toNNReal M2).trans (by exact_mod_cast le_add_of_nonneg_left (zero_le))
  refine ⟨K, fun α o l hl => ⟨fun w => max (-M2) (min M2 (k ((w - l) / rot α))), ?_, fun w => ?_, fun w hw h => ?_⟩⟩
  · have h1 : LipschitzWith 1 fun w : ℂ => (w - l) / rot α := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [dist_eq_norm, dist_eq_norm, ← sub_div, norm_coord]; simp
    have h2 : LipschitzWith K fun w => k ((w - l) / rot α) := by
      have := hkL.comp h1
      rw [mul_one] at this
      exact this.weaken (le_add_of_nonneg_right zero_le)
    exact (h2.const_min M2).const_max (-M2)
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (-M2) (min M2 (k ((w - l) / rot α)))]
    · exact max_le (by linarith) ((min_le_left _ _).trans hKM)
  · set y := (w - l) / rot α with hy
    have hyn : ‖y‖ = ‖w - l‖ := norm_coord _ _
    have hy0 : y ≠ 0 := div_ne_zero (sub_ne_zero.2 hw) (rot_ne α)
    have hyb : y ∈ closedBall (0 : ℂ) (3 / 10) := by rw [mem_closedBall_zero_iff, hyn]; exact h.le
    have h1 := hM2 y hyb
    rw [Real.norm_eq_abs, abs_le] at h1
    change _ = max (-M2) (min M2 (k y)) + _
    rw [latZ_eq hl hw (by linarith), ← hy, max_eq_right (le_min (by linarith [h1.1, h1.2]) h1.1), min_eq_right h1.2,
      stationarity_potential_series (by rw [hyn]; linarith) hy0, hk]
    have h2 : g y = S y := (hgS hyb).symm
    simp only [h2, hS, pol, ell, hyn, c]
    ring

theorem hasGradientAt_latZ {α : ℝ} {o l w : ℂ} (hl : l ∈ Lat α o) (hw : w ≠ l) (h : ‖w - l‖ < spacing) :
    HasGradientAt (latZ α o) (latE α o w) w := by
  rw [latE_eq hl hw h, hasGradientAt_iff_hasFDerivAt]
  have hy0 : (w - l) / rot α ≠ 0 := div_ne_zero (sub_ne_zero.2 hw) (rot_ne α)
  have h1 : HasFDerivAt (fun w : ℂ => (w - l) / rot α) (ContinuousLinearMap.mul ℝ ℂ (rot α)⁻¹) w := by
    have := ((ContinuousLinearMap.mul ℝ ℂ (rot α)⁻¹).hasFDerivAt (x := w - l)).comp w
      ((hasFDerivAt_id w).sub_const l)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv (by ext; simp)
    simp only [Function.comp_apply, id, ContinuousLinearMap.mul_apply', div_eq_inv_mul]
  have h2 := ((hasFDerivAt_thetaPotential hy0 (by rwa [norm_coord])).comp w h1).sub_const Sector.vertexValue
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · have ho : IsOpen {v : ℂ | v ≠ l ∧ ‖v - l‖ < spacing} := 
      isOpen_ne.inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    filter_upwards [ho.mem_nhds ⟨hw, h⟩] with v hv
    exact latZ_eq hl hv.1 hv.2
  · ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, Ef]
    have h3 : conj (rot α) = (rot α)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_rot]; simp
    have h4 : conj (rot α)⁻¹ = rot α := by rw [← h3, Complex.conj_conj]
    simp only [Complex.inner, map_div₀, h3, h4]
    rw [div_eq_mul_inv]
    congr 1; ring

/-- The gradient of the local form. -/
theorem gradient_local {α : ℝ} {o l : ℂ} (hl : l ∈ Lat α o) {B : ℂ → ℝ} {C : ℝ≥0} (hB : LipschitzWith C B)
    (h : ∀ w, w ≠ l → ‖w - l‖ < 3 / 10 → latZ α o w = B w + pol (1 / 10) (w - l)) :
    ∀ᵐ w : ℂ, ‖w - l‖ < 3 / 10 → gradient B w = latE α o w - epol (1 / 10) l w := by
  filter_upwards [hB.ae_differentiableAt, ae_good {l} fun _ => 1 / 10] with w h1 h2 hw
  obtain ⟨h3, h4⟩ := h2 l (Finset.mem_singleton_self l)
  have ho : IsOpen {v : ℂ | v ≠ l ∧ ‖v - l‖ < 3 / 10} := 
      isOpen_ne.inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have e : latZ α o =ᶠ[𝓝 w] fun w => B w + pol (1 / 10) (w - l) := by
    filter_upwards [ho.mem_nhds ⟨h3, hw⟩] with v hv using h v hv.1 hv.2
  have g1 := hasGradientAt_latZ hl h3 (hw.trans_le (by linarith [spacing_ge]))
  have g2 := hasGradientAt_pol (a := 1 / 10) (by norm_num) h3 h4
  have g3 := gradient_congr_nhds e
  rw [g1.gradient, gradient_add' h1 (hasGradientAt_iff_hasFDerivAt.1 g2).differentiableAt, g2.gradient] at g3
  rw [g3]; ring

/-! ## The weak identity and the energy of one hexagon -/

/-- The field of the hexagon, `0` outside. -/
def hexE (α : ℝ) (l w : ℂ) : ℂ := (hexCell α l).indicator (Ef (rot α) l) w

theorem measurable_hexE (α : ℝ) (l : ℂ) : Measurable (hexE α l) :=
  (measurable_Ef _ _).indicator (measurableSet_hexCell α l)

theorem Ef_integrableOn (α : ℝ) (l : ℂ) : IntegrableOn (Ef (rot α) l) (hexCell α l) := by
  obtain ⟨C, hC0, hC⟩ := exists_Ef_bound
  refine ((integrableOn_inv (isCompact_hexCell α l).isBounded l).const_mul C).mono'
    (measurable_Ef _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_hexCell α l), ae_restrict_of_ae (Measure.ae_ne volume l)] with w h1 h2
  have := hC α l w h1 h2
  rwa [div_eq_mul_inv] at this

theorem hexE_integrable (α : ℝ) (l : ℂ) : Integrable (hexE α l) :=
  (integrable_indicator_iff (measurableSet_hexCell α l)).2 (Ef_integrableOn α l)

theorem hexInd_integrable (α : ℝ) (l : ℂ) (c : ℝ) : Integrable ((hexCell α l).indicator fun _ => c) :=
  (integrable_indicator_iff (measurableSet_hexCell α l)).2 (integrableOn_const (isCompact_hexCell α l).measure_lt_top.ne)

theorem hex_weak_C1 (α : ℝ) (l : ℂ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ w in hexCell α l, ⟪Ef (rot α) l w, gradient φ w⟫_ℝ = 2 * π * φ l - 2 * π * ∫ w in hexCell α l, φ w := by
  have e : ∀ z, ⟪Ef (rot α) l z, gradient φ z⟫_ℝ = fderiv ℝ φ z (Ef (rot α) l z) := fun z => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [e, hexCell_eq]
  rw [Hx_weak (rot_ne α) hφ, norm_rot]; simp

theorem hex_wk (α : ℝ) (l : ℂ) :
    Wk (hexE α l) {l} (fun _ => 2 * π) ((hexCell α l).indicator fun _ => 2 * π) := by
  refine wk_of_C1 (hexE_integrable α l) (hexInd_integrable α l _) fun φ hφ => ?_
  have e1 : ∀ w, ⟪hexE α l w, gradient φ w⟫_ℝ = (hexCell α l).indicator (fun w => ⟪Ef (rot α) l w, gradient φ w⟫_ℝ) w := by
    intro w
    by_cases h : w ∈ hexCell α l <;> simp [hexE, h]
  have e2 : ∀ w, (hexCell α l).indicator (fun _ => 2 * π) w * φ w = (hexCell α l).indicator (fun w => 2 * π * φ w) w := by
    intro w
    by_cases h : w ∈ hexCell α l <;> simp [h]
  simp only [e1, e2]
  rw [integral_indicator (measurableSet_hexCell α l), integral_indicator (measurableSet_hexCell α l), hex_weak_C1 α l hφ,
    integral_const_mul, Finset.sum_singleton]

/-- `Ef` has the pole `−(w − l)/|w − l|²`. -/
theorem Ef_pole' (α : ℝ) (l : ℂ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ hexCell α l, w ≠ l → ‖Ef (rot α) l w + polU l w‖ ≤ M := by
  obtain ⟨M, h0, h⟩ := Ef_pole (rot_ne α) l
  exact ⟨M, h0, fun w hw hne => h w (by rwa [← hexCell_eq]) hne⟩

/-- **The energy identity on one hexagon**, for every Lipschitz trial potential. -/
theorem hex_energy (α : ℝ) (l : ℂ) {Z : ℂ → ℝ} {M : ℝ≥0} (hZ : LipschitzWith M Z) {τ : ℝ}
    (h : HasTrial (hexCell α l) {l} {l} Z τ) :
    eHex = τ + (∫ w in hexCell α l, ‖Ef (rot α) l w - gradient (logPot {l} Z) w‖ ^ 2) / (2 * π) := by
  have h1 := identityStatement (hexCell α l) {l} (Ef (rot α) l) Z M τ (measurableSet_hexCell α l)
    (isCompact_hexCell α l).isBounded
    (fun p hp => ⟨1 / 2, by norm_num, by rw [Finset.mem_singleton.1 hp]; exact ball_sub_hexCell α l⟩)
    (measurable_Ef _ _).aestronglyMeasurable
    (fun η hη => by
      have := Ef_sq_integrable (q := l) (rot_ne α) hη
      simpa [hexCell_eq] using this)
    (by
      obtain ⟨M, -, hM⟩ := Ef_pole' α l
      exact ⟨1, one_pos, M, fun p hp z hz hne _ => by
        rw [Finset.mem_singleton.1 hp] at hne ⊢; exact hM z hz hne⟩)
    (fun φ hφ => by rw [hex_weak_C1 α l hφ, Finset.sum_singleton]) hZ h
  have h2 := Hx_energy (q := l) (rot_ne α)
  rw [norm_rot, Real.log_one, add_zero, ← hexCell_eq] at h2
  refine tendsto_nhds_unique (h2.congr fun η => ?_) h1
  simp

end Paper3.SqrtLimit.X.GlueAux
