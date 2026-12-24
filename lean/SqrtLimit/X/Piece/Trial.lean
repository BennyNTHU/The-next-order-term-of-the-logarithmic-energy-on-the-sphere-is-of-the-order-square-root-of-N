import SqrtLimit.X.Defs
import SqrtLimit.ExcessLocal
import SphericalCellSectorAction

/-!
# X1, part 1: the trial potential in the gnomonic coordinate, bounds uniform in the configuration

`z = −log r + (regular part)`. On every clipped cell of a separated configuration the regular part, its radial derivative
and `r⁻¹` times its angular derivative are bounded by an absolute constant (`ray_bounds`): the factor `6w/π` of Chandler's
harmonics compensates the narrow facets. Chandler's `straight_physical_bounds` is not enough (it loses `21/r`, `3/r`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector

theorem clip_pos : 0 < clipRadius := by linarith [radius_enclosure.1]
theorem clip_lt : clipRadius < 63 / 100 := by linarith [radius_enclosure.2]
theorem clip_gt : 62 / 100 < clipRadius := by linarith [radius_enclosure.1]

open private length_slope tan_bound inverse_length singular_slope from PhysicalTrialGradient

/-- The absolute constant of the bounds on rays. -/
def BT : ℝ := 11000

section Straight

variable {d m w r θ : ℝ}

theorem radial_regular (ha : Sector.Admissible d m w) (hw : 0 < w) (ht : θ ∈ Icc (m - w) (m + w)) (hr : 0 < r)
    (hrL : r ≤ sectorLength d θ) (hR : r < clipRadius) :
    |deriv (fun s => trial d m w s θ) r + 1 / r| ≤ BT := by
  let L := sectorLength d θ
  let δ := boundaryCorrection d m w θ
  have hL : 0 < L := hr.trans_le hrL
  have hx : |id r| < clipRadius := by simpa [abs_of_pos hr] using hR
  obtain ⟨v, hv, hvb⟩ := harmonics_curve_slope ha hw (hasDerivAt_id r) (hasDerivAt_const r θ) hx
  have vb : |v| ≤ 11 / clipRadius := by simpa using hvb
  have hh := (singular_slope hr).add (((hv.const_add coreShift).add ((((hasDerivAt_id r).div_const L).pow 2).mul_const δ)))
  have HH : deriv (fun s => trial d m w s θ) r = (-1 / r + π * r) + (v + 2 * r * δ / L ^ 2) := by
    apply hh.deriv.trans; dsimp; ring
  have hδ : |δ| ≤ 30 := boundaryCorrection_bound ha ht
  have hI := inverse_length ha ht
  have H : |2 * r * δ / L ^ 2| ≤ 790 * r := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) hr), abs_of_pos (sq_pos_of_pos hL), div_le_iff₀ (sq_pos_of_pos hL)]
    have hδ' := mul_le_mul_of_nonneg_left hδ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le)
    have hL' : (60 : ℝ) ≤ 790 * L ^ 2 := by linarith
    nlinarith only [hδ', mul_le_mul_of_nonneg_right hL' hr.le]
  have e : deriv (fun s => trial d m w s θ) r + 1 / r = π * r + (v + 2 * r * δ / L ^ 2) := by rw [HH]; ring
  have h2 : 11 / clipRadius ≤ 20 := by rw [div_le_iff₀ clip_pos]; linarith [clip_gt]
  have hr1 : r ≤ 1 := by linarith [clip_lt]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 := abs_add_le v (2 * r * δ / L ^ 2)
  have h4 : |π * r| ≤ 4 := by
    rw [abs_of_pos (by positivity)]; nlinarith [pi_lt_four, pi_pos]
  unfold BT; linarith

theorem angular_regular (ha : Sector.Admissible d m w) (hw : 0 < w) (ht : θ ∈ Icc (m - w) (m + w)) (hr : 0 < r)
    (hrL : r ≤ sectorLength d θ) (hR : sectorLength d θ < clipRadius) :
    |deriv (fun t => trial d m w r t) θ| ≤ BT * r := by
  let L := sectorLength d θ
  let T := tan θ
  let δ := boundaryCorrection d m w θ
  have hL : 0 < L := hr.trans_le hrL
  have hrR : |r| < clipRadius := by rw [abs_of_pos hr]; exact hrL.trans_lt hR
  obtain ⟨v, hv, hvb⟩ := harmonics_curve_slope ha hw (hasDerivAt_const θ r) (hasDerivAt_id θ) hrR
  have hi : |v| ≤ 4 * r := by
    change |v| ≤ (11 * |0| + (6 * w / π) * |r| * |1|) / clipRadius at hvb
    simp only [abs_zero, mul_zero, zero_add, abs_one, mul_one, abs_of_pos hr] at hvb
    refine hvb.trans ((div_le_iff₀ clip_pos).mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right (harmonic_width ha).2 hr.le
    nlinarith [clip_gt]
  obtain ⟨b, hb, hm⟩ := facetCorrection_slope ha hw ht hR
  have hc := length_slope (d := d) (sectorLength_bounds ha ht).1
  have hdiv := (hasDerivAt_const θ r).div hc hL.ne'
  have H := (((hv.const_add coreShift).add ((hdiv.pow 2).mul hb)).const_add (singularRadial r))
  have he : deriv (fun t => trial d m w r t) θ = v + r ^ 2 / L ^ 2 * (b - 2 * δ * T) := by
    apply H.deriv.trans
    dsimp [L, T, δ]
    field_simp [show sectorLength d θ ≠ 0 from hL.ne']
    ring
  have hI := inverse_length ha ht
  have h₁ : 500 ≤ 6300 * L ^ 2 := by linarith
  have hn : |r ^ 2 / L ^ 2 * (b - 2 * δ * T)| ≤ 6300 * r ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hL))]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add hi hn).trans ?_)
  have hr1 : r ≤ 1 := by linarith [clip_lt]
  unfold BT; nlinarith

theorem value_regular (ha : Sector.Admissible d m w) (ht : θ ∈ Icc (m - w) (m + w)) (hr : 0 < r)
    (hrL : r ≤ sectorLength d θ) : |trial d m w r θ + log r| ≤ BT := by
  let L := sectorLength d θ
  have hL : 0 < L := hr.trans_le hrL
  have hR := hrL.trans (sectorLength_bounds ha ht).2.2
  have ht' : (r / L) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg hr.le hL.le) ((div_le_one hL).mpr hrL)
  have hh := harmonics_value_bound ha (show |r| ≤ clipRadius by rwa [abs_of_pos hr]) ((θ - m) / w)
  have hb := mul_le_mul ht' (boundaryCorrection_bound ha ht) (abs_nonneg _) (by norm_num)
  have e : trial d m w r θ + log r = π * r ^ 2 / 2 + (coreShift + harmonics r ((θ - m) / w) w +
      (r / L) ^ 2 * boundaryCorrection d m w θ) := by
    have h0 : singularRadial r + log r = π * r ^ 2 / 2 := by unfold singularRadial; ring
    unfold trial trialRegular boundaryCorrection; simp only [L]; linear_combination h0
  rw [e]
  have hr1 : r ≤ 1 := by linarith [clip_lt]
  have h4 : |π * r ^ 2 / 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul pi_lt_four.le (pow_le_one₀ hr.le hr1 : r ^ 2 ≤ 1) (sq_nonneg r) (by norm_num)
    linarith
  have h := abs_add_le (coreShift + harmonics r ((θ - m) / w) w) ((r / L) ^ 2 * boundaryCorrection d m w θ)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (r / L))] at h
  refine (abs_add_le ..).trans ?_
  have h5 := abs_add_le coreShift (harmonics r ((θ - m) / w) w)
  have h6 := coarse_coreShift
  unfold BT; linarith

end Straight

theorem signed_regular {d m w r θ : ℝ} (ha : Sector.Admissible d |m| w) (hw : 0 < w) (ht : θ ∈ Icc (m - w) (m + w)) (hr : 0 < r)
    (hrL : r ≤ sectorLength d θ) (hL : sectorLength d θ < clipRadius) :
    |trial d m w r θ + log r| ≤ BT ∧ |deriv (fun s => trial d m w s θ) r + 1 / r| ≤ BT ∧
      |deriv (fun t => trial d m w r t) θ| ≤ BT * r := by
  by_cases hm : 0 ≤ m
  · rw [abs_of_nonneg hm] at ha
    exact ⟨value_regular ha ht hr hrL, radial_regular ha hw ht hr hrL (hrL.trans_lt hL),
      angular_regular ha hw ht hr hrL hL⟩
  rw [abs_of_neg (not_le.mp hm)] at ha
  have ht' : -θ ∈ Icc (-m - w) (-m + w) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have he (s t : ℝ) : trial d (-m) w s (-t) = trial d m w s t := by simp only [trial, trialRegular_reflect]
  have hleq : sectorLength d (-θ) = sectorLength d θ := by simp [sectorLength]
  have hA := value_regular ha ht' hr (hleq.symm ▸ hrL)
  have hR := radial_regular ha hw ht' hr (hleq.symm ▸ hrL) (hrL.trans_lt hL)
  have hT := angular_regular ha hw ht' hr (hleq.symm ▸ hrL) (hleq.symm ▸ hL)
  have heθ : (fun t => trial d (-m) w r t) = fun t => trial d m w r (-t) := funext (fun t => by simpa only [neg_neg] using he r (-t))
  rw [heθ, deriv_comp_neg, neg_neg, abs_neg] at hT
  simpa only [he] using And.intro hA (And.intro hR hT)

theorem rayValue_bound {r : ℝ} (hr : 0 < r) (hR : r ≤ clipRadius) : |rayValue r + log r| ≤ 7 := by
    have hr1 : r ≤ 1 := by linarith [clip_lt]
    rw [rayValue]
    have hb := harmonics_apex_bound ⟨hr.le, hR⟩ (1 : ℝ) 0
    rw [angular_harmonic_on_rays _ _ (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)] at hb
    change |rayHarmonic r| ≤ r / clipRadius * harmonicAngleBound 0 at hb
    rw [show harmonicAngleBound 0 = 1 by simp [harmonicAngleBound], mul_one] at hb
    have hb' : r / clipRadius ≤ 1 := (div_le_one clip_pos).mpr hR
    have h4 : |π * r ^ 2 / 2| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      have := mul_le_mul pi_lt_four.le (pow_le_one₀ hr.le hr1 : r ^ 2 ≤ 1) (sq_nonneg r) (by norm_num)
      linarith
    have e : singularRadial r + coreShift + rayHarmonic r + log r = π * r ^ 2 / 2 + (coreShift + rayHarmonic r) := by
      unfold singularRadial; ring
    rw [e]
    have := abs_add_le (π * r ^ 2 / 2) (coreShift + rayHarmonic r)
    have := abs_add_le coreShift (rayHarmonic r)
    have := coarse_coreShift
    linarith

theorem circle_regular {r : ℝ} (hr : 0 < r) (hR : r < clipRadius) :
    |vertexTrace r + log r| ≤ BT ∧ |deriv vertexTrace r + 1 / r| ≤ BT := by
  have hr1 : r ≤ 1 := by linarith [clip_lt]
  have h1c : 1 / clipRadius ≤ 2 := by rw [div_le_iff₀ clip_pos]; linarith [clip_gt]
  constructor
  · rw [← physical_rayValue hr hR.le]
    exact (rayValue_bound hr hR.le).trans (by unfold BT; norm_num)
  · have hx : |r| ≤ clipRadius := by rw [abs_of_pos hr]; exact hR.le
    have hs := Summable.of_norm_bounded vertex_majorant_summable (fun k => vertex_term_derivative_bound k hx)
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 27) (by norm_num : (1 / 27 : ℝ) < 1)).mul_left (1 / clipRadius)
    have hb (k : ℕ) : ‖vertexTermDerivative k r‖ ≤ (1 / clipRadius) * (1 / 27 : ℝ) ^ k := by
      apply (vertex_term_derivative_bound k hx).trans
      rw [pow_succ]
      have H : 0 ≤ (1 / 27 : ℝ) ^ k / clipRadius := div_nonneg (by positivity) clip_pos.le
      calc
        _ = (26 / 27) * ((1 / 27 : ℝ) ^ k / clipRadius) := by ring
        _ ≤ 1 * ((1 / 27 : ℝ) ^ k / clipRadius) := mul_le_mul_of_nonneg_right (by norm_num) H
        _ = _ := by ring
    have h := hs.hasSum.norm_le_of_bounded hg hb
    rw [← vertexTrace_derivative hr hR, Real.norm_eq_abs] at h
    have h2 : 1 / clipRadius * (1 - 1 / 27 : ℝ)⁻¹ ≤ 4 := by
      have : (1 - 1 / 27 : ℝ)⁻¹ ≤ 2 := by norm_num
      have h0 : 0 ≤ 1 / clipRadius := by have := clip_pos; positivity
      nlinarith
    have h4 : |π * r| ≤ 4 := by
      rw [abs_of_pos (by positivity)]; nlinarith [pi_lt_four, pi_pos]
    have e : deriv vertexTrace r + 1 / r = (deriv vertexTrace r + 1 / r - π * r) + π * r := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    unfold BT; linarith

/-! ## Good directions -/

/-- The direction meets the boundary of the cell inside one facet or inside a circular arc. -/
def Good (S : Finset ℂ) (u : ℂ) : Prop := ‖u‖ = 1 ∧ u ∉ endpointDirections S clipRadius

open private endpoint_recorded from ClippedAngularPartition

/-- A good direction lies in the interior of a facet of positive width or of an arc. -/
theorem Good.cases {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {u : ℂ} (hu : Good S u) :
    (∃ a ∈ S, ∃ θ, (facetParameters (↑S) clipRadius a).Nonempty ∧
      θ ∈ Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a) ∧ facetUnit a θ = u) ∨
    (u ∈ circleDirections S clipRadius ∧ ∃! k, u ∈ sectorDirections S clipRadius k) := by
  have huq := unique_sector_off_endpoints hn clip_pos hu.1 hu.2
  obtain ⟨k, hk, -⟩ := id huq
  rcases k with _ | a
  · exact Or.inr ⟨hk, huq⟩
  · left
    have ha := a.property
    have ha0 := hn a ha
    obtain ⟨θ, hθ, he⟩ := facetDirections_parametrized hn clip_pos ha hk
    have hne : (facetParameters (↑S) clipRadius (a : ℂ)).Nonempty := by
      have hz : cellExit S clipRadius u • u ∈ facetPoints (↑S) clipRadius (a : ℂ) := ⟨cellExit_mem S hn clip_pos hu.1, hk.2⟩
      exact ⟨facetParameter a (cellExit S clipRadius u • u),
        (facetParameter_mem_iff ha0 _).mpr (by rw [facetPoint_parameter ha0 hz.2]; exact hz)⟩
    refine ⟨a, ha, θ, hne, ?_, he⟩
    obtain ⟨-, -, hang⟩ := facet_angular_interval hn clip_pos ha hne hθ
    rw [he] at hang
    refine ⟨lt_of_le_of_ne hθ.1 fun h => ?_, lt_of_le_of_ne hθ.2 fun h => ?_⟩
    · refine hu.2 (endpoint_recorded clip_pos ha ha0 hk (Or.inr ?_))
      rw [hang, ← h]; unfold facetMid facetWidth; ring
    · refine hu.2 (endpoint_recorded clip_pos ha ha0 hk (Or.inl ?_))
      rw [hang, h]; unfold facetMid facetWidth; ring

variable {N : ℕ}

/-- **The trial potential on a ray, uniformly in the configuration.** -/
theorem ray_bounds (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) {u : ℂ}
    (hu : Good (siteSet X i (densityScale N)) u) {r : ℝ} (hr : 0 < r)
    (hrL : r < cellExit (siteSet X i (densityScale N)) clipRadius u) :
    |directionField (siteSet X i (densityScale N)) u r + log r| ≤ BT ∧
    |deriv (directionField (siteSet X i (densityScale N)) u) r + 1 / r| ≤ BT ∧
    |directionDerivative (siteSet X i (densityScale N)) u r| ≤ BT * r := by
  set S := siteSet X i (densityScale N) with hS
  have hn : ∀ b ∈ S, b ≠ 0 := fun _ h => siteSet_nonzero hN hs i h
  rcases hu.cases hn with ⟨a, ha, θ, hne, ht, rfl⟩ | ⟨hc, huq⟩
  · let m := facetMid (↑S) clipRadius a
    let w := facetWidth (↑S) clipRadius a
    let L := sectorLength (‖a‖ / 2) θ
    have ht' : θ ∈ Icc (m - w) (m + w) := by dsimp [m, w, facetMid, facetWidth]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hw : 0 < w := by dsimp [w, facetWidth]; linarith [ht.1, ht.2]
    have hco : (↑S : Set ℂ) = effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
    have had : Sector.Admissible (‖a‖ / 2) |m| w := by
      unfold m w; rw [hco]; apply physical_facet_admissible hN hs i ((effectiveSites_finite ..).mem_toFinset.mp ha)
      simpa only [← hco] using hw
    have hθc := show θ ∈ Icc _ _ from ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hu', hlen, hang⟩ := facet_angular_interval hn clip_pos ha hne hθc
    have hpoint : cellExit S clipRadius (facetUnit a θ) • facetUnit a θ ∈ facetPoints (↑S) clipRadius a :=
      ⟨cellExit_mem S hn clip_pos hu'.1, hu'.2⟩
    have hnorm : ‖cellExit S clipRadius (facetUnit a θ) • facetUnit a θ‖ = L := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cellExit_pos S clip_pos _), hu'.1, mul_one, hlen]
    have hR : L < clipRadius := by
      apply lt_of_le_of_ne (hnorm ▸ (clippedPlanarCell_mem.mp hpoint.1).1)
      intro h
      have hh := shared_circle_is_endpoint (hn a ha) hpoint (hnorm.trans h)
      rw [hang] at hh
      rcases hh with he | he <;> unfold facetMid facetWidth at he <;> linarith [ht.1, ht.2]
    have hf : directionField S (facetUnit a θ) = fun s => trial (‖a‖ / 2) m w s θ :=
      funext fun s => straight_directionField hn ha hne hθc s
    rw [hf, straight_directionDerivative hn ha hne ht]
    exact signed_regular had hw ht' hr (by rw [hlen] at hrL; exact hrL.le) hR
  · have hθ : ∃ θ, u = meridianUnit θ := ⟨u.arg, by
      have := Complex.norm_mul_cos_add_sin_mul_I u
      rw [hu.1] at this
      simpa [meridianUnit] using this.symm⟩
    obtain ⟨θ, rfl⟩ := hθ
    rw [hc.2] at hrL
    obtain ⟨h1, h2, h3⟩ := circular_direction_derivatives hn hc huq ⟨hr, hrL⟩
    rw [h1, h2, h3, abs_zero]
    exact ⟨(circle_regular hr hrL).1, (circle_regular hr hrL).2, by unfold BT; positivity⟩

/-- The clipped cell contains the disk of radius `1/(2√π)`. -/
theorem angularExit_ge (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) {u : ℂ}
    (hu : ‖u‖ = 1) : 1 / √π / 2 ≤ cellExit (siteSet X i (densityScale N)) clipRadius u := by
  have hn : ∀ b ∈ siteSet X i (densityScale N), b ≠ 0 := fun _ h => siteSet_nonzero hN hs i h
  have h0 : 0 ≤ 1 / √π / 2 := by positivity
  refine (clipped_cell_on_ray _ hn clip_pos hu h0).mp ?_
  have hR : 1 / √π / 2 ≤ clipRadius := by
    have h1 : (1.7 : ℝ) ≤ √π := by rw [Real.le_sqrt (by norm_num) pi_pos.le]; linarith [pi_gt_three]
    have h2 : 1 / √π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [clip_gt]
  refine clippedPlanarCell_inner_ball (σ := 1 / √π) hR (fun y hy => ?_) ?_
  · exact effectiveSites_separated_from_origin hN hs i y ((effectiveSites_finite ..).mem_toFinset.mp hy)
  · rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg h0]

/-- The value bound holds in every direction. -/
theorem ray_value (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √(N : ℝ))) (i : Fin N) {u : ℂ}
    (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (hrL : r ≤ cellExit (siteSet X i (densityScale N)) clipRadius u) :
    |clippedTrialRay (siteSet X i (densityScale N)) clipRadius u r + log r| ≤ BT := by
  set S := siteSet X i (densityScale N) with hS
  have hn : ∀ b ∈ S, b ≠ 0 := fun _ h => siteSet_nonzero hN hs i h
  have hLR : cellExit S clipRadius u ≤ clipRadius := Excess.cellExit_le S clip_pos u
  have hrR := hrL.trans hLR
  by_cases h : (activeFacets S clipRadius u).Nonempty
  swap
  · rw [clippedTrialRay_on_open_circle h, ← physical_rayValue hr hrR]
    exact (rayValue_bound hr hrR).trans (by unfold BT; norm_num)
  obtain ⟨a, ha⟩ := h
  have haS := (Finset.mem_filter.mp ha).1
  have ha0 := hn a haS
  set z := cellExit S clipRadius u • u with hz
  have hzf : z ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn clip_pos hu, (Finset.mem_filter.mp ha).2⟩
  have hzn : ‖z‖ = cellExit S clipRadius u := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (cellExit_pos S clip_pos _), hu, mul_one]
  obtain ⟨hθ, hlen⟩ := facet_geometry ha0 hzf
  rw [hzn] at hlen
  rw [clippedTrialRay_on_facet hn clip_pos hu ha, facetTrial]
  set m := facetMid (↑S) clipRadius a
  set w := facetWidth (↑S) clipRadius a with hw
  set θ := facetAngle a z
  by_cases hw0 : 0 < w
  · have hco : (↑S : Set ℂ) = effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
    have had : Sector.Admissible (‖a‖ / 2) |m| w := by
      unfold m w; rw [hco]; apply physical_facet_admissible hN hs i ((effectiveSites_finite ..).mem_toFinset.mp haS)
      simpa only [← hco] using hw0
    by_cases hm : 0 ≤ m
    · rw [abs_of_nonneg hm] at had
      exact value_regular had hθ hr (hlen ▸ hrL)
    · rw [abs_of_neg (not_le.mp hm)] at had
      have ht' : -θ ∈ Icc (-m - w) (-m + w) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have he (s t : ℝ) : trial (‖a‖ / 2) (-m) w s (-t) = trial (‖a‖ / 2) m w s t := by simp only [trial, trialRegular_reflect]
      have hleq : sectorLength (‖a‖ / 2) (-θ) = sectorLength (‖a‖ / 2) θ := by simp [sectorLength]
      have := value_regular had ht' hr (by rw [hleq, ← hlen]; exact hrL)
      rwa [he] at this
  · have hθm : θ = m + w := by linarith [hθ.1, hθ.2]
    have hsep : 1 / √π / 2 ≤ cellExit S clipRadius u := (angularExit_ge hN hs i hu)
    have hLp := cellExit_pos S clip_pos u
    rw [trial_on_endpoint (Or.inl hθm), ← hlen]
    set L := cellExit S clipRadius u
    have h1 := rayValue_bound hr hrR
    have h2 := rayValue_bound hLp hLR
    have h3 := coarse_edgeTrace hsep hLR
    have h4 : (r / L) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg hr.le hLp.le) ((div_le_one hLp).mpr hrL)
    have h5 : |log L| ≤ 3 := by
      have hlo : (0.282 : ℝ) ≤ L := by linarith [separation_radius_lower.trans hsep]
      rw [abs_of_nonpos (log_nonpos hLp.le (by linarith [clip_lt])), ← log_inv]
      have : L⁻¹ ≤ 4 := (inv_le_comm₀ hLp (by norm_num)).mpr (by linarith)
      linarith [log_le_sub_one_of_pos (inv_pos.mpr hLp)]
    have h6 : |edgeTrace L - rayValue L| ≤ 30 := by
      rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
    have h7 : |(r / L) ^ 2 * (edgeTrace L - rayValue L)| ≤ 30 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (edgeTrace L - rayValue L), sq_nonneg (r / L)]
    have e : rayValue r + (r / L) ^ 2 * (edgeTrace L - rayValue L) + log r =
      (rayValue r + log r) + (r / L) ^ 2 * (edgeTrace L - rayValue L) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by unfold BT; linarith)

end Paper3.SqrtLimit.X.PieceAux
