/-
Node C, sphere side: the cell `Ψ(hexAt A p) ⊂ S²` of a `CellChart`.

* `toPoint c z`: the point `Ψ z ∈ S²`; `tangent`, `gram_det` (`det DΨᵀDΨ = 1` from
  `det[Ψ, ∂₁Ψ, ∂₂Ψ] = 1` and `|Ψ| = 1`).
* `hexAt_compact`, `image_eq`, `measurableSet_image`, `exists_close`.
-/
import SqrtUpper.Statements
import SphericalChartDifferentiation
import SphericalChartGradientMetric

noncomputable section
namespace Paper3.SqrtUpper.C
open SphericalLogEnergy SphericalLogEnergy.Triangular
open Real MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace

variable {A : ℝ}

/-- The point `Ψ z` of the sphere (junk `pole` off the sphere). -/
def toPoint (c : CellChart A) (z : ℂ) : Point :=
  if h : ‖c.Ψ z‖ = 1 then ⟨c.Ψ z, by simpa using h⟩ else pole

theorem coe_toPoint (c : CellChart A) {z : ℂ} (hz : z ∈ c.U) : (toPoint c z : Space) = c.Ψ z := by
  simp [toPoint, c.norm_eq_one z hz]

theorem continuousOn_Ψ (c : CellChart A) : ContinuousOn c.Ψ c.U := c.contDiffOn.continuousOn

theorem continuousOn_toPoint (c : CellChart A) : ContinuousOn (toPoint c) c.U := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact (continuousOn_Ψ c).congr fun z hz => coe_toPoint c hz

theorem toPoint_injOn (c : CellChart A) : InjOn (toPoint c) c.U := by
  intro z hz w hw h
  apply c.injOn hz hw
  rw [← coe_toPoint c hz, ← coe_toPoint c hw, h]

theorem differentiableAt_Ψ (c : CellChart A) {z : ℂ} (hz : z ∈ c.U) : DifferentiableAt ℝ c.Ψ z :=
  ((c.contDiffOn.contDiffAt (c.isOpen_U.mem_nhds hz)).differentiableAt (by norm_num))

/-- `DΨ v` is tangent to the sphere at `Ψ z`. -/
theorem tangent (c : CellChart A) {z : ℂ} (hz : z ∈ c.U) (v : ℂ) :
    ⟪c.Ψ z, fderiv ℝ c.Ψ z v⟫_ℝ = 0 := by
  have h1 := (differentiableAt_Ψ c hz).hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun w => ‖c.Ψ w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) z := by
    apply (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq
    filter_upwards [c.isOpen_U.mem_nhds hz] with w hw
    rw [c.norm_eq_one w hw, one_pow]
  have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

theorem norm_sq_eq3 (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_three]

theorem inner_eq3 (v w : Space) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- `det (DΨᵀ DΨ) = 1`. -/
theorem gram_det (c : CellChart A) {z : ℂ} (hz : z ∈ c.U) :
    ‖fderiv ℝ c.Ψ z 1‖ ^ 2 * ‖fderiv ℝ c.Ψ z Complex.I‖ ^ 2 -
      ⟪fderiv ℝ c.Ψ z 1, fderiv ℝ c.Ψ z Complex.I⟫_ℝ ^ 2 = 1 := by
  have hT := c.area_preserving z hz
  have hn := c.norm_eq_one z hz
  have ha := tangent c hz 1
  have hb := tangent c hz Complex.I
  set n := c.Ψ z
  set a := fderiv ℝ c.Ψ z 1
  set b := fderiv ℝ c.Ψ z Complex.I
  have hn2 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [norm_sq_eq3] at hn2
  rw [inner_eq3] at ha hb
  rw [norm_sq_eq3, norm_sq_eq3, inner_eq3]
  unfold tripleProduct at hT
  set G := (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
    (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2
  set T := n 0 * (a 1 * b 2 - a 2 * b 1) - n 1 * (a 0 * b 2 - a 2 * b 0) + n 2 * (a 0 * b 1 - a 1 * b 0)
  set na := n 0 * a 0 + n 1 * a 1 + n 2 * a 2
  set nb := n 0 * b 0 + n 1 * b 1 + n 2 * b 2
  set ab := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  set aa := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
  set bb := b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2
  linear_combination (-G) * hn2 + (T + 1) * hT + (-2 * nb * ab + na * bb) * ha + (nb * aa) * hb

/-! ### Topology of the cell -/

theorem hexAt_eq_preimage (A : ℝ) (p : ℂ) :
    hexAt A p = (fun z => (z - p) / (√A : ℂ)) ⁻¹' referenceHexagon := rfl

theorem hexAt_isClosed (A : ℝ) (p : ℂ) : IsClosed (hexAt A p) :=
  referenceHexagon_closed.preimage (by fun_prop)

theorem mem_hexAt_iff (hA : 0 < A) (p z : ℂ) :
    z ∈ hexAt A p ↔ ∃ u ∈ referenceHexagon, z = p + (√A : ℂ) * u := by
  have hs : (√A : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hA).ne'
  constructor
  · intro h; exact ⟨_, h, by field_simp; ring⟩
  · rintro ⟨u, hu, rfl⟩
    change (p + (√A : ℂ) * u - p) / (√A : ℂ) ∈ referenceHexagon
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

theorem hexAt_eq_image (hA : 0 < A) (p : ℂ) :
    hexAt A p = (fun u => p + (√A : ℂ) * u) '' referenceHexagon := by
  ext z; rw [mem_hexAt_iff hA]; simp [eq_comm]

theorem hexAt_compact (hA : 0 < A) (p : ℂ) : IsCompact (hexAt A p) := by
  rw [hexAt_eq_image hA]; exact referenceHexagon_compact.image (by fun_prop)

/-- An open neighbourhood of `0` inside the reference hexagon. -/
theorem hex_mem_nhds : referenceHexagon ∈ 𝓝 (0 : ℂ) := by
  have hs : 0 < spacing := by unfold spacing; positivity
  set O := {z : ℂ | |z.re| < spacing / 2 ∧ |z.re + √3 * z.im| < spacing ∧ |z.re - √3 * z.im| < spacing}
  have hO : IsOpen O := by
    simp only [O, setOf_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have h0 : (0 : ℂ) ∈ O := by
    simp only [O, mem_setOf_eq, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, sub_zero, abs_zero]
    exact ⟨by linarith, hs, hs⟩
  apply Filter.mem_of_superset (hO.mem_nhds h0)
  intro z hz
  exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

theorem hexAt_mem_nhds (p : ℂ) : hexAt A p ∈ 𝓝 p := by
  rw [hexAt_eq_preimage]
  apply ContinuousAt.preimage_mem_nhds (by fun_prop)
  simpa using hex_mem_nhds

theorem center_mem_hexAt (p : ℂ) : p ∈ hexAt A p := mem_of_mem_nhds (hexAt_mem_nhds p)

theorem image_eq (c : CellChart A) : c.image = toPoint c '' hexAt A c.p := by
  ext y
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, Subtype.ext ?_⟩
    rw [coe_toPoint c (c.hex_subset hz), h]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (coe_toPoint c (c.hex_subset hz)).symm⟩

theorem image_compact (hA : 0 < A) (c : CellChart A) : IsCompact c.image := by
  rw [image_eq]
  exact (hexAt_compact hA c.p).image_of_continuousOn ((continuousOn_toPoint c).mono c.hex_subset)

theorem measurableSet_image (hA : 0 < A) (c : CellChart A) : MeasurableSet c.image :=
  (image_compact hA c).isClosed.measurableSet

theorem toPoint_mem_image (c : CellChart A) {z : ℂ} (hz : z ∈ hexAt A c.p) : toPoint c z ∈ c.image := by
  rw [image_eq]; exact mem_image_of_mem _ hz

/-- Points of the cell close to `x = Ψ p` come from points close to `p`. -/
theorem exists_close (hA : 0 < A) (c : CellChart A) :
    ∀ δ > 0, ∃ r > 0, ∀ z ∈ hexAt A c.p, dist (toPoint c z) (toPoint c c.p) < r → ‖z - c.p‖ < δ := by
  intro δ hδ
  set K := hexAt A c.p \ ball c.p δ
  have hK : IsCompact K := (hexAt_compact hA c.p).diff isOpen_ball
  have hcont : ContinuousOn (fun z => dist (toPoint c z) (toPoint c c.p)) K := by
    have h1 : ContinuousOn (toPoint c) K := (continuousOn_toPoint c).mono (sdiff_subset.trans c.hex_subset)
    exact continuous_dist.comp_continuousOn (h1.prodMk continuousOn_const)
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z hz _ => ?_⟩
    by_contra h
    have : z ∈ K := ⟨hz, by simpa [dist_eq_norm] using h⟩
    rw [he] at this; exact this
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hcont
  have hpos : 0 < dist (toPoint c z₀) (toPoint c c.p) := by
    apply dist_pos.mpr
    intro h
    have := toPoint_injOn c (c.hex_subset hz₀.1) (c.hex_subset (center_mem_hexAt c.p)) h
    apply hz₀.2; rw [this]; exact mem_ball_self hδ
  refine ⟨_, hpos, fun z hz hd => ?_⟩
  by_contra h
  have hzK : z ∈ K := ⟨hz, by simpa [dist_eq_norm] using h⟩
  exact absurd (hmin hzK) (not_le.mpr hd)

end Paper3.SqrtUpper.C
