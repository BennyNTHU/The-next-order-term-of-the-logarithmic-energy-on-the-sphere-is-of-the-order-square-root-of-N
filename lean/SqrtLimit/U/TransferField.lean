import SqrtLimit.U.TransferMap
import SqrtLimit.U.TransferPlane
import SqrtUpper.C.Cell
import SqrtUpper.C.Energy4

/-!
# Node U, (T), part 3: the block on the sphere and its field

`Su b A l M R₀`: the poles of `b` with their hexagons, `S ⊆ B(0, R₀)`, `√A R₀ ≤ 1/20`. The map is `T z = Pt F t (√A z)`;
the planar field `V₀ = E + Σ_p Cr p` (corrections at the poles) is pushed forward to `Es` on `T '' S`. On the image of
`Hx l p` the field is the cell field of `SqrtUpper/C/CellBasic` for the chart `small` plus a bounded field.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Transfer

open SphericalLogEnergy SphericalLogEnergy.Triangular
open Paper3.SqrtUpper
open Paper3.SqrtUpper.P1 (Frame rhoOf_pos rhoOf_eq)
open Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.C (toPoint pushField cellF alphaOf betaOf spacing_pos inradius_pos)
open Paper3.SqrtLimit.U.Flat

/-- The standing assumptions. -/
structure Su (b : Block) (A l M R₀ : ℝ) : Prop where
  P : PoleData b l M
  hA : 0 < A
  one_le : 1 ≤ R₀
  hR : ∀ z ∈ b.S, ‖z‖ < R₀
  sm : √A * R₀ ≤ 1 / 20

variable {b : Block} {A l M R₀ : ℝ} (S : Su b A l M R₀) (F : Frame) (t : ℝ)

/-- The map `z ↦ wallChart F (√A z + i t)`. -/
def T (F : Frame) (t A : ℝ) (z : ℂ) : Point := Pt F t ((√A : ℂ) * z)

/-- Its scaled differential. -/
def D (F : Frame) (t A : ℝ) (z : ℂ) : ℂ →L[ℝ] Space := fderiv ℝ (Psi F t) ((√A : ℂ) * z)

/-- The strain parameters at `p`. -/
def al (F : Frame) (t A : ℝ) (p : ℂ) : ℝ := (‖D F t A p 1‖ ^ 2 + ‖D F t A p Complex.I‖ ^ 2) / 2 - 1

def be (F : Frame) (t A : ℝ) (p : ℂ) : ℂ :=
  ⟨(‖D F t A p 1‖ ^ 2 - ‖D F t A p Complex.I‖ ^ 2) / 2, -⟪D F t A p 1, D F t A p Complex.I⟫_ℝ⟩

/-- The planar field with the corrections at the poles. -/
def V₀ (b : Block) (F : Frame) (t A l : ℝ) (z : ℂ) : ℂ :=
  b.E z + ∑ p ∈ b.pts, Cr l p (al F t A p) (be F t A p) z

/-- The big hexagon that contains the whole block. -/
def big (F : Frame) (t : ℝ) : CellChart (1 / 100) :=
  mkChart F t (by norm_num) 0 (η := 1 / 8) (by norm_num) (by norm_num) (fun ζ hζ => by
    have h := Paper3.SqrtUpper.P1.norm_sub_le_of_mem_hexAt (by norm_num) hζ
    rw [rhoOf_eq (by norm_num), show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      sub_zero] at h
    have h8 := Flat.spacing_lt
    have h1 := Complex.abs_re_le_norm ζ
    have h2 := Complex.abs_im_le_norm ζ
    constructor <;> linarith)

/-- The field on the sphere. -/
def Es (b : Block) (F : Frame) (t A l : ℝ) : Point → Space :=
  pushField (big F t) (fun ζ => ((√A)⁻¹ : ℝ) • V₀ b F t A l (ζ / (√A : ℂ)))

namespace Su

include S

theorem sq_pos : 0 < √A := Real.sqrt_pos.mpr S.hA

theorem sq_ne : (√A : ℂ) ≠ 0 := by exact_mod_cast S.sq_pos.ne'

theorem norm_lt {z : ℂ} (hz : z ∈ b.S) : ‖(√A : ℂ) * z‖ < √A * R₀ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.sq_pos.le]
  exact mul_lt_mul_of_pos_left (S.hR z hz) S.sq_pos

theorem mem_big {z : ℂ} (hz : z ∈ b.S) : (√A : ℂ) * z ∈ hexAt (1 / 100) (big F t).p := by
  apply C.mem_hex_of_norm_le
  have h := (S.norm_lt hz).trans_le S.sm
  change ‖((√A : ℂ) * z - 0) / ((√(1 / 100) : ℝ) : ℂ)‖ ≤ _
  rw [sub_zero, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num), div_le_iff₀ (by norm_num)]
  have h2 : 1 / 2 ≤ Sector.inradius := by
    have h3 : spacing ^ 2 = 2 / √3 := by unfold spacing; rw [sq_sqrt (by positivity)]
    have h4 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    have h5 : 0 < √3 := by positivity
    have h6 : √3 ≤ 2 := by nlinarith
    have h7 : 1 ≤ 2 / √3 := by rw [le_div_iff₀ h5]; linarith
    unfold Sector.inradius
    nlinarith [spacing_pos]
  linarith

theorem re_lt {z : ℂ} (hz : z ∈ b.S) : |((√A : ℂ) * z).re| < 1 := by
  have := (Complex.abs_re_le_norm ((√A : ℂ) * z)).trans_lt (S.norm_lt hz)
  linarith [S.sm]

/-! ### The change of variables -/

omit S in
theorem T_image (S' : Set ℂ) : T F t A '' S' = toPoint (big F t) '' ((fun u => 0 + (√A : ℂ) * u) '' S') := by
  rw [image_image]
  refine image_congr fun z _ => ?_
  rw [zero_add]; rfl

theorem sub_big {S' : Set ℂ} (hs : S' ⊆ b.S) :
    (fun u => 0 + (√A : ℂ) * u) '' S' ⊆ hexAt (1 / 100) (big F t).p := by
  rintro _ ⟨z, hz, rfl⟩
  simp only [zero_add]
  exact S.mem_big F t (hs hz)

theorem meas_scale {S' : Set ℂ} (hm : MeasurableSet S') : MeasurableSet ((fun u => 0 + (√A : ℂ) * u) '' S') := by
  have hc : Continuous fun u : ℂ => 0 + (√A : ℂ) * u := by fun_prop
  exact (hc.measurableEmbedding (affine_inj S.sq_ne)).measurableSet_image.mpr hm

theorem T_injOn : InjOn (T F t A) b.S := by
  intro z hz w hw h
  have := C.toPoint_injOn (big F t) ((big F t).hex_subset (S.mem_big F t hz)) ((big F t).hex_subset (S.mem_big F t hw)) h
  exact mul_left_cancel₀ S.sq_ne this

theorem coe_T {z : ℂ} (hz : z ∈ b.S) : (T F t A z : Space) = Psi F t ((√A : ℂ) * z) := coe_Pt F t (S.re_lt hz)

theorem measurableSet_T {S' : Set ℂ} (hm : MeasurableSet S') (hs : S' ⊆ b.S) : MeasurableSet (T F t A '' S') := by
  rw [T_image]
  exact measurableSet_img (by norm_num) _ (S.meas_scale hm) (S.sub_big F t hs)

theorem integral_T {S' : Set ℂ} (hm : MeasurableSet S') (hs : S' ⊆ b.S) (g : Point → ℝ) :
    ∫ y in T F t A '' S', g y ∂σ = A * ∫ z in S', g (T F t A z) := by
  rw [T_image, integral_img (by norm_num) _ (S.meas_scale hm) (S.sub_big F t hs), integral_affine S.sq_ne hm,
    Complex.norm_real, Real.norm_of_nonneg S.sq_pos.le, sq_sqrt S.hA.le]
  simp only [zero_add]; rfl

theorem integrableOn_T {S' : Set ℂ} (hm : MeasurableSet S') (hs : S' ⊆ b.S) (g : Point → ℝ) :
    IntegrableOn g (T F t A '' S') σ ↔ IntegrableOn (fun z => g (T F t A z)) S' := by
  rw [T_image, integrableOn_img (by norm_num) _ (S.meas_scale hm) (S.sub_big F t hs),
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (fun u _ => (mul_hasFDerivAt (√A : ℂ) 0 u).hasFDerivWithinAt) (affine_inj S.sq_ne).injOn]
  simp only [det_mul, zero_add]
  rw [IntegrableOn, integrable_fun_smul_iff (by
    rw [Complex.norm_real, Real.norm_of_nonneg S.sq_pos.le, sq_sqrt S.hA.le]; exact S.hA.ne')]
  rfl

theorem aesm_T {β : Type*} [TopologicalSpace β] {S' : Set ℂ} (hm : MeasurableSet S') (hs : S' ⊆ b.S) (g : Point → β)
    (hg : AEStronglyMeasurable (fun z => g (T F t A z)) (volume.restrict S')) :
    AEStronglyMeasurable g (σ.restrict (T F t A '' S')) := by
  rw [T_image, aesm_img (by norm_num) _ (S.meas_scale hm) (S.sub_big F t hs)]
  have hne := inv_ne_zero S.sq_pos.ne'
  have hq : Measure.QuasiMeasurePreserving (fun ζ : ℂ => ((√A)⁻¹ : ℝ) • ζ) volume volume := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply (by fun_prop) hs, Measure.addHaar_preimage_smul volume hne, h0, mul_zero]
  have hmaps : MapsTo (fun ζ : ℂ => ((√A)⁻¹ : ℝ) • ζ) ((fun u => 0 + (√A : ℂ) * u) '' S') S' := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [zero_add, Complex.real_smul, Complex.ofReal_inv]
    rwa [inv_mul_cancel_left₀ S.sq_ne]
  have h := hg.comp_quasiMeasurePreserving (hq.restrict hmaps)
  refine h.congr (Eventually.of_forall fun ζ => ?_)
  simp only [Function.comp_apply, T, Complex.real_smul, Complex.ofReal_inv]
  rw [mul_inv_cancel_left₀ S.sq_ne]; rfl

/-! ### The differential -/

theorem strain_D {z : ℂ} (hz : z ∈ b.S) (v : ℂ) :
    |‖D F t A z v‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * (√A * R₀) ^ 2 * ‖v‖ ^ 2 := by
  have h1 : |((√A : ℂ) * z).re| ≤ √A * R₀ := (Complex.abs_re_le_norm _).trans (S.norm_lt hz).le
  have h2 : ((√A : ℂ) * z).re ^ 2 ≤ (√A * R₀) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (√A * R₀) ^ 2 ≤ (1 / 20) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg S.sq_pos.le (by linarith [S.one_le])) S.sm 2
  rw [D, fderiv_Psi F t (S.re_lt hz)]
  refine (strain_wall F (by rw [shift_re]; linarith) v).trans ?_
  rw [shift_re]
  gcongr

theorem s_le : 2 * (√A * R₀) ^ 2 ≤ 1 / 200 := by
  have h3 : (√A * R₀) ^ 2 ≤ (1 / 20) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg S.sq_pos.le (by linarith [S.one_le])) S.sm 2
  linarith

theorem norm_D {z : ℂ} (hz : z ∈ b.S) (v : ℂ) : ‖D F t A z v‖ ≤ 2 * ‖v‖ := by
  have h := (abs_le.mp (S.strain_D F t hz v)).2
  have h1 : ‖D F t A z v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by nlinarith [S.s_le, sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

theorem Es_T {z : ℂ} (hz : z ∈ b.S) :
    Es b F t A l (T F t A z) = D F t A z (((√A)⁻¹ : ℝ) • V₀ b F t A l z) := by
  have h := C.pushField_apply (big F t) (fun ζ => ((√A)⁻¹ : ℝ) • V₀ b F t A l (ζ / (√A : ℂ))) (S.mem_big F t hz)
  rw [mul_div_cancel_left₀ _ S.sq_ne] at h
  exact h

/-! ### The chart at a pole -/

theorem mem_small {p z : ℂ} : (√A : ℂ) * z ∈ hexAt ((l * √A) ^ 2) ((√A : ℂ) * p) ↔ z ∈ Hx l p := by
  have h : ((√A : ℂ) * z - (√A : ℂ) * p) / ((√((l * √A) ^ 2) : ℝ) : ℂ) = (z - p) / (l : ℂ) := by
    have := S.sq_ne; have := ofReal_ne S.P.pos
    rw [Real.sqrt_sq (mul_pos S.P.pos S.sq_pos).le]; push_cast; field_simp
  change _ ∈ referenceHexagon ↔ _ ∈ referenceHexagon
  rw [h]

theorem small_bound {p : ℂ} (hp : p ∈ b.pts) :
    ∀ ζ ∈ hexAt ((l * √A) ^ 2) ((√A : ℂ) * p), |ζ.re| ≤ √A * R₀ ∧ |ζ.im| < 1 := by
  intro ζ hζ
  have e : ζ = (√A : ℂ) * (ζ / (√A : ℂ)) := by field_simp [S.sq_ne]
  rw [e] at hζ ⊢
  have h := S.norm_lt (S.P.sub p hp (S.mem_small.mp hζ))
  exact ⟨(Complex.abs_re_le_norm _).trans h.le, (Complex.abs_im_le_norm _).trans_lt (by linarith [S.sm])⟩

/-- The chart of the hexagon around `p`. -/
def small {p : ℂ} (hp : p ∈ b.pts) : CellChart ((l * √A) ^ 2) :=
  mkChart F t (pow_pos (mul_pos S.P.pos S.sq_pos) 2) ((√A : ℂ) * p) (η := √A * R₀)
    (mul_nonneg S.sq_pos.le (by linarith [S.one_le])) (by linarith [S.sm]) (S.small_bound hp)

theorem small_image {p : ℂ} (hp : p ∈ b.pts) : (S.small F t hp).image = T F t A '' Hx l p := by
  rw [C.image_eq]
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have e : ζ = (√A : ℂ) * (ζ / (√A : ℂ)) := by field_simp [S.sq_ne]
    rw [e] at hζ ⊢
    exact ⟨_, S.mem_small.mp hζ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, S.mem_small.mpr hz, rfl⟩

theorem small_pt {p : ℂ} (hp : p ∈ b.pts) : toPoint (S.small F t hp) (S.small F t hp).p = T F t A p := rfl

theorem small_s {p : ℂ} (hp : p ∈ b.pts) : (S.small F t hp).s = 2 * (√A * R₀) ^ 2 := rfl

theorem small_o {p : ℂ} (hp : p ∈ b.pts) : (S.small F t hp).o = 4 * (√A * R₀) * rhoOf ((l * √A) ^ 2) := rfl

theorem small_adm {p : ℂ} (hp : p ∈ b.pts) :
    Paper3.SqrtUpper.C.Adm (al F t A p) (be F t A p) ∧ ‖be F t A p‖ ≤ 3 * (2 * (√A * R₀) ^ 2) :=
  C.adm_of (S.small F t hp) (by rw [small_s]; linarith [S.s_le])

/-- The cell field in the coordinate `z`. -/
theorem push_small {p : ℂ} (hp : p ∈ b.pts) {z : ℂ} (hz : z ∈ Hx l p) :
    pushField (S.small F t hp) (cellF (S.small F t hp)) (T F t A z) =
      D F t A z (((√A)⁻¹ : ℝ) • (Ef l p z + Cr l p (al F t A p) (be F t A p) z)) := by
  have h := C.pushField_apply (S.small F t hp) (cellF (S.small F t hp)) (S.mem_small.mpr hz)
  refine h.trans ?_
  change fderiv ℝ (Psi F t) ((√A : ℂ) * z) _ = fderiv ℝ (Psi F t) ((√A : ℂ) * z) _
  congr 1
  change ((√((l * √A) ^ 2))⁻¹ : ℝ) • C.field (al F t A p) (be F t A p)
    (((√A : ℂ) * z - (√A : ℂ) * p) / ((√((l * √A) ^ 2) : ℝ) : ℂ)) = _
  rw [Ef_add_Cr, smul_smul]
  have e : ((√A : ℂ) * z - (√A : ℂ) * p) / ((√((l * √A) ^ 2) : ℝ) : ℂ) = (z - p) / (l : ℂ) := by
    have := S.sq_ne; have := ofReal_ne S.P.pos
    rw [Real.sqrt_sq (mul_pos S.P.pos S.sq_pos).le]; push_cast; field_simp
  rw [e, Real.sqrt_sq (mul_pos S.P.pos S.sq_pos).le, mul_inv, mul_comm l⁻¹]

/-! ### Values of the planar field -/

theorem V₀_cell {p : ℂ} (hp : p ∈ b.pts) {z : ℂ} (hz : z ∈ Hx l p) :
    V₀ b F t A l z = Ef l p z + Cr l p (al F t A p) (be F t A p) z + (b.E z - Ef l p z) := by
  rw [V₀, Finset.sum_eq_single_of_mem p hp fun q hq hne => Cr_zero fun h =>
    disjoint_left.mp (S.P.disj q hq p hp hne) h hz]
  ring

omit S in
theorem V₀_rest {z : ℂ} (hz : z ∉ ⋃ p ∈ b.pts, Hx l p) : V₀ b F t A l z = b.E z := by
  rw [V₀, Finset.sum_eq_zero fun p hp => Cr_zero fun h => hz (mem_biUnion hp h), add_zero]

omit S in
theorem V₀_aesm {S' : Set ℂ} (hs : S' ⊆ b.S) : AEStronglyMeasurable (V₀ b F t A l) (volume.restrict S') := by
  have h : Measurable fun z => ∑ p ∈ b.pts, Cr l p (al F t A p) (be F t A p) z :=
    Finset.measurable_fun_sum _ fun p _ => measurable_Cr l p _ _
  exact (PoleData.aesm_E hs).add h.aestronglyMeasurable

omit S in
theorem D_aesm {S' : Set ℂ} {V : ℂ → ℂ} (hV : AEStronglyMeasurable V (volume.restrict S')) :
    AEStronglyMeasurable (fun z => D F t A z (V z)) (volume.restrict S') := by
  have h : Measurable (D F t A) := (measurable_fderiv ℝ (Psi F t)).comp (measurable_const_mul _)
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable.prodMk hV)

theorem Es_aesm : AEStronglyMeasurable (Es b F t A l) (σ.restrict (T F t A '' b.S)) := by
  refine S.aesm_T F t b.measurableSet_S subset_rfl _ ?_
  refine (D_aesm (A := A) F t (V := fun z => ((√A)⁻¹ : ℝ) • V₀ b F t A l z)
    ((V₀_aesm F t subset_rfl).const_smul ((√A)⁻¹ : ℝ))).congr ?_
  filter_upwards [ae_restrict_mem b.measurableSet_S] with z hz
  exact (S.Es_T F t hz).symm

end Su

end Paper3.SqrtLimit.U.Transfer
