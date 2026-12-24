import SqrtLimit.U.TransferWeak

/-!
# Node U, (T): transfer of a block to the sphere

`blockTransfer`: for small `A` the image of a block along any arc is a `Piece` with
`W ≤ W(b) + #pts · ½ log A + κ`. The energy is split (`Flat.Split`) into the images of the small hexagons around the
poles, where the field is a cell field (`cell_lim`, from `SqrtUpper/C`) plus a bounded one, and the rest; every part
exceeds its planar counterpart (`PoleData.W_eq`) by at most `C_b A` (`exists_energy`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Transfer

open SphericalLogEnergy SphericalLogEnergy.Triangular
open Paper3.SqrtUpper
open Paper3.SqrtUpper.P1 (Frame rhoOf_eq)
open Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.H (gradH exists_gradH_bound)
open Paper3.SqrtUpper.C (toPoint pushField cellF spacing_pos)
open Paper3.SqrtLimit.U.Flat

/-- The energy limit of a cell with its bound (the end of the proof of `NodeC`, keeping the field). -/
theorem cell_lim : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (_ : 0 < a) (c : CellChart a), c.s ≤ 1 / 40 →
    (∀ η > 0, IntegrableOn (fun y => ‖pushField c (cellF c) y‖ ^ 2) (c.image \ ball (toPoint c c.p) η) σ) ∧
    ∃ W : ℝ, W ≤ eHex + log a / 2 + C * (c.s ^ 2 + c.o) ∧
      Tendsto (fun η => (∫ y in c.image \ ball (toPoint c c.p) η, ‖pushField c (cellF c) y‖ ^ 2 ∂σ) /
        (2 * π) + log η) (𝓝[>] 0) (𝓝 W) := by
  obtain ⟨Cp, hCp, hP⟩ := C.planarEnergyBound
  obtain ⟨Cf, hCf, hfb⟩ := C.exists_field_bound
  set J := ∫ u in referenceHexagon, ‖u‖⁻¹ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg referenceHexagon_closed.measurableSet
    (fun u _ => inv_nonneg.mpr (norm_nonneg u))
  refine ⟨9 * Cp + Cf ^ 2 * J / (2 * π), by positivity, fun a ha c hs => ?_⟩
  obtain ⟨hadm, hβ⟩ := C.adm_of c hs
  obtain ⟨Δ, hΔ, hlim⟩ := hP _ _ hadm
  refine ⟨C.cell_sq_integrable ha c hs hadm hCf hfb, _, ?_, C.cell_energy ha c hs hadm hCf hfb hlim⟩
  have hs0 := c.s_nonneg
  have ho0 := c.o_nonneg
  have hΔ' : Δ ≤ 9 * Cp * c.s ^ 2 := by
    have h1 : ‖C.betaOf c‖ ^ 2 ≤ (3 * c.s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    have h2 := (abs_le.mp hΔ).2
    nlinarith
  have hlog : log √a = log a / 2 := Real.log_sqrt ha.le
  have he : (∫ z in hexAt a c.p, C.ee c z) / (2 * π) ≤ Cf ^ 2 * J / (2 * π) * c.o := by
    have := C.integral_ee_le ha c hadm hfb
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ c.o * Cf ^ 2 * J := this
      _ = _ := by field_simp
  have h3 : 0 ≤ Cf ^ 2 * J / (2 * π) * c.s ^ 2 := by positivity
  have h4 : 0 ≤ 9 * Cp * c.o := by positivity
  nlinarith

namespace Su

variable {b : Block} {A l M R₀ : ℝ} (S : Su b A l M R₀) (F : Frame) (t : ℝ)
include S

open Classical in
/-- The cell field at the pole `p`. -/
def G (p : ℂ) : Point → Space :=
  if hp : p ∈ b.pts then pushField (S.small F t hp) (cellF (S.small F t hp)) else 0

theorem G_eq {p : ℂ} (hp : p ∈ b.pts) : S.G F t p = pushField (S.small F t hp) (cellF (S.small F t hp)) := dif_pos hp

/-- The planar density of the bounded part, `A (‖E‖² − ‖G‖²) ∘ T`. -/
def Hh (_ : Su b A l M R₀) (F : Frame) (t : ℝ) (p z : ℂ) : ℝ :=
  ‖D F t A z (Ef l p z + Cr l p (al F t A p) (be F t A p) z + (b.E z - Ef l p z))‖ ^ 2 -
    ‖D F t A z (Ef l p z + Cr l p (al F t A p) (be F t A p) z)‖ ^ 2

theorem sq_smul (z v : ℂ) : ‖D F t A z (((√A)⁻¹ : ℝ) • v)‖ ^ 2 = A⁻¹ * ‖D F t A z v‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr S.sq_pos.le), inv_pow, sq_sqrt S.hA.le]

theorem h_T {p : ℂ} (hp : p ∈ b.pts) {z : ℂ} (hz : z ∈ Hx l p) :
    ‖Es b F t A l (T F t A z)‖ ^ 2 - ‖S.G F t p (T F t A z)‖ ^ 2 = A⁻¹ * S.Hh F t p z := by
  rw [S.Es_T F t (S.P.sub p hp hz), S.G_eq F t hp, S.push_small F t hp hz, S.sq_smul, S.sq_smul,
    S.V₀_cell F t hp hz, Hh]
  ring

/-- Constants: `Cg` for `|∇H| ≤ Cg/|u|`, `Cc` for the correction. -/
theorem Hh_le {Cg Cc : ℝ} (hCg0 : 0 ≤ Cg) (hCc0 : 0 ≤ Cc)
    (hCg : ∀ z ∈ referenceHexagon, z ≠ 0 → ‖gradH z‖ ≤ Cg / ‖z‖)
    (hCc : ∀ (α : ℝ) (β : ℂ), SqrtUpper.C.Adm α β → ∀ u : ℂ, u ≠ 0 → ‖SqrtUpper.C.corr α β u‖ ≤ Cc * ‖β‖ / ‖u‖)
    {p : ℂ} (hp : p ∈ b.pts) {z : ℂ} (hz : z ∈ Hx l p) (hzp : z ≠ p) :
    S.Hh F t p z ≤ (‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2) +
      2 * (√A * R₀) ^ 2 * (M ^ 2 + (2 * Cg * M + 12 * Cc * M) * ‖z - p‖⁻¹) := by
  have hzS := S.P.sub p hp hz
  set s := 2 * (√A * R₀) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by linarith [S.s_le]
  obtain ⟨hadm, hβ⟩ := S.small_adm F t hp
  have hM := S.P.M_nonneg
  have h := quad_le hs0 hs1 (S.strain_D F t hzS) (Ef l p z) (Cr l p (al F t A p) (be F t A p) z) (b.E z - Ef l p z)
  rw [show Ef l p z + (b.E z - Ef l p z) = b.E z by ring] at h
  have b1 := S.P.bound p hp z hz hzp
  have b2 := Ef_bound (ofReal_ne S.P.pos) hCg hz hzp
  have b3 := Cr_bound S.P.pos hCc hadm hzp
  rw [div_eq_mul_inv] at b2 b3
  set w := ‖z - p‖⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (norm_nonneg _)
  have b4 : Cc * ‖be F t A p‖ * w ≤ Cc * (3 * s) * w := by gcongr
  have c1 : s * ‖b.E z - Ef l p z‖ ^ 2 ≤ s * M ^ 2 := by gcongr
  have c2 : 2 * s * ‖Ef l p z‖ * ‖b.E z - Ef l p z‖ ≤ 2 * s * (Cg * w) * M := by gcongr
  have c3 : 4 * ‖Cr l p (al F t A p) (be F t A p) z‖ * ‖b.E z - Ef l p z‖ ≤ 4 * (Cc * (3 * s) * w) * M := by
    gcongr; exact b3.trans b4
  have e : s * (M ^ 2 + (2 * Cg * M + 12 * Cc * M) * w) =
      s * M ^ 2 + 2 * s * (Cg * w) * M + 4 * (Cc * (3 * s) * w) * M := by ring
  rw [e, Hh]
  linarith

theorem Hh_integrable {p : ℂ} (hp : p ∈ b.pts) : IntegrableOn (S.Hh F t p) (Hx l p) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradH_bound
  obtain ⟨Cc, hCc0, hCc⟩ := exists_corr_small
  have hM := S.P.M_nonneg
  have hsub := S.P.sub p hp
  have hmP : AEStronglyMeasurable (fun z => Ef l p z + Cr l p (al F t A p) (be F t A p) z)
      (volume.restrict (Hx l p)) := ((measurable_Ef _ p).add (measurable_Cr l p _ _)).aestronglyMeasurable
  have hmg : AEStronglyMeasurable (fun z => b.E z - Ef l p z) (volume.restrict (Hx l p)) :=
    (PoleData.aesm_E hsub).sub (measurable_Ef _ p).aestronglyMeasurable
  refine (((integrableOn_inv (q := p) (ofReal_ne S.P.pos)).const_mul (8 * (Cg + Cc) * M)).add
    (S.P.const_integrable (4 * M ^ 2) p)).mono'
    (((D_aesm F t (hmP.add hmg)).norm.pow 2).sub ((D_aesm F t hmP).norm.pow 2)) ?_
  filter_upwards [ae_restrict_mem (Hx_meas (l : ℂ) p), ae_restrict_of_ae (Measure.ae_ne volume p)] with z hz hzp
  obtain ⟨hadm, -⟩ := S.small_adm F t hp
  have hzS := hsub hz
  have b1 := S.P.bound p hp z hz hzp
  have b2 := Ef_bound (ofReal_ne S.P.pos) hCg hz hzp
  have b3 := Cr_bound S.P.pos hCc hadm hzp
  rw [div_eq_mul_inv] at b2 b3
  have hw : 0 ≤ ‖z - p‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have b4 : Cc * ‖be F t A p‖ * ‖z - p‖⁻¹ ≤ Cc * 1 * ‖z - p‖⁻¹ := by
    have := hadm.small
    gcongr; linarith
  simp only [Pi.add_apply]
  set P := Ef l p z + Cr l p (al F t A p) (be F t A p) z
  set g := b.E z - Ef l p z
  have hP : ‖P‖ ≤ (Cg + Cc) * ‖z - p‖⁻¹ := (norm_add_le _ _).trans (by linarith)
  have d1 := S.norm_D F t hzS P
  have d2 := S.norm_D F t hzS g
  have e : S.Hh F t p z = 2 * ⟪D F t A z P, D F t A z g⟫_ℝ + ‖D F t A z g‖ ^ 2 := by
    change ‖D F t A z (P + g)‖ ^ 2 - ‖D F t A z P‖ ^ 2 = _
    rw [map_add, norm_add_sq_real]; ring
  rw [e, Real.norm_eq_abs]
  have d3 : |⟪D F t A z P, D F t A z g⟫_ℝ| ≤ (2 * ((Cg + Cc) * ‖z - p‖⁻¹)) * (2 * M) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (d1.trans (by linarith)) (d2.trans (by linarith))
      (norm_nonneg _) (by positivity))
  have d4 : ‖D F t A z g‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (d2.trans (by linarith)) 2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖D F t A z g‖)]
  calc _ ≤ 2 * ((2 * ((Cg + Cc) * ‖z - p‖⁻¹)) * (2 * M)) + (2 * M) ^ 2 := by linarith
    _ = _ := by ring

theorem rest_set : T F t A '' b.S \ ⋃ p ∈ b.pts, T F t A '' Hx l p = T F t A '' (b.S \ ⋃ p ∈ b.pts, Hx l p) := by
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨z, ⟨hz, fun h' => h ?_⟩, rfl⟩
    obtain ⟨p, hp, h'⟩ := mem_iUnion₂.mp h'
    exact mem_biUnion hp (mem_image_of_mem _ h')
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hz, fun h' => h ?_⟩
    obtain ⟨p, hp, w, hw, h'⟩ := mem_iUnion₂.mp h'
    rw [← S.T_injOn F t (S.P.sub p hp hw) hz h']
    exact mem_biUnion hp hw

omit S in
theorem meas_rest : MeasurableSet (b.S \ ⋃ p ∈ b.pts, Hx (l : ℂ) p) :=
  b.measurableSet_S.diff (Finset.measurableSet_biUnion _ fun p _ => Hx_meas _ p)

theorem Es_rest {z : ℂ} (hz : z ∈ b.S \ ⋃ p ∈ b.pts, Hx l p) :
    ‖Es b F t A l (T F t A z)‖ ^ 2 = A⁻¹ * ‖D F t A z (b.E z)‖ ^ 2 := by
  rw [S.Es_T F t hz.1, V₀_rest F t hz.2, S.sq_smul]

theorem rest_int : IntegrableOn (fun z => ‖D F t A z (b.E z)‖ ^ 2) (b.S \ ⋃ p ∈ b.pts, Hx l p) := by
  refine (S.P.rest_integrable.const_mul 4).mono' ((D_aesm F t (PoleData.aesm_E sdiff_subset)).norm.pow 2) ?_
  filter_upwards [ae_restrict_mem meas_rest] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc _ ≤ (2 * ‖b.E z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (S.norm_D F t hz.1 _) 2
    _ = _ := by ring

/-- **The splitting on the sphere.** -/
theorem split_T {W : ℂ → ℝ} (hW : ∀ p ∈ b.pts, Tendsto (fun η =>
      (∫ y in T F t A '' Hx l p \ ball (T F t A p) η, ‖S.G F t p y‖ ^ 2 ∂σ) / (2 * π) + log η) (𝓝[>] 0) (𝓝 (W p)))
    (hG : ∀ p ∈ b.pts, ∀ η > 0, IntegrableOn (fun y => ‖S.G F t p y‖ ^ 2) (T F t A '' Hx l p \ ball (T F t A p) η) σ) :
    Split σ b.pts (T F t A) (T F t A '' b.S) (fun p => T F t A '' Hx l p) (fun y => ‖Es b F t A l y‖ ^ 2)
      (fun p y => ‖S.G F t p y‖ ^ 2) (fun p y => ‖Es b F t A l y‖ ^ 2 - ‖S.G F t p y‖ ^ 2) W where
  meas p hp := S.measurableSet_T F t (Hx_meas _ p) (S.P.sub p hp)
  sub p hp := image_mono (S.P.sub p hp)
  disj p hp q hq h := by
    rw [← (S.T_injOn F t).image_inter (S.P.sub p hp) (S.P.sub q hq), (S.P.disj p hp q hq h).inter_eq,
      image_empty, measure_empty]
  nhd := S.nhd_T F t
  rest := by
    rw [S.rest_set, S.integrableOn_T F t meas_rest sdiff_subset]
    exact IntegrableOn.congr_fun ((S.rest_int F t).const_mul A⁻¹) (fun z hz => (S.Es_rest F t hz).symm) meas_rest
  eq p _ := Eventually.of_forall fun z => by ring
  int_g := hG
  int_h p hp := by
    rw [S.integrableOn_T F t (Hx_meas _ p) (S.P.sub p hp)]
    exact IntegrableOn.congr_fun ((S.Hh_integrable F t hp).const_mul A⁻¹) (fun z hz => (S.h_T F t hp hz).symm) (Hx_meas _ p)
  null p hp := by
    have hs : ({p} : Set ℂ) ⊆ b.S := singleton_subset_iff.mpr (pts_mem hp)
    have h := S.integral_T F t (measurableSet_singleton p) hs (fun _ => 1)
    have hv : volume ({p} : Set ℂ) = 0 := measure_singleton p
    rw [setIntegral_const, setIntegral_const, image_singleton, measureReal_def, measureReal_def, hv] at h
    simp only [smul_eq_mul, mul_one, ENNReal.toReal_zero, mul_zero] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
  lim := hW

end Su

/-- The fixed error integral at a pole. -/
def errI (l M Cg Cc : ℝ) (p : ℂ) : ℝ := ∫ z in Hx l p, (M ^ 2 + (2 * Cg * M + 12 * Cc * M) * ‖z - p‖⁻¹)

/-- **The energy on the sphere**, with a constant that depends only on `b`. -/
theorem exists_energy {b : Block} {l M R₀ : ℝ} (P : PoleData b l M) (hR1 : 1 ≤ R₀) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (A : ℝ) (_ : Su b A l M R₀) (F : Frame) (t : ℝ),
      (∀ η > 0, IntegrableOn (fun y => ‖Es b F t A l y‖ ^ 2) (T F t A '' b.S \ ⋃ p ∈ b.pts, ball (T F t A p) η) σ) ∧
      ∃ W, W ≤ b.W + b.pts.card * (log A / 2) + K * A ∧
        Tendsto (fun η => (∫ y in T F t A '' b.S \ ⋃ p ∈ b.pts, ball (T F t A p) η, ‖Es b F t A l y‖ ^ 2 ∂σ) /
          (2 * π) + b.pts.card * log η) (𝓝[>] 0) (𝓝 W) := by
  obtain ⟨CN, hCN0, hCN⟩ := cell_lim
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradH_bound
  obtain ⟨Cc, hCc0, hCc⟩ := exists_corr_small
  have hM := P.M_nonneg
  set I := ∫ z in b.S \ ⋃ p ∈ b.pts, Hx l p, ‖b.E z‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have herr : ∀ p, 0 ≤ errI l M Cg Cc p := fun p => integral_nonneg fun z => by
    have := inv_nonneg.mpr (norm_nonneg (z - p)); positivity
  refine ⟨2 * R₀ ^ 2 * I / (2 * π) + ∑ p ∈ b.pts, (CN * (2 * R₀ ^ 2 + 8 * R₀) +
    2 * R₀ ^ 2 * errI l M Cg Cc p / (2 * π)), ?_, fun A S F t => ?_⟩
  · have : 0 ≤ ∑ p ∈ b.pts, (CN * (2 * R₀ ^ 2 + 8 * R₀) + 2 * R₀ ^ 2 * errI l M Cg Cc p / (2 * π)) :=
      Finset.sum_nonneg fun p _ => by have := herr p; positivity
    positivity
  have hA := S.hA
  have hs : 2 * (√A * R₀) ^ 2 = 2 * R₀ ^ 2 * A := by rw [mul_pow, sq_sqrt hA.le]; ring
  -- the cells
  have hcell : ∀ p ∈ b.pts, (∀ η > 0, IntegrableOn (fun y => ‖S.G F t p y‖ ^ 2)
      (T F t A '' Hx l p \ ball (T F t A p) η) σ) ∧ ∃ W : ℝ,
      W ≤ eHex + log l + log A / 2 + CN * (2 * R₀ ^ 2 + 8 * R₀) * A ∧
      Tendsto (fun η => (∫ y in T F t A '' Hx l p \ ball (T F t A p) η, ‖S.G F t p y‖ ^ 2 ∂σ) / (2 * π) + log η)
        (𝓝[>] 0) (𝓝 W) := by
    intro p hp
    have ha : 0 < l * √A := mul_pos S.P.pos S.sq_pos
    obtain ⟨h1, W, h2, h3⟩ := hCN _ (pow_pos ha 2) (S.small F t hp) (by rw [S.small_s F t hp]; linarith [S.s_le])
    rw [S.small_image F t hp, S.small_pt F t hp] at h1 h3
    rw [S.G_eq F t hp]
    refine ⟨h1, W, h2.trans ?_, h3⟩
    rw [S.small_s F t hp, S.small_o F t hp, rhoOf_eq (sq_nonneg _), Real.sqrt_sq ha.le, Real.log_pow,
      Real.log_mul S.P.pos.ne' S.sq_pos.ne', Real.log_sqrt hA.le]
    have hs1 : (2 * (√A * R₀) ^ 2) ^ 2 ≤ 2 * R₀ ^ 2 * A := by
      have h0 : 0 ≤ 2 * (√A * R₀) ^ 2 := by positivity
      rw [← hs]; nlinarith [S.s_le]
    have ho : 4 * (√A * R₀) * (l * √A * spacing) ≤ 8 * R₀ * A := by
      have h8 := Flat.spacing_lt
      have h9 : l * spacing ≤ 1 * 2 := mul_le_mul S.P.le_one (by linarith) spacing_pos.le zero_le_one
      have e : 4 * (√A * R₀) * (l * √A * spacing) = 4 * R₀ * (√A * √A) * (l * spacing) := by ring
      rw [e, mul_self_sqrt hA.le]
      have : 0 ≤ 4 * R₀ * A := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hs1 ho) hCN0
    push_cast
    linarith
  choose! W hWle hWlim using fun p hp => (hcell p hp).2
  have hSp := S.split_T F t hWlim fun p hp => (hcell p hp).1
  refine ⟨fun η hη => hSp.integrable hη, _, ?_, hSp.tendsto⟩
  -- comparison with the plane
  have h1 : ∫ y in T F t A '' b.S \ ⋃ p ∈ b.pts, T F t A '' Hx l p, ‖Es b F t A l y‖ ^ 2 ∂σ ≤
      (1 + 2 * R₀ ^ 2 * A) * I := by
    rw [S.rest_set, S.integral_T F t Su.meas_rest sdiff_subset,
      setIntegral_congr_fun Su.meas_rest (fun z hz => S.Es_rest F t hz), integral_const_mul,
      mul_inv_cancel_left₀ hA.ne', hI, ← integral_const_mul]
    refine setIntegral_mono_on (S.rest_int F t) (S.P.rest_integrable.const_mul _) Su.meas_rest fun z hz => ?_
    have := (abs_le.mp (S.strain_D F t hz.1 (b.E z))).2
    rw [hs] at this
    linarith
  have h2 : ∀ p ∈ b.pts, ∫ y in T F t A '' Hx l p, (‖Es b F t A l y‖ ^ 2 - ‖S.G F t p y‖ ^ 2) ∂σ ≤
      (∫ z in Hx l p, (‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2)) + 2 * R₀ ^ 2 * A * errI l M Cg Cc p := by
    intro p hp
    have hi : IntegrableOn (fun z => M ^ 2 + (2 * Cg * M + 12 * Cc * M) * ‖z - p‖⁻¹) (Hx l p) :=
      (P.const_integrable (M ^ 2) p).add ((integrableOn_inv (q := p) (ofReal_ne P.pos)).const_mul _)
    rw [S.integral_T F t (Hx_meas _ p) (P.sub p hp),
      setIntegral_congr_fun (Hx_meas _ p) (fun z hz => S.h_T F t hp hz), integral_const_mul,
      mul_inv_cancel_left₀ hA.ne', errI, ← integral_const_mul, ← integral_add (P.diff_integrable hp) (hi.const_mul _)]
    refine integral_mono_ae (S.Hh_integrable F t hp) ((P.diff_integrable hp).add (hi.const_mul _)) ?_
    filter_upwards [ae_restrict_mem (Hx_meas (l : ℂ) p), ae_restrict_of_ae (Measure.ae_ne volume p)] with z hz hzp
    have := S.Hh_le F t hCg0 hCc0 hCg hCc hp hz hzp
    rw [hs] at this
    exact this
  have hπ : 0 < 2 * π := by positivity
  have h3 := div_le_div_of_nonneg_right h1 hπ.le
  have h4 : ∑ p ∈ b.pts, (W p + (∫ y in T F t A '' Hx l p, (‖Es b F t A l y‖ ^ 2 - ‖S.G F t p y‖ ^ 2) ∂σ) / (2 * π)) ≤
      ∑ p ∈ b.pts, ((eHex + log l + (∫ z in Hx l p, (‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2)) / (2 * π)) + log A / 2 +
        (CN * (2 * R₀ ^ 2 + 8 * R₀) + 2 * R₀ ^ 2 * errI l M Cg Cc p / (2 * π)) * A) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have h5 := div_le_div_of_nonneg_right (h2 p hp) hπ.le
    have h6 := hWle p hp
    rw [add_div] at h5
    have e : 2 * R₀ ^ 2 * errI l M Cg Cc p / (2 * π) * A = 2 * R₀ ^ 2 * A * errI l M Cg Cc p / (2 * π) := by ring
    linarith
  have h5 : ∀ u v : ℂ → ℝ, ∑ p ∈ b.pts, (u p + log A / 2 + v p * A) =
      ∑ p ∈ b.pts, u p + b.pts.card * (log A / 2) + (∑ p ∈ b.pts, v p) * A := fun u v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  rw [h5 (fun p => eHex + log l + (∫ z in Hx l p, (‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2)) / (2 * π))] at h4
  rw [P.W_eq, ← hI]
  have e : (1 + 2 * R₀ ^ 2 * A) * I / (2 * π) = I / (2 * π) + 2 * R₀ ^ 2 * I / (2 * π) * A := by ring
  linarith

end Transfer

open Transfer in
/-- **(T) Transfer of blocks.** -/
theorem blockTransfer : BlockTransfer := by
  classical
  intro b κ hκ
  obtain ⟨l, M, P⟩ := exists_poleData b
  obtain ⟨R₀, hR1, hR⟩ := PoleData.S_bounded b
  have hR0 : 0 < R₀ := by linarith
  obtain ⟨K, hK, hE⟩ := exists_energy P hR1
  refine ⟨min ((1 / (20 * R₀)) ^ 2) (κ / (K + 1)), by positivity, fun A hA hAη F t => ?_⟩
  have h1 : √A * R₀ ≤ 1 / 20 := by
    have h2 : √A ≤ 1 / (20 * R₀) := Real.sqrt_le_iff.mpr ⟨by positivity, (hAη.trans_le (min_le_left _ _)).le⟩
    calc √A * R₀ ≤ 1 / (20 * R₀) * R₀ := by gcongr
      _ = 1 / 20 := by field_simp
  have hKA : K * A ≤ κ := by
    have h2 := (hAη.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  have S : Su b A l M R₀ := ⟨P, hA, hR1, hR, h1⟩
  obtain ⟨hint, W, hW, hlim⟩ := hE A S F t
  have hinj : Set.InjOn (Transfer.T F t A) b.pts := (S.T_injOn F t).mono fun p hp => Su.pts_mem hp
  have hcard : (b.pts.image (Transfer.T F t A)).card = b.pts.card := Finset.card_image_of_injOn hinj
  have hU : ∀ η, ⋃ x ∈ b.pts.image (Transfer.T F t A), ball x η = ⋃ p ∈ b.pts, ball (Transfer.T F t A p) η :=
    fun η => Finset.set_biUnion_finset_image
  have hD : blockImg b F A t = Transfer.T F t A '' b.S := by
    ext y
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, Subtype.ext ((S.coe_T F t hz).trans h)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (S.coe_T F t hz).symm⟩
  obtain ⟨r, hr, hnhd⟩ := S.nhd_T F t
  obtain ⟨r', hr', K', hpole⟩ := S.pole_T F t
  refine ⟨{ D := Transfer.T F t A '' b.S
            pts := b.pts.image (Transfer.T F t A)
            E := Es b F t A l
            W := W
            measurableSet_D := S.measurableSet_T F t b.measurableSet_S subset_rfl
            area := by rw [hcard]; exact S.area_T F t
            mem_interior := fun x hx => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨r, hr, fun y hy => image_mono (P.sub p hp) (hnhd p hp hy)⟩
            aestronglyMeasurable_E := S.Es_aesm F t
            sq_integrable := fun η hη => by rw [hU]; exact hint η hη
            pole_bound := ⟨r', hr', K', fun x hx y hy hne hd => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact hpole p hp y hy hne hd⟩
            weak_div := fun φ hφ => by
              rw [Finset.sum_image hinj]; exact S.weak_T F t φ hφ
            energy := by simp only [hU, hcard]; exact hlim }, hD.symm, hcard, ?_⟩
  exact hW.trans (by linarith)

end Paper3.SqrtLimit.U
