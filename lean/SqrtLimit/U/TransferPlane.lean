import SqrtLimit.U.FlatBlocks

/-!
# Node U, (T), part 2: planar preparation

* `Cr l p α β`: the correction `J∇(χh)` of `SqrtUpper/C/Field`, scaled to the hexagon `Hx l p`; size `C ‖β‖/|z − p|`
  (`exists_Cr_bound`), weakly divergence free (`Cr_weak`).
* `PoleData b l M`: small disjoint hexagons `Hx l p ⊆ S` around the poles of a block on which `E − Ef l p` is bounded by
  `M`; `W_eq`: the energy of the block, split into these hexagons and the rest.
* `quad_le`: the pointwise estimate for the transferred energy density.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Transfer

open SphericalLogEnergy SphericalLogEnergy.Triangular
open SphericalLogEnergy.Sector (inradius)
open Paper3.SqrtUpper (eHex)
open Paper3.SqrtUpper.H
open Paper3.SqrtUpper.C
open Paper3.SqrtLimit.U.Flat

/-! ### The correction -/

/-- `|corr| ≤ C ‖β‖/|u|`. -/
theorem exists_corr_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (β : ℂ), SqrtUpper.C.Adm α β → ∀ u : ℂ, u ≠ 0 → ‖corr α β u‖ ≤ C * ‖β‖ / ‖u‖ := by
  obtain ⟨K, hK, hKb⟩ := exists_cut'_bound
  have hr0 := rOut_pos
  refine ⟨3 + K * rOut, by positivity, fun α β h u h0 => ?_⟩
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr h0
  by_cases hr : ‖u‖ < rOut
  · have hB : ‖β * unitv u ^ 2‖ = ‖β‖ := by rw [norm_mul, norm_pow, norm_unitv h0, one_pow, mul_one]
    have hadm : SqrtUpper.C.Adm α (β * unitv u ^ 2) := ⟨h.nonneg, hB ▸ h.det, hB ▸ h.small⟩
    have hk : |kf α β u| ≤ 3 * ‖β‖ := by rw [← hB]; exact hadm.kB_abs
    have he : |etaf α β u| ≤ ‖β‖ := by rw [← hB]; exact hadm.eta_bounds.1
    rw [corr_of_lt hr, norm_mul, norm_unitv h0, mul_one]
    calc ‖((cut ‖u‖ * kf α β u / ‖u‖ : ℝ) : ℂ) + ((cut' ‖u‖ * etaf α β u : ℝ) : ℂ) * Complex.I‖
        ≤ |cut ‖u‖ * kf α β u / ‖u‖| + |cut' ‖u‖ * etaf α β u| := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 3 * ‖β‖ / ‖u‖ + K * ‖β‖ := by
          refine add_le_add ?_ ?_
          · rw [abs_div, abs_mul, abs_norm]
            refine div_le_div_of_nonneg_right ?_ hn.le
            calc |cut ‖u‖| * |kf α β u| ≤ 1 * (3 * ‖β‖) := by
                  gcongr
                  rw [abs_of_nonneg (cut_nonneg _)]; exact cut_le_one _
              _ = _ := one_mul _
          · rw [abs_mul]; exact mul_le_mul (hKb _) he (abs_nonneg _) hK
      _ ≤ _ := by
          have : K * ‖β‖ ≤ K * rOut * ‖β‖ / ‖u‖ := by
            rw [le_div_iff₀ hn]
            have : K * ‖β‖ * ‖u‖ ≤ K * ‖β‖ * rOut := mul_le_mul_of_nonneg_left hr.le (by positivity)
            linarith
          calc _ ≤ 3 * ‖β‖ / ‖u‖ + K * rOut * ‖β‖ / ‖u‖ := by linarith
            _ = _ := by ring
  · rw [corr_of_ge (not_lt.mp hr), norm_zero]; positivity

/-- The scaled correction at the pole `p`. -/
def Cr (l : ℝ) (p : ℂ) (α : ℝ) (β : ℂ) (z : ℂ) : ℂ := (l⁻¹ : ℝ) • corr α β ((z - p) / (l : ℂ))

variable {l : ℝ} {p : ℂ} {α : ℝ} {β : ℂ}

theorem measurable_Cr (l : ℝ) (p : ℂ) (α : ℝ) (β : ℂ) : Measurable (Cr l p α β) := by
  have h : Measurable fun z : ℂ => corr α β ((z - p) / (l : ℂ)) :=
    (measurable_corr α β).comp ((measurable_id.sub_const p).div_const _)
  exact h.const_smul (l⁻¹ : ℝ)

theorem ofReal_ne (hl : 0 < l) : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'

theorem norm_ofReal (hl : 0 < l) : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_of_nonneg hl.le]

theorem Cr_zero {z : ℂ} (hz : z ∉ Hx l p) : Cr l p α β z = 0 := by
  rw [Cr, corr_of_ge, smul_zero]
  exact (rOut_lt_inradius.trans (norm_gt_of_not_mem_hex hz)).le

theorem Cr_bound (hl : 0 < l) {C : ℝ} (hC : ∀ (α : ℝ) (β : ℂ), SqrtUpper.C.Adm α β → ∀ u : ℂ, u ≠ 0 → ‖corr α β u‖ ≤ C * ‖β‖ / ‖u‖)
    (h : SqrtUpper.C.Adm α β) {z : ℂ} (hz : z ≠ p) : ‖Cr l p α β z‖ ≤ C * ‖β‖ / ‖z - p‖ := by
  have hw := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [Cr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
  calc l⁻¹ * _ ≤ l⁻¹ * (C * ‖β‖ / ‖(z - p) / (l : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (hC α β h _ (div_ne_zero (sub_ne_zero.mpr hz) (ofReal_ne hl))) (by positivity)
    _ = _ := by rw [norm_div, norm_ofReal hl]; field_simp

/-- `Ef + Cr` is the scaled cell field. -/
theorem Ef_add_Cr (z : ℂ) : Ef l p z + Cr l p α β z = (l⁻¹ : ℝ) • field α β ((z - p) / (l : ℂ)) := by
  rw [Ef, Cr, field, smul_add, Complex.conj_ofReal, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_inv, div_eq_inv_mul]

theorem Cr_integrable (hl : 0 < l) (h : SqrtUpper.C.Adm α β) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun z => fderiv ℝ ψ z (Cr l p α β z)) (Hx l p) := by
  obtain ⟨C, hC0, hC⟩ := exists_corr_small
  obtain ⟨M, hM⟩ := (Hx_compact (q := p) (ofReal_ne hl)).exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).continuousOn
  refine ((integrableOn_inv (q := p) (ofReal_ne hl)).const_mul (max M 0 * (C * ‖β‖))).mono'
    ((ContinuousLinearMap.measurable_apply₂.comp
      ((measurable_fderiv ℝ ψ).prodMk (measurable_Cr l p α β))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (Hx_meas (l : ℂ) p), ae_restrict_of_ae (Measure.ae_ne volume p)] with z h1 h2
  calc _ ≤ ‖fderiv ℝ ψ z‖ * ‖Cr l p α β z‖ := (fderiv ℝ ψ z).le_opNorm _
    _ ≤ max M 0 * (C * ‖β‖ / ‖z - p‖) := mul_le_mul ((hM z h1).trans (le_max_left _ _)) (Cr_bound hl hC h h2)
        (norm_nonneg _) (le_max_right _ _)
    _ = _ := by ring

/-- The correction is weakly divergence free. -/
theorem Cr_weak (hl : 0 < l) (h : SqrtUpper.C.Adm α β) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ z in Hx l p, fderiv ℝ ψ z (Cr l p α β z) = 0 := by
  have ha := ofReal_ne hl
  have hψ' : ContDiff ℝ 1 (fun u => ψ (p + (l : ℂ) * u)) := hψ.comp (by fun_prop)
  have hg := corr_weak isOpen_univ (subset_univ _) hψ'.contDiffOn h
  rw [integral_Hx ha]
  have e : ∀ u, fderiv ℝ ψ (p + (l : ℂ) * u) (Cr l p α β (p + (l : ℂ) * u)) =
      (l ^ 2)⁻¹ * fderiv ℝ (fun u => ψ (p + (l : ℂ) * u)) u (corr α β u) := by
    intro u
    have h1 := ((hψ.differentiable one_ne_zero (p + (l : ℂ) * u)).hasFDerivAt.comp u
      (mul_hasFDerivAt (l : ℂ) p u)).fderiv
    change fderiv ℝ (fun u => ψ (p + (l : ℂ) * u)) u = _ at h1
    rw [h1, ContinuousLinearMap.comp_apply, ← smul_eq_mul (l ^ 2)⁻¹, ← map_smul, Cr, add_sub_cancel_left,
      mul_div_cancel_left₀ _ ha]
    congr 1
    rw [ContinuousLinearMap.mul_apply', Complex.real_smul, Complex.real_smul]
    push_cast; field_simp
  simp_rw [e]
  rw [integral_const_mul, hg, mul_zero, mul_zero]

/-! ### The pointwise estimate -/

theorem inner_close {D : ℂ →L[ℝ] Space} {s : ℝ} (hD : ∀ v, |‖D v‖ ^ 2 - ‖v‖ ^ 2| ≤ s * ‖v‖ ^ 2)
    (v w : ℂ) : ⟪D v, D w⟫_ℝ ≤ ⟪v, w⟫_ℝ + s * ‖v‖ * ‖w‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv' := norm_pos_iff.mpr hv
  have hw' := norm_pos_iff.mpr hw
  -- polarisation for `v' = |w| v`, `w' = |v| w`
  set v' := ‖w‖ • v
  set w' := ‖v‖ • w
  have n1 : ‖v'‖ = ‖v‖ * ‖w‖ := by rw [norm_smul, norm_norm, mul_comm]
  have n2 : ‖w'‖ = ‖v‖ * ‖w‖ := by rw [norm_smul, norm_norm]
  have a1 := (abs_le.mp (hD (v' + w'))).2
  have a2 := (abs_le.mp (hD (v' - w'))).1
  rw [map_add, norm_add_sq_real (D v'), norm_add_sq_real v'] at a1
  rw [map_sub, norm_sub_sq_real (D v'), norm_sub_sq_real v'] at a2
  rw [n1, n2] at a1 a2
  have b : ⟪D v', D w'⟫_ℝ ≤ ⟪v', w'⟫_ℝ + s * (‖v‖ * ‖w‖) ^ 2 := by linarith
  have c1 : ⟪D v', D w'⟫_ℝ = (‖v‖ * ‖w‖) * ⟪D v, D w⟫_ℝ := by
    simp only [v', w', map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have c2 : ⟪v', w'⟫_ℝ = (‖v‖ * ‖w‖) * ⟪v, w⟫_ℝ := by
    simp only [v', w', real_inner_smul_left, real_inner_smul_right]; ring
  rw [c1, c2] at b
  have hp : 0 < ‖v‖ * ‖w‖ := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc _ ≤ _ := b
    _ = _ := by ring

/-- With the reference field `e`, the correction `c` and the bounded part `g`. -/
theorem quad_le {D : ℂ →L[ℝ] Space} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hD : ∀ v, |‖D v‖ ^ 2 - ‖v‖ ^ 2| ≤ s * ‖v‖ ^ 2) (e c g : ℂ) :
    ‖D (e + c + g)‖ ^ 2 - ‖D (e + c)‖ ^ 2 ≤ ‖e + g‖ ^ 2 - ‖e‖ ^ 2 +
      (s * ‖g‖ ^ 2 + 2 * s * ‖e‖ * ‖g‖ + 4 * ‖c‖ * ‖g‖) := by
  have h1 := inner_close hD (e + c) g
  have h2 := (abs_le.mp (hD g)).2
  rw [map_add D (e + c) g, norm_add_sq_real, norm_add_sq_real e]
  have h3 : ⟪e + c, g⟫_ℝ ≤ ⟪e, g⟫_ℝ + ‖c‖ * ‖g‖ := by
    rw [inner_add_left]; linarith [real_inner_le_norm c g]
  have h4 : s * ‖e + c‖ * ‖g‖ ≤ s * ‖e‖ * ‖g‖ + ‖c‖ * ‖g‖ := by
    have h5 : ‖e + c‖ * ‖g‖ ≤ (‖e‖ + ‖c‖) * ‖g‖ := mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    have h6 : s * (‖c‖ * ‖g‖) ≤ 1 * (‖c‖ * ‖g‖) := mul_le_mul_of_nonneg_right hs1 (by positivity)
    nlinarith
  linarith

/-! ### The poles of a block -/

variable {b : Block}

/-- Small hexagons around the poles. -/
structure PoleData (b : Block) (l M : ℝ) : Prop where
  pos : 0 < l
  le_one : l ≤ 1
  M_nonneg : 0 ≤ M
  sub : ∀ p ∈ b.pts, Hx l p ⊆ b.S
  disj : ∀ p ∈ b.pts, ∀ q ∈ b.pts, p ≠ q → Disjoint (Hx l p) (Hx l q)
  bound : ∀ p ∈ b.pts, ∀ z ∈ Hx l p, z ≠ p → ‖b.E z - Ef l p z‖ ≤ M

theorem Hx_dist (hl : 0 < l) {z : ℂ} (hz : z ∈ Hx l p) : ‖z - p‖ < l := by
  have h := Hx_norm (ofReal_ne hl) hz
  rw [norm_ofReal hl] at h
  have h8 := Flat.spacing_lt
  nlinarith

theorem exists_poleData (b : Block) : ∃ l M, PoleData b l M := by
  obtain ⟨r₁, hr₁, -, h1⟩ := uniform b.pts (Q := fun p r _ => ball p r ⊆ b.S)
    (fun p r r' _ _ h h1 _ => (ball_subset_ball h1).trans h)
    (fun p hp => by obtain ⟨r, hr, h⟩ := b.pts_interior p hp; exact ⟨r, hr, 0, h⟩)
  obtain ⟨r₂, hr₂, -, h2⟩ := uniform b.pts (Q := fun p r _ => ∀ q ∈ b.pts, p ≠ q → r ≤ ‖p - q‖)
    (fun p r r' _ _ h h1 _ q hq hne => h1.trans (h q hq hne))
    (fun p _ => by
      obtain ⟨r, hr, -, h⟩ := uniform b.pts (Q := fun q r _ => p ≠ q → r ≤ ‖p - q‖)
        (fun q r r' _ _ h h1 _ hne => h1.trans (h hne))
        (fun q _ => by
          by_cases hpq : p = q
          · exact ⟨1, one_pos, 0, fun h => absurd hpq h⟩
          · exact ⟨‖p - q‖, norm_pos_iff.mpr (sub_ne_zero.mpr hpq), 0, fun _ => le_rfl⟩)
      exact ⟨r, hr, 0, h⟩)
  obtain ⟨r₃, hr₃, M₃, h3⟩ := b.pole_bound
  set l := min (min 1 r₁) (min (r₂ / 2) r₃) with hl
  have hl0 : 0 < l := lt_min (lt_min one_pos hr₁) (lt_min (by positivity) hr₃)
  have hl1 : l ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hl2 : l ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hl3 : l ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ p ∈ b.pts, Hx l p ⊆ b.S := fun p hp z hz =>
    h1 p hp (by rw [mem_ball, dist_eq_norm]; exact (Hx_dist hl0 hz).trans_le hl1)
  obtain ⟨-, -, M, hM⟩ := uniform b.pts
    (Q := fun p _ M => ∀ z ∈ Hx l p, z ≠ p → ‖b.E z - Ef l p z‖ ≤ M)
    (fun p _ _ M M' h _ h1 z hz hne => (h z hz hne).trans h1)
    (fun p hp => by
      obtain ⟨M', -, h⟩ := Ef_pole (ofReal_ne hl0) p
      refine ⟨1, one_pos, M₃ + M', fun z hz hne => ?_⟩
      have e : b.E z - Ef l p z = (b.E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)) -
        (Ef l p z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add
        (h3 p hp z (hsub p hp hz) hne ((Hx_dist hl0 hz).trans_le hl3)) (h z hz hne)))
  refine ⟨l, max M 0, hl0, (min_le_left _ _).trans (min_le_left _ _), le_max_right _ _, hsub, ?_,
    fun p hp z hz hne => (hM p hp z hz hne).trans (le_max_left _ _)⟩
  intro p hp q hq hne
  rw [disjoint_left]
  intro z hz hz'
  have a1 := Hx_dist hl0 hz
  have a2 := Hx_dist hl0 hz'
  have a3 := h2 p hp q hq hne
  have a4 : ‖p - q‖ ≤ ‖z - q‖ + ‖z - p‖ := by
    have : p - q = (z - q) - (z - p) := by ring
    rw [this]; exact norm_sub_le _ _
  linarith

namespace PoleData

variable {M : ℝ} (P : PoleData b l M)
include P

theorem near {p : ℂ} (_hp : p ∈ b.pts) : ball p (l * inradius) ⊆ Hx l p := by
  have := Hx_ball (q := p) (ofReal_ne P.pos); rwa [norm_ofReal P.pos] at this

theorem rad_pos : 0 < l * inradius := mul_pos P.pos inradius_pos

/-- `|E|²` is integrable off the hexagons. -/
theorem rest_integrable : IntegrableOn (fun z => ‖b.E z‖ ^ 2) (b.S \ ⋃ p ∈ b.pts, Hx l p) :=
  (b.sq_integrable _ P.rad_pos).mono_set (sdiff_subset_sdiff_right (iUnion₂_mono fun _ hp => P.near hp))

omit P in
theorem S_bounded (b : Block) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z ∈ b.S, ‖z‖ < R₀ := by
  refine ⟨1 + (|b.xl - 2| + |b.xr + 2|) + b.win * b.R, ?_, fun z hz => ?_⟩
  · have := b.R_ge; have := abs_nonneg (b.xl - 2); have := abs_nonneg (b.xr + 2)
    have : (0 : ℝ) ≤ b.win * b.R := by positivity
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := b.S_subset z hz
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    rw [abs_of_nonneg h3]
    have : |z.re| ≤ |b.xl - 2| + |b.xr + 2| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (b.xl - 2), abs_nonneg (b.xr + 2)]
      · linarith [le_abs_self (b.xr + 2), abs_nonneg (b.xl - 2)]
    linarith

omit P in
theorem volume_ne_top (b : Block) : volume b.S ≠ ⊤ := by
  obtain ⟨R₀, -, h⟩ := S_bounded b
  exact ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : ℂ)) (r := R₀)).ne
    (measure_mono fun z hz => mem_ball_zero_iff.mpr (h z hz))

omit P in
theorem aesm_E {T : Set ℂ} (hT : T ⊆ b.S) : AEStronglyMeasurable b.E (volume.restrict T) :=
  b.aestronglyMeasurable_E.mono_measure (Measure.restrict_mono hT le_rfl)

theorem E_bound {C : ℝ} (hC : ∀ z ∈ referenceHexagon, z ≠ 0 → ‖gradH z‖ ≤ C / ‖z‖) {p : ℂ} (hp : p ∈ b.pts)
    {z : ℂ} (hz : z ∈ Hx l p) (hzp : z ≠ p) : ‖b.E z‖ ≤ C * ‖z - p‖⁻¹ + M := by
  have h1 := P.bound p hp z hz hzp
  have h2 := Ef_bound (ofReal_ne P.pos) hC hz hzp
  rw [div_eq_mul_inv] at h2
  have : b.E z = Ef l p z + (b.E z - Ef l p z) := by ring
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

theorem const_integrable (c : ℝ) (p : ℂ) : IntegrableOn (fun _ : ℂ => c) (Hx l p) :=
  integrableOn_const (Hx_volume_ne_top (ofReal_ne P.pos))

/-- `E` is integrable on `S`. -/
theorem E_integrable : IntegrableOn b.E b.S := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  have e : b.S = (b.S \ ⋃ p ∈ b.pts, Hx l p) ∪ ⋃ p ∈ b.pts, Hx l p := by
    rw [sdiff_union_self, union_eq_left.mpr (iUnion₂_subset P.sub)]
  rw [e]
  refine IntegrableOn.union ?_ ?_
  · have hf : volume (b.S \ ⋃ p ∈ b.pts, Hx l p) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_ne_top b) (measure_mono sdiff_subset)
    refine ((integrableOn_const (C := (1 : ℝ)) hf).add P.rest_integrable).mono' (aesm_E sdiff_subset) ?_
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖b.E z‖ - 1), norm_nonneg (b.E z)]
  · refine (integrableOn_finset_iUnion).mpr fun p hp => ?_
    refine (((integrableOn_inv (q := p) (ofReal_ne P.pos)).const_mul C).add (P.const_integrable M p)).mono'
      (aesm_E (P.sub p hp)) ?_
    filter_upwards [ae_restrict_mem (Hx_meas (l : ℂ) p), ae_restrict_of_ae (Measure.ae_ne volume p)] with z h1 h2
    exact P.E_bound hC hp h1 h2

theorem diff_integrable {p : ℂ} (hp : p ∈ b.pts) :
    IntegrableOn (fun z => ‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2) (Hx l p) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradH_bound
  refine (((integrableOn_inv (q := p) (ofReal_ne P.pos)).const_mul (2 * C * M)).add
    (P.const_integrable (M ^ 2) p)).mono'
    (((aesm_E (P.sub p hp)).norm.pow 2).sub ((measurable_Ef (l : ℂ) p).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (Hx_meas (l : ℂ) p), ae_restrict_of_ae (Measure.ae_ne volume p)] with z h1 h2
  have b1 := P.bound p hp z h1 h2
  have b2 := Ef_bound (ofReal_ne P.pos) hC h1 h2
  rw [div_eq_mul_inv] at b2
  have b3 := (abs_norm_sub_norm_le (b.E z) (Ef l p z)).trans b1
  have hM := P.M_nonneg
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, show ‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2 =
    (‖b.E z‖ - ‖Ef l p z‖) * ((‖b.E z‖ - ‖Ef l p z‖) + 2 * ‖Ef l p z‖) by ring, abs_mul]
  have b4 : |(‖b.E z‖ - ‖Ef l p z‖) + 2 * ‖Ef l p z‖| ≤ M + 2 * (C * ‖z - p‖⁻¹) := by
    refine (abs_add_le _ _).trans (add_le_add b3 ?_)
    rw [abs_of_nonneg (by positivity)]; linarith
  calc _ ≤ M * (M + 2 * (C * ‖z - p‖⁻¹)) := mul_le_mul b3 b4 (abs_nonneg _) hM
    _ = _ := by ring

theorem split : Split volume b.pts id b.S (Hx (l : ℂ)) (fun z => ‖b.E z‖ ^ 2) (fun p z => ‖Ef l p z‖ ^ 2)
    (fun p z => ‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2) (fun _ => eHex + log l) where
  meas p _ := Hx_meas _ p
  sub := P.sub
  disj p hp q hq h := by rw [(P.disj p hp q hq h).inter_eq, measure_empty]
  nhd := ⟨_, P.rad_pos, fun p hp => P.near hp⟩
  rest := P.rest_integrable
  eq p _ := Eventually.of_forall fun z => by ring
  int_g p _ η hη := Ef_sq_integrable (ofReal_ne P.pos) hη
  int_h p hp := P.diff_integrable hp
  null p _ := measure_singleton _
  lim p _ := by have := Hx_energy (q := p) (ofReal_ne P.pos); rwa [norm_ofReal P.pos] at this

/-- **The energy of the block, split.** -/
theorem W_eq : b.W = (∫ z in b.S \ ⋃ p ∈ b.pts, Hx l p, ‖b.E z‖ ^ 2) / (2 * π) +
    ∑ p ∈ b.pts, (eHex + log l + (∫ z in Hx l p, (‖b.E z‖ ^ 2 - ‖Ef l p z‖ ^ 2)) / (2 * π)) :=
  tendsto_nhds_unique b.energy P.split.tendsto

end PoleData

/-- The area of a block is its number of points. -/
theorem volume_S (b : Block) : volume.real b.S = b.pts.card := by
  have h := b.weak_div (fun _ => 1) contDiff_const
  have hg : ∀ z : ℂ, gradient (fun _ : ℂ => (1 : ℝ)) z = 0 := fun z => by simp [gradient]
  simp only [hg, inner_zero_right, integral_zero, Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const,
    smul_eq_mul] at h
  have := pi_pos
  nlinarith

end Paper3.SqrtLimit.U.Transfer
