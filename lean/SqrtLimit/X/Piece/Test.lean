import SqrtLimit.X.Piece.Push

/-!
# X1, part 13: test functions on the sphere and the weak identity of the raw field

A `C¹` function `φ` of the plane with support in the rectangle is carried to a Lipschitz function on the sphere
(`exists_test`); Chandler's `poleGradient_pairing` then gives the weak identity of `rawE` (`raw_weak`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace NNReal

namespace Paper3.SqrtLimit.X.PieceAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open Paper3.SqrtUpper (σ pole)
open Paper3.SqrtUpper.P1 (Frame rad)

variable {N : ℕ} {X : Configuration N} {F : Frame} {A L : ℝ} {P : Finset ℂ}

/-- The coordinates of a point of the sphere in the chart. -/
def iv (F : Frame) (v : Space) : ℂ := ⟨(Complex.log ⟨⟪v, F.u⟫_ℝ, ⟪v, F.v⟫_ℝ⟩).im, ⟪v, F.w⟫_ℝ⟩

theorem iv_Ψ (F : Frame) {z : ℂ} (h1 : |z.re| < π) (h2 : |z.im| < 1) : iv F (F.Ψ z) = z := by
  unfold iv
  rw [F.inner_Ψ_u, F.inner_Ψ_v, F.inner_Ψ_w, Complex.log_im]
  have hr := Paper3.SqrtUpper.P1.rad_pos h2
  have e : (⟨rad z.im * cos z.re, rad z.im * sin z.re⟩ : ℂ) =
      ((rad z.im : ℝ) : ℂ) * (Complex.cos (z.re : ℂ) + Complex.sin (z.re : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩]

theorem iv_contDiffAt (F : Frame) {v : Space} (h : 0 < ⟪v, F.u⟫_ℝ) : ContDiffAt ℝ 1 (iv F) v := by
  have hu : ContDiff ℝ 1 fun v : Space => ⟪v, F.u⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have hv : ContDiff ℝ 1 fun v : Space => ⟪v, F.v⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have hw : ContDiff ℝ 1 fun v : Space => ⟪v, F.w⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have mk : ∀ f g : Space → ℝ, ContDiffAt ℝ 1 f v → ContDiffAt ℝ 1 g v → ContDiffAt ℝ 1 (fun v => (⟨f v, g v⟩ : ℂ)) v := by
    intro f g hf hg
    have : (fun v => (⟨f v, g v⟩ : ℂ)) = fun v => Complex.ofRealCLM (f v) + Complex.ofRealCLM (g v) * Complex.I := by
      funext v; apply Complex.ext <;> simp
    rw [this]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v hf).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp v hg).mul contDiffAt_const)
  have h1 := mk _ _ hu.contDiffAt hv.contDiffAt
  have hs : (⟨⟪v, F.u⟫_ℝ, ⟪v, F.v⟫_ℝ⟩ : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl h)
  have h2 : ContDiffAt ℝ 1 (fun v : Space => Complex.log ⟨⟪v, F.u⟫_ℝ, ⟪v, F.v⟫_ℝ⟩) v :=
    ContDiffAt.comp (g := Complex.log) v ((Complex.contDiffAt_log (n := 1) hs).restrict_scalars ℝ) h1
  exact mk _ _ (Complex.imCLM.contDiff.contDiffAt.comp v h2) hw.contDiffAt

/-- The rectangle. -/
def Rc (A L : ℝ) : Set ℂ := recC (-A) A 0 L

theorem Rc_meas (A L : ℝ) : MeasurableSet (Rc A L) := (recC_closed _ _ _ _).measurableSet

namespace Pk

variable (H : Pk X F A L P)
include H

theorem Rc_sub : Rc A L ⊆ Bx L := fun _ hw => H.inB3 hw

theorem Rc_u {w : ℂ} (hw : w ∈ Bx L) : 9 / 10 ≤ ⟪(sphPt F N w : Space), F.u⟫_ℝ := by
  obtain ⟨a, b⟩ := H.cx.inB hw
  have hl := H.cx.hl
  rw [H.cx.coe hw, F.inner_Ψ_u]
  have h1 := rad_half (show |((tN N : ℂ) * w).im| ≤ 1 / 2 by linarith)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := ((tN N : ℂ) * w).re)
  have h3 : ((tN N : ℂ) * w).re ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (a.trans hl) 2
  have h4 : 95 / 100 ≤ rad ((tN N : ℂ) * w).im := by
    have h5 := Paper3.SqrtUpper.P1.rad_sq (show |((tN N : ℂ) * w).im| < 1 by linarith)
    have h6 : ((tN N : ℂ) * w).im ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b.trans hl) 2
    nlinarith [h1.1]
  have h7 : 99 / 100 ≤ cos ((tN N : ℂ) * w).re := by linarith
  have := mul_le_mul h4 h7 (by norm_num) (by linarith)
  linarith

/-- **Test functions.** -/
theorem exists_test {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ boxC (-A) A 0 L) :
    ∃ f : Point → ℝ, (∃ K, LipschitzWith K f) ∧ (∀ w ∈ Bx L, f (sphPt F N w) = φ w) ∧ ∀ y ∉ sphPt F N '' Rc A L, f y = 0 := by
  classical
  have ht := H.cx.t0
  have htc : (tN N : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hφ0 : ∀ w, w ∉ Rc A L → φ w = 0 := fun w hw => by
    by_contra h
    have := hsupp (subset_tsupport φ h)
    exact hw ⟨this.1.le, this.2.1.le, this.2.2.1.le, this.2.2.2.le⟩
  set f : Point → ℝ := fun y => if 1 / 2 < ⟪(y : Space), F.u⟫_ℝ then φ (iv F y / (tN N : ℂ)) else 0 with hf
  have h1 : ∀ w ∈ Bx L, f (sphPt F N w) = φ w := by
    intro w hw
    obtain ⟨a, b⟩ := H.cx.inB hw
    have hl := H.cx.hl
    rw [hf]
    simp only
    rw [if_pos (by linarith [H.Rc_u hw]), H.cx.coe hw, iv_Ψ F (by linarith [pi_gt_three]) (by linarith), mul_div_cancel_left₀ _ htc]
  have h2 : ∀ y ∉ sphPt F N '' Rc A L, f y = 0 := by
    intro y hy
    rw [hf]; simp only
    split_ifs with h
    swap
    · rfl
    obtain ⟨z, hz, -, hre⟩ := F.exists_preimage (norm_eq_of_mem_sphere y) (by linarith)
    have hv : |⟪(y : Space), F.v⟫_ℝ| ≤ 9 / 10 := by
      have h3 := F.norm_comb ⟪(y : Space), F.u⟫_ℝ ⟪(y : Space), F.v⟫_ℝ ⟪(y : Space), F.w⟫_ℝ
      rw [← F.expand, norm_eq_of_mem_sphere] at h3
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith [sq_nonneg ⟪(y : Space), F.w⟫_ℝ]
    have hre' : |z.re| < π := by
      refine hre.trans_lt ?_
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [pi_pos]
    by_cases him : |z.im| < 1
    · rw [← hz, iv_Ψ F hre' him]
      by_contra h4
      have h5 : z / (tN N : ℂ) ∈ Rc A L := by by_contra h6; exact h4 (hφ0 _ h6)
      refine hy ⟨_, h5, Subtype.ext ?_⟩
      rw [H.cx.coe (H.Rc_sub h5), mul_div_cancel₀ _ htc, hz]
    · -- the pole of the chart: `u`-coordinate zero
      exfalso
      have h5 : ⟪(y : Space), F.u⟫_ℝ = rad z.im * cos z.re := by rw [← hz, F.inner_Ψ_u]
      have h6 : rad z.im = 0 := by
        unfold rad; refine Real.sqrt_eq_zero_of_nonpos ?_
        nlinarith [sq_abs z.im, not_lt.mp him]
      rw [h5, h6, zero_mul] at h; linarith
  refine ⟨f, ?_, h1, h2⟩
  have hloc : LocallyLipschitzOn univ f := by
    intro y _
    have hcu : Continuous fun y : Point => ⟪(y : Space), F.u⟫_ℝ := by fun_prop
    by_cases h : 1 / 2 < ⟪(y : Space), F.u⟫_ℝ
    · have h3 : ContDiffAt ℝ 1 (fun v : Space => φ (iv F v / (tN N : ℂ))) (y : Space) :=
        hφ.contDiffAt.comp _ ((iv_contDiffAt F (by linarith)).div_const _)
      obtain ⟨K, V, hV, hK⟩ := h3.exists_lipschitzOnWith
      refine ⟨K, (Subtype.val ⁻¹' V) ∩ {y : Point | 1 / 2 < ⟪(y : Space), F.u⟫_ℝ}, ?_, ?_⟩
      · rw [nhdsWithin_univ]
        exact inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hV) (hcu.continuousAt.eventually (lt_mem_nhds h))
      · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
        have ha' : 1 / 2 < ⟪(a : Space), F.u⟫_ℝ := ha.2
        have hb' : 1 / 2 < ⟪(b : Space), F.u⟫_ℝ := hb.2
        simp only [hf, if_pos ha', if_pos hb']
        exact hK.dist_le_mul _ ha.1 _ hb.1
    · refine ⟨0, {y : Point | ⟪(y : Space), F.u⟫_ℝ < 6 / 10}, ?_, ?_⟩
      · rw [nhdsWithin_univ]
        exact hcu.continuousAt.eventually (gt_mem_nhds (by linarith [not_lt.mp h]))
      · have hz : ∀ a : Point, ⟪(a : Space), F.u⟫_ℝ < 6 / 10 → f a = 0 := by
          intro a ha
          refine h2 a ?_
          rintro ⟨w, hw, rfl⟩
          linarith [H.Rc_u (H.Rc_sub hw)]
        refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
        rw [hz a ha, hz b hb]; simp
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, lipschitzOnWith_univ.mp hK⟩

omit H in
theorem rawE_eq (w : ℂ) : rawE X F w = (tN N : ℂ) * psh F ((tN N : ℂ) * w) (Excess.poleField X (sphPt F N w)) := rfl

omit H in
theorem poleField_tangent (X : Configuration N) (y : Point) : ⟪Excess.poleField X y, (y : Space)⟫_ℝ = 0 := by
  rw [Excess.poleField, sum_inner]
  exact Finset.sum_eq_zero fun i _ => poleGradient_tangent _ _

/-- A curve gradient on the sphere, read in the plane. -/
theorem curve_plane {w : ℂ} (hw : InB (L + 2) w) {f : Point → ℝ} {G : Point → Space} (hG : IsCurveGradientAt f G (sphPt F N w)) (h : ℂ) :
    HasDerivAt (fun s : ℝ => f (sphPt F N (w + s • h))) (tN N * ⟪F.dΨ ((tN N : ℂ) * w) h, G (sphPt F N w)⟫_ℝ) 0 := by
  have hw3 : w ∈ Bx L := hw.mono (by linarith)
  have hl : HasDerivAt (fun s : ℝ => w + s • h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  have hBx : ∀ᶠ s : ℝ in 𝓝 0, w + s • h ∈ Bx L := by
    have hc : ContinuousAt (fun s : ℝ => w + s • h) 0 := hl.continuousAt
    exact hc.eventually (by simpa using Cx.Bx_nhds hw)
  have h1 : HasDerivAt (fun s : ℝ => F.Ψ ((tN N : ℂ) * (w + s • h))) (tN N • F.dΨ ((tN N : ℂ) * w) h) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (tN N : ℂ) * (w + s • h)) ((tN N : ℂ) * h) 0 := hl.const_mul _
    have h3 : HasFDerivAt F.Ψ (F.dΨ ((tN N : ℂ) * w)) ((tN N : ℂ) * (w + (0 : ℝ) • h)) := by
      rw [zero_smul, add_zero]; exact F.hasFDerivAt_Ψ (by linarith [(H.cx.inB hw3).2, H.cx.hl])
    have := h3.comp_hasDerivAt 0 h2
    rwa [map_tmul] at this
  have h4 : HasDerivAt (fun s : ℝ => (sphPt F N (w + s • h) : Space)) (tN N • F.dΨ ((tN N : ℂ) * w) h) 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hBx] with s hs using H.cx.coe hs
  have h5 := hG (γ := fun s : ℝ => sphPt F N (w + s • h)) (r := 0) (by simp)
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h4.continuousAt) h4
  rwa [real_inner_smul_left] at h5

/-- **The weak identity of the raw field.** -/
theorem raw_weak {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ boxC (-A) A 0 L) :
    ∫ w in Rc A L, ⟪rawE X F w, gradient φ w⟫_ℝ = 2 * π * ∑ p ∈ P, φ p - 2 * π * ∫ w, φ w := by
  obtain ⟨f, ⟨K, hK⟩, hf1, hf2⟩ := H.exists_test hφ hsupp
  obtain ⟨G, hGm, ⟨B, hB⟩, hGt, s, hsm, hsae, hGs⟩ := exists_spherical_curve_gradient pole hK
  have hmer := curveGradient_meridian pole hsm hsae hGs
  have ht := H.cx.t0
  have hRm := Rc_meas A L
  have hRs := H.Rc_sub
  have him : MeasurableSet (sphPt F N '' Rc A L) := H.cx.image_meas hRm hRs
  have hfc := hK.continuous
  -- the pairing on the sphere
  have hint : ∀ i, Integrable (fun y => ⟪poleGradient (X i) y, G y⟫_ℝ) σ := fun i => by
    refine ((spherical_reciprocal_integrable pole (X i)).mul_const B).mono'
      (continuous_inner.measurable.comp ((poleGradient_measurable _).prodMk hGm)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (poleGradient_norm_le _ _) (hB y) (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
  have h1 : ∫ y, ⟪Excess.poleField X y, G y⟫_ℝ ∂σ = 2 * π * ∑ i, f (X i) - N * ((∫ y, f y ∂σ) / 2) := by
    simp only [Excess.poleField, sum_inner]
    rw [integral_finsetSum _ fun i _ => hint i]
    have hp : ∀ i, ∫ y, ⟪poleGradient (X i) y, G y⟫_ℝ ∂σ = 2 * π * f (X i) - (∫ y, f y ∂σ) / 2 := fun i =>
      poleGradient_pairing pole (X i) hK hGm ⟨B, hB⟩ hmer
    simp only [hp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have h2 : ∑ i, f (X i) = ∑ p ∈ P, φ p := by
    obtain ⟨R, hR1, hR2⟩ := H.sum_split
    rw [hR2 f, Finset.sum_eq_zero (s := R) fun y hy => hf2 y ?_, add_zero]
    · exact Finset.sum_congr rfl fun p hp => hf1 p (H.inB3 (H.P_rec hp))
    · rintro ⟨w, hw, he⟩; exact hR1 y hy w hw he
  have h3 : ∫ y, f y ∂σ = tN N ^ 2 * ∫ w, φ w := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := sphPt F N '' Rc A L) hf2,
      H.cx.integral_sph hfc.aestronglyMeasurable hRm hRs, setIntegral_congr_fun hRm fun w hw => hf1 w (hRs hw)]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    by_contra h
    have := hsupp (subset_tsupport φ h)
    exact hw ⟨this.1.le, this.2.1.le, this.2.2.1.le, this.2.2.2.le⟩
  -- `G = 0` off the image
  have hclosed : IsClosed (sphPt F N '' Rc A L) := by
    have : IsCompact (Rc A L) := Metric.isCompact_of_isClosed_isBounded (recC_closed _ _ _ _) ((Bx_bounded L).subset hRs)
    exact (this.image_of_continuousOn ((H.cx.sphPt_continuousOn).mono hRs)).isClosed
  have h4 : ∫ y, ⟪Excess.poleField X y, G y⟫_ℝ ∂σ = ∫ y in sphPt F N '' Rc A L, ⟪Excess.poleField X y, G y⟫_ℝ ∂σ := by
    symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hsae] with y hy hyn
    have h5 : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hyn] with z hz using hf2 z hz
    have h6 : Excess.IsSurfaceGradient f (G y) y := ⟨hGt y, fun {γ r v} h7 h8 h9 => hGs y hy h7 h8 h9⟩
    have h7 : Excess.IsSurfaceGradient f 0 y := by
      refine ⟨inner_zero_left _, fun {γ r v} h7 h8 h9 => ?_⟩
      rw [inner_zero_right]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      rw [← h7] at h5
      exact h8.eventually h5
    rw [h6.unique h7, inner_zero_right]
  have hpm : Measurable (Excess.poleField X) := Finset.measurable_sum _ fun i _ => poleGradient_measurable _
  have hpGm : Measurable fun y => ⟪Excess.poleField X y, G y⟫_ℝ := continuous_inner.measurable.comp (hpm.prodMk hGm)
  rw [H.cx.integral_sph hpGm.aestronglyMeasurable hRm hRs] at h4
  -- in the plane
  have h5 : ∫ w in Rc A L, ⟪rawE X F w, gradient φ w⟫_ℝ =
      ∫ w in Rc A L, tN N ^ 2 * ⟪Excess.poleField X (sphPt F N w), G (sphPt F N w)⟫_ℝ := by
    have hae := ae_restrict_of_ae_restrict_of_subset hRs (H.cx.ae_sph (F := F) (P := fun y => IsCurveGradientAt f G y) (hsae.mono fun y hy {γ r v} => hGs y hy))
    refine integral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem hRm] with w hw hwR
    have hw2 : InB (L + 2) w := H.inB2 hwR
    set v := Excess.poleField X (sphPt F N w) with hv
    have him1 : |((tN N : ℂ) * w).im| < 1 := by linarith [(H.cx.inB (hRs hwR)).2, H.cx.hl]
    have hvt : ⟪v, F.Ψ ((tN N : ℂ) * w)⟫_ℝ = 0 := by rw [← H.cx.coe (hRs hwR)]; exact poleField_tangent X _
    have k1 := H.curve_plane hw2 hw (psh F ((tN N : ℂ) * w) v)
    rw [dΨ_psh F him1 hvt] at k1
    have k2 : HasDerivAt (fun s : ℝ => φ (w + s • psh F ((tN N : ℂ) * w) v)) ⟪gradient φ w, psh F ((tN N : ℂ) * w) v⟫_ℝ 0 := by
      have hl : HasDerivAt (fun s : ℝ => w + s • psh F ((tN N : ℂ) * w) v) (psh F ((tN N : ℂ) * w) v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (psh F ((tN N : ℂ) * w) v)).const_add w
      have hd : HasFDerivAt φ (fderiv ℝ φ w) (w + (0 : ℝ) • psh F ((tN N : ℂ) * w) v) := by
        rw [zero_smul, add_zero]; exact (hφ.differentiable one_ne_zero w).hasFDerivAt
      have := hd.comp_hasDerivAt 0 hl
      refine this.congr_deriv ?_
      rw [gradient]; exact InnerProductSpace.toDual_symm_apply.symm
    have k3 : (fun s : ℝ => f (sphPt F N (w + s • psh F ((tN N : ℂ) * w) v))) =ᶠ[𝓝 0]
        fun s : ℝ => φ (w + s • psh F ((tN N : ℂ) * w) v) := by
      have hc : ContinuousAt (fun s : ℝ => w + s • psh F ((tN N : ℂ) * w) v) 0 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact Cx.Bx_nhds hw2)] with s hs using hf1 _ hs
    have k4 := (k2.congr_of_eventuallyEq k3).unique k1
    rw [Pk.rawE_eq, real_inner_comm, ← Complex.real_smul, real_inner_smul_right, k4]; ring
  rw [h5, integral_const_mul, ← h4, h1, h2, h3]
  have hN : (0 : ℝ) < N := by exact_mod_cast H.cx.hN
  have h6 : tN N ^ 2 = 4 * π / N := Real.sq_sqrt (by positivity)
  rw [h6]; field_simp
  ring

end Pk

end Paper3.SqrtLimit.X.PieceAux
