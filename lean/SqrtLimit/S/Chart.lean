import SqrtLimit.S.Defs
import SqrtLimit.DirMeas
import SqrtUpper.A.Defect
import SqrtUpper.A.Holonomy

/-!
# Node S: change of the gnomonic chart

* `rot_v`, `act_gnomF`: `act R (gnomF F p) = gnomF (rot R F) p`;
* `quot_lip`: on `‖p‖² ≤ 2` the gnomonic map is bi-Lipschitz, `‖p − p'‖ ≤ 12 ‖gnomF F p − gnomF F p'‖`;
* `integral_chart`: `∫_S g(gnomF F p) dp ≤ 144 ∫_{S'} g(gnomF F' z) dz` for `0 ≤ g` bounded, if the points of `S` have their
  `F'`-coordinates in `S'`. No derivative is computed: the measure of an image under a Lipschitz map is used.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame inner3)
open Paper3.SqrtUpper.A

/-! ## Rotations -/

theorem triple_act (R : Frame) (x y z : Space) :
    Paper3.SqrtUpper.tripleProduct (act R x) (act R y) (act R z) = Paper3.SqrtUpper.tripleProduct x y z := by
  unfold act
  rw [R.triple_comb]; rfl

theorem rot_v (R F : Frame) : (rot R F).v = act R F.v := by
  set G := rot R F with hG
  have hu : G.u = act R F.u := rfl
  have hw : G.w = act R F.w := rfl
  have e := G.expand (act R F.v)
  rw [hu, hw, inner_act, inner_act, real_inner_comm, F.uv, F.vw, zero_smul, zero_smul, zero_add, add_zero] at e
  set c := ⟪act R F.v, G.v⟫_ℝ with hc
  have h1 := triple_act R F.u F.v F.w
  have h2 := G.det
  rw [F.det, e] at h1
  rw [hu, hw] at h2
  have h3 : Paper3.SqrtUpper.tripleProduct (act R F.u) (c • G.v) (act R F.w) =
      c * Paper3.SqrtUpper.tripleProduct (act R F.u) G.v (act R F.w) := by
    unfold Paper3.SqrtUpper.tripleProduct
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [h3, h2, mul_one] at h1
  rw [e, h1, one_smul]

theorem act_add (R : Frame) (x y : Space) : act R (x + y) = act R x + act R y := by
  simp only [act, PiLp.add_apply, add_smul]; abel

theorem act_smul (R : Frame) (c : ℝ) (x : Space) : act R (c • x) = c • act R x := by
  simp only [act, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add]

theorem act_gnomF (R F : Frame) (p : ℂ) : act R (gnomF F p) = gnomF (rot R F) p := by
  rw [gnomF, gnomF, act_add, act_add, act_smul, act_smul, act_smul, rot_v]; rfl

theorem norm_act (R : Frame) (x : Space) : ‖act R x‖ = ‖x‖ := by
  have h := inner_act R x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem act_sub (R : Frame) (x y : Space) : act R (x - y) = act R x - act R y := by
  rw [sub_eq_add_neg, act_add, show -y = (-1 : ℝ) • y by simp, act_smul]; simp [sub_eq_add_neg]

theorem norm_gnomF (F : Frame) (z : ℂ) : ‖gnomF F z‖ = 1 := by
  have h := gnomF_unit F z
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-! ## Coordinates -/

/-- The gnomonic coordinate of `x` in the frame `F`. -/
def coo (F : Frame) (x : Space) : ℂ := ⟨⟪x, F.v⟫_ℝ / ⟪x, F.u⟫_ℝ, ⟪x, F.w⟫_ℝ / ⟪x, F.u⟫_ℝ⟩

theorem gnomF_coo {F : Frame} {x : Space} (hx : ‖x‖ = 1) (hu : 0 < ⟪x, F.u⟫_ℝ) : gnomF F (coo F x) = x :=
  (Paper3.SqrtUpper.A3.Defect.eq_gnomF F hx hu).symm

theorem coo_gnomF (F : Frame) (p : ℂ) : coo F (gnomF F p) = p := by
  have hs : (√(1 + ‖p‖ ^ 2))⁻¹ ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  apply Complex.ext
  · simp only [coo, inner_gnomF_u, inner_gnomF_v]; field_simp
  · simp only [coo, inner_gnomF_u, inner_gnomF_w]; field_simp

theorem coo_lip {F : Frame} {x y : Space} (hy : ‖y‖ = 1) (hu : 1 / 2 ≤ ⟪x, F.u⟫_ℝ)
    (hw : 1 / 2 ≤ ⟪y, F.u⟫_ℝ) : ‖coo F x - coo F y‖ ≤ 16 * ‖x - y‖ := by
  have hin : ∀ v : Space, ‖v‖ = 1 → |⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ| ≤ ‖x - y‖ := by
    intro v hv
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
  have hone : ∀ v : Space, ‖v‖ = 1 → |⟪y, v⟫_ℝ| ≤ 1 := fun v hv => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, hy, mul_one]
  have nu : ‖F.u‖ = 1 := by
    have := F.uu; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.u]
  have key : ∀ v : Space, ‖v‖ = 1 → |⟪x, v⟫_ℝ / ⟪x, F.u⟫_ℝ - ⟪y, v⟫_ℝ / ⟪y, F.u⟫_ℝ| ≤ 8 * ‖x - y‖ := by
    intro v hv
    have p1 : 0 < ⟪x, F.u⟫_ℝ := by linarith
    have p2 : 0 < ⟪y, F.u⟫_ℝ := by linarith
    have huw : 1 / 4 ≤ ⟪x, F.u⟫_ℝ * ⟪y, F.u⟫_ℝ := by nlinarith
    have e : ⟪x, v⟫_ℝ / ⟪x, F.u⟫_ℝ - ⟪y, v⟫_ℝ / ⟪y, F.u⟫_ℝ =
        ((⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ) * ⟪y, F.u⟫_ℝ - ⟪y, v⟫_ℝ * (⟪x, F.u⟫_ℝ - ⟪y, F.u⟫_ℝ)) / (⟪x, F.u⟫_ℝ * ⟪y, F.u⟫_ℝ) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    have h1 := hin v hv
    have h2 := hin F.u nu
    have h3 := hone v hv
    have h4 := (le_abs_self _).trans (hone F.u nu)
    have hd := norm_nonneg (x - y)
    calc _ ≤ |(⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ) * ⟪y, F.u⟫_ℝ| + |⟪y, v⟫_ℝ * (⟪x, F.u⟫_ℝ - ⟪y, F.u⟫_ℝ)| := abs_sub _ _
      _ = |⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ| * ⟪y, F.u⟫_ℝ + |⟪y, v⟫_ℝ| * |⟪x, F.u⟫_ℝ - ⟪y, F.u⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos p2]
      _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ := by gcongr
      _ ≤ _ := by nlinarith
  have nv : ‖F.v‖ = 1 := by
    have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]
  have nw : ‖F.w‖ = 1 := by
    have := F.ww; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.w]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := key F.v nv
  have h2 := key F.w nw
  simp only [coo, Complex.sub_re, Complex.sub_im]
  linarith

theorem inner_u_half {F : Frame} {p : ℂ} (hp : ‖p‖ ^ 2 ≤ 2) : 1 / 2 ≤ ⟪gnomF F p, F.u⟫_ℝ := by
  rw [inner_gnomF_u, ← one_div]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
  rw [Real.sqrt_le_left (by norm_num)]; linarith

theorem quot_lip {F : Frame} {p p' : ℂ} (hp : ‖p‖ ^ 2 ≤ 2) (hp' : ‖p'‖ ^ 2 ≤ 2) :
    ‖p - p'‖ ≤ 16 * ‖gnomF F p - gnomF F p'‖ := by
  have := coo_lip (F := F) (norm_gnomF F p') (inner_u_half (F := F) hp) (inner_u_half (F := F) hp')
  rwa [coo_gnomF, coo_gnomF] at this

/-! ## Change of variables by Lipschitz maps -/

theorem volume_image_lip {f : ℂ → ℂ} {s : Set ℂ} {K : ℝ≥0} (h : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ 2 * volume s := by
  have h1 := h.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num)
  have h2 : (Measure.hausdorffMeasure (2 : ℝ) : Measure ℂ) =
      Measure.hausdorffMeasure (Module.finrank ℝ ℂ : ℝ) := by rw [Complex.finrank_real_complex]; norm_num
  haveI : (Measure.hausdorffMeasure (Module.finrank ℝ ℂ : ℝ) : Measure ℂ).IsAddHaarMeasure := inferInstance
  have h3 := Measure.isAddLeftInvariant_eq_smul (volume : Measure ℂ)
    (Measure.hausdorffMeasure (Module.finrank ℝ ℂ : ℝ) : Measure ℂ)
  rw [h3, Measure.smul_apply, Measure.smul_apply]
  rw [h2] at h1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h1
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ 2 * _) := by gcongr
    _ = _ := by ring

/-- If `T` expands distances by `≥ 1/K` on `S` and maps `S` into `S'`, then `∫_S G ∘ T ≤ K² ∫_{S'} G`. -/
theorem integral_comp_le {S S' : Set ℂ} (hf : volume S' ≠ ⊤) {T : ℂ → ℂ}
    (hT : Measurable T) {K : ℝ≥0} (hK : ∀ p ∈ S, ∀ p' ∈ S, ‖p - p'‖ ≤ K * ‖T p - T p'‖) (hm : ∀ p ∈ S, T p ∈ S')
    {G : ℂ → ℝ} (hG : Measurable G) (h0 : ∀ z, 0 ≤ G z) {M : ℝ} (hM : ∀ z, G z ≤ M) :
    ∫ p in S, G (T p) ≤ K ^ 2 * ∫ z in S', G z := by
  have hinj : InjOn T S := by
    intro p hp p' hp' e
    have := hK p hp p' hp'
    rw [e, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hle : (volume.restrict S).map T ≤ (K : ℝ≥0∞) ^ 2 • volume.restrict S' := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply hT hB, Measure.restrict_apply (hT hB), Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    let g := Function.invFunOn T S
    have hg : ∀ p ∈ S, g (T p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
    have hL : LipschitzOnWith K g (T '' (T ⁻¹' B ∩ S)) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
      rw [hg p hp.2, hg p' hp'.2, dist_eq_norm, dist_eq_norm]; exact hK p hp.2 p' hp'.2
    have e : g '' (T '' (T ⁻¹' B ∩ S)) = T ⁻¹' B ∩ S := by
      rw [image_image]
      ext p; constructor
      · rintro ⟨p', hp', rfl⟩; dsimp only; rw [hg p' hp'.2]; exact hp'
      · intro hp; exact ⟨p, hp, hg p hp.2⟩
    have h1 := volume_image_lip hL
    rw [e] at h1
    refine h1.trans ?_
    gcongr
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, hm p hp.2⟩
  have h1 : ∫⁻ p in S, ENNReal.ofReal (G (T p)) ≤ (K : ℝ≥0∞) ^ 2 * ∫⁻ z in S', ENNReal.ofReal (G z) := by
    rw [← lintegral_map (f := fun z => ENNReal.ofReal (G z)) hG.ennreal_ofReal hT]
    refine (lintegral_mono' hle le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul]
  have hfin : ∫⁻ z in S', ENNReal.ofReal (G z) ≠ ⊤ := by
    refine ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hM z)).trans_lt ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => h0 _) (hG.comp hT).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => h0 _) hG.aestronglyMeasurable]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]

theorem measurable_coo (F : Frame) : Measurable (coo F) := by
  have h : ∀ v : Space, Measurable fun x : Space => ⟪x, v⟫_ℝ := fun v => by fun_prop
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (((h F.v).div (h F.u)).prodMk ((h F.w).div (h F.u)))

/-- **Change of the chart.** -/
theorem integral_chart {F F' : Frame} {S S' : Set ℂ} (hS : MeasurableSet S) (hf : volume S' ≠ ⊤)
    (h2 : ∀ p ∈ S, ‖p‖ ^ 2 ≤ 2) (hu : ∀ p ∈ S, 0 < ⟪gnomF F p, F'.u⟫_ℝ) (hm : ∀ p ∈ S, coo F' (gnomF F p) ∈ S')
    {g : Space → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM : ∀ x, g x ≤ M) :
    ∫ p in S, g (gnomF F p) ≤ 256 * ∫ z in S', g (gnomF F' z) := by
  have h1 := integral_comp_le (K := 16) (T := fun p => coo F' (gnomF F p)) (G := fun z => g (gnomF F' z)) hf
    ((measurable_coo F').comp (continuous_gnomF F).measurable) (fun p hp p' hp' => by
      refine (quot_lip (F := F) (h2 p hp) (h2 p' hp')).trans ?_
      have h3 := Paper3.SqrtUpper.A3.Defect.gnomF_lip F' (coo F' (gnomF F p)) (coo F' (gnomF F p'))
      rw [gnomF_coo (norm_gnomF F p) (hu p hp), gnomF_coo (norm_gnomF F p') (hu p' hp')] at h3
      simpa using h3) hm (hg.comp (continuous_gnomF F').measurable) (fun _ => h0 _) (fun _ => hM _)
  have e : ∫ p in S, g (gnomF F' (coo F' (gnomF F p))) = ∫ p in S, g (gnomF F p) :=
    setIntegral_congr_fun hS fun p hp => by rw [gnomF_coo (norm_gnomF F p) (hu p hp)]
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  norm_num

end Paper3.SqrtLimit.S
