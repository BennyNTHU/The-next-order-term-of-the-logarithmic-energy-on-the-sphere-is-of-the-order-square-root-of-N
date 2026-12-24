import SqrtLimit.U.Glue.Rot
import SqrtUpper.P1.Chart
import SqrtUpper.P1.Hexagon
import SqrtUpper.C.SphereArea

/-!
# `GlueProp`, part 2: the averaging lemma

`pertF E a b`: the frame `E` after a rotation by `b` about `E.v` and by `a` about `E.w`. In Archimedes' coordinates of
`E` the parameter `a` translates the longitude and `b` moves the height with derivative `≥ 1/2`; hence for a Borel set
`B` and a point `x` near `H.u` the set of the `(a, b)` with `(rotTo H (pertF E a b)) x ∈ B` has area `≤ 2 σ(B)`
(`volume_params_le`). By Tonelli there is one `(a, b)` that is good for finitely many curves at once (`exists_good`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoOf hexAt CellChart tripleProduct)
open Paper3.SqrtUpper.P1 (Frame rad rhoOf_eq rhoOf_pos norm_sub_le_of_mem_hexAt)
open Paper3.SqrtUpper.P1.Frame (chart exists_preimage)

/-- `E` turned by `b` about `E.v`, then by `a` about `E.w`. -/
def pertF (E : Frame) (a b : ℝ) : Frame :=
  Paper3.SqrtUpper.A.Frame.ofOrtho
    ((cos b * cos a) • E.u + (cos b * sin a) • E.v + sin b • E.w)
    ((-sin a) • E.u + cos a • E.v + (0 : ℝ) • E.w)
    ((-(sin b * cos a)) • E.u + (-(sin b * sin a)) • E.v + cos b • E.w)
    (by
      rw [real_inner_self_eq_norm_sq, E.norm_comb]
      linear_combination cos b ^ 2 * sin_sq_add_cos_sq a + sin_sq_add_cos_sq b)
    (by
      rw [real_inner_self_eq_norm_sq, E.norm_comb]
      linear_combination sin_sq_add_cos_sq a)
    (by
      rw [real_inner_self_eq_norm_sq, E.norm_comb]
      linear_combination sin b ^ 2 * sin_sq_add_cos_sq a + sin_sq_add_cos_sq b)
    (by simp only [inner_add_right, inner_smul_right, E.inner_comb_u, E.inner_comb_v, E.inner_comb_w]; ring)
    (by
      simp only [inner_add_right, inner_smul_right, E.inner_comb_u, E.inner_comb_v, E.inner_comb_w]
      linear_combination (-(sin b * cos b)) * sin_sq_add_cos_sq a)
    (by simp only [inner_add_right, inner_smul_right, E.inner_comb_u, E.inner_comb_v, E.inner_comb_w]; ring)
    (by
      rw [E.triple_comb]
      linear_combination (cos b ^ 2 + sin b ^ 2) * sin_sq_add_cos_sq a + sin_sq_add_cos_sq b)

theorem pertF_u (E : Frame) (a b : ℝ) :
    (pertF E a b).u = (cos b * cos a) • E.u + (cos b * sin a) • E.v + sin b • E.w := rfl
theorem pertF_v (E : Frame) (a b : ℝ) :
    (pertF E a b).v = (-sin a) • E.u + cos a • E.v + (0 : ℝ) • E.w := rfl
theorem pertF_w (E : Frame) (a b : ℝ) :
    (pertF E a b).w = (-(sin b * cos a)) • E.u + (-(sin b * sin a)) • E.v + cos b • E.w := rfl

/-- The three vectors move by at most `2 (|a| + |b|)`. -/
theorem pertF_near (E : Frame) {a b δ : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    ‖(pertF E a b).u - E.u‖ ≤ 4 * δ ∧ ‖(pertF E a b).v - E.v‖ ≤ 4 * δ ∧ ‖(pertF E a b).w - E.w‖ ≤ 4 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg a).trans ha
  have sa : |sin a| ≤ δ := abs_sin_le_abs.trans ha
  have sb : |sin b| ≤ δ := abs_sin_le_abs.trans hb
  have a2 : a ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have b2 : b ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have ca : 1 - a ^ 2 / 2 ≤ cos a := one_sub_sq_div_two_le_cos
  have cb : 1 - b ^ 2 / 2 ≤ cos b := one_sub_sq_div_two_le_cos
  have ca1 := cos_le_one a
  have cb1 := cos_le_one b
  have key : ∀ (n : Space), ‖n‖ ^ 2 ≤ (4 * δ) ^ 2 → ‖n‖ ≤ 4 * δ := fun n h =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  have pa := sin_sq_add_cos_sq a
  have pb := sin_sq_add_cos_sq b
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩
  · have e : (pertF E a b).u - E.u = (cos b * cos a - 1) • E.u + (cos b * sin a) • E.v + sin b • E.w := by
      rw [pertF_u, sub_smul, one_smul]; abel
    rw [e, E.norm_comb]
    have : 1 - cos b * cos a ≤ δ ^ 2 := by nlinarith [neg_one_le_cos a, neg_one_le_cos b]
    nlinarith
  · have e : (pertF E a b).v - E.v = (-sin a) • E.u + (cos a - 1) • E.v + (0 : ℝ) • E.w := by
      rw [pertF_v, sub_smul, one_smul]; abel
    rw [e, E.norm_comb]; nlinarith
  · have e : (pertF E a b).w - E.w = (-(sin b * cos a)) • E.u + (-(sin b * sin a)) • E.v + (cos b - 1) • E.w := by
      rw [pertF_w, sub_smul, one_smul]; abel
    rw [e, E.norm_comb]; nlinarith [sq_nonneg (sin b), sq_nonneg (sin a)]

/-- The point `(rotTo H (pertF E a b)) x` in Archimedes' coordinates of `E`. -/
theorem comb_pert (H E : Frame) (a b : ℝ) (x : Space) {z : ℂ}
    (hz : E.Ψ z = comb H (pertF E 0 b) x) : comb H (pertF E a b) x = E.Ψ (z + a) := by
  have h : ∀ F : Frame, E.Ψ z = comb H (pertF E 0 b) x → F = E →
      rad z.im * cos z.re = ⟪x, H.u⟫_ℝ * cos b - ⟪x, H.w⟫_ℝ * sin b ∧ rad z.im * sin z.re = ⟪x, H.v⟫_ℝ ∧
      z.im = ⟪x, H.u⟫_ℝ * sin b + ⟪x, H.w⟫_ℝ * cos b := by
    rintro F h rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [← F.inner_Ψ_u, h, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, F.inner_comb_u]
      simp only [cos_zero, sin_zero]
      ring
    · rw [← F.inner_Ψ_v, h, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [F.vv, F.uv, F.vw, real_inner_comm F.v F.w, cos_zero, sin_zero]
      ring
    · rw [← F.inner_Ψ_w, h, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [F.ww, F.uw, F.vw, cos_zero, sin_zero]
      ring
  obtain ⟨h1, h2, h3⟩ := h E hz rfl
  unfold comb Paper3.SqrtUpper.P1.Frame.Ψ
  rw [pertF_u, pertF_v, pertF_w]
  have e1 : (z + (a : ℂ)).im = z.im := by simp
  have e2 : (z + (a : ℂ)).re = z.re + a := by simp
  rw [e1, e2, cos_add, sin_add]
  simp only [smul_add, smul_smul]
  have f1 : rad z.im * (cos z.re * cos a - sin z.re * sin a) =
      ⟪x, H.u⟫_ℝ * (cos b * cos a) + ⟪x, H.v⟫_ℝ * -sin a + ⟪x, H.w⟫_ℝ * -(sin b * cos a) := by
    linear_combination cos a * h1 - sin a * h2
  have f2 : rad z.im * (sin z.re * cos a + cos z.re * sin a) =
      ⟪x, H.u⟫_ℝ * (cos b * sin a) + ⟪x, H.v⟫_ℝ * cos a + ⟪x, H.w⟫_ℝ * -(sin b * sin a) := by
    linear_combination sin a * h1 + cos a * h2
  rw [f1, f2, h3]
  module

/-! ### Archimedes' map preserves the area on `[−1/10, 1/10]²` -/

/-- The area of the reference cell: `ρ = 3/10`. -/
def Abig : ℝ := (3 / 10 / Triangular.spacing) ^ 2

theorem spacing_pos : 0 < Triangular.spacing := by unfold Triangular.spacing; positivity

theorem Abig_pos : 0 < Abig := by have := spacing_pos; unfold Abig; positivity

theorem rho_Abig : rhoOf Abig = 3 / 10 := by
  have := spacing_pos
  rw [rhoOf_eq Abig_pos.le, Abig, sqrt_sq (by positivity)]; field_simp

theorem hexBig_sub : hexAt Abig 0 ⊆ Paper3.SqrtUpper.P1.chartV := by
  intro z hz
  have h := norm_sub_le_of_mem_hexAt Abig_pos hz
  rw [rho_Abig, sub_zero] at h
  exact ⟨by linarith [Complex.abs_re_le_norm z], by linarith [Complex.abs_im_le_norm z]⟩

theorem box_sub {z : ℂ} (h1 : |z.re| ≤ 1 / 10) (h2 : |z.im| ≤ 1 / 10) : z ∈ hexAt Abig 0 := by
  have hs := spacing_pos
  have hA : √Abig = 3 / 10 / Triangular.spacing := by rw [Abig, sqrt_sq (by positivity)]
  have e : (z - 0) / (√Abig : ℂ) = ((10 / 3 * Triangular.spacing : ℝ) : ℂ) * z := by
    rw [hA]; push_cast
    have : (Triangular.spacing : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp; simp
  show (z - 0) / (√Abig : ℂ) ∈ Triangular.referenceHexagon
  rw [e, Paper3.SqrtUpper.P1.mem_refHex]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  set s := Triangular.spacing
  have h3 : √3 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have h30 : 0 ≤ √3 := sqrt_nonneg _
  have h4 : |√3 * z.im| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_nonneg h30]; nlinarith [abs_nonneg z.im]
  rw [abs_le] at h1 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [show 10 / 3 * s * z.re + √3 * (10 / 3 * s * z.im) = (10 / 3 * (z.re + √3 * z.im)) * s by ring, abs_mul,
      abs_of_pos hs]
    have : |10 / 3 * (z.re + √3 * z.im)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · rw [show 10 / 3 * s * z.re - √3 * (10 / 3 * s * z.im) = (10 / 3 * (z.re - √3 * z.im)) * s by ring, abs_mul,
      abs_of_pos hs]
    have : |10 / 3 * (z.re - √3 * z.im)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith

/-- The chart. -/
def bigC (E : Frame) : CellChart Abig :=
  E.chart Abig_pos 0 hexBig_sub (η := 1 / 4) (by norm_num) le_rfl fun z hz => (hexBig_sub hz).2.le

/-- The part of the box that is mapped to `B`. -/
def boxB (E : Frame) (B : Set Point) : Set (ℝ × ℝ) :=
  {q | |q.1| ≤ 1 / 10 ∧ |q.2| ≤ 1 / 10 ∧ ∃ y ∈ B, (y : Space) = E.Ψ ⟨q.1, q.2⟩}

theorem boxB_eq (E : Frame) (B : Set Point) :
    boxB E B = ({q : ℝ × ℝ | |q.1| ≤ 1 / 10} ∩ {q | |q.2| ≤ 1 / 10}) ∩
      Complex.measurableEquivRealProd.symm ⁻¹' (hexAt Abig 0 ∩ SqrtUpper.C.toPoint (bigC E) ⁻¹' B) := by
  ext q
  have e : Complex.measurableEquivRealProd.symm q = ⟨q.1, q.2⟩ := rfl
  simp only [boxB, mem_setOf_eq, mem_inter_iff, mem_preimage, e]
  constructor
  · rintro ⟨h1, h2, y, hy, h⟩
    have hz := box_sub (z := ⟨q.1, q.2⟩) h1 h2
    refine ⟨⟨h1, h2⟩, hz, ?_⟩
    have : SqrtUpper.C.toPoint (bigC E) ⟨q.1, q.2⟩ = y :=
      Subtype.ext ((SqrtUpper.C.coe_toPoint (bigC E) ((bigC E).hex_subset hz)).trans h.symm)
    rw [this]; exact hy
  · rintro ⟨⟨h1, h2⟩, hz, h⟩
    exact ⟨h1, h2, _, h, SqrtUpper.C.coe_toPoint (bigC E) ((bigC E).hex_subset hz)⟩

theorem measurableSet_boxB (E : Frame) {B : Set Point} (hB : MeasurableSet B) : MeasurableSet (boxB E B) := by
  rw [boxB_eq]
  exact ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)).inter
    (Complex.measurableEquivRealProd.symm.measurable (SqrtUpper.C.measurableSet_preimage (bigC E) hB))

theorem volume_boxB (E : Frame) {B : Set Point} (hB : MeasurableSet B) : volume (boxB E B) ≤ σ B := by
  have h1 := SqrtUpper.C.map_eq Abig_pos (bigC E)
  have h2 : volume (hexAt Abig 0 ∩ SqrtUpper.C.toPoint (bigC E) ⁻¹' B) ≤ σ B := by
    have h3 := congrArg (fun μ : Measure Point => μ B) h1
    simp only [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable (SqrtUpper.C.aemeasurable_toPoint (bigC E)) hB,
      Measure.restrict_apply' (SqrtUpper.C.hexAt_isClosed Abig (bigC E).p).measurableSet] at h3
    rw [inter_comm]
    exact h3.le.trans (measure_mono inter_subset_left)
  rw [boxB_eq]
  refine (measure_mono inter_subset_right).trans ?_
  have := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv
    (hexAt Abig 0 ∩ SqrtUpper.C.toPoint (bigC E) ⁻¹' B)
  exact this.le.trans h2

/-! ### The averaging lemma -/

/-- The parameters `(a, b)`, `|a|, |b| ≤ δ`, that send `x` into `B`. -/
def params (H E : Frame) (δ : ℝ) (B : Set Point) (x : Point) : Set (ℝ × ℝ) :=
  (Icc (-δ) δ ×ˢ Icc (-δ) δ) ∩ {q | (rotTo H (pertF E q.1 q.2)).pt x ∈ B}

theorem continuous_pert' (H E : Frame) {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {x : X → Point}
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) :
    Continuous fun s => (rotTo H (pertF E (a s) (b s))).pt (x s) := by
  have hx' : Continuous fun s => (x s : Space) := continuous_subtype_val.comp hx
  apply Continuous.subtype_mk (f := fun s => (rotTo H (pertF E (a s) (b s))).L (x s))
  simp only [rotTo_apply, comb, pertF_u, pertF_v, pertF_w]
  fun_prop

theorem measurableSet_params (H E : Frame) (δ : ℝ) {B : Set Point} (hB : MeasurableSet B) (x : Point) :
    MeasurableSet (params H E δ B x) := by
  refine (measurableSet_Icc.prod measurableSet_Icc).inter ?_
  have h : Continuous fun q : ℝ × ℝ => (rotTo H (pertF E q.1 q.2)).pt x :=
    continuous_pert' H E continuous_fst continuous_snd continuous_const
  exact h.measurable hB

theorem volume_params_le (H E : Frame) {δ : ℝ} (hδ : δ ≤ 1 / 50) {B : Set Point} (hB : MeasurableSet B)
    {x : Point} (hx : ‖(x : Space) - H.u‖ ≤ 1 / 50) : volume (params H E δ B x) ≤ 2 * σ B := by
  -- coordinates of `x`
  have hn : ‖(x : Space)‖ = 1 := by simp
  have hHu : ‖H.u‖ = 1 := by
    have := H.uu; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg H.u]
  set x₁ := ⟪(x : Space), H.u⟫_ℝ with hx1
  set x₂ := ⟪(x : Space), H.v⟫_ℝ with hx2
  set x₃ := ⟪(x : Space), H.w⟫_ℝ with hx3
  have hsum : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 := by
    have := H.norm_comb x₁ x₂ x₃
    rw [← H.expand x, hn] at this; linarith
  have h1 : 4999 / 5000 ≤ x₁ := by
    have := norm_sub_sq_real (x : Space) H.u
    rw [hn, hHu] at this
    have h2 : ‖(x : Space) - H.u‖ ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    linarith
  have h2 : |x₂| ≤ 1 / 49 := by rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; nlinarith
  have h3 : |x₃| ≤ 1 / 49 := by rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; nlinarith
  have hx1' : x₁ ≤ 1 := by nlinarith
  -- the height
  set y : ℝ → ℝ := fun b => x₁ * sin b + x₃ * cos b with hy
  set y' : ℝ → ℝ := fun b => x₁ * cos b - x₃ * sin b with hy'
  have hder : ∀ b, HasDerivAt y (y' b) b := fun b =>
    (((hasDerivAt_sin b).const_mul x₁).add ((hasDerivAt_cos b).const_mul x₃)).congr_deriv (by simp [hy']; ring)
  have hy'pos : ∀ b ∈ Icc (-δ) δ, 1 / 2 ≤ y' b := by
    intro b hb
    have hb' : |b| ≤ 1 / 50 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have c1 : 1 - b ^ 2 / 2 ≤ cos b := one_sub_sq_div_two_le_cos
    have b2 : b ^ 2 ≤ 1 / 2500 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    have s1 : |x₃ * sin b| ≤ 1 / 49 := by
      rw [abs_mul]; nlinarith [abs_nonneg x₃, abs_nonneg (sin b), abs_sin_le_one b]
    have := le_abs_self (x₃ * sin b)
    simp only [hy']; nlinarith
  have hinj : InjOn y (Icc (-δ) δ) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun b _ => (hder b).continuousAt.continuousWithinAt)
      fun b hb => ?_).injOn
    rw [(hder b).deriv]
    linarith [hy'pos b (interior_subset hb)]
  set S := boxB E B
  have hS := measurableSet_boxB E hB
  set f : ℝ → ENNReal := fun t => volume {θ : ℝ | (θ, t) ∈ S} with hf
  -- the slices
  have hsl : ∀ b ∈ Icc (-δ) δ, volume {a : ℝ | (a, b) ∈ params H E δ B x} ≤ f (y b) := by
    intro b hb
    have hb' : |b| ≤ 1 / 50 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    set P := comb H (pertF E 0 b) (x : Space) with hP
    have hPn : ‖P‖ = 1 := by rw [hP, comb_norm, hn]
    have hPu : ⟪P, E.u⟫_ℝ = y' b := by
      rw [hP, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [E.uu, E.uv, E.uw, real_inner_comm E.u E.v, real_inner_comm E.u E.w, cos_zero, sin_zero]
      simp only [hy']; ring
    have hPv : ⟪P, E.v⟫_ℝ = x₂ := by
      rw [hP, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [E.vv, E.uv, E.vw, real_inner_comm E.v E.w, cos_zero, sin_zero]
      ring
    have hPw : ⟪P, E.w⟫_ℝ = y b := by
      rw [hP, comb, pertF_u, pertF_v, pertF_w]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [E.ww, E.uw, E.vw, cos_zero, sin_zero]
      simp only [hy]; ring
    have hy1 := hy'pos b hb
    obtain ⟨z, hz, him, hre⟩ := E.exists_preimage hPn (by rw [hPu]; linarith)
    rw [hPw] at him
    rw [hPu, hPv] at hre
    have hre' : |z.re| ≤ 2 / 25 := by
      refine hre.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have := pi_lt_d2
      nlinarith [abs_nonneg x₂]
    have hyb : |y b| ≤ 1 / 10 := by
      have s1 : |sin b| ≤ 1 / 50 := abs_sin_le_abs.trans hb'
      have c1 := abs_cos_le_one b
      calc |y b| ≤ |x₁ * sin b| + |x₃ * cos b| := abs_add_le _ _
        _ = |x₁| * |sin b| + |x₃| * |cos b| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (1 / 50) + 1 / 49 * 1 := by
            have : |x₁| ≤ 1 := by rw [abs_of_pos (by linarith)]; exact hx1'
            gcongr
        _ ≤ 1 / 10 := by norm_num
    have hsub : {a : ℝ | (a, b) ∈ params H E δ B x} ⊆ (fun a => z.re + a) ⁻¹' {θ : ℝ | (θ, y b) ∈ S} := by
      rintro a ⟨⟨ha, -⟩, hB'⟩
      have ha' : |a| ≤ 1 / 50 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      refine ⟨(abs_add_le _ _).trans (by linarith), hyb, _, hB', ?_⟩
      rw [Rot.coe_pt, rotTo_apply, comb_pert H E a b x hz]
      congr 1
      apply Complex.ext
      · simp
      · simp [him]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    exact measure_preimage_add volume _ _
  have hfm : Measurable f := by
    have := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hS
    exact this
  calc volume (params H E δ B x) = ∫⁻ b, volume {a : ℝ | (a, b) ∈ params H E δ B x} := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_params H E δ hB x)]; rfl
    _ ≤ ∫⁻ b in Icc (-δ) δ, f (y b) := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun b => ?_
        by_cases hb : b ∈ Icc (-δ) δ
        · rw [indicator_of_mem hb]; exact hsl b hb
        · have : {a : ℝ | (a, b) ∈ params H E δ B x} = ∅ := by
            ext a; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
            exact fun h => hb h.1.2
          rw [this]; simp
    _ ≤ ∫⁻ b in Icc (-δ) δ, 2 * (ENNReal.ofReal |y' b| * f (y b)) := by
        refine setLIntegral_mono' measurableSet_Icc fun b hb => ?_
        rw [← mul_assoc]
        have h := hy'pos b hb
        have : (1 : ENNReal) ≤ 2 * ENNReal.ofReal |y' b| := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [abs_of_pos (by linarith)]; linarith
        calc f (y b) = 1 * f (y b) := (one_mul _).symm
          _ ≤ _ := by gcongr
    _ = 2 * ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal |y' b| * f (y b) := lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ∫⁻ t in y '' Icc (-δ) δ, f t := by
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
          (fun b _ => (hder b).hasDerivWithinAt) hinj]
    _ ≤ 2 * ∫⁻ t, f t := by gcongr; exact Measure.restrict_le_self
    _ = 2 * volume S := by rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]; rfl
    _ ≤ 2 * σ B := by gcongr; exact volume_boxB E hB

/-- **One rotation for finitely many curves.** -/
theorem exists_good (H E : Frame) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 50) {B : Set Point} (hB : MeasurableSet B)
    {ι : Type} [Fintype ι] (x : ι → ℝ → Point) (hx : ∀ k, Continuous (x k)) (T : ι → Set ℝ)
    (hT : ∀ k, MeasurableSet (T k)) (hT1 : ∀ k, T k ⊆ Icc (-1) 1)
    (hxT : ∀ k, ∀ t ∈ T k, ‖(x k t : Space) - H.u‖ ≤ 1 / 50) {lam : ℝ}
    (hlam : Fintype.card ι * σ.real B ≤ lam * δ ^ 2) :
    ∃ a b : ℝ, |a| ≤ δ ∧ |b| ≤ δ ∧
      ∀ k, volume {t ∈ T k | (rotTo H (pertF E a b)).pt (x k t) ∈ B} ≤ ENNReal.ofReal lam := by
  classical
  set Q : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ with hQ
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQv : volume Q = ENNReal.ofReal (4 * δ ^ 2) := by
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  set M : ι → Set ((ℝ × ℝ) × ℝ) := fun k =>
    {q | q.1 ∈ Q ∧ q.2 ∈ T k ∧ (rotTo H (pertF E q.1.1 q.1.2)).pt (x k q.2) ∈ B} with hM
  have hMm : ∀ k, MeasurableSet (M k) := by
    intro k
    have h : Continuous fun q : (ℝ × ℝ) × ℝ => (rotTo H (pertF E q.1.1 q.1.2)).pt (x k q.2) :=
      continuous_pert' H E (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        ((hx k).comp continuous_snd)
    exact (measurable_fst hQm).inter ((measurable_snd (hT k)).inter (h.measurable hB))
  set h : ℝ × ℝ → ENNReal := fun q => ∑ k, volume {t : ℝ | (q, t) ∈ M k} with hh
  have hhm : Measurable h := Finset.measurable_sum _ fun k _ => measurable_measure_prodMk_left (hMm k)
  have hint : ∫⁻ q in Q, h q ≤ Fintype.card ι * (4 * σ B) := by
    calc ∫⁻ q in Q, h q ≤ ∫⁻ q, h q := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑ k, ∫⁻ q, volume {t : ℝ | (q, t) ∈ M k} :=
          lintegral_finsetSum _ fun k _ => measurable_measure_prodMk_left (hMm k)
      _ ≤ ∑ _k : ι, 4 * σ B := by
          refine Finset.sum_le_sum fun k _ => ?_
          have e : ∫⁻ q, volume {t : ℝ | (q, t) ∈ M k} = ∫⁻ t, volume {q : ℝ × ℝ | (q, t) ∈ M k} := by
            have a1 := Measure.prod_apply (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ)) (hMm k)
            have a2 := Measure.prod_apply_symm (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ)) (hMm k)
            exact a1.symm.trans a2
          rw [e]
          calc ∫⁻ t, volume {q : ℝ × ℝ | (q, t) ∈ M k} ≤ ∫⁻ t, (T k).indicator (fun _ => 2 * σ B) t := by
                refine lintegral_mono fun t => ?_
                by_cases ht : t ∈ T k
                · rw [indicator_of_mem ht]
                  refine le_trans (measure_mono ?_) (volume_params_le H E hδ hB (hxT k t ht))
                  rintro q ⟨q1, -, q3⟩
                  exact ⟨q1, q3⟩
                · have : {q : ℝ × ℝ | (q, t) ∈ M k} = ∅ := by
                    ext q; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
                    exact fun h => ht h.2.1
                  rw [this]; simp
            _ = 2 * σ B * volume (T k) := by rw [lintegral_indicator (hT k), setLIntegral_const]
            _ ≤ 2 * σ B * 2 := by
                gcongr
                refine (measure_mono (hT1 k)).trans ?_
                rw [Real.volume_Icc]; norm_num
            _ = 4 * σ B := by ring
      _ = Fintype.card ι * (4 * σ B) := by simp
  obtain ⟨q, hqQ, hq⟩ := exists_le_setLAverage (μ := volume) (s := Q) (f := h)
    (by rw [hQv]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (by rw [hQv]; exact ENNReal.ofReal_ne_top) hhm.aemeasurable
  refine ⟨q.1, q.2, abs_le.mpr hqQ.1, abs_le.mpr hqQ.2, fun k => ?_⟩
  have hk : volume {t ∈ T k | (rotTo H (pertF E q.1 q.2)).pt (x k t) ∈ B} ≤ h q := by
    refine le_trans (measure_mono ?_) (Finset.single_le_sum (f := fun k => volume {t : ℝ | (q, t) ∈ M k})
      (fun _ _ => by positivity) (Finset.mem_univ k))
    rintro t ⟨t1, t2⟩
    exact ⟨hqQ, t1, t2⟩
  refine hk.trans (hq.trans ?_)
  rw [setLAverage_eq, hQv]
  refine (ENNReal.div_le_div_right hint _).trans ?_
  have hσ : σ B = ENNReal.ofReal (σ.real B) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hσ, show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  linarith

end Paper3.SqrtLimit.U.GlueAux
