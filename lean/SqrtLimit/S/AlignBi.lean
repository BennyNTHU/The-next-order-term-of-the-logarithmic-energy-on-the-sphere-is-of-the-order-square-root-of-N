import SqrtLimit.S.AlignPlane
import SqrtLimit.S.Turn
import SqrtLimit.S.Poincare

/-!
# Node S, sub-node (A), part 3: from the line of Node B to a `Bi`

* `exists_bi`: a function with two values of modulus `1` separated by a line, in the coordinates of a square, is
  `e^{6i b}` of a `Bi` with jump `≤ π/6`;
* `dev_le`: the `dev` of this `Bi`, with the change of frame from an ancestor (`dir6_turn`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.S.Al

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame inner3)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3

theorem exists_frame_v {n : Space} (hn : ‖n‖ = 1) : ∃ E : Frame, E.v = n := by
  obtain ⟨F, hF⟩ := Paper3.SqrtUpper.P1.exists_frame n hn
  refine ⟨⟨F.w, F.u, F.v, F.ww, F.uu, F.vv, ?_, ?_, F.uv, ?_, fun x => ?_⟩, hF⟩
  · rw [real_inner_comm]; exact F.uw
  · rw [real_inner_comm]; exact F.vw
  · rw [← F.det]; unfold Paper3.SqrtUpper.tripleProduct; ring
  · nth_rewrite 1 [F.expand x]; abel

theorem exp_arg {w : ℂ} (hw : ‖w‖ = 1) (ψ : ℝ) :
    Complex.exp ((6 * (Complex.arg w / 6 + ψ) : ℝ) * Complex.I) = Complex.exp ((6 * ψ : ℝ) * Complex.I) * w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at h
  nth_rewrite 2 [← h]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem exists_bi {J : ℕ} (q : Sq J) (ψ s : ℝ) {ν w₁ w₂ : ℂ} (h0 : ‖ν‖ = 1) (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) :
    ∃ b : Bi, |b.αr - b.αl| ≤ π / 6 ∧ ∀ z, Complex.exp ((6 * b.ang (gnom q.1 (par q z)) : ℝ) * Complex.I) =
      Complex.exp ((6 * ψ : ℝ) * Complex.I) * bicrystal ν s w₁ w₂ z := by
  have hπ := pi_pos
  set t : ℝ := 2 * (1 / 2) ^ J with ht
  have ht0 : 0 < t := by positivity
  set F := face q.1 with hF
  set s' : ℝ := t * s + (corner q).re * ν.re + (corner q).im * ν.im with hs'
  set V := (-s') • F.u + ν.re • F.v + ν.im • F.w with hV
  have key : ∀ z, ⟪gnom q.1 (par q z), V⟫_ℝ = ((√(1 + ‖par q z‖ ^ 2))⁻¹ * t) * ((z * conj ν).re - s) := by
    intro z
    have e1 : (par q z).re = (corner q).re + t * z.re := by simp only [par, Complex.add_re, Complex.re_ofReal_mul, ht]
    have e2 : (par q z).im = (corner q).im + t * z.im := by simp only [par, Complex.add_im, Complex.im_ofReal_mul, ht]
    rw [gnom, gnomF, Frame.inner_comb2, Complex.mul_re, Complex.conj_re, Complex.conj_im, e1, e2, hs']; ring
  have hn : 0 < ‖V‖ := by
    have e : ‖V‖ ^ 2 = s' ^ 2 + 1 := by
      rw [← real_inner_self_eq_norm_sq, hV, Frame.inner_comb2]
      have := normSq_eq ν
      rw [h0] at this; linarith
    by_contra h
    have : ‖V‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at e; nlinarith [sq_nonneg s']
  obtain ⟨E, hE⟩ := exists_frame_v (n := ‖V‖⁻¹ • V)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have hside : ∀ z, ⟪gnom q.1 (par q z), E.v⟫_ℝ < 0 ↔ (z * conj ν).re < s := by
    intro z
    have hp : 0 < ‖V‖⁻¹ * ((√(1 + ‖par q z‖ ^ 2))⁻¹ * t) :=
      mul_pos (inv_pos.2 hn) (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ht0)
    rw [hE, inner_smul_right, key, ← mul_assoc, ← sub_neg (a := (z * conj ν).re)]
    exact ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg hp.le (not_lt.1 h'))), fun h => mul_neg_of_pos_of_neg hp h⟩
  set a := Complex.arg w₁ / 6 + ψ with ha
  set a' := Complex.arg w₂ / 6 + ψ with ha'
  set k : ℤ := round ((a' - a) / (π / 3)) with hk
  refine ⟨⟨E, a, a' - k * (π / 3)⟩, ?_, fun z => ?_⟩
  · have h3 := abs_sub_round ((a' - a) / (π / 3))
    rw [← hk] at h3
    have e : a' - k * (π / 3) - a = (π / 3) * ((a' - a) / (π / 3) - k) := by field_simp; ring
    change |a' - k * (π / 3) - a| ≤ π / 6
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ π / 3 * (1 / 2) := by gcongr
      _ = _ := by ring
  · unfold Bi.ang bicrystal
    by_cases h : (z * conj ν).re < s
    · rw [if_pos ((hside z).2 h), if_pos h, ha, exp_arg h1]
    · rw [if_neg (fun h' => h ((hside z).1 h')), if_neg h, ← exp_arg h2, ← ha']
      rw [show ((6 * (a' - k * (π / 3)) : ℝ) : ℂ) * Complex.I =
        ((6 * a' : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_periodic.int_mul (-k) _

theorem integrable_dir {N : ℕ} (X : Configuration N) (R F : Frame) {J : ℕ} (q : Sq J) :
    IntegrableOn (fun z => dir6 X F (act R (gnom q.1 z))) (sqBox q) := by
  obtain ⟨M, hM⟩ := exists_norm_dir6_le X F
  have hm : Measurable fun z => dir6 X F (act R (gnom q.1 z)) := by
    simp only [gnom, act_gnomF]; exact (measurable_dir6 X F).comp (continuous_gnomF _).measurable
  exact Measure.integrableOn_of_bounded (M := M) (isCompact_sqBox q).measure_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall fun z => hM _)

theorem integrable_ang (b : Bi) {J : ℕ} (q : Sq J) :
    IntegrableOn (fun z => Complex.exp ((6 * b.ang (gnom q.1 z) : ℝ) * Complex.I)) (sqBox q) := by
  have hm : Measurable fun z => Complex.exp ((6 * b.ang (gnom q.1 z) : ℝ) * Complex.I) := by
    have h1 : Measurable fun z => 6 * b.ang (gnom q.1 z) :=
      ((measurable_ang b).comp (continuous_gnom q.1).measurable).const_mul 6
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
  exact Measure.integrableOn_of_bounded (M := 1) (isCompact_sqBox q).measure_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)

/-- **The `Bi` of a square**, from a function `u` close to `dir6` in the frame of an ancestor. -/
theorem dev_le : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) {J₀ J : ℕ}
    (h : J₀ ≤ J) (q : Sq J) {u : ℂ → ℂ}, Continuous u → ∀ (s : ℝ) {ν w₁ w₂ : ℂ}, ‖ν‖ = 1 → ‖w₁‖ = 1 → ‖w₂‖ = 1 →
    (1 / 2 : ℝ) ^ J₀ ≤ 1 / 10 → ∃ b : Bi, |b.αr - b.αl| ≤ π / 6 ∧
      dev X R q b ≤ (∫ z in sqBox q, ‖u z - dir6 X (rot R (frameQ (up J₀ h q))) (act R (gnom q.1 z))‖) +
        (2 * (1 / 2) ^ J) ^ 2 * (∫ z in unitQ, ‖u (par q z) - bicrystal ν s w₁ w₂ z‖) +
        (2 * (1 / 2) ^ J) ^ 2 * (10 ^ 5 * ((2 * (1 / 2) ^ J₀) ^ 2 + rhoN N)) := by
  obtain ⟨N₀, hN₀, ht⟩ := dir6_turn
  refine ⟨N₀, hN₀, fun N hN X hX R J₀ J h q u hu s ν w₁ w₂ hν h1 h2 hJ => ?_⟩
  set G := rot R (frameQ (up J₀ h q)) with hG
  set G' := rot R (frameQ q) with hG'
  set ψ := angleIn G' (transport G G'.u).v with hψ
  set e := Complex.exp ((6 * ψ : ℝ) * Complex.I) with he
  have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨b, hb, hbe⟩ := exists_bi q ψ s hν h1 h2
  refine ⟨b, hb, ?_⟩
  set K : ℝ := 10 ^ 5 * ((2 * (1 / 2) ^ J₀) ^ 2 + rhoN N) with hK
  set E : ℂ → ℂ := fun z => Complex.exp ((6 * b.ang (gnom q.1 z) : ℝ) * Complex.I) with hE
  have near : ∀ {J' : ℕ} (hJ' : J₀ ≤ J') (q' : Sq J') (x : Space), x ∈ cellS q' →
      ‖(rot R (frameQ q')).u - act R x‖ ≤ 2 * (1 / 2) ^ J₀ := by
    intro J' hJ' q' x hx
    have e1 : (rot R (frameQ q')).u - act R x = act R ((frameQ q').u - x) := by rw [act_sub]; rfl
    have hle : (1 / 2 : ℝ) ^ J' ≤ (1 / 2) ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ'
    rw [e1, norm_act]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine (U.CubeMis.dist_centre_sq hx).trans ?_
    have e2 : ((1 : ℝ) / 4) ^ J' = ((1 / 2) ^ J') ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e2]
    have : ((1 / 2 : ℝ) ^ J') ^ 2 ≤ ((1 / 2) ^ J₀) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ J₀)]
  have hpt : ∀ z ∈ sqBox q, ‖dir6 X G' (act R (gnom q.1 z)) - E z‖ ≤
      (‖u z - dir6 X G (act R (gnom q.1 z))‖ + ‖e * u z - E z‖) + K := by
    intro z hz
    set y := act R (gnom q.1 z) with hy
    have hy1 : ‖y‖ = 1 := by rw [hy, gnom, act_gnomF]; exact norm_gnomF _ _
    have hx : gnom q.1 z ∈ cellS q := ⟨z, hz, rfl⟩
    have h3 := ht N hN X hX G G' y (2 * (1 / 2) ^ J₀) hy1 (near le_rfl _ _ (cell_up h q hx)) (near h _ _ hx) (by linarith)
    rw [show dir6 X G' y - E z = (dir6 X G' y - e * dir6 X G y) + (-(e * (u z - dir6 X G y)) + (e * u z - E z)) by ring]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_add_le (-(e * (u z - dir6 X G y))) (e * u z - E z)
    rw [norm_neg, norm_mul, he1, one_mul] at h4
    linarith
  have iu : IntegrableOn u (sqBox q) := hu.continuousOn.integrableOn_compact (isCompact_sqBox q)
  have iE : IntegrableOn E (sqBox q) := integrable_ang b q
  have i1 : IntegrableOn (fun z => ‖u z - dir6 X G (act R (gnom q.1 z))‖) (sqBox q) := (iu.sub (integrable_dir X R G q)).norm
  have i2 : IntegrableOn (fun z => ‖e * u z - E z‖) (sqBox q) := ((iu.const_mul e).sub iE).norm
  have i3 : IntegrableOn (fun _ : ℂ => K) (sqBox q) := integrableOn_const (isCompact_sqBox q).measure_lt_top.ne
  have i4 : IntegrableOn (fun z => ‖dir6 X G' (act R (gnom q.1 z)) - E z‖) (sqBox q) := ((integrable_dir X R G' q).sub iE).norm
  have hv : volume.real (sqBox q) = (2 * (1 / 2) ^ J) ^ 2 := by rw [Poin.sqBox_eq, Poin.vol_sq (by positivity)]
  have j2 : ∫ z in sqBox q, ‖e * u z - E z‖ = (2 * (1 / 2) ^ J) ^ 2 * ∫ z in unitQ, ‖u (par q z) - bicrystal ν s w₁ w₂ z‖ := by
    rw [integral_aff (fun z => ‖e * u z - E z‖) (corner q) (by positivity) measurableSet_unitQ (measurableSet_sqBox q)
      (par_mem q), smul_eq_mul]
    congr 2; funext z
    change ‖e * u (par q z) - Complex.exp ((6 * b.ang (gnom q.1 (par q z)) : ℝ) * Complex.I)‖ = _
    rw [hbe, ← mul_sub, norm_mul, he1, one_mul]
  calc dev X R q b ≤ ∫ z in sqBox q, ((‖u z - dir6 X G (act R (gnom q.1 z))‖ + ‖e * u z - E z‖) + K) :=
        setIntegral_mono_on i4 ((i1.add i2).add i3) (measurableSet_sqBox q) hpt
    _ = _ := by
        have i12 : IntegrableOn (fun z => ‖u z - dir6 X G (act R (gnom q.1 z))‖ + ‖e * u z - E z‖) (sqBox q) := i1.add i2
        rw [integral_add i12 i3, integral_add i1 i2, setIntegral_const, hv, j2, smul_eq_mul]

end Paper3.SqrtLimit.S.Al
