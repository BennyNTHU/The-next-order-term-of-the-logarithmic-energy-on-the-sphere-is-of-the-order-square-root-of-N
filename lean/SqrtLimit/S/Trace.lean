import SqrtLimit.S.TraceChart
import SqrtLimit.S.Fan

/-!
# Node S, sub-node (T): traces of the direction field on the sides of the squares

For two squares `q`, `q'` with a common side let `U` be the field of `BVStatement` in the chart of the frame of `q'`.
`trB_side`: on the sides of `P ∈ {q, q'}` the function `e^{6i(ψ + b_P)}` (`ψ = turn q q'`, resp. `0`) is `L¹`-close to `U`.
Integrate along the rays of `TraceFlat.lean`; the field `U` is compared with `dir6` on the square, `dir6` in the frames of `P`
and `q'` by `dir6_turn`, and `dir6` with `b_P` by `dev`. The rays that are cut by the circle of `b_P` have measure
`O(n/n')` (`bad_meas`). The triangle inequality and `bdP_swap` give the misorientation on the common side.
Second part: the same with `q' = q`, and the `L¹` Poincaré inequality `Poin.poincare_sq` for `U`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S.Tr

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A
open Paper3.SqrtLimit.U.CubeMis
open Poin (sq mem_sq sqBox_eq sidePt)

variable {N J : ℕ} {X : Configuration N}

/-! ## Angles -/

/-- `e^{6iθ}`. -/
def E6 (θ : ℝ) : ℂ := Complex.exp ((6 * θ : ℝ) * Complex.I)

theorem norm_E6 (θ : ℝ) : ‖E6 θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem E6_add (a b : ℝ) : E6 (a + b) = E6 a * E6 b := by
  unfold E6; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem E6_zero : E6 0 = 1 := by simp [E6]

theorem continuous_E6 : Continuous E6 := by unfold E6; fun_prop

theorem E6_period (x : ℝ) (k : ℤ) : E6 (x - π / 3 * k) = E6 x := by
  unfold E6
  rw [show ((6 * (x - π / 3 * k) : ℝ) : ℂ) * Complex.I = ((6 * x : ℝ) : ℂ) * Complex.I - k * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_periodic.sub_int_mul_eq k

theorem norm_E6_sub (a b : ℝ) : ‖E6 a - E6 b‖ = ‖E6 (a - b) - 1‖ := by
  have e : E6 a - E6 b = E6 b * (E6 (a - b) - 1) := by
    rw [mul_sub, ← E6_add, mul_one]; congr 2; ring
  rw [e, norm_mul, norm_E6, one_mul]

theorem abs_le_E6 {y : ℝ} (hy : |y| ≤ π / 6) : 3 * |y| ≤ ‖E6 y - 1‖ := by
  have h1 : ‖E6 y - 1‖ = 2 * |sin (3 * y)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one (x := 6 * y)
    rw [mul_comm Complex.I] at this
    rw [E6, this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    congr 3; ring
  have h2 := Real.mul_abs_le_abs_sin (x := 3 * y) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
  have h3 : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
  rw [h1]
  nlinarith [abs_nonneg y, mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 3 * |y|)]

/-- `misor x ≤ ⅓ |e^{6ix} − 1|`. -/
theorem misor_le_E6 (x : ℝ) : 3 * misor x ≤ ‖E6 x - 1‖ := by
  obtain ⟨k, hk⟩ := misor_exists x
  have h := misor_le_pi x
  rw [hk] at h ⊢
  rw [← E6_period x k]
  exact abs_le_E6 h

/-! ## The transported frame -/

theorem angleIn_act (R F : Frame) (x : Space) : angleIn (rot R F) (act R x) = angleIn F x := by
  have hw : (rot R F).w = act R F.w := rfl
  unfold angleIn
  rw [rot_v, hw, inner_act, inner_act]

theorem transport_act (R F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    (transport (rot R F) (act R b)).v = act R (transport F b).v := by
  have h1 := transport_v (rot R F) (b := act R b) (by rw [act_u, inner_act]; exact hc) (by rw [inner_act]; exact hb)
  rw [h1, transport_v F hc hb, rot_v, act_u, inner_act, inner_act, act_sub, act_smul, act_add]

/-- The two frames, in the notation of `turn`. -/
theorem dir6_cell {N₀ : ℕ} (hT : ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (G G' : Frame) (y : Space)
    (r : ℝ), ‖y‖ = 1 → ‖G.u - y‖ ≤ r → ‖G'.u - y‖ ≤ r → r ≤ 1 / 5 →
    ‖dir6 X G' y - Complex.exp ((6 * angleIn G' (transport G G'.u).v : ℝ) * Complex.I) * dir6 X G y‖ ≤
      10 ^ 5 * (r ^ 2 + rhoN N)) (hN : N₀ ≤ N) (hX : IsMinimizer X) (R : Frame) (hh : (1 / 2 : ℝ) ^ J ≤ 1 / 30) {q q' : Sq J}
    (hc : (cellS q ∩ cellS q').Nonempty) {x : Space} (hx : x ∈ cellS q) :
    ‖dir6 X (rot R (frameQ q')) (act R x) - E6 (turn q q') * dir6 X (rot R (frameQ q)) (act R x)‖ ≤
      10 ^ 5 * (20 * ((1 / 2) ^ J) ^ 2 + rhoN N) := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have h1 : ‖(rot R (frameQ q)).u - act R x‖ ≤ 849 / 200 * (1 / 2) ^ J := by
    rw [norm_sub_rev, dist_act]; linarith [dist_u hx]
  have h2 : ‖(rot R (frameQ q')).u - act R x‖ ≤ 849 / 200 * (1 / 2) ^ J := by
    rw [norm_sub_rev, dist_act]; exact dist_u' hc hx
  have h := hT N hN X hX _ _ (act R x) _ (by rw [norm_act]; exact norm_cell hx) h1 h2 (by linarith)
  -- the centres are not antipodal
  have hin : -1 < ⟪(frameQ q).u, (frameQ q').u⟫_ℝ := by
    have a1 := (frameQ_u q) ▸ gnom_mem (centre_mem q)
    have := inner_u_of_dist (F := frameQ q') (norm_u (frameQ q)) (dist_u' hc a1) (by linarith)
    linarith
  rw [act_u R (frameQ q'), transport_act R _ hin (frameQ q').uu, angleIn_act] at h
  refine h.trans ?_
  gcongr
  nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ J)]

/-! ## The error on the sides -/

/-- `|e^{6i(ψ + b)} − U|` at a point of the pattern; `U` in the chart of the frame of `q'`. -/
def tr (R : Frame) (q' : Sq J) (U : ℂ → ℂ) (ψ : ℝ) (b : Bi) (x : Space) : ℝ :=
  ‖E6 (ψ + b.ang x) - U (coo (rot R (frameQ q')) (act R x))‖

variable {R : Frame} {q' P : Sq J} {U : ℂ → ℂ} {C δ : ℝ}

theorem measurable_E6_ang (ψ : ℝ) (b : Bi) : Measurable fun x => E6 (ψ + b.ang x) :=
  continuous_E6.measurable.comp ((measurable_ang b).const_add ψ)

theorem nice_tr (hB : BVd X (rot R (frameQ q')) U C δ) (ψ : ℝ) (b : Bi) : Nice (tr R q' U ψ b) := by
  refine ⟨?_, fun _ => norm_nonneg _, 1 + C, fun x => (norm_sub_le _ _).trans (add_le_add (norm_E6 _).le (hB.bound _))⟩
  exact ((measurable_E6_ang ψ b).sub
    (hB.smooth.continuous.measurable.comp ((measurable_coo _).comp (continuous_act R).measurable))).norm

/-- **The error on the sides**, for a function `b₁` in the square that agrees with `b` along the rays that end off `D`. -/
theorem bdI_tr (hX : IsFiniteMeasure (Excess.excessMeasure X)) (hB : BVd X (rot R (frameQ q')) U C δ) (hs : Scale N J)
    (hc : (cellS P ∩ cellS q').Nonempty) {n : ℕ} (hn : 8 ≤ n) {ψ κ : ℝ}
    (hψ : ∀ x ∈ cellS P, ‖dir6 X (rot R (frameQ q')) (act R x) - E6 ψ * dir6 X (rot R (frameQ P)) (act R x)‖ ≤ κ)
    (b b₁ : Bi) {D : Set Space} (hD : MeasurableSet D)
    (hb : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, sPt P k t ∉ D → ∀ τ ∈ Icc (1 - 2 / (n : ℝ)) (1 - 1 / n),
      b₁.ang (gnom P.1 (ray (centre P) ((1 / 2) ^ J) k τ t)) = b.ang (sPt P k t))
    {S₂ : Set ℂ} (hS₂ : MeasurableSet S₂) (hS₂P : S₂ ⊆ sqBox P)
    (hS₂m : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Icc (1 - 2 / (n : ℝ)) 1, ray (centre P) ((1 / 2) ^ J) k τ t ∈ S₂) :
    bdI P (tr R q' U ψ b) ≤ (1 + C) * bdM P D + 64 * (n / (1 / 2) ^ J) * (dev X R P b₁ + 4 * κ * ((1 / 2) ^ J) ^ 2 +
      768 * δ * (1 / 2) ^ J * (enQ X R P + 9 * ((1 / 2) ^ J) ^ 2)) + 128 * ∫ z in S₂, ‖fderiv ℝ (pull R q' P U) z‖ := by
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hg := continuous_gnom P.1
  set u := pull R q' P U with hu
  have hum : Measurable u := measurable_pull hB.smooth.continuous
  have hsm : ∀ z ∈ sqBox P, ContDiffAt ℝ 1 u z := fun z hz => pull_contDiffAt hB.smooth hs.small hc hz
  set G : ℂ → ℂ := fun z => E6 (ψ + b₁.ang (gnom P.1 z)) with hG
  have hGm : Measurable G := (measurable_E6_ang ψ b₁).comp hg.measurable
  have hfin : volume (sqBox P) ≠ ⊤ := (isCompact_sqBox P).measure_lt_top.ne
  -- the area integral
  have hA : ∫ z in sqBox P, ‖G z - u z‖ ≤ dev X R P b₁ + 4 * κ * h ^ 2 + 768 * δ * h * (enQ X R P + 9 * h ^ 2) := by
    obtain ⟨M, hM⟩ := exists_norm_dir6_le X (rot R (frameQ P))
    obtain ⟨M', hM'⟩ := exists_norm_dir6_le X (rot R (frameQ q'))
    have hag : Measurable fun z => act R (gnom P.1 z) := ((continuous_act R).comp hg).measurable
    have i1 : IntegrableOn (fun z => ‖dir6 X (rot R (frameQ P)) (act R (gnom P.1 z)) - E6 (b₁.ang (gnom P.1 z))‖) (sqBox P) := by
      refine Measure.integrableOn_of_bounded (M := M + 1) hfin ?_ (Eventually.of_forall fun z => ?_)
      · have : Measurable fun z => E6 (b₁.ang (gnom P.1 z)) :=
          continuous_E6.measurable.comp ((measurable_ang b₁).comp hg.measurable)
        exact (((measurable_dir6 X _).comp hag).sub this).norm.aestronglyMeasurable
      · rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (hM _) (norm_E6 _).le)
    have i2 : IntegrableOn (fun z => ‖u z - dir6 X (rot R (frameQ q')) (act R (gnom P.1 z))‖) (sqBox P) := by
      refine Measure.integrableOn_of_bounded (M := C + M') hfin
        (hum.sub ((measurable_dir6 X _).comp hag)).norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (hB.bound _) (hM' _))
    have ic : IntegrableOn (fun _ : ℂ => κ) (sqBox P) := integrableOn_const hfin
    have i12 : IntegrableOn (fun z => ‖dir6 X (rot R (frameQ P)) (act R (gnom P.1 z)) - E6 (b₁.ang (gnom P.1 z))‖ + κ)
      (sqBox P) := i1.add ic
    have h1 : ∫ z in sqBox P, ‖G z - u z‖ ≤ ∫ z in sqBox P,
        ((‖dir6 X (rot R (frameQ P)) (act R (gnom P.1 z)) - E6 (b₁.ang (gnom P.1 z))‖ + κ) +
          ‖u z - dir6 X (rot R (frameQ q')) (act R (gnom P.1 z))‖) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i12.add i2) ?_
      filter_upwards [ae_restrict_mem (measurableSet_sqBox P)] with z hz
      have h3 := hψ _ (gnom_mem hz)
      set d := dir6 X (rot R (frameQ P)) (act R (gnom P.1 z))
      set d' := dir6 X (rot R (frameQ q')) (act R (gnom P.1 z))
      have e : G z - u z = -(E6 ψ * (d - E6 (b₁.ang (gnom P.1 z)))) + -(d' - E6 ψ * d) + -(u z - d') := by
        simp only [hG, E6_add]; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_neg, norm_mul, norm_E6, one_mul]
      · rw [norm_neg]; exact h3
      · rw [norm_neg]
    rw [integral_add i12 i2, integral_add i1 ic, setIntegral_const, smul_eq_mul] at h1
    have hv : volume.real (sqBox P) = 4 * h ^ 2 := by rw [sqBox_eq, Poin.vol_sq h0.le]; ring
    rw [hv] at h1
    have h2 := pull_dir6 (R := R) hX hB hs hc
    refine h1.trans ?_
    have e : ∫ z in sqBox P, ‖dir6 X (rot R (frameQ P)) (act R (gnom P.1 z)) - E6 (b₁.ang (gnom P.1 z))‖ = dev X R P b₁ := rfl
    rw [e, show 4 * κ * h ^ 2 = 4 * h ^ 2 * κ by ring]
    exact add_le_add_right h2 _
  have hA' : ∫ z in sq (centre P) ((1 - 1 / (n : ℝ)) * h), ‖G z - u z‖ ≤ ∫ z in sqBox P, ‖G z - u z‖ := by
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _) (LE.le.eventuallyLE ?_)
    · refine Measure.integrableOn_of_bounded (M := 1 + C) hfin (hGm.sub hum).norm.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (norm_E6 _).le (hB.bound _))
    · rw [sqBox_eq]
      have : (1 - 1 / (n : ℝ)) * h ≤ h := by
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        nlinarith
      exact fun z hz => ⟨hz.1.trans this, hz.2.trans this⟩
  -- a bound of the gradient
  obtain ⟨M', hM'⟩ := (isCompact_sqBox P).exists_bound_of_continuousOn (f := fun z => ‖fderiv ℝ u z‖)
    fun z hz => (Poin.continuousAt_fderiv (hsm z hz)).continuousWithinAt
  have hside : ∀ k : Fin 4, h * ∫ t in (-1 : ℝ)..1, tr R q' U ψ b (sPt P k t) ≤
      (1 + C) * (h * ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt P k t)) +
      16 * (n / h) * (∫ z in sqBox P, ‖G z - u z‖) + 32 * ∫ z in S₂, ‖fderiv ℝ u z‖ := by
    intro k
    have h1 := flat_side (p := centre P) (h := h) (ν := n) (M := C) (M' := M') h0 hn0 k (u := u) (G := G)
      (v := fun t => E6 (ψ + b.ang (sPt P k t))) (bad := {t | sPt P k t ∈ D}) (S₂ := S₂)
      (fun z hz => hsm z (by rwa [sqBox_eq])) hum (fun _ => hB.bound _) hGm (fun _ => (norm_E6 _).le)
      ((measurable_E6_ang ψ b).comp (continuous_sPt P k).measurable) (fun _ => (norm_E6 _).le)
      (hD.preimage (continuous_sPt P k).measurable) (fun t ht hbad τ hτ => by simp only [hG]; rw [hb k t ht hbad τ hτ])
      hS₂ ((measure_mono hS₂P).trans_lt hfin.lt_top).ne (hS₂m k)
      (fun z hz => by have := hM' z (hS₂P hz); rwa [norm_norm] at this)
    have e : ∫ t in (-1 : ℝ)..1, {t | sPt P k t ∈ D}.indicator (1 : ℝ → ℝ) t =
      ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt P k t) := rfl
    rw [e] at h1
    refine h1.trans ?_
    gcongr
  calc bdI P (tr R q' U ψ b) ≤ ∑ k : Fin 4, ((1 + C) * (h * ∫ t in (-1 : ℝ)..1, D.indicator (1 : Space → ℝ) (sPt P k t)) +
      16 * (n / h) * (∫ z in sqBox P, ‖G z - u z‖) + 32 * ∫ z in S₂, ‖fderiv ℝ u z‖) := Finset.sum_le_sum fun k _ => hside k
    _ = (1 + C) * bdM P D + 64 * (n / h) * (∫ z in sqBox P, ‖G z - u z‖) + 128 * ∫ z in S₂, ‖fderiv ℝ u z‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [bdM, bdI]; push_cast; ring
    _ ≤ _ := by gcongr

/-! ## The rays that are cut -/

/-- The points of the sides near the circle of `E`. -/
def near (n' J : ℕ) (E : Frame) : Set Space := {x | |⟪x, E.v⟫_ℝ| ≤ 4 * (1 / 2) ^ J / n'}

theorem measurableSet_near (n' J : ℕ) (E : Frame) : MeasurableSet (near n' J E) :=
  measurableSet_le (by fun_prop) measurable_const

theorem aff_zero {q : Sq J} {E : Frame} {z : ℂ} (h : ⟪gnom q.1 z, E.v⟫_ℝ = 0) : aff q.1 E.v z = 0 := by
  rw [inner_gnom] at h
  exact (mul_eq_zero.1 h).resolve_left (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'

theorem inner_sub_box {n : ℕ} {q : Sq J} {z : ℂ} (hz : z ∈ inner n q) : z ∈ sqBox q := by
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have : (1 - 1 / (n : ℝ)) * (1 / 2) ^ J ≤ (1 / 2) ^ J := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith
  rw [sqBox_eq]
  exact ⟨hz.1.trans this, hz.2.trans this⟩

/-- **Their measure.** -/
theorem bad_meas {n n' : ℕ} (hn : 8 ≤ n) (hn' : 8 * n ≤ n') {q : Sq J} {E : Frame} (hd : Deep n q E) :
    bdM q (near n' J E) ≤ 4 * 10 ^ 5 * (n / n' * (1 / 2) ^ J) := by
  obtain ⟨z, hz, h0⟩ := hd
  have hh : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  rcases le_or_gt (4 * 10 ^ 4 * (n : ℝ)) (n' : ℝ) with hc | hc
  · have h1 := side_meas hn (m := 1 / (25 * n')) (by positivity) (by
        rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_one (by positivity)]; linarith) hz (inner_sub_box hz) (norm_v E)
      (aff_zero h0) (D := near n' J E) (fun x _ hx => le_trans (show |⟪x, E.v⟫_ℝ| ≤ _ from hx) (le_of_eq (by field_simp; norm_num)))
    refine h1.trans ?_
    have e : 10 ^ 6 * ((n : ℝ) * (1 / (25 * n'))) * (1 / 2) ^ J = 4 * 10 ^ 4 * (n / n' * (1 / 2) ^ J) := by
      field_simp; norm_num
    rw [e]; gcongr <;> norm_num
  · have h1 : bdM q (near n' J E) ≤ 8 * 1 * (1 / 2) ^ J := by
      rw [← bdI_const]
      refine bdI_mono (nice_indicator (measurableSet_near _ _ _)) ⟨measurable_const, fun _ => zero_le_one, 1, fun _ => le_rfl⟩
        fun x => indicator_le_self' (fun _ _ => zero_le_one) x
    refine h1.trans ?_
    have h2 : 1 / (4 * 10 ^ 4) ≤ (n : ℝ) / n' := by rw [div_le_div_iff₀ (by norm_num) hn'0]; linarith
    calc 8 * 1 * (1 / 2 : ℝ) ^ J ≤ 4 * 10 ^ 5 * (1 / (4 * 10 ^ 4) * (1 / 2) ^ J) := by
          have : 4 * 10 ^ 5 * (1 / (4 * 10 ^ 4) * (1 / 2 : ℝ) ^ J) = 10 * (1 / 2) ^ J := by ring
          rw [this]; linarith
      _ ≤ _ := by gcongr

/-- Off `near` the function is constant along the end of the ray. -/
theorem ang_ray {n' : ℕ} (hn : 8 ≤ n') (q : Sq J) (b : Bi) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hD : sPt q k t ∉ near n' J b.E) {τ : ℝ} (hτ : τ ∈ Icc (1 - 2 / (n' : ℝ)) (1 - 1 / n')) :
    b.ang (gnom q.1 (ray (centre q) ((1 / 2) ^ J) k τ t)) = b.ang (sPt q k t) := by
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hn0 : (8 : ℝ) ≤ n' := by exact_mod_cast hn
  set z := ray (centre q) h k τ t with hz
  set z₁ := sidePt (centre q) h k t with hz₁
  have e1 : sPt q k t = gnom q.1 z₁ := rfl
  have hin : ∀ v : Space, ‖v‖ = 1 → |⟪v, b.E.v⟫_ℝ| ≤ 1 := fun v hv => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, norm_v, mul_one]
  have hv1 := hin _ (norm_v (face q.1))
  have hw1 := hin _ (norm_w (face q.1))
  -- the affine function changes by at most `4h/n'`
  have hdiff : |aff q.1 b.E.v z₁ - aff q.1 b.E.v z| ≤ 4 * h / n' := by
    have hτ1 : 0 ≤ 1 - τ ∧ 1 - τ ≤ 2 / n' := by
      have : 0 ≤ 1 / (n' : ℝ) := by positivity
      constructor <;> linarith [hτ.1, hτ.2]
    have hd : |z₁.re - z.re| ≤ 2 * h / n' ∧ |z₁.im - z.im| ≤ 2 * h / n' := by
      have a1 : |h * (1 - τ)| ≤ 2 * h / n' := by
        rw [abs_mul, abs_of_pos h0, abs_of_nonneg hτ1.1]
        calc h * (1 - τ) ≤ h * (2 / n') := by gcongr; exact hτ1.2
          _ = _ := by ring
      have a2 : |h * (1 - τ) * t| ≤ 2 * h / n' := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ht)).trans a1
      have a3 : |-(h * (1 - τ))| ≤ 2 * h / n' := by rwa [abs_neg]
      rw [hz₁, ← ray_one, hz]
      obtain ⟨r0, r1, r2, r3⟩ := ray_re (centre q) h τ t
      obtain ⟨i0, i1, i2, i3⟩ := ray_im (centre q) h τ t
      obtain ⟨r0', r1', r2', r3'⟩ := ray_re (centre q) h 1 t
      obtain ⟨i0', i1', i2', i3'⟩ := ray_im (centre q) h 1 t
      rcases fin4 k with rfl | rfl | rfl | rfl
      · rw [r0, r0', i0, i0']; exact ⟨by convert a1 using 2; ring, by convert a2 using 2; ring⟩
      · rw [r1, r1', i1, i1']; exact ⟨by convert a3 using 2; ring, by convert a2 using 2; ring⟩
      · rw [r2, r2', i2, i2']; exact ⟨by convert a2 using 2; ring, by convert a1 using 2; ring⟩
      · rw [r3, r3', i3, i3']; exact ⟨by convert a2 using 2; ring, by convert a3 using 2; ring⟩
    have e : aff q.1 b.E.v z₁ - aff q.1 b.E.v z = (z₁.re - z.re) * ⟪(face q.1).v, b.E.v⟫_ℝ +
        (z₁.im - z.im) * ⟪(face q.1).w, b.E.v⟫_ℝ := by unfold aff; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * h / n' * 1 + 2 * h / n' * 1 := by gcongr; exacts [hd.1, hd.2]
      _ = _ := by ring
  have hfar : 4 * h / n' < |aff q.1 b.E.v z₁| := by
    have h1 : 4 * h / n' < |⟪sPt q k t, b.E.v⟫_ℝ| := not_le.1 hD
    rw [e1, inner_gnom, abs_mul] at h1
    have h2 := (fac_bounds (q := q) (z := z₁) (zS_mem q k ht)).2
    have h3 : 0 < (√(1 + ‖z₁‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [abs_of_pos h3] at h1
    exact h1.trans_le (mul_le_of_le_one_left (abs_nonneg _) h2)
  have hsg : ∀ y : ℂ, ⟪gnom q.1 y, b.E.v⟫_ℝ < 0 ↔ aff q.1 b.E.v y < 0 := fun y => by
    have h3 : 0 < (√(1 + ‖y‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [inner_gnom]
    exact ⟨fun h' => (pos_iff_neg_of_mul_neg h').1 h3, fun h' => mul_neg_of_pos_of_neg h3 h'⟩
  have hiff : ⟪gnom q.1 z, b.E.v⟫_ℝ < 0 ↔ ⟪sPt q k t, b.E.v⟫_ℝ < 0 := by
    rw [e1, hsg, hsg]
    rw [abs_le] at hdiff
    rcases lt_abs.1 hfar with h' | h' <;> constructor <;> intro h'' <;> linarith [hdiff.1, hdiff.2]
  unfold Bi.ang
  simp only [hiff]

/-! ## Squares with a `TrB` -/

/-- The errors that are small for large `N`. -/
theorem err_small {ν ν' h κ dv δ δ' en : ℝ} (hh : 0 < h) (hC : 1 ≤ C) (hν : 0 < ν) (hν' : ν ≤ ν') (hδ : 0 < δ)
    (hδ' : δ' = δ / (10 ^ 7 * C * ν')) (hen : 0 ≤ en) (hκ0 : 0 ≤ κ) (hκ : 256 * ν' * κ ≤ 3 / 5 * δ * h) :
    64 * (ν / h) * (dv + 4 * κ * h ^ 2 + 768 * δ' * h * (en + 9 * h ^ 2)) ≤ 64 * (ν / h) * dv + 7 / 10 * δ * (en + h ^ 2) := by
  have hν'0 : 0 < ν' := hν.trans_le hν'
  have h1 : 64 * (ν / h) * (4 * κ * h ^ 2) ≤ 3 / 5 * δ * h ^ 2 := by
    calc _ = 256 * ν * κ * h := by field_simp; ring
      _ ≤ 256 * ν' * κ * h := by gcongr
      _ ≤ 3 / 5 * δ * h * h := by gcongr
      _ = _ := by ring
  have h2 : ν * δ' ≤ δ / 10 ^ 7 := by
    have hδ'0 : 0 < δ' := by rw [hδ']; positivity
    calc ν * δ' ≤ ν' * δ' := by gcongr
      _ = δ / 10 ^ 7 / C := by rw [hδ']; field_simp
      _ ≤ δ / 10 ^ 7 := div_le_self (by positivity) hC
  have h3 : 64 * (ν / h) * (768 * δ' * h * (en + 9 * h ^ 2)) ≤ 1 / 10 * δ * (en + h ^ 2) := by
    calc _ = 49152 * (ν * δ') * (en + 9 * h ^ 2) := by field_simp; ring
      _ ≤ 49152 * (δ / 10 ^ 7) * (en + 9 * h ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hδ.le hen, mul_nonneg hδ.le (sq_nonneg h)]
  have h4 : 0 ≤ δ * en := by positivity
  calc _ = 64 * (ν / h) * dv + 64 * (ν / h) * (4 * κ * h ^ 2) + 64 * (ν / h) * (768 * δ' * h * (en + 9 * h ^ 2)) := by ring
    _ ≤ _ := by linarith

theorem dev_nn (X : Configuration N) (R : Frame) (q : Sq J) (b : Bi) : 0 ≤ dev X R q b := integral_nonneg fun _ => norm_nonneg _

theorem coll_nn (X : Configuration N) (R : Frame) (n : ℕ) (q : Sq J) : 0 ≤ coll X R n q :=
  Finset.sum_nonneg fun _ _ => enB_nonneg _ _

theorem enQ_nn (X : Configuration N) (R : Frame) (q : Sq J) : 0 ≤ enQ X R q := enB_nonneg _ _

theorem trB_nonneg {n n' : ℕ} {q : Sq J} {b : Bi} {e : ℝ} (h : TrB X R n n' q b e) : 0 ≤ e := by
  rcases h with h | ⟨-, b', -, h⟩ | ⟨-, h⟩
  · exact le_trans (by positivity) h
  · refine le_trans (add_nonneg (coll_nn _ _ _ _) (mul_nonneg (by positivity) (dev_nn _ _ _ _))) h
  · refine le_trans (add_nonneg (add_nonneg (coll_nn _ _ _ _) (mul_nonneg (by positivity) (dev_nn _ _ _ _)))
      (by positivity)) h

/-- **The error on the sides of a square with a `TrB`.** -/
theorem trB_side (hX : IsFiniteMeasure (Excess.excessMeasure X)) {δ' : ℝ} (hB : BVd X (rot R (frameQ q')) U C δ')
    (hs : Scale N J) (hc : (cellS P ∩ cellS q').Nonempty) {n n' : ℕ} (hn : 8 ≤ n) (hn' : 8 * n ≤ n')
    (hρ : rhoN N ^ (17 / 40 : ℝ) ≤ 2 * (1 / 2) ^ J / n') (hδ : 0 < δ) (hδ' : δ' = δ / (10 ^ 7 * C * n')) {ψ κ : ℝ}
    (hψ : ∀ x ∈ cellS P, ‖dir6 X (rot R (frameQ q')) (act R x) - E6 ψ * dir6 X (rot R (frameQ P)) (act R x)‖ ≤ κ)
    (hκ0 : 0 ≤ κ) (hκ : 256 * n' * κ ≤ 3 / 5 * δ * (1 / 2) ^ J) {b : Bi} {e : ℝ} (hb : TrB X R n n' P b e) :
    bdI P (tr R q' U ψ b) ≤ 10 ^ 6 * C * (e + δ * (enQ X R P + ((1 / 2) ^ J) ^ 2)) := by
  have he := trB_nonneg hb
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hC := hB.C1
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (8 : ℝ) * n ≤ n' := by exact_mod_cast hn'
  have hn'0 : (0 : ℝ) < n' := by linarith
  have hen := enQ_nn X R P
  have hEr : 0 ≤ δ * (enQ X R P + h ^ 2) := by positivity
  have hδ'1 : δ' ≤ δ / 10 ^ 7 := by
    rw [hδ']
    refine div_le_div_of_nonneg_left hδ.le (by norm_num) ?_
    nlinarith [mul_le_mul hC (by linarith : (1 : ℝ) ≤ n') (by norm_num) (by linarith)]
  -- the gradient on the collar
  have hgr : ∀ m : ℕ, 8 ≤ m → m ≤ n' → 128 * ∫ z in colN m P, ‖fderiv ℝ (pull R q' P U) z‖ ≤
      76800 * C * coll X R m P + 1 / 5 * C * (δ * (enQ X R P + h ^ 2)) := by
    intro m hm hm'
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 := pull_grad_coll (R := R) hX hB hs hc hm (hρ.trans (by gcongr))
    calc _ ≤ 128 * (600 * C * (coll X R m P + 20 * δ' * h ^ 2)) := by gcongr
      _ ≤ 128 * (600 * C * (coll X R m P + 20 * (δ / 10 ^ 7) * h ^ 2)) := by gcongr
      _ = 76800 * C * coll X R m P + 0.1536 * C * (δ * h ^ 2) := by ring
      _ ≤ 76800 * C * coll X R m P + 0.2 * C * (δ * (enQ X R P + h ^ 2)) := by gcongr <;> linarith
      _ = _ := by norm_num
  have hEC : δ * (enQ X R P + h ^ 2) ≤ C * (δ * (enQ X R P + h ^ 2)) := le_mul_of_one_le_left hEr hC
  rcases hb with hb | ⟨hb1, b', hb2, hb3⟩ | ⟨hd, hb3⟩
  · -- the trivial case
    have h1 : bdI P (tr R q' U ψ b) ≤ 8 * (1 + C) * h := by
      rw [← bdI_const]
      exact bdI_mono (nice_tr hB _ _) ⟨measurable_const, fun _ => by linarith, 1 + C, fun _ => le_rfl⟩
        fun x => (norm_sub_le _ _).trans (add_le_add (norm_E6 _).le (hB.bound _))
    refine h1.trans ?_
    calc 8 * (1 + C) * h ≤ 16 * C * e := by nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ C)]
      _ ≤ 10 ^ 6 * C * e := by gcongr; norm_num
      _ ≤ _ := by gcongr; linarith
  · -- a constant
    have hang : ∀ x, b.ang x = b.αr := fun x => by unfold Bi.ang; rw [hb1, ite_self]
    have h1 := bdI_tr hX hB hs hc hn hψ b b' (D := ∅) MeasurableSet.empty (fun k t ht _ τ hτ => by
        rw [hang]
        refine hb2 _ ?_
        have h2 : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact ray_mem h0 k ht (by linarith [hτ.1]) hτ.2) (measurableSet_colN n P) (colN_sub n P)
      (fun k t ht τ hτ => ray_mem_colN hn P k ht hτ)
    have h2 : bdM P (∅ : Set Space) = 0 := by simp [bdM, bdI]
    have h3 := err_small (dv := dev X R P b') h0 hC (by linarith) (by linarith : (n : ℝ) ≤ n') hδ hδ' hen hκ0 hκ
    have h4 := hgr n hn (by omega)
    rw [h2, mul_zero, zero_add] at h1
    have h5 : 0 ≤ n / h * dev X R P b' := mul_nonneg (by positivity) (dev_nn _ _ _ _)
    have h6 := coll_nn X R n P
    have h7 : 64 * (n / h) * dev X R P b' + 76800 * C * coll X R n P ≤ 76800 * C * e := by
      calc _ ≤ 76800 * C * (n / h * dev X R P b') + 76800 * C * coll X R n P := by
            have : 64 * (n / h * dev X R P b') ≤ 76800 * C * (n / h * dev X R P b') := by gcongr; linarith
            linarith
        _ = 76800 * C * (coll X R n P + n / h * dev X R P b') := by ring
        _ ≤ _ := by gcongr
    have h8 : 0 ≤ C * e := by positivity
    have h9 : 0 ≤ C * (δ * (enQ X R P + h ^ 2)) := by positivity
    calc _ ≤ 76800 * C * e + 7 / 10 * (C * (δ * (enQ X R P + h ^ 2))) + 1 / 5 * C * (δ * (enQ X R P + h ^ 2)) := by linarith
      _ ≤ _ := by linarith
  · -- the circle meets the inner square
    have h1 := bdI_tr hX hB hs hc (by omega : 8 ≤ n') hψ b b (measurableSet_near n' J b.E)
      (fun k t ht hD τ hτ => ang_ray (by omega) P b k ht hD hτ) (measurableSet_colN n' P) (colN_sub n' P)
      (fun k t ht τ hτ => ray_mem_colN (by omega) P k ht hτ)
    have h2 := bad_meas hn hn' hd
    have h3 := err_small (dv := dev X R P b) h0 hC hn'0 le_rfl hδ hδ' hen hκ0 hκ
    have h4 := hgr n' (by omega) le_rfl
    have h5 : 0 ≤ n' / h * dev X R P b := mul_nonneg (by positivity) (dev_nn _ _ _ _)
    have h6 := coll_nn X R n' P
    have h6' : 0 ≤ (n : ℝ) / n' * h := by positivity
    have h7 : (1 + C) * bdM P (near n' J b.E) + 64 * (n' / h) * dev X R P b + 76800 * C * coll X R n' P ≤
        8 * 10 ^ 5 * C * e := by
      calc _ ≤ 8 * 10 ^ 5 * C * (n / n' * h) + 8 * 10 ^ 5 * C * (n' / h * dev X R P b) + 8 * 10 ^ 5 * C * coll X R n' P := by
            have a1 : 64 * (n' / h * dev X R P b) ≤ 8 * 10 ^ 5 * C * (n' / h * dev X R P b) := by gcongr; linarith
            have a2 : 76800 * C * coll X R n' P ≤ 8 * 10 ^ 5 * C * coll X R n' P := by gcongr; norm_num
            have a3 : (1 + C) * bdM P (near n' J b.E) ≤ (2 * C) * (4 * 10 ^ 5 * (n / n' * h)) := by
              gcongr
              · exact bdM_nonneg _ _
              · linarith
            linarith
        _ = 8 * 10 ^ 5 * C * (coll X R n' P + n' / h * dev X R P b + n / n' * h) := by ring
        _ ≤ _ := by gcongr
    have h8 : 0 ≤ C * e := by positivity
    have h9 : 0 ≤ C * (δ * (enQ X R P + h ^ 2)) := by positivity
    calc _ ≤ 8 * 10 ^ 5 * C * e + 7 / 10 * (C * (δ * (enQ X R P + h ^ 2))) + 1 / 5 * C * (δ * (enQ X R P + h ^ 2)) := by
          linarith
      _ ≤ _ := by linarith

/-! ## The jump -/

/-- **The jump of `b`** is bounded by the error on the sides and the gradient. -/
theorem jump_bd (hX : IsFiniteMeasure (Excess.excessMeasure X)) {q : Sq J} {δ' : ℝ} (hB : BVd X (rot R (frameQ q)) U C δ')
    (hs : Scale N J) {b : Bi} (hj : |b.αr - b.αl| ≤ π / 6) :
    3 * (|b.αr - b.αl| * small q b.E) ≤ bdI q (tr R q U 0 b) + 6000 * C * (enQ X R q + 9 * δ' * ((1 / 2) ^ J) ^ 2) := by
  have hc : (cellS q ∩ cellS q).Nonempty := ⟨_, gnom_mem (centre_mem q), gnom_mem (centre_mem q)⟩
  have h0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have h1 := Poin.poincare_sq q (u := pull R q q U) fun z hz => pull_contDiffAt hB.smooth hs.small hc hz
  set c := ⨍ w in sqBox q, pull R q q U w with hcd
  have h2 := pull_grad_all (R := R) hX hB hs hc
  have hint : 0 ≤ (2 * (1 / 2 : ℝ) ^ J)⁻¹ * ∫ z in sqBox q, ‖pull R q q U z - c‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  let g : Space → ℝ := fun x => ‖U (coo (rot R (frameQ q)) (act R x)) - c‖
  have hg : Nice g := by
    refine ⟨?_, fun _ => norm_nonneg _, C + ‖c‖, fun x => (norm_sub_le _ _).trans (by gcongr; exact hB.bound _)⟩
    exact ((hB.smooth.continuous.measurable.comp ((measurable_coo _).comp (continuous_act R).measurable)).sub_const c).norm
  have h3 : bdI q g ≤ 6000 * C * (enQ X R q + 9 * δ' * ((1 / 2) ^ J) ^ 2) := by
    have e : bdI q g = ∑ k : Fin 4, (1 / 2) ^ J *
        ∫ t in (-1 : ℝ)..1, ‖pull R q q U (sidePt (centre q) ((1 / 2) ^ J) k t) - c‖ := rfl
    rw [e]; linarith
  -- the two values of `b`
  let f : Space → ℝ := fun x => ‖E6 (b.ang x) - c‖
  have hf : Nice f := by
    refine ⟨?_, fun _ => norm_nonneg _, 1 + ‖c‖, fun x => (norm_sub_le _ _).trans (by gcongr; exact (norm_E6 _).le)⟩
    exact ((continuous_E6.measurable.comp (measurable_ang b)).sub_const c).norm
  have h4 : bdI q f ≤ bdI q (tr R q U 0 b) + bdI q g := by
    rw [← bdI_add (nice_tr hB 0 b) hg]
    refine bdI_mono hf ((nice_tr hB 0 b).add hg) fun x => ?_
    simp only [f, g, tr, zero_add]
    have := norm_add_le (E6 (b.ang x) - U (coo (rot R (frameQ q)) (act R x))) (U (coo (rot R (frameQ q)) (act R x)) - c)
    rwa [sub_add_sub_cancel] at this
  have m1 : MeasurableSet {x : Space | ⟪x, b.E.v⟫_ℝ < 0} := measurableSet_lt (by fun_prop) measurable_const
  have m2 : MeasurableSet {x : Space | 0 ≤ ⟪x, b.E.v⟫_ℝ} := measurableSet_le measurable_const (by fun_prop)
  have h5 : bdI q f = ‖E6 b.αl - c‖ * bdM q {x | ⟪x, b.E.v⟫_ℝ < 0} + ‖E6 b.αr - c‖ * bdM q {x | 0 ≤ ⟪x, b.E.v⟫_ℝ} := by
    rw [bdM, bdM, ← bdI_mul, ← bdI_mul, ← bdI_add ((nice_indicator m1).mul (norm_nonneg _))
      ((nice_indicator m2).mul (norm_nonneg _))]
    congr 1; funext x
    simp only [f, Bi.ang, indicator, mem_setOf_eq, Pi.one_apply]
    by_cases hx : ⟪x, b.E.v⟫_ℝ < 0
    · rw [if_pos hx, if_pos hx, if_neg (not_le.2 hx)]; ring
    · rw [if_neg hx, if_neg hx, if_pos (not_lt.1 hx)]; ring
  have hs0 : 0 ≤ small q b.E := le_min (bdM_nonneg _ _) (bdM_nonneg _ _)
  have h6 : (‖E6 b.αl - c‖ + ‖E6 b.αr - c‖) * small q b.E ≤ bdI q f := by
    rw [h5, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _))
  have h7 : 3 * |b.αr - b.αl| ≤ ‖E6 b.αl - c‖ + ‖E6 b.αr - c‖ := by
    refine (abs_le_E6 hj).trans ?_
    rw [← norm_E6_sub, add_comm, norm_sub_rev (E6 b.αl)]
    have := norm_add_le (E6 b.αr - c) (c - E6 b.αl)
    rwa [sub_add_sub_cancel] at this
  calc _ = 3 * |b.αr - b.αl| * small q b.E := by ring
    _ ≤ (‖E6 b.αl - c‖ + ‖E6 b.αr - c‖) * small q b.E := by gcongr
    _ ≤ _ := by linarith

end Paper3.SqrtLimit.S.Tr

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy Tr
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A
open Paper3.SqrtLimit.U.CubeMis

set_option maxHeartbeats 1000000 in
/-- **Sub-node (T).** -/
theorem traceStatement (hV : BVStatement) : TraceStatement := by
  obtain ⟨C, hC, hV⟩ := hV
  obtain ⟨N₁, -, hT⟩ := dir6_turn
  refine ⟨4 * 10 ^ 6 * C, by linarith, fun n n' δ₀ hn hn' hδ₀ => ?_⟩
  -- `δ ≤ 1`
  set δ := min δ₀ 1 with hδd
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδδ : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (8 : ℝ) * n ≤ n' := by exact_mod_cast hn'
  have hn'0 : (0 : ℝ) < n' := by linarith
  set δ' := δ / (10 ^ 7 * C * n') with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨N₂, hV⟩ := hV δ' hδ'0
  set s : ℝ := δ / (10 ^ 9 * n') with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨N₃, hN₃, hsm⟩ := rho_small (show 0 < min (min (1 / 30) (2 / (n' : ℝ))) s by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun N hN X hXm R J hJ => ?_⟩
  have hNa : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNb : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNc : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : 3 ≤ N := hN₃.trans hNc
  obtain ⟨hρ, hρ1, hp⟩ := hsm N hNc
  have hX : IsFiniteMeasure (Excess.excessMeasure X) :=
    Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer hN3 hXm)
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have p1 : ∀ p : ℝ, 1 / 200 ≤ p → rhoN N ^ p ≤ 1 / 30 := fun p h' =>
    (hp p h').trans ((min_le_left _ _).trans (min_le_left _ _))
  have p2 : ∀ p : ℝ, 1 / 200 ≤ p → rhoN N ^ p ≤ 2 / n' := fun p h' =>
    (hp p h').trans ((min_le_left _ _).trans (min_le_right _ _))
  have p3 : ∀ p : ℝ, 1 / 200 ≤ p → rhoN N ^ p ≤ s := fun p h' => (hp p h').trans (min_le_right _ _)
  have hSc : Scale N J :=
    { small := hJ.2.trans (p1 _ (by norm_num))
      up := hJ.2
      low := (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)).trans hJ.1 }
  have hρa : rhoN N ^ (17 / 40 : ℝ) ≤ 2 * h / n' := by
    calc rhoN N ^ (17 / 40 : ℝ) = rhoN N ^ (1 / 200 : ℝ) * rhoN N ^ (21 / 50 : ℝ) := by
          rw [← Real.rpow_add hρ]; norm_num
      _ ≤ 2 / n' * h := by gcongr; exacts [p2 _ le_rfl, hJ.1]
      _ = _ := by ring
  have hhs : h ≤ s := hJ.2.trans (p3 _ (by norm_num))
  have hρs : rhoN N ≤ s * h := by
    calc rhoN N = rhoN N ^ (29 / 50 : ℝ) * rhoN N ^ (21 / 50 : ℝ) := by
          rw [← Real.rpow_add hρ]; norm_num
      _ ≤ _ := by gcongr; exacts [p3 _ (by norm_num), hJ.1]
  set κ : ℝ := 10 ^ 5 * (20 * h ^ 2 + rhoN N) with hκd
  have hκ0 : 0 ≤ κ := by positivity
  have hκ : 256 * n' * κ ≤ 3 / 5 * δ * h := by
    calc 256 * n' * κ ≤ 256 * n' * (10 ^ 5 * (20 * (s * h) + s * h)) := by
          have : h ^ 2 ≤ s * h := by rw [sq]; gcongr
          rw [hκd]; gcongr
      _ = 0.5376 * δ * h := by rw [hs]; field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  -- the field in the chart of the frame of a square
  have hU : ∀ q' : Sq J, ∃ U : ℂ → ℂ, BVd X (rot R (frameQ q')) U C δ' := fun q' => by
    obtain ⟨U, h1, h2, h3⟩ := hV N hNb X hXm (rot R (frameQ q'))
    exact ⟨U, hC, hδ'0, h1, h2, fun z a ha hz => (h3 z a ha hz).1, fun z a ha hz => (h3 z a ha hz).2.2⟩
  have hself : ∀ q : Sq J, ∀ x ∈ cellS q,
      ‖dir6 X (rot R (frameQ q)) (act R x) - E6 0 * dir6 X (rot R (frameQ q)) (act R x)‖ ≤ κ := fun q x _ => by
    rw [E6_zero, one_mul, sub_self, norm_zero]; exact hκ0
  have hcs : ∀ q : Sq J, (cellS q ∩ cellS q).Nonempty := fun q =>
    ⟨_, gnom_mem (centre_mem q), gnom_mem (centre_mem q)⟩
  refine ⟨fun q q' b b' e e' hne hb hb' => ?_, fun q b hd hj => ?_⟩
  · -- the common side
    have he := trB_nonneg hb
    have he' := trB_nonneg hb'
    have hen := enQ_nn X R q
    have hen' := enQ_nn X R q'
    by_cases hc : (cellS q ∩ cellS q').Nonempty
    swap
    · rw [bdP_eq_zero hc]; positivity
    obtain ⟨U, hB⟩ := hU q'
    have h1 := trB_side hX hB hSc hc hn hn' hρa hδ hδ' (fun x hx => dir6_cell hT hNa hXm R hSc.small hc hx) hκ0 hκ hb
    have h2 := trB_side hX hB hSc (hcs q') hn hn' hρa hδ hδ' (hself q') hκ0 hκ hb'
    have n1 := nice_tr hB (turn q q') b
    have n2 := nice_tr hB 0 b'
    have n3 : Nice fun x => misor (turn q q' + b.ang x - b'.ang x) :=
      nice_misor (((measurable_ang b).const_add _).sub (measurable_ang b'))
    have h3 : bdP q q' (fun x => 3 * misor (turn q q' + b.ang x - b'.ang x)) ≤
        bdP q q' (tr R q' U (turn q q') b) + bdP q q' (tr R q' U 0 b') := by
      rw [← bdP_add n1 n2]
      refine bdP_mono (n3.mul (by norm_num)) (n1.add n2) fun x => ?_
      refine (misor_le_E6 _).trans ?_
      rw [← norm_E6_sub]
      simp only [tr, zero_add]
      rw [norm_sub_rev (E6 (b'.ang x))]
      have := norm_add_le (E6 (turn q q' + b.ang x) - U (coo (rot R (frameQ q')) (act R x)))
        (U (coo (rot R (frameQ q')) (act R x)) - E6 (b'.ang x))
      rwa [sub_add_sub_cancel] at this
    have h4 : bdP q q' (fun x => 3 * misor (turn q q' + b.ang x - b'.ang x)) =
        3 * bdP q q' (fun x => misor (turn q q' + b.ang x - b'.ang x)) := by
      unfold bdP
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; split_ifs <;> simp
    have h5 := bdP_le_bdI (q := q) (q' := q') n1
    have h6 := bdP_swap hne n2
    have h7 : δ * (enQ X R q + h ^ 2) ≤ δ₀ * (enQ X R q + enQ X R q' + h ^ 2) := by
      gcongr; linarith
    have h8 : δ * (enQ X R q' + h ^ 2) ≤ δ₀ * (enQ X R q + enQ X R q' + h ^ 2) := by
      gcongr; linarith
    set Q := δ₀ * (enQ X R q + enQ X R q' + h ^ 2)
    have hQ : 0 ≤ Q := by positivity
    have h9 : bdI q (tr R q' U (turn q q') b) ≤ 10 ^ 6 * C * (e + Q) := h1.trans (by gcongr)
    have h10 : bdI q' (tr R q' U 0 b') ≤ 10 ^ 6 * C * (e' + Q) := h2.trans (by gcongr)
    have a1 : 0 ≤ C * e := by positivity
    have a2 : 0 ≤ C * e' := by positivity
    have a3 : 0 ≤ C * Q := by positivity
    have h11 : 3 * bdP q q' (fun x => misor (turn q q' + b.ang x - b'.ang x)) ≤
        10 ^ 6 * C * (e + Q) + 4 * (10 ^ 6 * C * (e' + Q)) := by linarith
    linarith
  · -- the jump
    obtain ⟨U, hB⟩ := hU q
    have h1 := jump_bd hX hB hSc hj
    have h2 := bdI_tr hX hB hSc (hcs q) (by omega : 8 ≤ n') (hself q) b b (measurableSet_near n' J b.E)
      (fun k t ht hD τ hτ => ang_ray (by omega) q b k ht hD hτ) (measurableSet_sqBox q) subset_rfl
      (fun k t ht τ hτ => colN_sub n' q (ray_mem_colN (by omega) q k ht hτ))
    have h3 := bad_meas hn hn' hd
    have hen := enQ_nn X R q
    have h4 := err_small (dv := dev X R q b) h0 hC hn'0 le_rfl hδ hδ' hen hκ0 hκ
    have h5 := pull_grad_all (R := R) hX hB hSc (hcs q)
    have hδ'1 : δ' ≤ δ₀ / 10 ^ 7 := by
      rw [hδ']
      refine div_le_div₀ hδ₀.le hδδ (by norm_num) ?_
      nlinarith [mul_le_mul hC (by linarith : (1 : ℝ) ≤ n') (by norm_num) (by linarith)]
    set A := n' / h * dev X R q b with hA
    set B := (n : ℝ) / n' * h with hBd
    have hA0 : 0 ≤ A := mul_nonneg (by positivity) (dev_nn _ _ _ _)
    have hB0 : 0 ≤ B := by positivity
    set S := δ₀ * h ^ 2 with hSd
    have hS0 : 0 ≤ S := by positivity
    have e1 : 9 * δ' * h ^ 2 ≤ S := by
      calc 9 * δ' * h ^ 2 ≤ 9 * (δ₀ / 10 ^ 7) * h ^ 2 := by gcongr
        _ ≤ _ := by rw [hSd]; nlinarith [mul_nonneg hδ₀.le (sq_nonneg h)]
    have e2 : 7 / 10 * δ * (enQ X R q + h ^ 2) ≤ enQ X R q + S := by
      have b1 : δ * enQ X R q ≤ 1 * enQ X R q := by gcongr
      have b2 : δ * h ^ 2 ≤ S := by rw [hSd]; gcongr
      have b3 : 0 ≤ δ * enQ X R q := by positivity
      have b4 : 0 ≤ δ * h ^ 2 := by positivity
      linarith
    have e3 : (1 + C) * bdM q (near n' J b.E) ≤ 8 * 10 ^ 5 * C * B := by
      calc _ ≤ (2 * C) * (4 * 10 ^ 5 * B) := by
            gcongr
            · exact bdM_nonneg _ _
            · linarith
        _ = _ := by ring
    have e4 : 600 * C * (enQ X R q + 9 * δ' * h ^ 2) ≤ 600 * C * (enQ X R q + S) := by gcongr
    have e5 : 6000 * C * (enQ X R q + 9 * δ' * h ^ 2) ≤ 6000 * C * (enQ X R q + S) := by gcongr
    have c1 : A ≤ C * A := le_mul_of_one_le_left hA0 hC
    have c2 : enQ X R q ≤ C * enQ X R q := le_mul_of_one_le_left hen hC
    have c3 : S ≤ C * S := le_mul_of_one_le_left hS0 hC
    have c4 : 0 ≤ C * B := by positivity
    have e6 : 64 * (n' / h) * dev X R q b = 64 * A := by rw [hA]; ring
    rw [e6] at h4
    have hgoal : 3 * (|b.αr - b.αl| * small q b.E) ≤ 8 * 10 ^ 5 * C * B + (64 * A + (enQ X R q + S)) +
        128 * (600 * C * (enQ X R q + S)) + 6000 * C * (enQ X R q + S) := by linarith
    linarith

end Paper3.SqrtLimit.S
