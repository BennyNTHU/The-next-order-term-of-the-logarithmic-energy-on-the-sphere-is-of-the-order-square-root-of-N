import SqrtLimit.X.Glue.Weak

/-!
# Node X7, part 3: the renormalised energy of a trial potential

A trial potential is written `zz A P r = A + Σ_P pol (r p) (· − p)` with `A` Lipschitz; `Zl` is its regular part in the
sense of `logPot`. `omg` is the renormalised density `−2z − (1/2π)(|∇z|² − Σ_I 1_{B(p,r)}|· − p|⁻²)`; it is integrable
and `HasTrial S I P Zl τ` holds with `τ = Σ_I (2 regAt − log r) + ∫_S omg` (`hasTrial_zz`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

def zz (A : ℂ → ℝ) (P : Finset ℂ) (r : ℂ → ℝ) (w : ℂ) : ℝ := A w + ∑ p ∈ P, pol (r p) (w - p)

def Zl (A : ℂ → ℝ) (P : Finset ℂ) (r : ℂ → ℝ) (w : ℂ) : ℝ := A w + ∑ p ∈ P, ell (r p) (w - p)

def gz (A : ℂ → ℝ) (P : Finset ℂ) (r : ℂ → ℝ) (w : ℂ) : ℂ := gradient A w + ∑ p ∈ P, epol (r p) p w

/-- `Σ_I 1_{B(p,r)} |w − p|⁻²`. -/
def sing (I : Finset ℂ) (r : ℂ → ℝ) (w : ℂ) : ℝ := ∑ p ∈ I, (ball p (r p)).indicator (fun w => (‖w - p‖ ^ 2)⁻¹) w

def omg (A : ℂ → ℝ) (I P : Finset ℂ) (r : ℂ → ℝ) (w : ℂ) : ℝ :=
  -2 * zz A P r w - (‖gz A P r w‖ ^ 2 - sing I r w) / (2 * π)

variable {A : ℂ → ℝ} {I P : Finset ℂ} {r : ℂ → ℝ} {K : ℝ≥0}

theorem logPot_Zl (A : ℂ → ℝ) (P : Finset ℂ) (r : ℂ → ℝ) : logPot P (Zl A P r) = zz A P r := by
  funext w
  simp only [logPot, Zl, zz, pol, Finset.sum_sub_distrib]; ring

theorem Zl_lipschitz (hA : LipschitzWith K A) (hr : ∀ p ∈ P, 0 < r p) : ∃ M : ℝ≥0, LipschitzWith M (Zl A P r) := by
  classical
  have h : ∃ M : ℝ≥0, LipschitzWith M fun w => ∑ p ∈ P, ell (r p) (w - p) := by
    revert hr
    induction P using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert p T hp ih =>
      intro hr
      obtain ⟨M, hM⟩ := ih fun q hq => hr q (Finset.mem_insert_of_mem hq)
      simp only [Finset.sum_insert hp]
      exact ⟨_, (ell_lipschitz (hr p (Finset.mem_insert_self _ _)) p).add hM⟩
  obtain ⟨M, hM⟩ := h
  exact ⟨K + M, hA.add hM⟩

/-- The points where a gradient formula may fail form a null set. -/
theorem ae_good (P : Finset ℂ) (r : ℂ → ℝ) : ∀ᵐ w : ℂ, ∀ p ∈ P, w ≠ p ∧ ‖w - p‖ ≠ r p := by
  refine (Finset.eventually_all _).2 fun p _ => ?_
  have h1 : ∀ᵐ w : ℂ, w ≠ p := Measure.ae_ne volume p
  have h2 : ∀ᵐ w : ℂ, w ∉ sphere p (r p) := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume p (r p))
  filter_upwards [h1, h2] with w h1 h2
  exact ⟨h1, fun h => h2 (by rwa [mem_sphere, dist_eq_norm])⟩

theorem gradient_zz (hA : LipschitzWith K A) (hr : ∀ p ∈ P, 0 < r p) :
    ∀ᵐ w : ℂ, gradient (zz A P r) w = gz A P r w := by
  filter_upwards [hA.ae_differentiableAt, ae_good P r] with w h1 h2
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, gz, map_add, map_sum]
  exact (hasGradientAt_iff_hasFDerivAt.1 h1.hasGradientAt).add (HasFDerivAt.fun_sum fun p hp =>
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_pol (hr p hp) (h2 p hp).1 (h2 p hp).2))

theorem measurable_gz (A : ℂ → ℝ) (P : Finset ℂ) (r : ℂ → ℝ) : Measurable (gz A P r) :=
  (measurable_gradient A).add (Finset.measurable_sum _ fun p _ => measurable_epol (r p) p)

theorem measurable_sing (I : Finset ℂ) (r : ℂ → ℝ) : Measurable (sing I r) :=
  Finset.measurable_sum _ fun p _ => (Measurable.indicator (by fun_prop) measurableSet_ball)

theorem integrableOn_zz {S : Set ℂ} (hS : Bornology.IsBounded S) (hA : LipschitzWith K A) (hr : ∀ p ∈ P, 0 < r p) :
    IntegrableOn (zz A P r) S := by
  have hc {f : ℂ → ℝ} (h : Continuous f) : IntegrableOn f S :=
    (h.locallyIntegrable.integrableOn_isCompact hS.isCompact_closure).mono_set subset_closure
  refine (hc hA.continuous).add (integrable_finsetSum _ fun p hp => ?_)
  exact (hc (ell_lipschitz (hr p hp) p).continuous).sub (integrableOn_log hS p)

theorem sum_epol_eq {w : ℂ} {p : ℂ} (hp : p ∈ P) (h : ∀ p' ∈ P, p' ≠ p → r p' ≤ ‖w - p'‖) :
    ∑ q ∈ P, epol (r q) q w = epol (r p) p w :=
  Finset.sum_eq_single_of_mem p hp fun q hq hne => epol_of_le (h q hq hne)

theorem sing_eq {w : ℂ} {p : ℂ} (hp : p ∈ I) (h : ∀ p' ∈ I, p' ≠ p → r p' ≤ ‖w - p'‖) (hw : ‖w - p‖ < r p) :
    sing I r w = (‖w - p‖ ^ 2)⁻¹ := by
  rw [sing, Finset.sum_eq_single_of_mem p hp fun q hq hne => ?_, indicator_of_mem (by rwa [mem_ball, dist_eq_norm])]
  exact indicator_of_notMem (by rw [mem_ball, dist_eq_norm, not_lt]; exact h q hq hne) _

theorem sing_eq_zero {w : ℂ} (h : ∀ p ∈ I, r p ≤ ‖w - p‖) : sing I r w = 0 :=
  Finset.sum_eq_zero fun q hq => indicator_of_notMem (by rw [mem_ball, dist_eq_norm, not_lt]; exact h q hq) _

/-- The hypotheses on the balls around the poles. -/
structure Balls (S : Set ℂ) (I P : Finset ℂ) (r : ℂ → ℝ) : Prop where
  sub : I ⊆ P
  pos : ∀ p ∈ P, 0 < r p
  ball_sub : ∀ p ∈ I, ball p (r p) ⊆ S
  disj : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (ball p (r p)) (ball p' (r p'))
  null : ∀ p ∈ P, p ∉ I → volume (S ∩ ball p (r p)) = 0

theorem Balls.far {S : Set ℂ} (h : Balls S I P r) {p : ℂ} (hp : p ∈ I) {w : ℂ} (hw : ‖w - p‖ < r p) :
    ∀ p' ∈ I, p' ≠ p → r p' ≤ ‖w - p'‖ := by
  intro p' hp' hne
  by_contra hc
  push Not at hc
  exact disjoint_left.1 (h.disj p hp p' hp' hne.symm) (by rwa [mem_ball, dist_eq_norm]) (by rwa [mem_ball, dist_eq_norm])

/-- On `S` only the poles in `I` matter. -/
theorem Balls.ae_far {S : Set ℂ} (hS : MeasurableSet S) (h : Balls S I P r) :
    ∀ᵐ w ∂(volume.restrict S), ∀ p ∈ P, p ∉ I → r p ≤ ‖w - p‖ := by
  have h1 : ∀ᵐ w : ℂ, ∀ p ∈ P, p ∉ I → w ∉ S ∩ ball p (r p) := by
    refine (Finset.eventually_all _).2 fun p hp => ?_
    by_cases hI : p ∈ I
    · exact Eventually.of_forall fun _ h => absurd hI h
    · exact (measure_eq_zero_iff_ae_notMem.1 (h.null p hp hI)).mono fun w hw _ => hw
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hS] with w h1 h3 p hp hpI
  by_contra hc
  push Not at hc
  exact h1 p hp hpI ⟨h3, by rwa [mem_ball, dist_eq_norm]⟩

/-- Off the balls the renormalised square is `|∇A|²`, in a ball it is `|∇A|² + 2⟨∇A, epol⟩ − 2/r² + …`. -/
theorem Balls.sq_bound {S : Set ℂ} (h : Balls S I P r) {w : ℂ} (hA : ‖gradient A w‖ ≤ K)
    (hI : ∀ p ∈ P, p ∉ I → r p ≤ ‖w - p‖) (hw : w ∉ I) :
    |‖gz A P r w‖ ^ 2 - sing I r w| ≤ K ^ 2 + ∑ p ∈ I, (2 * K * ‖w - p‖⁻¹ + 3 / r p ^ 2) := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hsum : ∀ p ∈ I, 0 ≤ 2 * K * ‖w - p‖⁻¹ + 3 / r p ^ 2 := fun p _ => by positivity
  by_cases hex : ∃ p ∈ I, ‖w - p‖ < r p
  · obtain ⟨p, hp, hwp⟩ := hex
    have hf := h.far hp hwp
    have hrp := h.pos p (h.sub hp)
    have hne : w ≠ p := fun h => hw (h ▸ hp)
    have e1 : gz A P r w = gradient A w + epol (r p) p w := by
      rw [gz, sum_epol_eq (h.sub hp) fun p' hp' hne' => ?_]
      by_cases hi : p' ∈ I
      · exact hf p' hi hne'
      · exact hI p' hp' hi
    have h3 := sq_epol hrp hwp hne
    have h4 := norm_epol_le hrp p w
    have h5 : |⟪gradient A w, epol (r p) p w⟫_ℝ| ≤ K * ‖w - p‖⁻¹ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hA h4 (norm_nonneg _) hK)
    have h6 : ‖w - p‖ ^ 2 / r p ^ 4 ≤ 1 / r p ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖w - p‖ ^ 2 ≤ r p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwp.le 2
      nlinarith [sq_nonneg (r p)]
    have h7 : 0 ≤ ‖w - p‖ ^ 2 / r p ^ 4 := by positivity
    have h8 : ‖gradient A w‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    rw [e1, sing_eq hp hf hwp, norm_add_sq_real]
    refine le_trans ?_ (add_le_add_right (Finset.single_le_sum hsum hp) _)
    have e2 : 3 / r p ^ 2 = 3 * (1 / r p ^ 2) := by ring
    have e3 : -2 / r p ^ 2 = -2 * (1 / r p ^ 2) := by ring
    have h9 : 0 < 1 / r p ^ 2 := by positivity
    rw [e3] at h3
    rw [e2]
    rw [abs_le] at h5 ⊢
    constructor <;> nlinarith [sq_nonneg ‖gradient A w‖, h5.1, h5.2]
  · push Not at hex
    have hall : ∀ p ∈ P, r p ≤ ‖w - p‖ := fun p hp => by
      by_cases hi : p ∈ I
      · exact hex p hi
      · exact hI p hp hi
    have e1 : gz A P r w = gradient A w := by
      rw [gz, Finset.sum_eq_zero fun p hp => epol_of_le (hall p hp), add_zero]
    rw [e1, sing_eq_zero hex, sub_zero, abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans (le_add_of_nonneg_right (Finset.sum_nonneg hsum))

theorem ae_notMem_finset (I : Finset ℂ) : ∀ᵐ w : ℂ, w ∉ I := I.finite_toSet.countable.ae_notMem _

theorem Balls.sq_integrable {S : Set ℂ} (hSm : MeasurableSet S) (hS : Bornology.IsBounded S) (h : Balls S I P r)
    (hA : LipschitzWith K A) : IntegrableOn (fun w => ‖gz A P r w‖ ^ 2 - sing I r w) S := by
  have hi : IntegrableOn (fun w => (K : ℝ) ^ 2 + ∑ p ∈ I, (2 * K * ‖w - p‖⁻¹ + 3 / r p ^ 2)) S := by
    refine (integrableOn_const hS.measure_lt_top.ne).add (integrable_finsetSum _ fun p _ => ?_)
    exact ((integrableOn_inv hS p).const_mul _).add (integrableOn_const hS.measure_lt_top.ne)
  refine Integrable.mono' hi (((measurable_gz A P r).norm.pow_const 2).sub (measurable_sing I r)).aestronglyMeasurable ?_
  filter_upwards [h.ae_far hSm, ae_restrict_of_ae (ae_notMem_finset I)] with w h1 h2
  exact h.sq_bound (norm_gradient_le hA w) h1 h2

theorem Balls.omg_integrable {S : Set ℂ} (hSm : MeasurableSet S) (hS : Bornology.IsBounded S) (h : Balls S I P r)
    (hA : LipschitzWith K A) : IntegrableOn (omg A I P r) S :=
  ((integrableOn_zz hS hA h.pos).const_mul (-2)).sub ((h.sq_integrable hSm hS hA).div_const _)

/-- **The renormalised energy.** -/
theorem Balls.hasTrial {S : Set ℂ} (hSm : MeasurableSet S) (hS : Bornology.IsBounded S) (h : Balls S I P r)
    (hA : LipschitzWith K A) :
    HasTrial S I P (Zl A P r) ((∑ p ∈ I, (2 * regAt P (Zl A P r) p - log (r p))) + ∫ w in S, omg A I P r w) := by
  set D : ℂ → ℝ := fun w => ‖gz A P r w‖ ^ 2 - sing I r w with hD
  have iD : IntegrableOn D S := h.sq_integrable hSm hS hA
  have hDm : Measurable D := ((measurable_gz A P r).norm.pow_const 2).sub (measurable_sing I r)
  have hBm (η : ℝ) : MeasurableSet (⋃ p ∈ I, ball p η) := I.measurableSet_biUnion fun p _ => measurableSet_ball
  -- the limit of the regular part
  have hlim : Tendsto (fun η => ∫ w in S \ ⋃ p ∈ I, ball p η, D w) (𝓝[>] 0) (𝓝 (∫ w in S, D w)) := by
    have e : ∀ η, ∫ w in S \ ⋃ p ∈ I, ball p η, D w = ∫ w in S, (⋃ p ∈ I, ball p η)ᶜ.indicator D w := fun η => by
      rw [setIntegral_indicator (hBm η).compl]; rfl
    simp only [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖D w‖)
      (Eventually.of_forall fun η => (hDm.indicator (hBm η).compl).aestronglyMeasurable)
      (Eventually.of_forall fun η => Eventually.of_forall fun w => norm_indicator_le_norm_self _ _) iD.norm ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_finset I)] with w hw
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨d, hd, hdI⟩ := exists_sep I (fun p => ‖w - p‖) fun p hp =>
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hw (h ▸ hp))
    filter_upwards [Ioo_mem_nhdsGT hd] with η hη
    rw [indicator_of_mem]
    intro hc
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hc
    rw [mem_ball, dist_eq_norm] at hwp
    linarith [hdI p hp, hη.2]
  obtain ⟨d, hd, hdI⟩ := exists_sep I r fun p hp => h.pos p (h.sub hp)
  -- the singular part
  have hsing : ∀ η, 0 < η → η < d → IntegrableOn (sing I r) (S \ ⋃ p ∈ I, ball p η) ∧
      ∫ w in S \ ⋃ p ∈ I, ball p η, sing I r w = ∑ p ∈ I, 2 * π * log (r p / η) := by
    intro η hη hηd
    have hset : ∀ p ∈ I, (S \ ⋃ p ∈ I, ball p η) ∩ ball p (r p) = ball p (r p) \ ball p η := by
      intro p hp
      ext w
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, fun h4 => h2 (mem_iUnion₂.2 ⟨p, hp, h4⟩)⟩
      · rintro ⟨h2, h3⟩
        refine ⟨⟨h.ball_sub p hp h2, fun h4 => ?_⟩, h2⟩
        obtain ⟨p', hp', h5⟩ := mem_iUnion₂.1 h4
        by_cases hpp : p = p'
        · exact h3 (hpp ▸ h5)
        · exact disjoint_left.1 (h.disj p hp p' hp' hpp) h2 (ball_subset_ball (hηd.le.trans (hdI p' hp')) h5)
    have hint : ∀ p ∈ I, IntegrableOn (fun w => (‖w - p‖ ^ 2)⁻¹) (ball p (r p) \ ball p η) := by
      intro p hp
      refine Measure.integrableOn_of_bounded (M := (η ^ 2)⁻¹)
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)) (by fun_prop) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with w hw
      have h2 := hw.2
      rw [mem_ball, dist_eq_norm, not_lt] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hη.le h2 2)
    have hint2 : ∀ p ∈ I, IntegrableOn ((ball p (r p)).indicator fun w => (‖w - p‖ ^ 2)⁻¹) (S \ ⋃ p ∈ I, ball p η) := by
      intro p hp
      rw [IntegrableOn, integrable_indicator_iff measurableSet_ball, IntegrableOn,
        Measure.restrict_restrict measurableSet_ball, inter_comm, hset p hp]
      exact hint p hp
    refine ⟨integrable_finsetSum _ hint2, ?_⟩
    unfold sing
    rw [integral_finsetSum _ hint2]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [setIntegral_indicator measurableSet_ball, hset p hp,
      integral_annulus hη (hηd.le.trans (hdI p hp))]
  have hπ := pi_pos
  have hmain := (((hlim.div_const (2 * π)).const_sub
    (2 * (∑ p ∈ I, regAt P (Zl A P r) p) - 2 * (∫ w in S, zz A P r w))).sub_const (∑ p ∈ I, log (r p)))
  have hval : 2 * (∑ p ∈ I, regAt P (Zl A P r) p) - 2 * (∫ w in S, zz A P r w) - (∫ w in S, D w) / (2 * π) -
      ∑ p ∈ I, log (r p) = (∑ p ∈ I, (2 * regAt P (Zl A P r) p - log (r p))) + ∫ w in S, omg A I P r w := by
    have e : ∫ w in S, omg A I P r w = -2 * (∫ w in S, zz A P r w) - (∫ w in S, D w) / (2 * π) := by
      unfold omg
      rw [integral_sub ((integrableOn_zz hS hA h.pos).const_mul (-2)) (iD.div_const _), integral_const_mul,
        integral_div]
    rw [e, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with η hη
  obtain ⟨hs1, hs2⟩ := hsing η hη.1 hη.2
  rw [logPot_Zl]
  have e1 : ∫ w in S \ ⋃ p ∈ I, ball p η, ‖gradient (zz A P r) w‖ ^ 2 =
      (∫ w in S \ ⋃ p ∈ I, ball p η, D w) + ∑ p ∈ I, 2 * π * log (r p / η) := by
    rw [← hs2, ← integral_add (iD.mono_set sdiff_subset) hs1]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [gradient_zz hA h.pos] with w hw
    simp only [hw, hD]; ring
  have e2 : ∑ p ∈ I, 2 * π * log (r p / η) = 2 * π * ((∑ p ∈ I, log (r p)) - I.card * log η) := by
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun p hp =>
      Real.log_div (h.pos p (h.sub hp)).ne' hη.1.ne', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2, add_div, mul_div_cancel_left₀ _ (by positivity)]
  ring

/-- The regular part at a pole. -/
theorem regAt_Zl {p : ℂ} (hp : p ∈ P) (hrp : 0 < r p) (h : ∀ p' ∈ P, p' ≠ p → r p' ≤ ‖p - p'‖) :
    regAt P (Zl A P r) p = A p + log (r p) - 1 / 2 := by
  classical
  have e : ∑ q ∈ P, ell (r q) (p - q) = ell (r p) 0 + ∑ q ∈ P.erase p, log ‖p - q‖ := by
    rw [← Finset.add_sum_erase _ _ hp, sub_self]
    congr 1
    exact Finset.sum_congr rfl fun q hq => ell_of_le (h q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
  rw [regAt, Zl, e, ell_zero hrp]; ring

theorem HasTrial.unique {S : Set ℂ} {Z : ℂ → ℝ} {τ τ' : ℝ} (h : HasTrial S I P Z τ) (h' : HasTrial S I P Z τ') : τ = τ' :=
  tendsto_nhds_unique h h'

end Paper3.SqrtLimit.X.GlueAux
