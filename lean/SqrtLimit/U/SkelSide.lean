import SqrtLimit.U.SkelArc
import SqrtLimit.U.SkelBlock

/-!
# Node U, (K), part 5: the pieces of a side and the crude cost

The moved chords of `q` and of its neighbour cut the side `p = (q, k)` into at most four pieces `Ts P s p b`,
`b ∈ Bool × Bool` (`true` = right of the chord). On a piece the misorientation `mu P p b` is constant.

* `side_sum`: `Σ_b |T_b| h(μ_b) ≤ 2^{−J} ∫ h(mis_s)`, `mis_s` the misorientation with the moved chords;
* `tendsto_gs`: for `s → 0+` the integral tends to the one in `Pattern.crude`;
* `cover_side`: the closures of the pieces cover the closed side.
-/

noncomputable section

open Metric Set Real Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Skel

open SphericalLogEnergy CubeMis
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat

variable {J : ℕ}

/-- `⟨x, sN b n⟩ < 0`: `x` is on the right side (`b = true`, `⟨x, n⟩ > 0`) or on the left side of `n`. -/
def sN (b : Bool) (n : Space) : Space := if b then -n else n

theorem sN_true (x n : Space) : ⟪x, sN true n⟫_ℝ < 0 ↔ 0 < ⟪x, n⟫_ℝ := by simp [sN]

theorem sN_false (x n : Space) : ⟪x, sN false n⟫_ℝ < 0 ↔ ⟪x, n⟫_ℝ < 0 := by simp [sN]

theorem sN_unique {x n : Space} {b b' : Bool} (h : ⟪x, sN b n⟫_ℝ < 0) (h' : ⟪x, sN b' n⟫_ℝ < 0) : b = b' := by
  cases b <;> cases b' <;> simp only [sN_true, sN_false] at h h' <;> first | rfl | linarith

theorem sN_exists {x n : Space} (h : ⟪x, n⟫_ℝ ≠ 0) : ∃ b, ⟪x, sN b n⟫_ℝ < 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨false, (sN_false x n).mpr h⟩
  · exact ⟨true, (sN_true x n).mpr h⟩

variable (P : Pattern)

/-- The two angles of a square. -/
def th (b : Bool) (q : Sq P.J) : ℝ := if b then P.θr q else P.θl q

/-- `angleAt` for the moved chord. -/
def ang (s : ℝ) (q : Sq P.J) (x : Space) : ℝ := if ⟪x, Nrm P s q⟫_ℝ < 0 then P.θl q else P.θr q

variable {P}

theorem ang_eq {s : ℝ} {q : Sq P.J} {x : Space} {b : Bool} (h : ⟪x, sN b (Nrm P s q)⟫_ℝ < 0) :
    ang P s q x = th P b q := by
  cases b
  · rw [sN_false] at h; simp [ang, th, h]
  · rw [sN_true] at h; simp [ang, th, not_lt.mpr h.le]

variable (P)

/-- The angle of the transported frame in `Pattern.mis`. -/
def tra (q q' : Sq P.J) : ℝ := angleIn (frameQ q') (transport (frameQ q) (frameQ q').u).v

/-- The misorientation on the piece `b` of the side `p`. -/
def mu (p : Sq P.J × Fin 4) (b : Bool × Bool) : ℝ := misor (tra P p.1 (nb p).1 + th P b.1 p.1 - th P b.2 (nb p).1)

/-- `h(mis)` on the side `p`, with the moved chords. -/
def gs (s : ℝ) (p : Sq P.J × Fin 4) (t : ℝ) : ℝ :=
  hRS (misor (tra P p.1 (nb p).1 + ang P s p.1 (sPt p.1 p.2 t) - ang P s (nb p).1 (sPt p.1 p.2 t)))

/-- The piece `b` of the side `p`, as a set of parameters of `arc (S p)`. -/
def Ts (s : ℝ) (p : Sq P.J × Fin 4) (b : Bool × Bool) : Set ℝ :=
  (⋂ j : {j // j ≠ p.2}, HS (S p.1 p.2) (S p.1 j).w) ∩
    (HS (S p.1 p.2) (sN b.1 (Nrm P s p.1)) ∩ HS (S p.1 p.2) (sN b.2 (Nrm P s (nb p).1)))

variable {P}

theorem isOpen_Ts (s : ℝ) (p : Sq P.J × Fin 4) (b : Bool × Bool) : IsOpen (Ts P s p b) :=
  (isOpen_iInter_of_finite fun _ => isOpen_HS _ _).inter ((isOpen_HS _ _).inter (isOpen_HS _ _))

theorem ordConnected_Ts (s : ℝ) (p : Sq P.J × Fin 4) (b : Bool × Bool) : (Ts P s p b).OrdConnected :=
  (ordConnected_iInter fun _ => ordConnected_HS _ _).inter ((ordConnected_HS _ _).inter (ordConnected_HS _ _))

theorem Ts_sub (s : ℝ) (p : Sq P.J × Fin 4) (b : Bool × Bool) : Ts P s p b ⊆ Ioo (-1) 1 := fun _ h => h.2.1.1

theorem mem_Ts {s : ℝ} {p : Sq P.J × Fin 4} {b : Bool × Bool} {t : ℝ} : t ∈ Ts P s p b ↔ t ∈ Ioo (-1 : ℝ) 1 ∧
    OpenSide p.1 p.2 (arc (S p.1 p.2) t) ∧ ⟪arc (S p.1 p.2) t, sN b.1 (Nrm P s p.1)⟫_ℝ < 0 ∧
      ⟪arc (S p.1 p.2) t, sN b.2 (Nrm P s (nb p).1)⟫_ℝ < 0 := by
  simp only [Ts, HS, mem_inter_iff, mem_iInter, mem_setOf_eq, Subtype.forall, OpenSide]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h2, ⟨inner_arc_w _ _, fun j hj => (h1 j hj).2⟩, h3, h5⟩
  · rintro ⟨h2, ⟨-, h1⟩, h3, h5⟩
    exact ⟨fun j hj => ⟨h2, h1 j hj⟩, ⟨h2, h3⟩, h2, h5⟩

theorem Ts_param {s : ℝ} {p : Sq P.J × Fin 4} {b : Bool × Bool} {t : ℝ} (h : t ∈ Ts P s p b) :
    ∃ τ ∈ Ioo (-1 : ℝ) 1, par p.1 p.2 τ = t := by
  obtain ⟨h1, h2, -, -⟩ := mem_Ts.mp h
  obtain ⟨τ, hτ, e⟩ := openSide_param (norm_arc _ _) h2
  refine ⟨τ, hτ, (arc_inj (F := S p.1 p.2) (abs_lt.mpr h1) (par_abs _ _ ⟨hτ.1.le, hτ.2.le⟩) ?_).symm⟩
  rw [e, sPt_eq_arc]

/-- The piece in the parameter of `Pattern.sidePt`. -/
theorem vol_le {s : ℝ} (p : Sq P.J × Fin 4) (b : Bool × Bool) :
    volume.real (Ts P s p b) ≤ eps P.J * volume.real (Ioo (-1 : ℝ) 1 ∩ par p.1 p.2 ⁻¹' Ts P s p b) := by
  have hε := eps_pos P.J
  set U := Ioo (-1 : ℝ) 1 ∩ par p.1 p.2 ⁻¹' Ts P s p b
  have hsub : Ts P s p b ⊆ par p.1 p.2 '' U := by
    intro t ht
    obtain ⟨τ, hτ, e⟩ := Ts_param ht
    exact ⟨τ, ⟨hτ, by rw [mem_preimage, e]; exact ht⟩, e⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (c : ℝ) = eps P.J := ⟨⟨eps P.J, hε.le⟩, rfl⟩
  have hL : LipschitzWith c (par p.1 p.2) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq, Real.dist_eq, hc]; exact par_lip _ _ _ _
  have h1 := hL.hausdorffMeasure_image_le zero_le_one U
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h1
  have hU : volume U ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
  have h2 : volume (Ts P s p b) ≤ (c : ENNReal) * volume U := (measure_mono hsub).trans h1
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hU) h2
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, hc] at h3

theorem vol_le_two {s : ℝ} (p : Sq P.J × Fin 4) (b : Bool × Bool) :
    volume.real (Ts P s p b) ≤ 2 * eps P.J := by
  refine (vol_le p b).trans ?_
  have h : volume.real (Ioo (-1 : ℝ) 1 ∩ par p.1 p.2 ⁻¹' Ts P s p b) ≤ volume.real (Ioo (-1 : ℝ) 1) :=
    measureReal_mono inter_subset_left measure_Ioo_lt_top.ne
  have h2 : volume.real (Ioo (-1 : ℝ) 1) = 2 := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [h2] at h
  nlinarith [eps_pos P.J]

theorem continuous_sPt (q : Sq J) (k : Fin 4) : Continuous (sPt q k) := by
  have : sPt q k = fun t => arc (S q k) (par q k t) := funext (sPt_eq_arc q k)
  rw [this]; exact (continuous_arc _).comp (continuous_par q k)

theorem measurable_gs (s : ℝ) (p : Sq P.J × Fin 4) : Measurable (gs P s p) := by
  have key : ∀ q : Sq P.J, Measurable fun t => ang P s q (sPt p.1 p.2 t) := by
    intro q
    unfold ang
    exact Measurable.ite (measurableSet_lt (((continuous_sPt p.1 p.2).inner continuous_const).measurable)
      measurable_const) measurable_const measurable_const
  unfold gs
  exact measurable_hRS.comp (measurable_misor.comp (((key _).const_add _).sub (key _)))

theorem gs_bound (s : ℝ) (p : Sq P.J × Fin 4) (t : ℝ) : 0 ≤ gs P s p t ∧ gs P s p t ≤ 1 := hRS_misor _

theorem integrableOn_gs (s : ℝ) (p : Sq P.J × Fin 4) : IntegrableOn (gs P s p) (Ioo (-1) 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne (measurable_gs s p).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (gs_bound s p t).1]; exact (gs_bound s p t).2

/-- **The pieces of a side against the crude cost** (with moved chords). -/
theorem side_sum (s : ℝ) (p : Sq P.J × Fin 4) :
    ∑ b, volume.real (Ts P s p b) * hRS (mu P p b) ≤ eps P.J * ∫ t in (-1 : ℝ)..1, gs P s p t := by
  have hε := eps_pos P.J
  set U : Bool × Bool → Set ℝ := fun b => Ioo (-1 : ℝ) 1 ∩ par p.1 p.2 ⁻¹' Ts P s p b with hU
  have hUm : ∀ b, MeasurableSet (U b) := fun b =>
    (isOpen_Ioo.inter ((isOpen_Ts s p b).preimage (continuous_par _ _))).measurableSet
  have h1 : ∑ b, volume.real (Ts P s p b) * hRS (mu P p b) ≤ ∑ b, eps P.J * (volume.real (U b) * hRS (mu P p b)) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (vol_le p b) (hRS_misor _).1
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hint : ∀ b, IntegrableOn ((U b).indicator fun _ => hRS (mu P p b)) (Ioo (-1) 1) := fun b =>
    (integrable_const (hRS (mu P p b))).indicator (hUm b)
  have e : ∀ b, volume.real (U b) * hRS (mu P p b) =
      ∫ t in Ioo (-1 : ℝ) 1, (U b).indicator (fun _ => hRS (mu P p b)) t := by
    intro b
    rw [setIntegral_indicator (hUm b), setIntegral_const, smul_eq_mul]
    congr 2
    exact (inter_eq_self_of_subset_right inter_subset_left).symm
  rw [Finset.sum_congr rfl fun b _ => e b, ← integral_finsetSum _ fun b _ => hint b]
  refine integral_mono (integrable_finsetSum _ fun b _ => hint b) (integrableOn_gs s p) fun t => ?_
  simp only
  by_cases h : ∃ b, t ∈ U b
  · obtain ⟨b, hb⟩ := h
    obtain ⟨-, -, h3, h4⟩ := mem_Ts.mp hb.2
    rw [Finset.sum_eq_single b]
    · rw [indicator_of_mem hb, gs, mu, sPt_eq_arc, ang_eq h3, ang_eq h4]
    · intro b' _ hne
      refine indicator_of_notMem (fun hb' => hne ?_) _
      obtain ⟨-, -, h3', h4'⟩ := mem_Ts.mp hb'.2
      exact Prod.ext (sN_unique h3' h3) (sN_unique h4' h4)
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at h
    rw [Finset.sum_eq_zero fun b _ => indicator_of_notMem (h b) _]
    exact (gs_bound s p t).1

/-- For `s → 0+` the integral over a side tends to the one with the chords of the pattern. -/
theorem tendsto_gs (p : Sq P.J × Fin 4) : Tendsto (fun s => ∫ t in (-1 : ℝ)..1, gs P s p t) (𝓝[>] 0)
    (𝓝 (∫ t in (-1 : ℝ)..1, hRS (P.mis p.1 (nb p).1 (P.sidePt p.1 p.2 t)))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => (measurable_gs s p).aestronglyMeasurable) ?_ (by simp) ?_
  · refine Eventually.of_forall fun s => Eventually.of_forall fun t _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gs_bound s p t).1]; exact (gs_bound s p t).2
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hx := norm_sPt p.1 p.2 t
    have h1 := sPt_closed p.1 p.2 ht'
    have h2 : Closed (nb p).1 (sPt p.1 p.2 t) := by
      obtain ⟨t', ht'', e⟩ := nb_sPt p ht'
      rw [e]; exact sPt_closed _ _ ht''
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_side hx h1, eventually_side hx h2] with s h3 h4
    rw [sidePt_eq, Pattern.mis, h3.2, h4.2]
    rfl

/-! ## The closed side is covered -/

theorem inner_sPt_affine (q : Sq J) (k : Fin 4) (n : Space) : ∃ a b : ℝ, ∀ t, ∃ c > 0,
    ⟪sPt q k t, n⟫_ℝ = c * (a + b * t) := by
  refine ⟨⟪(E q.1 k).u, n⟫_ℝ + sc q k * ⟪(E q.1 k).v, n⟫_ℝ + dc q k * ⟪(E q.1 k).w, n⟫_ℝ,
    sg k * eps J * ⟪(E q.1 k).w, n⟫_ℝ, fun t => ?_⟩
  refine ⟨(√(1 + ‖(⟨sc q k, dc q k + sg k * eps J * t⟩ : ℂ)‖ ^ 2))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  rw [sPt_eq, gnomF]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The great circle `n^⊥` meets a side at most once, unless it contains the side. -/
theorem zeros_finite {q : Sq J} {k : Fin 4} {n : Space} (h : ⟪sPt q k 0, n⟫_ℝ ≠ 0) :
    {t | ⟪sPt q k t, n⟫_ℝ = 0}.Finite := by
  obtain ⟨a, b, hab⟩ := inner_sPt_affine q k n
  have ha : a ≠ 0 := by
    intro ha
    obtain ⟨c, -, e⟩ := hab 0
    rw [ha] at e; exact h (by rw [e]; ring)
  refine Set.Subsingleton.finite fun t ht t' ht' => ?_
  obtain ⟨c, hc, e⟩ := hab t
  obtain ⟨c', hc', e'⟩ := hab t'
  rw [mem_setOf_eq, e, mul_eq_zero] at ht
  rw [mem_setOf_eq, e', mul_eq_zero] at ht'
  have h1 : a + b * t = 0 := ht.resolve_left hc.ne'
  have h2 : a + b * t' = 0 := ht'.resolve_left hc'.ne'
  have hb : b ≠ 0 := by rintro rfl; exact ha (by linarith)
  exact mul_left_cancel₀ hb (by linarith)

theorem cover_side {s : ℝ} {p : Sq P.J × Fin 4} (h1 : ⟪sPt p.1 p.2 0, Nrm P s p.1⟫_ℝ ≠ 0)
    (h2 : ⟪sPt p.1 p.2 0, Nrm P s (nb p).1⟫_ℝ ≠ 0) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ b, par p.1 p.2 t ∈ closure (Ts P s p b) := by
  set Z := {t | ⟪sPt p.1 p.2 t, Nrm P s p.1⟫_ℝ = 0} ∪ {t | ⟪sPt p.1 p.2 t, Nrm P s (nb p).1⟫_ℝ = 0}
  have hZ : Dense Zᶜ := ((zeros_finite h1).union (zeros_finite h2)).countable.dense_compl ℝ
  have h3 : Ioo (-1 : ℝ) 1 ⊆ closure (Ioo (-1) 1 ∩ Zᶜ) := hZ.open_subset_closure_inter isOpen_Ioo
  have h4 : t ∈ closure (Ioo (-1 : ℝ) 1 ∩ Zᶜ) := by
    have := closure_minimal h3 isClosed_closure
    rw [closure_Ioo (by norm_num)] at this
    exact this ht
  have h5 : par p.1 p.2 t ∈ closure (⋃ b, Ts P s p b) := by
    refine closure_mono ?_ (image_closure_subset_closure_image (continuous_par p.1 p.2) ⟨t, h4, rfl⟩)
    rintro _ ⟨τ, ⟨hτ, hz⟩, rfl⟩
    simp only [Z, mem_compl_iff, mem_union, mem_setOf_eq, not_or] at hz
    obtain ⟨b₁, hb₁⟩ := sN_exists hz.1
    obtain ⟨b₂, hb₂⟩ := sN_exists hz.2
    refine mem_iUnion.mpr ⟨(b₁, b₂), mem_Ts.mpr ⟨abs_lt.mp (par_abs _ _ ⟨hτ.1.le, hτ.2.le⟩), ?_, ?_, ?_⟩⟩
    · rw [← sPt_eq_arc]; exact sPt_open _ _ hτ
    · rw [← sPt_eq_arc]; exact hb₁
    · rw [← sPt_eq_arc]; exact hb₂
  rw [closure_iUnion_of_finite] at h5
  exact mem_iUnion.mp h5

end Paper3.SqrtLimit.U.Skel
