import SqrtLimit.B.Structure
import SqrtLimit.B.Rect

/-!
# Node B, step 3: compactness

Functions `A k` on the unit square with approximately `|A k| = 1` and increments approximately on the rays of
linear maps converge, along a subsequence, in `L¹` to a function with two values separated by a line.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

/-- The square `[δ, 1 - δ]²`. -/
def sq (δ : ℝ) : Set ℂ := rect δ (1 - δ) δ (1 - δ)

/-- The open unit square. -/
def openQ : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1

lemma openQ_ae : openQ =ᵐ[volume] unitQ := by
  rw [unitQ_eq]; exact ae_eq_reProdIm Ioo_ae_eq_Icc Ioo_ae_eq_Icc

lemma isOpen_openQ : IsOpen openQ := isOpen_Ioo.reProdIm isOpen_Ioo

lemma openQ_subset : openQ ⊆ unitQ := fun _ hz => ⟨hz.1.1.le, hz.1.2.le, hz.2.1.le, hz.2.2.le⟩

lemma isCompact_unitQ : IsCompact unitQ := by rw [unitQ_eq]; exact isCompact_rect _ _ _ _

lemma eventually_sq {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {z : ℂ} (hz : z ∈ openQ) :
    ∀ᶠ k in atTop, z ∈ sq (δ k) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hm : 0 < min (min z.re (1 - z.re)) (min z.im (1 - z.im)) :=
    lt_min (lt_min h1 (by linarith)) (lt_min h3 (by linarith))
  filter_upwards [hδ.eventually_lt_const hm] with k hk
  simp only [lt_min_iff] at hk
  rw [sq, mem_rect]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hk.1.1, hk.1.2, hk.2.1, hk.2.2]

/-- The approximate ray condition passes to the limit. -/
lemma onRay_lim {l : Filter ℕ} [l.NeBot] {p q a b : ℕ → ℂ} {δ : ℕ → ℝ} {p₀ q₀ a₀ b₀ h : ℂ}
    (hp : Tendsto p l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hδ : Tendsto δ l (𝓝 0))
    (H : ∀ᶠ k in l, ∃ t : ℝ, 0 ≤ t ∧ ‖b k - a k - t * lin (p k) (q k) h‖ ≤ δ k) :
    OnRay (lin p₀ q₀ h) (b₀ - a₀) := by
  have hL : Tendsto (fun k => lin (p k) (q k) h) l (𝓝 (lin p₀ q₀ h)) := by
    unfold lin
    exact (hp.const_mul _).add (hq.const_mul _)
  have hw := hb.sub ha
  have h1 : Tendsto (fun k => (‖lin (p k) (q k) h‖ : ℂ) * (b k - a k) - (‖b k - a k‖ : ℂ) * lin (p k) (q k) h) l
      (𝓝 ((‖lin p₀ q₀ h‖ : ℂ) * (b₀ - a₀) - (‖b₀ - a₀‖ : ℂ) * lin p₀ q₀ h)) :=
    (((Complex.continuous_ofReal.tendsto _).comp hL.norm).mul hw).sub
      (((Complex.continuous_ofReal.tendsto _).comp hw.norm).mul hL)
  have h2 : Tendsto (fun k => 2 * ‖lin (p k) (q k) h‖ * δ k) l (𝓝 0) := by
    simpa using (hL.norm.const_mul 2).mul hδ
  have h3 := squeeze_zero_norm' (f := fun k => (‖lin (p k) (q k) h‖ : ℂ) * (b k - a k) - (‖b k - a k‖ : ℂ) * lin (p k) (q k) h)
    (a := fun k => 2 * ‖lin (p k) (q k) h‖ * δ k) ?_ h2
  · exact sub_eq_zero.1 (tendsto_nhds_unique h1 h3)
  filter_upwards [H] with k ⟨t, ht, hk⟩
  set w := b k - a k
  set L := lin (p k) (q k) h
  have e : (‖L‖ : ℂ) * w - (‖w‖ : ℂ) * L = (‖L‖ : ℂ) * (w - t * L) + ((t * ‖L‖ - ‖w‖ : ℝ) : ℂ) * L := by
    push_cast; ring
  have e2 : |t * ‖L‖ - ‖w‖| ≤ δ k := by
    have h5 : ‖(t : ℂ) * L‖ = t * ‖L‖ := by
      rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg ht]
    rw [← h5]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hk)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_nonneg (norm_nonneg L)]
  nlinarith [norm_nonneg L, mul_le_mul_of_nonneg_left hk (norm_nonneg L), mul_le_mul_of_nonneg_right e2 (norm_nonneg L)]

lemma measurable_bicrystal (ν : ℂ) (s : ℝ) (w₁ w₂ : ℂ) : Measurable (bicrystal ν s w₁ w₂) := by
  unfold bicrystal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma norm_bicrystal {ν : ℂ} {s : ℝ} {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) (z : ℂ) :
    ‖bicrystal ν s w₁ w₂ z‖ = 1 := by
  unfold bicrystal; split_ifs <;> assumption

/-- Lines are null sets. -/
lemma line_null {ν : ℂ} (hν : ‖ν‖ = 1) (s : ℝ) : ∀ᵐ z : ℂ, (z * conj ν).re ≠ s := by
  let ℓ : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z => (z * conj ν).re
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun t x => by simp; ring }
  have hν2 : ν * conj ν = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]; simp
  have h1 : ℓ ν = 1 := by change (ν * conj ν).re = 1; rw [hν2]; simp
  have hS := Measure.addHaar_affineSubspace volume (AffineSubspace.mk' ((s : ℂ) * ν) (LinearMap.ker ℓ)) (by
    intro h
    have : ((s : ℂ) * ν + ν) ∈ AffineSubspace.mk' ((s : ℂ) * ν) (LinearMap.ker ℓ) := by rw [h]; trivial
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker, h1] at this
    exact one_ne_zero this)
  refine measure_mono_null (fun z hz => ?_) hS
  have hz : (z * conj ν).re = s := by simpa using hz
  change z ∈ AffineSubspace.mk' _ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
  change ((z - s * ν) * conj ν).re = 0
  rw [sub_mul, mul_assoc, hν2, Complex.sub_re, hz]; simp

/-- `L¹` convergence gives a subsequence that converges almost everywhere. -/
lemma exists_ae_subseq {S : Set ℂ} {g : ℕ → ℂ → ℝ} (hg : ∀ k, IntegrableOn (g k) S)
    (h : Tendsto (fun k => ∫ z in S, |g k z|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂volume.restrict S, Tendsto (fun k => g (φ k) z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => eLpNorm (g k - 0) 1 (volume.restrict S)) atTop (𝓝 0) := by
    have : ∀ k, eLpNorm (g k - 0) 1 (volume.restrict S) = ENNReal.ofReal (∫ z in S, |g k z|) := by
      intro k
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hg k)]
      rfl
    simp only [this]
    simpa using ENNReal.tendsto_ofReal h
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => (hg k).aestronglyMeasurable)
    aestronglyMeasurable_const h1).exists_seq_tendsto_ae

theorem compactness {p q : ℕ → ℂ} {δ : ℕ → ℝ} {A : ℕ → ℂ → ℂ} {T : ℝ}
    (hpq : ∀ k, ‖p k‖ ^ 2 + ‖q k‖ ^ 2 = 1) (hδ : Tendsto δ atTop (𝓝 0)) (hA : ∀ k, Measurable (A k))
    (hT : ∀ k z, ‖A k z‖ ≤ T)
    (hc : ∀ k, ∀ x ∈ sq (δ k), ∀ y ∈ sq (δ k), ∃ t : ℝ, 0 ≤ t ∧
      ‖A k y - A k x - t * lin (p k) (q k) (y - x)‖ ≤ δ k)
    (h1 : Tendsto (fun k => ∫ z in unitQ, |‖A k z‖ - 1|) atTop (𝓝 0)) :
    ∃ (ν w₁ w₂ : ℂ) (s : ℝ), ‖ν‖ = 1 ∧ ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => ∫ z in unitQ, ‖A (φ k) z - bicrystal ν s w₁ w₂ z‖) atTop (𝓝 0) := by
  have hfin : volume unitQ ≠ ⊤ := isCompact_unitQ.measure_lt_top.ne
  have hmQ : MeasurableSet unitQ := isCompact_unitQ.isClosed.measurableSet
  haveI : IsFiniteMeasure (volume.restrict unitQ) := ⟨by simpa using hfin.lt_top⟩
  -- first subsequence: `|A k| → 1` almost everywhere
  obtain ⟨φ₁, hφ₁, hae⟩ := exists_ae_subseq (g := fun k z => ‖A k z‖ - 1) (S := unitQ) (fun k => by
    refine Measure.integrableOn_of_bounded (M := T + 1) hfin ((hA k).norm.sub_const 1).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_eq_abs, abs_le]; constructor <;> linarith [norm_nonneg (A k z), hT k z]) h1
  let P : ℂ → Prop := fun z => z ∈ openQ → Tendsto (fun k => ‖A (φ₁ k) z‖) atTop (𝓝 1)
  have hP : ∀ᵐ z : ℂ, P z := by
    filter_upwards [(ae_restrict_iff' hmQ).1 hae] with z hz hzO
    simpa using (hz (openQ_subset hzO)).add_const 1
  -- a countable dense set
  let G : Set ℂ := openQ ∩ {z | P z}
  have hG : openQ ⊆ closure G := (Measure.dense_of_ae hP).open_subset_closure_inter isOpen_openQ
  obtain ⟨D, hDG, hDc, hGD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have hDO : D ⊆ openQ := fun d hd => (hDG hd).1
  have hOD : openQ ⊆ closure D := hG.trans (closure_minimal hGD isClosed_closure)
  have hDne : D.Nonempty := by
    have : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openQ := by constructor <;> simp <;> norm_num
    exact closure_nonempty_iff.1 ⟨_, hOD this⟩
  -- second subsequence: convergence on `D` and of `p`, `q`
  haveI : Countable D := hDc
  let K : Set ((D → ℂ) × ℂ × ℂ) := (Set.pi univ fun _ => closedBall 0 T) ×ˢ closedBall 0 1 ×ˢ closedBall 0 1
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨⟨f', p₀, q₀⟩, -, φ₂, hφ₂, hlim⟩ := hK.tendsto_subseq
    (x := fun k => (fun d : D => A (φ₁ k) d, p (φ₁ k), q (φ₁ k))) (fun k => by
      refine ⟨fun d _ => by simpa using hT _ _, ?_, ?_⟩
      · have := hpq (φ₁ k)
        simp only [mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg (p (φ₁ k)), sq_nonneg ‖q (φ₁ k)‖]
      · have := hpq (φ₁ k)
        simp only [mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg (q (φ₁ k)), sq_nonneg ‖p (φ₁ k)‖])
  set ψ : ℕ → ℕ := φ₁ ∘ φ₂ with hψ
  have hψm : StrictMono ψ := hφ₁.comp hφ₂
  have hA' : Tendsto (fun k => fun d : D => A (ψ k) d) atTop (𝓝 f') := (Prod.tendsto_iff _ _).1 hlim |>.1
  have hpq' := (Prod.tendsto_iff _ _).1 ((Prod.tendsto_iff _ _).1 hlim).2
  have hp' : Tendsto (fun k => p (ψ k)) atTop (𝓝 p₀) := hpq'.1
  have hq' : Tendsto (fun k => q (ψ k)) atTop (𝓝 q₀) := hpq'.2
  classical
  let f : ℂ → ℂ := fun z => if h : z ∈ D then f' ⟨z, h⟩ else 0
  have hf : ∀ d ∈ D, Tendsto (fun k => A (ψ k) d) atTop (𝓝 (f d)) := by
    intro d hd
    simpa [f, hd] using (tendsto_pi_nhds.1 hA') ⟨d, hd⟩
  have hδ' : Tendsto (fun k => δ (ψ k)) atTop (𝓝 0) := hδ.comp hψm.tendsto_atTop
  have hpq0 : p₀ ≠ 0 ∨ q₀ ≠ 0 := by
    have : ‖p₀‖ ^ 2 + ‖q₀‖ ^ 2 = 1 := by
      refine tendsto_nhds_unique ((hp'.norm.pow 2).add (hq'.norm.pow 2)) ?_
      simp only [hpq]; exact tendsto_const_nhds
    by_contra hcon
    push Not at hcon
    simp [hcon.1, hcon.2] at this
  have hsq : ∀ {x y : ℂ}, x ∈ openQ → y ∈ openQ → ∀ᶠ k in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖A (ψ k) y - A (ψ k) x - t * lin (p (ψ k)) (q (ψ k)) (y - x)‖ ≤ δ (ψ k) := by
    intro x y hx hy
    filter_upwards [eventually_sq hδ' hx, eventually_sq hδ' hy] with k h1 h2 using hc _ _ h1 _ h2
  have hone : ∀ x ∈ openQ, P x → Tendsto (fun k => ‖A (ψ k) x‖) atTop (𝓝 1) := fun x hx hPx =>
    (hPx hx).comp hφ₂.tendsto_atTop
  obtain ⟨ν, w₁, w₂, s, hν, hw₁, hw₂, hS⟩ := structure_exact (f := f) isOpen_openQ
    (isCompact_unitQ.isBounded.subset openQ_subset) hDO hOD hDne hpq0
    (fun d hd => tendsto_nhds_unique (hf d hd).norm (hone d (hDO hd) (hDG hd).2))
    (fun x hx y hy => onRay_lim hp' hq' (hf x hx) (hf y hy) hδ' (hsq (hDO hx) (hDO hy)))
  refine ⟨ν, w₁, w₂, s, hν, hw₁, hw₂, ψ, hψm, ?_⟩
  have hpt : ∀ᵐ z ∂volume.restrict unitQ,
      Tendsto (fun k => ‖A (ψ k) z - bicrystal ν s w₁ w₂ z‖) atTop (𝓝 0) := by
    rw [← Measure.restrict_congr_set openQ_ae, ae_restrict_iff' isOpen_openQ.measurableSet]
    filter_upwards [hP, line_null hν s] with x hPx hxs hx
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    refine (isCompact_closedBall (0 : ℂ) T).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k => by simpa using hT _ _) fun v _ hv => ?_
    obtain ⟨U, hU, hUv⟩ := mapClusterPt_iff_ultrafilter.1 hv
    refine hS x hx hxs v (tendsto_nhds_unique hUv.norm ((hone x hx hPx).mono_left hU)) fun d hd => ?_
    exact onRay_lim (hp'.mono_left hU) (hq'.mono_left hU) ((hf d hd).mono_left hU) hUv (hδ'.mono_left hU)
      (hU (hsq (hDO hd) hx))
  have := tendsto_integral_of_dominated_convergence (μ := volume.restrict unitQ)
    (F := fun k z => ‖A (ψ k) z - bicrystal ν s w₁ w₂ z‖) (f := fun _ => 0) (fun _ => T + 1)
    (fun k => ((hA _).sub (measurable_bicrystal ν s w₁ w₂)).norm.aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun z => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hT _ _) (norm_bicrystal hw₁ hw₂ z).le)) hpt
  simpa using this

end Paper3.SqrtLimit.B
