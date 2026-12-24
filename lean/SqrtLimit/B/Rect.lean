import SqrtLimit.StatementsPlane

/-!
# Node B, step 2: rectangles in the plane

Measure of rectangles, the fundamental theorem of calculus on a rectangle, and the cells of the unit square.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

/-- The closed rectangle `[a, a'] × [b, b']`. -/
def rect (a a' b b' : ℝ) : Set ℂ := Icc a a' ×ℂ Icc b b'

lemma reProdIm_eq (s t : Set ℝ) : s ×ℂ t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
  ext z; simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd_apply]

lemma volume_reProdIm (s t : Set ℝ) : volume (s ×ℂ t) = volume s * volume t := by
  rw [reProdIm_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

lemma ae_eq_reProdIm {s s' t t' : Set ℝ} (h : s =ᵐ[volume] s') (h' : t =ᵐ[volume] t') :
    (s ×ℂ t : Set ℂ) =ᵐ[volume] (s' ×ℂ t' : Set ℂ) := by
  rw [reProdIm_eq, reProdIm_eq]
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
    (Measure.set_prod_ae_eq h h')

lemma measurable_reProdIm {s t : Set ℝ} (h : MeasurableSet s) (h' : MeasurableSet t) :
    MeasurableSet (s ×ℂ t : Set ℂ) := by
  rw [reProdIm_eq]; exact Complex.measurableEquivRealProd.measurable (h.prod h')

lemma mem_rect {a a' b b' : ℝ} {z : ℂ} :
    z ∈ rect a a' b b' ↔ a ≤ z.re ∧ z.re ≤ a' ∧ b ≤ z.im ∧ z.im ≤ b' := by
  simp [rect, Complex.mem_reProdIm, and_assoc]

lemma isCompact_rect (a a' b b' : ℝ) : IsCompact (rect a a' b b') :=
  isCompact_Icc.reProdIm isCompact_Icc

lemma measurable_rect (a a' b b' : ℝ) : MeasurableSet (rect a a' b b') :=
  (isCompact_rect a a' b b').isClosed.measurableSet

lemma unitQ_eq : unitQ = rect 0 1 0 1 := by
  ext z; rw [mem_rect]; rfl

lemma cellQ_eq (n : ℕ) (a b : Fin n) :
    cellQ n a b = rect ((a : ℝ) / n) (((a : ℝ) + 1) / n) ((b : ℝ) / n) (((b : ℝ) + 1) / n) := by
  ext z; rw [mem_rect]; rfl

lemma volume_rect {a a' b b' : ℝ} (h : a ≤ a') (h' : b ≤ b') :
    volume.real (rect a a' b b') = (a' - a) * (b' - b) := by
  rw [Measure.real, rect, volume_reProdIm, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

lemma setIntegral_rect (f : ℂ → ℂ) (a a' b b' : ℝ) :
    ∫ z in rect a a' b b', f z = ∫ x in Icc (a, b) (a', b'), f ⟨x.1, x.2⟩ := by
  rw [← Icc_prod_Icc, rect, reProdIm_eq]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun x : ℝ × ℝ => f ⟨x.1, x.2⟩) _

section FTC
variable {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) {a a' b b' : ℝ} (h : a ≤ a') (h' : b ≤ b')
include hG h h'

lemma integral_div (c d : ℂ) :
    ∫ z in rect a a' b b', (c * pd 0 G z + d * pd 1 G z) =
      (((∫ t in a..a', d * G ⟨t, b'⟩) - ∫ t in a..a', d * G ⟨t, b⟩) + ∫ t in b..b', c * G ⟨a', t⟩) -
        ∫ t in b..b', c * G ⟨a, t⟩ := by
  let e := Complex.equivRealProdCLM.symm
  have he : ∀ x : ℝ × ℝ, e x = ⟨x.1, x.2⟩ := fun x => rfl
  have hd : ∀ (c : ℂ) (x : ℝ × ℝ), HasFDerivAt (fun x : ℝ × ℝ => c * G (e x))
      (c • (fderiv ℝ G (e x)).comp (e : ℝ × ℝ →L[ℝ] ℂ)) x := fun c x =>
    (((hG.differentiable one_ne_zero) _).hasFDerivAt.comp x e.hasFDerivAt).const_mul c
  have hc : ∀ v, Continuous fun x : ℝ × ℝ => (fderiv ℝ G (e x)) (e v) := fun v =>
    ((hG.continuous_fderiv one_ne_zero).comp e.continuous).clm_apply continuous_const
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun x : ℝ × ℝ => c * G (e x))
    (fun x : ℝ × ℝ => d * G (e x))
    (fun x => c • (fderiv ℝ G (e x)).comp (e : ℝ × ℝ →L[ℝ] ℂ))
    (fun x => d • (fderiv ℝ G (e x)).comp (e : ℝ × ℝ →L[ℝ] ℂ)) (a, b) (a', b') ⟨h, h'⟩
    ((continuous_const.mul (hG.continuous.comp e.continuous)).continuousOn)
    ((continuous_const.mul (hG.continuous.comp e.continuous)).continuousOn) (fun x _ => hd c x)
    (fun x _ => hd d x) (by
      have h1 := hc (1, 0)
      have h2 := hc (0, 1)
      exact ((continuous_const.mul h1).add (continuous_const.mul h2)).continuousOn.integrableOn_compact
        isCompact_Icc)
  rw [setIntegral_rect]
  have e0 : e (1, 0) = dirV 0 := by simp [he, dirV]; rfl
  have e1 : e (0, 1) = dirV 1 := by simp [he, dirV]; rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e0, e1,
    smul_eq_mul] at key
  exact key

/-- **FTC on a rectangle**, horizontal direction. -/
lemma integral_pd0 : ∫ z in rect a a' b b', pd 0 G z = (∫ t in b..b', G ⟨a', t⟩) - ∫ t in b..b', G ⟨a, t⟩ := by
  simpa using integral_div hG h h' 1 0

/-- **FTC on a rectangle**, vertical direction. -/
lemma integral_pd1 : ∫ z in rect a a' b b', pd 1 G z = (∫ t in a..a', G ⟨t, b'⟩) - ∫ t in a..a', G ⟨t, b⟩ := by
  simpa using integral_div hG h h' 0 1

end FTC

/-- The half-open cell. -/
def cellO (n : ℕ) (a b : Fin n) : Set ℂ :=
  Ico ((a : ℝ) / n) (((a : ℝ) + 1) / n) ×ℂ Ico ((b : ℝ) / n) (((b : ℝ) + 1) / n)

lemma cellO_ae (n : ℕ) (a b : Fin n) : cellO n a b =ᵐ[volume] cellQ n a b := by
  rw [cellQ_eq]; exact ae_eq_reProdIm Ico_ae_eq_Icc Ico_ae_eq_Icc

lemma measurable_cellO (n : ℕ) (a b : Fin n) : MeasurableSet (cellO n a b) :=
  measurable_reProdIm measurableSet_Ico measurableSet_Ico

lemma mem_Ico_iff {n : ℕ} (hn : 1 ≤ n) (a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Ico ((a : ℝ) / n) (((a : ℝ) + 1) / n) ↔ ⌊n * x⌋₊ = a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (by positivity), mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn', mul_comm x]

lemma floor_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ⌊n * x⌋₊ < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_lt (by have := hx.1; positivity)]
  nlinarith [hx.2]

/-- The half-open unit square. -/
def unitO : Set ℂ := Ico (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1

lemma unitO_ae : unitO =ᵐ[volume] unitQ := by
  rw [unitQ_eq]; exact ae_eq_reProdIm Ico_ae_eq_Icc Ico_ae_eq_Icc

lemma mem_cellO {n : ℕ} (hn : 1 ≤ n) (a b : Fin n) {z : ℂ} (hz : z ∈ unitO) :
    z ∈ cellO n a b ↔ ⌊n * z.re⌋₊ = a ∧ ⌊n * z.im⌋₊ = b := by
  rw [cellO, Complex.mem_reProdIm, mem_Ico_iff hn _ hz.1.1, mem_Ico_iff hn _ hz.2.1]

lemma cellO_subset {n : ℕ} (a b : Fin n) : cellO n a b ⊆ unitO := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast a.pos
  have key : ∀ c : Fin n, Ico ((c : ℝ) / n) (((c : ℝ) + 1) / n) ⊆ Ico 0 1 := by
    intro c
    refine Ico_subset_Ico (by positivity) ?_
    rw [div_le_one hn']; exact_mod_cast c.2
  exact fun z hz => ⟨key a hz.1, key b hz.2⟩

/-- The unit square is the union of the cells. -/
lemma sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) {f : ℂ → E}
    (hf : IntegrableOn f unitQ) :
    ∫ z in unitQ, f z = ∑ a : Fin n, ∑ b : Fin n, ∫ z in cellQ n a b, f z := by
  have hU : unitO = ⋃ i : Fin n × Fin n, cellO n i.1 i.2 := by
    ext z
    simp only [mem_iUnion]
    refine ⟨fun hz => ⟨(⟨_, floor_lt hn hz.1⟩, ⟨_, floor_lt hn hz.2⟩), (mem_cellO hn _ _ hz).2 ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨i, hi⟩
    exact cellO_subset _ _ hi
  have hf' : IntegrableOn f unitO := hf.congr_set_ae unitO_ae
  rw [← setIntegral_congr_set unitO_ae, hU, integral_iUnion_fintype (fun i => measurable_cellO _ _ _) ?_
    fun i => hf'.mono_set (cellO_subset _ _), Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => setIntegral_congr_set (cellO_ae _ _ _)
  · intro i j hij
    refine Set.disjoint_left.2 fun z hz hz' => hij ?_
    have h1 := (mem_cellO hn _ _ (cellO_subset _ _ hz)).1 hz
    have h2 := (mem_cellO hn _ _ (cellO_subset _ _ hz)).1 hz'
    exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))

end Paper3.SqrtLimit.B
