import SqrtLimit.U.Defs
import SqrtLimit.U.FlatHex

/-!
# Node U, (B₀): perfect-lattice blocks

`S` = the closed hexagons of the unit-density lattice `e^{iβ}Λ` with centre in `0 < re < 4`, `1 < im < R − 1`, one
window (`win = 1`), no bad window, the field of the lattice in every hexagon. The excess is `0`, and for large `R`
the tolerance is `≤ h(m) + κ`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Flat

open SphericalLogEnergy SphericalLogEnergy.Triangular
open SphericalLogEnergy.Sector (inradius)
open Paper3.SqrtUpper (eHex hexAt rhoOf triLattice)
open Paper3.SqrtUpper.P1 (latPt rhoOf_eq rhoOf_pos refHex_inter nrm exists_hexAt normSq_latPt)
open Paper3.SqrtUpper.C (inradius_pos spacing_pos)

/-! ### Lines are null -/

theorem line_null {b : ℂ} (hb : b ≠ 0) (c : ℝ) : volume {z : ℂ | (z * b).re = c} = 0 := by
  let s : AffineSubspace ℝ ℂ :=
    { carrier := {z : ℂ | (z * b).re = c}
      smul_vsub_vadd_mem' := by
        intro r p₁ p₂ p₃ h₁ h₂ h₃
        simp only [mem_setOf_eq, vsub_eq_sub, vadd_eq_add, Complex.real_smul] at *
        rw [show ((r : ℂ) * (p₁ - p₂) + p₃) * b = (r : ℂ) * (p₁ * b) - (r : ℂ) * (p₂ * b) + p₃ * b by ring,
          Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h₁, h₂, h₃]
        ring }
  refine Measure.addHaar_affineSubspace volume s fun h => ?_
  have h1 : (((c + 1 : ℝ) : ℂ) / b) ∈ s := by rw [h]; trivial
  have h2 : ((((c + 1 : ℝ) : ℂ) / b) * b).re = c := h1
  rw [div_mul_cancel₀ _ hb, Complex.ofReal_re] at h2
  linarith

/-! ### The lattice -/

theorem rhoOf_one : rhoOf 1 = spacing := by rw [rhoOf_eq zero_le_one, Real.sqrt_one, one_mul]

theorem spacing_lt : 4 / 5 * spacing < 1 := by
  have h : spacing ^ 2 = 2 / √3 := by unfold spacing; rw [sq_sqrt (by positivity)]
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have h1 : 1.7 < √3 := by nlinarith
  have h2 : 2 / √3 < 1.5 := by rw [div_lt_iff₀ h3']; linarith
  by_contra hc
  nlinarith [spacing_pos]

/-- The rotation `e^{iβ}`. -/
def rot (β : ℝ) : ℂ := Complex.exp (β * Complex.I)

theorem norm_rot (β : ℝ) : ‖rot β‖ = 1 := Complex.norm_exp_ofReal_mul_I β

theorem rot_ne (β : ℝ) : rot β ≠ 0 := Complex.exp_ne_zero _

theorem triLattice_iff (p : ℂ) : p ∈ triLattice (rhoOf 1) 0 ↔ ∃ k l : ℤ, p = latPt 1 k l := by
  simp [triLattice, latPt]

/-- The hexagons in `hexLeft`, `hexRight` are the cells `Hx (rot β) (rot β * p)`. -/
theorem mem_cell_iff (β : ℝ) (p z : ℂ) :
    Complex.exp (-(β * Complex.I)) * (z - 0) ∈ hexAt 1 p ↔ z ∈ Hx (rot β) (rot β * p) := by
  have h : (Complex.exp (-(β * Complex.I)) * (z - 0) - p) / ((√1 : ℝ) : ℂ) = (z - rot β * p) / rot β := by
    rw [Real.sqrt_one, Complex.ofReal_one, div_one, sub_zero, sub_div, mul_div_cancel_left₀ _ (rot_ne β),
      Complex.exp_neg, rot, div_eq_inv_mul]
  change _ ∈ referenceHexagon ↔ _ ∈ referenceHexagon
  rw [h]

theorem cell_inter {β : ℝ} {k l k' l' : ℤ} {z : ℂ} (h : z ∈ Hx (rot β) (rot β * latPt 1 k l))
    (h' : z ∈ Hx (rot β) (rot β * latPt 1 k' l')) (hne : rot β * latPt 1 k l ≠ rot β * latPt 1 k' l') :
    ∃ j : Fin 6, ((z - rot β * latPt 1 k l) / rot β * conj (nrm j)).re = spacing / 2 := by
  refine refHex_inter h (k := k' - k) (l := l' - l) ?_ ?_
  · have e : (z - rot β * latPt 1 k l) / rot β - (spacing : ℂ) * (((k' - k : ℤ) : ℂ) + ((l' - l : ℤ) : ℂ) * tau) =
        (z - rot β * latPt 1 k' l') / rot β := by
      rw [sub_div, sub_div, mul_div_cancel_left₀ _ (rot_ne β), mul_div_cancel_left₀ _ (rot_ne β), latPt, latPt,
        rhoOf_one]
      push_cast; ring
    rw [e]; exact h'
  · rintro ⟨h1, h2⟩
    apply hne
    rw [show k' = k by omega, show l' = l by omega]

/-- Cells of different centres overlap in a null set. -/
theorem cell_null {β : ℝ} {k l k' l' : ℤ} (hne : rot β * latPt 1 k l ≠ rot β * latPt 1 k' l') :
    volume (Hx (rot β) (rot β * latPt 1 k l) ∩ Hx (rot β) (rot β * latPt 1 k' l')) = 0 := by
  set q := rot β * latPt 1 k l
  have hsub : Hx (rot β) q ∩ Hx (rot β) (rot β * latPt 1 k' l') ⊆
      ⋃ j : Fin 6, {z : ℂ | (z * (conj (nrm j) / rot β)).re = spacing / 2 + (q * (conj (nrm j) / rot β)).re} := by
    rintro z ⟨h, h'⟩
    obtain ⟨j, hj⟩ := cell_inter h h' hne
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [mem_setOf_eq, ← hj, ← Complex.add_re]
    congr 1; ring
  refine measure_mono_null hsub (measure_iUnion_null fun j => line_null ?_ _)
  refine div_ne_zero ((map_ne_zero _).mpr fun h => ?_) (rot_ne β)
  have := Paper3.SqrtUpper.P1.norm_nrm j
  rw [h, norm_zero] at this; exact zero_ne_one this

/-- Near a centre there is only one cell. -/
theorem cell_near {β : ℝ} {k l k' l' : ℤ} {z : ℂ} (hz : ‖z - rot β * latPt 1 k l‖ < inradius)
    (h' : z ∈ Hx (rot β) (rot β * latPt 1 k' l')) : rot β * latPt 1 k l = rot β * latPt 1 k' l' := by
  by_contra hne
  have h : z ∈ Hx (rot β) (rot β * latPt 1 k l) :=
    Hx_ball (rot_ne β) (by rw [norm_rot, one_mul, mem_ball, dist_eq_norm]; exact hz)
  obtain ⟨j, hj⟩ := cell_inter h h' hne
  have h1 := Complex.re_le_norm ((z - rot β * latPt 1 k l) / rot β * conj (nrm j))
  rw [hj, norm_mul, norm_div, norm_rot, div_one, Complex.norm_conj, Paper3.SqrtUpper.P1.norm_nrm, mul_one] at h1
  unfold inradius at hz
  linarith

/-! ### The centres -/

/-- The set of centres. -/
def ctrSet (β R : ℝ) : Set ℂ :=
  {q | (∃ k l : ℤ, q = rot β * latPt 1 k l) ∧ 0 < q.re ∧ q.re < 4 ∧ 1 < q.im ∧ q.im < R - 1}

theorem finite_ctrSet (β R : ℝ) : (ctrSet β R).Finite := by
  have hρ := rhoOf_pos one_pos
  set B : ℝ := 4 + |R|
  set M : ℤ := ⌈2 * B / rhoOf 1⌉
  refine (((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)).finite_toSet.image
    fun t : ℤ × ℤ => rot β * latPt 1 t.1 t.2).subset ?_
  rintro q ⟨⟨k, l, rfl⟩, h1, h2, h3, h4⟩
  refine ⟨(k, l), ?_, rfl⟩
  set q := rot β * latPt 1 k l with hq
  have hB : 0 ≤ B := by positivity
  have hR := le_abs_self R
  have hn : ‖latPt 1 k l‖ ≤ B := by
    have e : ‖latPt 1 k l‖ = ‖q‖ := by rw [hq, norm_mul, norm_rot, one_mul]
    rw [e]
    refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
    rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [normSq_latPt] at hsq
  have hk : ((k : ℝ) * rhoOf 1) ^ 2 ≤ (2 * B) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (rhoOf 1)) (sq_nonneg ((l : ℝ) + k / 2))]
  have hl : ((l : ℝ) * rhoOf 1) ^ 2 ≤ (2 * B) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (rhoOf 1)) (sq_nonneg ((k : ℝ) + l / 2))]
  have hk' := abs_le_of_sq_le_sq hk (by positivity)
  have hl' := abs_le_of_sq_le_sq hl (by positivity)
  rw [abs_mul, abs_of_pos hρ, ← le_div_iff₀ hρ] at hk' hl'
  have hM := Int.le_ceil (2 * B / rhoOf 1)
  have a1 := abs_le.mp (hk'.trans hM)
  have a2 := abs_le.mp (hl'.trans hM)
  simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast a1.1, by exact_mod_cast a1.2⟩, by exact_mod_cast a2.1, by exact_mod_cast a2.2⟩

/-- The centres. -/
def ctr (β R : ℝ) : Finset ℂ := (finite_ctrSet β R).toFinset

variable {β R : ℝ}

theorem mem_ctr {q : ℂ} : q ∈ ctr β R ↔
    (∃ k l : ℤ, q = rot β * latPt 1 k l) ∧ 0 < q.re ∧ q.re < 4 ∧ 1 < q.im ∧ q.im < R - 1 := by
  rw [ctr, Set.Finite.mem_toFinset]; rfl

theorem ctr_null {q q' : ℂ} (h : q ∈ ctr β R) (h' : q' ∈ ctr β R) (hne : q ≠ q') :
    volume (Hx (rot β) q ∩ Hx (rot β) q') = 0 := by
  obtain ⟨⟨k, l, rfl⟩, -⟩ := mem_ctr.mp h
  obtain ⟨⟨k', l', rfl⟩, -⟩ := mem_ctr.mp h'
  exact cell_null hne

theorem ctr_near {q q' z : ℂ} (h : q ∈ ctr β R) (h' : q' ∈ ctr β R) (hz : ‖z - q‖ < inradius)
    (hz' : z ∈ Hx (rot β) q') : q' = q := by
  obtain ⟨⟨k, l, rfl⟩, -⟩ := mem_ctr.mp h
  obtain ⟨⟨k', l', rfl⟩, -⟩ := mem_ctr.mp h'
  exact (cell_near hz hz').symm

/-! ### The set and the field -/

/-- The set of the block. -/
def flatS (β R : ℝ) : Set ℂ := ⋃ q ∈ ctr β R, Hx (rot β) q

/-- The field of the block. -/
def flatE (β R : ℝ) (z : ℂ) : ℂ := ∑ q ∈ ctr β R, (Hx (rot β) q).indicator (Ef (rot β) q) z

theorem cell_norm {q z : ℂ} (hz : z ∈ Hx (rot β) q) : ‖z - q‖ < 1 := by
  have h := Hx_norm (rot_ne β) hz
  rw [norm_rot, mul_one] at h
  exact h.trans_lt spacing_lt

theorem cell_re_im {q z : ℂ} (hz : z ∈ Hx (rot β) q) : |z.re - q.re| < 1 ∧ |z.im - q.im| < 1 := by
  have h := cell_norm hz
  refine ⟨?_, ?_⟩
  · rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt h
  · rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h

theorem exists_cell (β : ℝ) (z : ℂ) : ∃ k l : ℤ, z ∈ Hx (rot β) (rot β * latPt 1 k l) := by
  obtain ⟨k, l, h⟩ := exists_hexAt one_pos (Complex.exp (-(β * Complex.I)) * (z - 0))
  exact ⟨k, l, (mem_cell_iff β _ z).mp h⟩

theorem mem_flatS {z : ℂ} : z ∈ flatS β R ↔ ∃ q ∈ ctr β R, z ∈ Hx (rot β) q := by simp [flatS]

theorem flatS_meas : MeasurableSet (flatS β R) := Finset.measurableSet_biUnion _ fun q _ => Hx_meas _ q

theorem flatE_ae {q : ℂ} (hq : q ∈ ctr β R) :
    ∀ᵐ z ∂(volume.restrict (Hx (rot β) q)), flatE β R z = Ef (rot β) q z := by
  classical
  have h0 : ∀ᵐ z ∂(volume : Measure ℂ), ∀ q' ∈ (ctr β R).erase q, z ∉ Hx (rot β) q ∩ Hx (rot β) q' := by
    refine (Finset.eventually_all _).mpr fun q' hq' => ?_
    exact measure_eq_zero_iff_ae_notMem.mp
      (ctr_null hq (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq').symm)
  filter_upwards [ae_restrict_mem (Hx_meas (rot β) q), ae_restrict_of_ae h0] with z hz h1
  rw [flatE, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => ?_, indicator_of_mem hz]
  exact indicator_of_notMem (fun h => h1 q' (Finset.mem_erase.mpr ⟨hne, hq'⟩) ⟨hz, h⟩) _

theorem flatE_near {q z : ℂ} (hq : q ∈ ctr β R) (hz : ‖z - q‖ < inradius) : flatE β R z = Ef (rot β) q z := by
  have hzH : z ∈ Hx (rot β) q :=
    Hx_ball (rot_ne β) (by rw [norm_rot, one_mul, mem_ball, dist_eq_norm]; exact hz)
  rw [flatE, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => ?_, indicator_of_mem hzH]
  exact indicator_of_notMem (fun h => hne (ctr_near hq hq' hz h)) _

theorem flatE_measurable : Measurable (flatE β R) := by
  unfold flatE
  refine Finset.measurable_fun_sum (ctr β R) fun q _ => ?_
  exact Measurable.indicator (measurable_Ef (rot β) q) (Hx_meas (rot β) q)

/-- Integrals over the block are sums over its cells. -/
theorem integral_flatS {f : ℂ → ℝ} (hf : ∀ q ∈ ctr β R, IntegrableOn f (Hx (rot β) q)) :
    ∫ z in flatS β R, f z = ∑ q ∈ ctr β R, ∫ z in Hx (rot β) q, f z := by
  have e : flatS β R = ⋃ q : ctr β R, Hx (rot β) q := by
    ext z; simp [flatS]
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun q : ctr β R => Hx (rot β) (q : ℂ)) :=
    fun q q' h => ctr_null q.2 q'.2 fun h' => h (Subtype.ext h')
  have hi : IntegrableOn f (⋃ q : ctr β R, Hx (rot β) (q : ℂ)) :=
    integrableOn_finite_iUnion.mpr fun q => hf q q.2
  rw [e, integral_iUnion_ae (s := fun q : ctr β R => Hx (rot β) (q : ℂ))
    (fun q => (Hx_meas (rot β) (q : ℂ)).nullMeasurableSet) hd hi, tsum_fintype]
  exact Finset.sum_coe_sort (ctr β R) (fun q => ∫ z in Hx (rot β) q, f z)

theorem flat_weak (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫ z in flatS β R, ⟪flatE β R z, gradient φ z⟫_ℝ =
      2 * π * ∑ p ∈ ctr β R, φ p - 2 * π * ∫ z in flatS β R, φ z := by
  have e : ∀ z, ⟪flatE β R z, gradient φ z⟫_ℝ = fderiv ℝ φ z (flatE β R z) := fun z => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp_rw [e]
  have h1 : ∀ q ∈ ctr β R, (fun z => fderiv ℝ φ z (Ef (rot β) q z)) =ᵐ[volume.restrict (Hx (rot β) q)]
      fun z => fderiv ℝ φ z (flatE β R z) := fun q hq => by
    filter_upwards [flatE_ae hq] with z hz
    rw [hz]
  rw [integral_flatS fun q hq => (Ef_weak_integrable (rot_ne β) hφ).congr (h1 q hq),
    integral_flatS fun q _ => hφ.continuous.continuousOn.integrableOn_compact (Hx_compact (rot_ne β)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← integral_congr_ae (h1 q hq), Hx_weak (rot_ne β) hφ, norm_rot]
  simp

theorem flat_split : Split volume (ctr β R) id (flatS β R) (Hx (rot β)) (fun z => ‖flatE β R z‖ ^ 2)
    (fun q z => ‖Ef (rot β) q z‖ ^ 2) (fun _ _ => 0) (fun _ => eHex + log ‖rot β‖) where
  meas q _ := Hx_meas _ q
  sub q hq := fun z hz => mem_flatS.mpr ⟨q, hq, hz⟩
  disj q hq q' hq' h := ctr_null hq hq' h
  nhd := ⟨inradius, inradius_pos, fun q _ => by
    have := Hx_ball (q := q) (rot_ne β); rwa [norm_rot, one_mul] at this⟩
  rest := by rw [flatS, Set.sdiff_self]; exact integrableOn_empty
  eq q hq := by filter_upwards [flatE_ae hq] with z hz; rw [hz, add_zero]
  int_g q _ η hη := Ef_sq_integrable (rot_ne β) hη
  int_h q _ := integrableOn_zero
  null q _ := measure_singleton _
  lim q _ := Hx_energy (rot_ne β)

theorem flat_pole (β R : ℝ) : ∃ r > 0, ∃ M : ℝ, ∀ p ∈ ctr β R, ∀ z ∈ flatS β R, z ≠ p → ‖z - p‖ < r →
    ‖flatE β R z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨r, hr, M, h⟩ := uniform (ctr β R)
    (Q := fun p r M => r ≤ inradius ∧ ∀ z, z ≠ p → ‖z - p‖ < r →
      ‖flatE β R z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M)
    (fun p r r' M M' h h1 h2 => ⟨h1.trans h.1, fun z hz hd => (h.2 z hz (hd.trans_le h1)).trans h2⟩)
    (fun p hp => by
      obtain ⟨M, -, hM⟩ := Ef_pole (rot_ne β) p
      refine ⟨inradius, inradius_pos, M, le_rfl, fun z hz hd => ?_⟩
      rw [flatE_near hp hd]
      refine hM z (Hx_ball (rot_ne β) ?_) hz
      rw [norm_rot, one_mul, mem_ball, dist_eq_norm]; exact hd)
  exact ⟨r, hr, M, fun p hp z _ hz hd => (h p hp).2 z hz hd⟩

/-! ### The block -/

/-- A point in the interior of the frame lies in `S` iff its cell has its centre between the walls. -/
theorem side_iff {z : ℂ} {P : ℂ → Prop} (h1 : 2 ≤ z.im) (h2 : z.im ≤ R - 2)
    (hP : ∀ q, z ∈ Hx (rot β) q → (P q ↔ 0 < q.re ∧ q.re < 4)) :
    z ∈ flatS β R ↔ ∃ p ∈ triLattice (rhoOf 1) 0, P (0 + Complex.exp (β * Complex.I) * p) ∧
      Complex.exp (-(β * Complex.I)) * (z - 0) ∈ hexAt 1 p := by
  rw [mem_flatS]
  constructor
  · rintro ⟨q, hq, hz⟩
    obtain ⟨⟨k, l, rfl⟩, h3, h4, -⟩ := mem_ctr.mp hq
    refine ⟨latPt 1 k l, (triLattice_iff _).mpr ⟨k, l, rfl⟩, ?_, (mem_cell_iff β _ z).mpr hz⟩
    rw [zero_add]; exact (hP _ hz).mpr ⟨h3, h4⟩
  · rintro ⟨p, hp, h3, hz⟩
    obtain ⟨k, l, rfl⟩ := (triLattice_iff _).mp hp
    have hz' := (mem_cell_iff β _ z).mp hz
    rw [zero_add] at h3
    have h4 := (hP _ hz').mp h3
    have h5 := abs_lt.mp (cell_re_im hz').2
    exact ⟨_, mem_ctr.mpr ⟨⟨k, l, rfl⟩, h4.1, h4.2, by linarith [h5.2], by linarith [h5.1]⟩, hz'⟩

/-- The perfect-lattice block. -/
def flatBlock (β : ℝ) {m R : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hR : 16 ≤ R) : Block where
  pts := ctr β R
  S := flatS β R
  E := flatE β R
  W := (ctr β R).card * eHex
  win := 1
  R := R
  m := m
  xl := 0
  xr := 4
  βl := β
  βr := β
  αl _ := β
  αr _ := β
  ol _ := 0
  or _ := 0
  bad := ∅
  win_pos := one_pos
  R_ge := hR
  m_pos := hm
  m_le := hm1
  xl_lt := by norm_num
  measurableSet_S := flatS_meas
  S_subset z hz := by
    obtain ⟨q, hq, hz⟩ := mem_flatS.mp hz
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_ctr.mp hq
    obtain ⟨h5, h6⟩ := cell_re_im hz
    rw [abs_lt] at h5 h6
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  S_core z h1 h2 h3 h4 := by
    push_cast at h4
    obtain ⟨k, l, h⟩ := exists_cell β z
    obtain ⟨h5, h6⟩ := cell_re_im h
    rw [abs_lt] at h5 h6
    exact mem_flatS.mpr ⟨_, mem_ctr.mpr ⟨⟨k, l, rfl⟩, by linarith, by linarith, by linarith, by linarith⟩, h⟩
  pts_interior p hp := ⟨inradius, inradius_pos, fun z hz => mem_flatS.mpr ⟨p, hp,
    Hx_ball (rot_ne β) (by rwa [norm_rot, one_mul])⟩⟩
  aestronglyMeasurable_E := flatE_measurable.aestronglyMeasurable
  sq_integrable η hη := flat_split.integrable hη
  pole_bound := flat_pole β R
  weak_div := flat_weak
  energy := by
    have h := (flat_split (β := β) (R := R)).tendsto
    rw [show flatS β R \ ⋃ q ∈ ctr β R, Hx (rot β) q = ∅ by rw [flatS, Set.sdiff_self]] at h
    simpa [norm_rot] using h
  right i _ := by
    refine ⟨by simpa using hm.le, fun z h1 h2 h3 => ?_⟩
    have hi : ((i : ℕ) : ℝ) = 0 := by simp
    rw [hi] at h2 h3
    exact side_iff (P := fun q => q.re < 4) (by linarith) (by linarith) fun q hz => by
      have h5 := abs_lt.mp (cell_re_im hz).1
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  left i _ := by
    refine ⟨by simpa using hm.le, fun z h1 h2 h3 => ?_⟩
    have hi : ((i : ℕ) : ℝ) = 0 := by simp
    rw [hi] at h2 h3
    exact side_iff (P := fun q => 0 < q.re) (by linarith) (by linarith) fun q hz => by
      have h5 := abs_lt.mp (cell_re_im hz).1
      exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩

end Flat

/-- **(B₀) Perfect-lattice blocks.** -/
theorem flatBlocks : FlatBlocks := by
  intro β m κ hm hm1 hκ
  set c := 2 / (m ^ 4 * κ) with hc
  have hc0 : 0 < c := by positivity
  set R := 16 + c ^ 2 + 8 / (m * κ) with hR
  have hR16 : 16 ≤ R := by
    have : 0 < 8 / (m * κ) := by positivity
    nlinarith [sq_nonneg c]
  have hR0 : 0 < R := by linarith
  refine ⟨Flat.flatBlock β hm hm1 hR16, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Block.eLen, Flat.flatBlock, sub_self, mul_zero, zero_div]; exact hκ.le
  · have e : (Flat.flatBlock β hm hm1 hR16).tol = hRS m + 1 / (m ^ 4 * √R) + 4 / (m * R) := by
      simp [Block.tol, Block.len, Flat.flatBlock]
    rw [e]
    have h1 : 1 / (m ^ 4 * √R) ≤ κ / 2 := by
      have hs : c ≤ √R := Real.le_sqrt_of_sq_le (by
        have : 0 < 8 / (m * κ) := by positivity
        linarith)
      have hs0 : 0 < √R := Real.sqrt_pos.mpr hR0
      rw [div_le_iff₀ (by positivity)]
      have : κ / 2 * (m ^ 4 * c) = 1 := by rw [hc]; field_simp
      calc 1 = κ / 2 * (m ^ 4 * c) := this.symm
        _ ≤ κ / 2 * (m ^ 4 * √R) := by gcongr
    have h2 : 4 / (m * R) ≤ κ / 2 := by
      have hs : 8 / (m * κ) ≤ R := by nlinarith [sq_nonneg c]
      rw [div_le_iff₀ (by positivity)]
      have : κ / 2 * (m * (8 / (m * κ))) = 4 := by field_simp; norm_num
      calc 4 = κ / 2 * (m * (8 / (m * κ))) := this.symm
        _ ≤ κ / 2 * (m * R) := by gcongr
    linarith

end Paper3.SqrtLimit.U
