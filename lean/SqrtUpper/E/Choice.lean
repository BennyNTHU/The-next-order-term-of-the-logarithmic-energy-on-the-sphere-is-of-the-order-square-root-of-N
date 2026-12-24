import SqrtUpper.E.Basic

/-!
# Node E, Steps 1 and 2: charges and the choice of the random points

A *charge* `(P, S)` stands for `δ_P − A⁻¹ σ|_S`. Its potential is `pot A (P, S)` and the
interaction of two charges is `B A c c' = ∫ pot A c d(c')`, written with iterated integrals.

* `B_symm`: `B` is symmetric (Fubini for the kernel `lk`).
* `sum_lk_eq` (Step 1): for charges whose sets fill `S²` (areas `A`, `N A = 4π`),
  `Σ_{a,b} lk(P_a, P_b) = κ N² + Σ_{a,b} B(c_a, c_b)`.
* `choose_points` (Step 2, without product measures): the points of the lumps are chosen one at
  a time, each time a point doing at least as well as the mean.
-/

noncomputable section

open Real MeasureTheory Filter Topology Metric Finset

namespace Paper3.SqrtUpper.E

open SphericalLogEnergy

/-- A charge `δ_P − A⁻¹ σ|_S`. -/
abbrev Charge := Point × Set Point

/-- `sm S w = ∫_{v ∈ S} lk v w dσ(v)`. -/
def sm (S : Set Point) (w : Point) : ℝ := ∫ v in S, lk v w ∂σ

theorem measurable_sm (S : Set Point) : Measurable (sm S) := by
  have h := (measurable_lk.stronglyMeasurable).integral_prod_left' (μ := σ.restrict S)
  exact h.measurable

theorem abs_sm_le (S : Set Point) (w : Point) : |sm S w| ≤ C0 := by
  unfold sm
  calc |∫ v in S, lk v w ∂σ| ≤ ∫ v in S, |lk v w| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ v, |lk v w| ∂σ :=
        setIntegral_le_integral (integrable_lk_right w).abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ C0 := integral_abs_lk_le_right w

theorem integrable_sm (S : Set Point) {μ : Measure Point} [IsFiniteMeasure μ] :
    Integrable (sm S) μ :=
  Integrable.of_bound (measurable_sm S).aestronglyMeasurable C0
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_sm_le S w)

theorem sm_comm_integral (S T : Set Point) :
    ∫ w in T, sm S w ∂σ = ∫ v in S, sm T v ∂σ := by
  unfold sm
  have hi : Integrable (Function.uncurry fun (w v : Point) => lk v w)
      ((σ.restrict T).prod (σ.restrict S)) := by
    have : (Function.uncurry fun (w v : Point) => lk v w) = Function.uncurry lk := by
      funext p; simp [Function.uncurry, lk_comm]
    rw [this, Measure.prod_restrict]
    exact integrable_lk_prod.restrict
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun v =>
    integral_congr_ae (ae_of_all _ fun w => lk_comm v w))

/-! ## Potentials and interactions -/

/-- The potential of the charge `c = (P, S)`. -/
def pot (A : ℝ) (c : Charge) (w : Point) : ℝ := lk c.1 w - sm c.2 w / A

/-- The interaction `∬ lk dc dc'` of two charges. -/
def B (A : ℝ) (c c' : Charge) : ℝ := pot A c c'.1 - (∫ w in c'.2, pot A c w ∂σ) / A

theorem integrableOn_pot (A : ℝ) (c : Charge) (T : Set Point) :
    IntegrableOn (pot A c) T σ :=
  ((integrable_lk c.1).sub ((integrable_sm c.2).div_const A)).integrableOn

theorem setIntegral_lk_left (P : Point) (T : Set Point) :
    ∫ w in T, lk P w ∂σ = sm T P := by
  unfold sm; exact integral_congr_ae (ae_of_all _ fun w => lk_comm P w)

theorem B_expand (A : ℝ) (c c' : Charge) :
    B A c c' = lk c.1 c'.1 - sm c.2 c'.1 / A - sm c'.2 c.1 / A +
      (∫ w in c'.2, sm c.2 w ∂σ) / A ^ 2 := by
  unfold B pot
  rw [integral_sub (integrable_lk c.1).integrableOn ((integrable_sm c.2).div_const A).integrableOn,
    integral_div, setIntegral_lk_left]
  ring

theorem B_symm (A : ℝ) (c c' : Charge) : B A c c' = B A c' c := by
  rw [B_expand, B_expand, sm_comm_integral c.2 c'.2, lk_comm]; ring

theorem B_self (A : ℝ) (w : Point) (E : Set Point) :
    B A (w, E) (w, E) = -2 * sm E w / A + (∫ v in E, sm E v ∂σ) / A ^ 2 := by
  rw [B_expand]; simp; ring

/-- Averaging the point of a lump charge against a fixed charge gives `0`. -/
theorem integral_B_lump (A : ℝ) (hA : A ≠ 0) (c : Charge) (E : Set Point)
    (hE : σ.real E = A) :
    ∫ w in E, B A c (w, E) ∂σ = 0 := by
  unfold B
  simp only
  rw [integral_sub (integrableOn_pot A c E) (integrable_const _), integral_const]
  simp [Measure.real] at *
  rw [hE]
  field_simp; ring

theorem integral_B_self (A : ℝ) (hA : A ≠ 0) (E : Set Point) (hE : σ.real E = A) :
    ∫ w in E, B A (w, E) (w, E) ∂σ = -(∫ v in E, sm E v ∂σ) / A := by
  simp_rw [B_self]
  rw [integral_add ((integrable_sm E).const_mul (-2) |>.div_const A).integrableOn
    (integrable_const _), integral_const]
  simp only [mul_div_assoc]
  rw [integral_const_mul, integral_div]
  simp [Measure.real, Measure.restrict_apply MeasurableSet.univ] at hE ⊢
  rw [hE]; field_simp; ring

/-- The self-interaction of a lump is controlled by its diameter. -/
theorem self_le_log_diam (A : ℝ) (hA : 0 < A) (E : Set Point) (hEm : MeasurableSet E)
    (hE : σ.real E = A) :
    -(∫ v in E, sm E v ∂σ) / A ^ 2 ≤ log (diam E) := by
  have hb : Bornology.IsBounded E := Metric.isBounded_iff.2 ⟨2, fun x _ y _ => dist_le_two x y⟩
  have hv : ∀ v ∈ E, -(A * log (diam E)) ≤ sm E v := by
    intro v hvE
    unfold sm
    have h1 : ∀ᵐ w ∂σ.restrict E, -log (diam E) ≤ lk w v := by
      filter_upwards [ae_restrict_mem hEm, (ae_restrict_of_ae (ae_ne v))] with w hw hwv
      have hpos : 0 < dist w v := dist_pos.mpr hwv
      exact neg_le_neg (log_le_log hpos (dist_le_diam_of_mem hb hw hvE))
    have h2 := integral_mono_ae (integrable_const _) (integrable_lk_right v).integrableOn h1
    simp [Measure.real, Measure.restrict_apply MeasurableSet.univ] at hE h2 ⊢
    rw [hE] at h2; linarith
  have h3 : ∫ v in E, -(A * log (diam E)) ∂σ ≤ ∫ v in E, sm E v ∂σ :=
    setIntegral_mono_on (integrable_const _).integrableOn (integrable_sm E).integrableOn hEm hv
  rw [setIntegral_const, hE, smul_eq_mul] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h3]

theorem integrableOn_B_right (A : ℝ) (c : Charge) (E T : Set Point) :
    IntegrableOn (fun w => B A c (w, E)) T σ := by
  show IntegrableOn (fun w => pot A c w - (∫ w' in E, pot A c w' ∂σ) / A) T σ
  exact (integrableOn_pot A c T).sub (integrable_const _).integrableOn

theorem integrableOn_B_self (A : ℝ) (E T : Set Point) :
    IntegrableOn (fun w => B A (w, E) (w, E)) T σ := by
  simp_rw [B_self]
  exact (((integrable_sm E).const_mul (-2)).div_const A |>.add (integrable_const _)).integrableOn

/-! ## Step 1 -/

/-- **Step 1.** For charges whose sets fill `S²` (areas `A`, `N A = 4π`),
`Σ_{a,b} lk(P_a, P_b) = κ N² + Σ_{a,b} B(c_a, c_b)`. -/
theorem sum_lk_eq {ι : Type*} [Fintype ι] (A : ℝ) (hA : A ≠ 0) (P : ι → Point)
    (S : ι → Set Point) (hS : ∀ a, MeasurableSet (S a)) (hd : ∀ a b, a ≠ b → σ (S a ∩ S b) = 0)
    (harea : ∀ a, σ.real (S a) = A) (hN : (Fintype.card ι : ℝ) * A = 4 * π) :
    ∑ a, ∑ b, lk (P a) (P b) =
      background * (Fintype.card ι : ℝ) ^ 2 + ∑ a, ∑ b, B A (P a, S a) (P b, S b) := by
  have hfull : ∑ a, σ.real (S a) = 4 * π := by
    simp only [harea, sum_const, card_univ, nsmul_eq_mul]; exact hN
  have h1 : ∀ w, ∑ a, sm (S a) w = 4 * π * background := by
    intro w; unfold sm
    rw [sum_setIntegral_eq_integral S hS hd hfull (integrable_lk_right w), integral_lk_right]
  have h2 : ∀ b, ∑ a, ∫ w in S b, sm (S a) w ∂σ = A * (4 * π * background) := by
    intro b
    rw [← integral_finsetSum _ (fun a _ => (integrable_sm (S a)).integrableOn)]
    simp_rw [h1]
    rw [setIntegral_const, harea, smul_eq_mul]
  simp_rw [B_expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun a b => sm (S a) (P b))]
  rw [Finset.sum_comm (f := fun a b => ∫ w in S b, sm (S a) w ∂σ)]
  simp only [h1, h2, sum_const, card_univ, nsmul_eq_mul]
  rw [← hN]
  field_simp
  ring

/-! ## Step 2: the choice of the points, one at a time -/

/-- **Step 2.** The points `y_k ∈ E_k` (`k < K`) can be chosen one after another, outside a
given finite set and pairwise distinct, so that the interaction terms that contain them are at
most the sum of the mean self-interactions. -/
theorem choose_points (A : ℝ) (hA : 0 < A) {m : ℕ} (c : Fin m → Charge) (E : ℕ → Set Point)
    (F : Set Point) (hF : F.Finite) :
    ∀ K : ℕ, (∀ k < K, MeasurableSet (E k) ∧ σ.real (E k) = A) →
    ∃ y : ℕ → Point, (∀ k < K, y k ∈ E k ∧ y k ∉ F ∧ ∀ l < k, y l ≠ y k) ∧
      ∑ k ∈ range K, (2 * ∑ i, B A (c i) (y k, E k) +
          2 * ∑ l ∈ range k, B A (y l, E l) (y k, E k) + B A (y k, E k) (y k, E k)) ≤
        ∑ k ∈ range K, (-(∫ v in E k, sm (E k) v ∂σ) / A ^ 2) := by
  intro K
  induction K with
  | zero => intro _; exact ⟨fun _ => pole, by simp, by simp⟩
  | succ K ih =>
    intro hE
    obtain ⟨y, hy, hsum⟩ := ih (fun k hk => hE k (by omega))
    obtain ⟨hEm, hEa⟩ := hE K (by omega)
    set EK := E K with hEK
    let f : Point → ℝ := fun w => 2 * ∑ i, B A (c i) (w, EK) +
      2 * ∑ l ∈ range K, B A (y l, E l) (w, EK) + B A (w, EK) (w, EK)
    have i1 : IntegrableOn (fun w => 2 * ∑ i, B A (c i) (w, EK)) EK σ :=
      (integrable_finsetSum _ fun i _ => integrableOn_B_right A (c i) EK EK).const_mul 2
    have i2 : IntegrableOn (fun w => 2 * ∑ l ∈ range K, B A (y l, E l) (w, EK)) EK σ :=
      (integrable_finsetSum _ fun l _ => integrableOn_B_right A (y l, E l) EK EK).const_mul 2
    have i12 : IntegrableOn (fun w => 2 * ∑ i, B A (c i) (w, EK) +
        2 * ∑ l ∈ range K, B A (y l, E l) (w, EK)) EK σ := i1.add i2
    have i3 := integrableOn_B_self A EK EK
    have hfint : IntegrableOn f EK σ := i12.add i3
    have hint : ∫ w in EK, f w ∂σ = -(∫ v in EK, sm EK v ∂σ) / A := by
      simp only [f]
      rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => integrableOn_B_right A (c i) EK EK,
        integral_finsetSum _ fun l _ => integrableOn_B_right A (y l, E l) EK EK,
        integral_B_self A hA.ne' EK hEa]
      simp [integral_B_lump A hA.ne' _ EK hEa]
    have hσE : σ EK ≠ 0 := by
      intro h; simp [Measure.real, h] at hEa; linarith
    let μ : Measure Point := (σ EK)⁻¹ • σ.restrict EK
    haveI : IsProbabilityMeasure μ := ⟨by
      simp [μ, Measure.smul_apply, ENNReal.inv_mul_cancel hσE (measure_ne_top σ EK)]⟩
    let Nset : Set Point := F ∪ y '' Set.Iio K ∪ EKᶜ
    have hN : μ Nset = 0 := by
      have h0 : σ.restrict EK Nset = 0 := by
        rw [Measure.restrict_apply' hEm]
        apply measure_mono_null (t := F ∪ y '' Set.Iio K)
        · intro z ⟨hz, hzE⟩
          rcases hz with hz | hz
          · exact hz
          · exact absurd hzE hz
        · exact σ_finite_null _ (hF.union ((Set.finite_Iio K).image y))
      simp [μ, Measure.smul_apply, h0]
    have hfμ : Integrable f μ := hfint.smul_measure (ENNReal.inv_ne_top.mpr hσE)
    obtain ⟨w, hwN, hw⟩ := exists_notMem_null_le_integral hfμ hN
    have hμint : ∫ z, f z ∂μ = A⁻¹ * ∫ z in EK, f z ∂σ := by
      simp only [μ]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      congr 2
    rw [hμint, hint] at hw
    have hwE : w ∈ EK := by
      by_contra h; exact hwN (Or.inr h)
    have hwF : w ∉ F := fun h => hwN (Or.inl (Or.inl h))
    have hwy : ∀ l < K, y l ≠ w := fun l hl h => hwN (Or.inl (Or.inr ⟨l, hl, h⟩))
    refine ⟨Function.update y K w, ?_, ?_⟩
    · intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk | rfl
      · obtain ⟨h1, h2, h3⟩ := hy k hk
        rw [Function.update_of_ne (by omega)]
        refine ⟨h1, h2, fun l hl => ?_⟩
        rw [Function.update_of_ne (by omega)]; exact h3 l hl
      · rw [Function.update_self]
        refine ⟨hwE, hwF, fun l hl => ?_⟩
        rw [Function.update_of_ne (by omega)]; exact hwy l hl
    · rw [sum_range_succ, sum_range_succ]
      have e : ∀ l, l < K → Function.update y K w l = y l :=
        fun l hl => Function.update_of_ne (by omega) _ _
      have hold : ∑ k ∈ range K, (2 * ∑ i, B A (c i) (Function.update y K w k, E k) +
          2 * ∑ l ∈ range k, B A (Function.update y K w l, E l) (Function.update y K w k, E k) +
          B A (Function.update y K w k, E k) (Function.update y K w k, E k)) =
          ∑ k ∈ range K, (2 * ∑ i, B A (c i) (y k, E k) +
          2 * ∑ l ∈ range k, B A (y l, E l) (y k, E k) + B A (y k, E k) (y k, E k)) := by
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        have hl : ∑ l ∈ range k, B A (Function.update y K w l, E l) (Function.update y K w k, E k) =
            ∑ l ∈ range k, B A (y l, E l) (y k, E k) :=
          sum_congr rfl (fun l hl => by rw [mem_range] at hl; rw [e l (by omega), e k hk])
        rw [hl, e k hk]
      have hnew : (2 * ∑ i, B A (c i) (Function.update y K w K, E K) +
          2 * ∑ l ∈ range K, B A (Function.update y K w l, E l) (Function.update y K w K, E K) +
          B A (Function.update y K w K, E K) (Function.update y K w K, E K)) = f w := by
        have hl : ∑ l ∈ range K, B A (Function.update y K w l, E l) (Function.update y K w K, E K) =
            ∑ l ∈ range K, B A (y l, E l) (w, E K) :=
          sum_congr rfl (fun l hl => by rw [mem_range] at hl; rw [e l hl, Function.update_self])
        rw [hl, Function.update_self]
      rw [hold, hnew]
      have : A⁻¹ * (-(∫ v in EK, sm EK v ∂σ) / A) = -(∫ v in E K, sm (E K) v ∂σ) / A ^ 2 := by
        rw [hEK]; field_simp
      linarith

end Paper3.SqrtUpper.E
