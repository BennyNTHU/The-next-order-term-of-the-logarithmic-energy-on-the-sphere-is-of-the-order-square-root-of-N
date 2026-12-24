import SqrtLower.AssemblyBasic

/-!
# Paper 3, lower bound: Steps 1–4 of the proof of Theorem L

Each lemma takes the node it uses as a hypothesis.

* `sum_excess` : `Σ_t (Σ_v A_t(v) − π) = 4π` (Node G with `g = 1`).
* `step1` : the left side of the identity of Node D is `≥ ∫Ψ dν − 4π(δ + c_D ρ₀)` when `ϕ_v = Ψ(x_v)` up to `δ`, exactly on
  bad faces (Node G, (G1) of Node K, `badAtDefect_holds`).
* `steps23` : `Σ_t (r_t + r'_t) ≤ 8 o S̃ + 4π o` (Steps 2, 3).
* `step4bad` : edges with a bad face contribute `≤ 240 o S̃` (Step 4(a), (b)).
* `step4good` : edges with two good faces contribute `≤ ρ₀(κ(6S̃ + 4c_K + C₂²c_Kμ²C₃#Y) + 4c_o²c_Kλ²#Y)`
  (Step 4(c): near edges by (G3), far edges by Node R, parts 3–5 of Node X and (G3); all
  products by `2ab ≤ a² + b²` instead of Cauchy–Schwarz).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

theorem norm_point (x : Point) : ‖(x : Space)‖ = 1 := by
  simp

theorem areaS_univ : areaS.real Set.univ = 4 * π := by
  unfold areaS; exact sphereArea_total pole

/-- The regions of the faces have total area `4π`. -/
theorem sum_area (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z) :
    ∑ t ∈ T Z, areaS.real (regionP Z t) = 4 * π := by
  have h := (hG N Z hZ).2 (fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [← h, areaS_univ]

theorem excess_eq (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) : excess Z t = areaS.real (regionP Z t) := ((hG N Z hZ).1 t ht).2.symm

theorem excess_nonneg (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) : 0 ≤ excess Z t := by
  rw [excess_eq hG hZ ht]; exact measureReal_nonneg

theorem sum_excess (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z) :
    ∑ t ∈ T Z, excess Z t = 4 * π := by
  rw [← sum_area hG hZ]
  exact Finset.sum_congr rfl fun t ht => excess_eq hG hZ ht

/-! ## Step 1 -/

theorem continuous_of_angle_lip {Ψ : Space → ℝ}
    (hΨ : ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → |Ψ x - Ψ y| ≤ InnerProductGeometry.angle x y) :
    Continuous fun x : Point => Ψ x := by
  have hL : LipschitzWith (Real.toNNReal (π / 2)) fun x : Point => Ψ x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, dist_eq_norm]
    exact (hΨ x y (norm_point x) (norm_point y)).trans
      (angle_le_chord (norm_point x) (norm_point y))
  exact hL.continuous

/-- **Step 1.** If `ϕ_v = Ψ(x_v)` up to `δ`, exactly at vertices of bad faces, then the left side of
the identity of Node D is at least `∫Ψ dν − 4π(δ + c_D ρ₀)`. -/
theorem step1 (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {cD : ℝ} (hcD : 0 ≤ cD)
    (hG1 : ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ x ∈ region Z t, ∀ v, MemT v t →
      InnerProductGeometry.angle x (Z v) ≤ cD * rho0 N)
    {Ψ : Space → ℝ}
    (hΨ : ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → |Ψ x - Ψ y| ≤ InnerProductGeometry.angle x y)
    (hΨbad : ∀ t ∈ badTris Z, ∀ x ∈ region Z t, Ψ x = Ψ (Z t.1))
    {ϕ : Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hϕΨ : ∀ v, |ϕ v - Ψ (Z v)| ≤ δ)
    (hϕbad : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = Ψ (Z v)) :
    nuInt Z Ψ - 4 * π * (δ + cD * rho0 N) ≤
      π / 3 * ∑ v, ϕ v * charge Z v - ∑ t ∈ T Z, vmean ϕ t * excess Z t := by
  classical
  have hZ1 := hZ.2.1
  have hρ0 : 0 ≤ rho0 N := (rho0_pos (by have := hZ.1; omega)).le
  -- (a) the charges only see vertices of bad faces
  have hq : ∑ v, ϕ v * charge Z v = ∑ v, charge Z v * Ψ (Z v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hd : deg Z v = 6
    · simp [charge, hd]
    · obtain ⟨t, ht, hbad⟩ := badAtDefect_holds Fan.sumSphAngle_holds N Z hZ hρ v hd
      have htT : t ∈ T Z := (Finset.mem_filter.mp ht).1
      have hv : MemT v t := (Finset.mem_filter.mp ht).2
      have htb : t ∈ badTris Z := Finset.mem_filter.mpr ⟨htT, hbad⟩
      rw [hϕbad t htb v hv, mul_comm]
  -- (b) pointwise bound on each region
  set ε := δ + cD * rho0 N with hε
  have hε0 : 0 ≤ ε := by positivity
  have hpt : ∀ t ∈ T Z, ∀ x ∈ regionP Z t, |Ψ (x : Space) - vmean ϕ t| ≤ ε := by
    intro t ht x hx
    have hx' : (x : Space) ∈ region Z t := hx
    by_cases hb : etaS ^ 2 < triSq Z t
    · have htb : t ∈ badTris Z := Finset.mem_filter.mpr ⟨ht, hb⟩
      have hv : ∀ v, MemT v t → ϕ v = Ψ (Z t.1) := fun v hv => by
        rw [hϕbad t htb v hv]
        exact hΨbad t htb _ (vertex_mem_region' hZ1 t hv)
      have hm : vmean ϕ t = Ψ (Z t.1) := by
        unfold vmean vsum
        rw [hv _ (memT_fst t), hv _ (memT_snd t), hv _ (memT_thd t)]; ring
      rw [hm, hΨbad t htb _ hx', sub_self, abs_zero]; exact hε0
    · push Not at hb
      have hv : ∀ v, MemT v t → |Ψ (x : Space) - ϕ v| ≤ ε := by
        intro v hv
        have h1 := hϕΨ v
        have h2 := hΨ (x : Space) (Z v) (norm_point x) (hZ1 v)
        have h3 := hG1 t ht hb (x : Space) hx' v hv
        calc |Ψ (x : Space) - ϕ v| ≤ |Ψ (x : Space) - Ψ (Z v)| + |ϕ v - Ψ (Z v)| := by
              rw [abs_sub_comm (ϕ v)]; exact abs_sub_le _ _ _
          _ ≤ ε := by rw [hε]; linarith
      have e : Ψ (x : Space) - vmean ϕ t =
          ((Ψ (x : Space) - ϕ t.1) + (Ψ (x : Space) - ϕ t.2.1) + (Ψ (x : Space) - ϕ t.2.2)) / 3 := by
        unfold vmean vsum; ring
      rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
      have := abs_add_three (Ψ (x : Space) - ϕ t.1) (Ψ (x : Space) - ϕ t.2.1)
        (Ψ (x : Space) - ϕ t.2.2)
      have := hv _ (memT_fst t)
      have := hv _ (memT_snd t)
      have := hv _ (memT_thd t)
      linarith
  -- (c) integrate over the tiling
  have hc := continuous_of_angle_lip hΨ
  have hint : Integrable (fun x : Point => Ψ x) areaS :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htile := (hG N Z hZ).2 _ hc
  have hreg : ∀ t ∈ T Z, ∫ x in regionP Z t, Ψ (x : Space) ∂areaS - vmean ϕ t * excess Z t =
      ∫ x in regionP Z t, (Ψ (x : Space) - vmean ϕ t) ∂areaS := by
    intro t ht
    rw [integral_sub hint.integrableOn (integrableOn_const (by simp)), setIntegral_const,
      smul_eq_mul, excess_eq hG hZ ht, mul_comm]
  have hbd : ∀ t ∈ T Z, |∫ x in regionP Z t, (Ψ (x : Space) - vmean ϕ t) ∂areaS| ≤
      ε * areaS.real (regionP Z t) := fun t ht =>
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx =>
      (Real.norm_eq_abs _).trans_le (hpt t ht x hx)
  have hsum : |∫ x, Ψ (x : Space) ∂areaS - ∑ t ∈ T Z, vmean ϕ t * excess Z t| ≤ ε * (4 * π) := by
    rw [htile, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hreg, ← sum_area hG hZ,
      Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbd)
  unfold nuInt
  rw [hq]
  have := (abs_le.mp hsum).1
  linarith

/-! ## Steps 2 and 3 -/

/-- **Steps 2 and 3.** If `ϕ` is constant on bad faces and has oscillation `≤ o` on good faces, then
`Σ_t (r_t + r'_t) ≤ 8 o S̃ + 4π o`. -/
theorem steps23 (hG : NodeG) {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {ϕ : Fin N → ℝ} {o : ℝ} (ho : 0 ≤ o)
    (hbad : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = ϕ t.1)
    (hgood : ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ a b, MemT a t → MemT b t → |ϕ a - ϕ b| ≤ o) :
    ∑ t ∈ T Z, (remLin Z ϕ t + remCurv Z ϕ t) ≤ 8 * o * Stilde Z + 4 * π * o := by
  classical
  have hterm : ∀ t ∈ T Z, remLin Z ϕ t + remCurv Z ϕ t ≤
      8 * o * min (triSq Z t) (etaS ^ 2) + o * excess Z t := by
    intro t ht
    have hex := excess_nonneg hG hZ ht
    by_cases hb : etaS ^ 2 < triSq Z t
    · have htb : t ∈ badTris Z := Finset.mem_filter.mpr ⟨ht, hb⟩
      rw [remLin_const hZ ht (hbad t htb), remCurv_const (hbad t htb)]
      have h0 : 0 ≤ min (triSq Z t) (etaS ^ 2) := le_min (triSq_nonneg Z t) (sq_nonneg _)
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ho) h0
      have := mul_nonneg ho hex
      linarith
    · push Not at hb
      have h1 := remLin_good hZ ht hb (hgood t ht hb)
      have h2 := remCurv_good hZ hρ ht hb (hgood t ht hb)
      rw [min_eq_left hb]
      linarith [le_abs_self (remLin Z ϕ t), le_abs_self (remCurv Z ϕ t)]
  calc ∑ t ∈ T Z, (remLin Z ϕ t + remCurv Z ϕ t)
      ≤ ∑ t ∈ T Z, (8 * o * min (triSq Z t) (etaS ^ 2) + o * excess Z t) :=
        Finset.sum_le_sum hterm
    _ = 8 * o * Stilde Z + o * ∑ t ∈ T Z, excess Z t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    _ = 8 * o * Stilde Z + 4 * π * o := by rw [sum_excess hG hZ]; ring

/-! ## Step 4 -/

/-- The crude bound `|(Hϕ)_e| ≤ 4o` (bad faces contribute `0`, good faces `≤ 2o`). -/
theorem rhomb_crude {Z : Fin N → Space} (hZ : HullConfig Z) {ϕ : Fin N → ℝ} {o : ℝ} (ho : 0 ≤ o)
    (hbad : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = ϕ t.1)
    (hgood : ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ a b, MemT a t → MemT b t → |ϕ a - ϕ b| ≤ o)
    {e : Fin N × Fin N} (he : e ∈ edges Z) : |rhomb Z ϕ e| ≤ 4 * o := by
  classical
  have hterm : ∀ t ∈ trisAt Z e, |2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2| ≤ 2 * o := by
    intro t ht
    obtain ⟨htT, h1, h2⟩ := trisAt_sub ht
    have h3 := memT_third e.1 e.2 t
    by_cases hb : etaS ^ 2 < triSq Z t
    · have htb : t ∈ badTris Z := Finset.mem_filter.mpr ⟨htT, hb⟩
      rw [hbad t htb _ h1, hbad t htb _ h2, hbad t htb _ h3]
      have hz : 2 * ϕ t.1 - ϕ t.1 - ϕ t.1 = 0 := by ring
      rw [hz, abs_zero]; linarith
    · push Not at hb
      have a := hgood t htT hb _ _ h3 h1
      have b := hgood t htT hb _ _ h3 h2
      have e' : 2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2 =
          (ϕ (third e.1 e.2 t) - ϕ e.1) + (ϕ (third e.1 e.2 t) - ϕ e.2) := by ring
      rw [e']
      exact (abs_add_le _ _).trans (by linarith)
  have hs : |∑ t ∈ trisAt Z e, (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)| ≤ 2 * (2 * o) := by
    calc _ ≤ ∑ t ∈ trisAt Z e, |2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ trisAt Z e, 2 * o := Finset.sum_le_sum hterm
      _ = 2 * (2 * o) := by rw [Finset.sum_const, card_trisAt hZ he, nsmul_eq_mul]; norm_num
  have h3 : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3' : 0 < √3 := by positivity
  unfold rhomb
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √3)]
  have hinv : 1 / √3 ≤ 1 := by rw [div_le_one h3']; exact h3
  calc 1 / √3 * |∑ t ∈ trisAt Z e, (2 * ϕ (third e.1 e.2 t) - ϕ e.1 - ϕ e.2)|
      ≤ 1 * (2 * (2 * o)) := mul_le_mul hinv hs (abs_nonneg _) zero_le_one
    _ = 4 * o := by ring

/-- At most `3b` edges have a bad face. -/
theorem card_badEdges_le (Z : Fin N → Space) :
    (((edges Z).filter fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2).card : ℝ) ≤
      3 * (badTris Z).card := by
  classical
  set h : Fin N × Fin N × Fin N → ℝ := fun t => if etaS ^ 2 < triSq Z t then 1 else 0 with hh
  have h0 : ∀ t ∈ T Z, 0 ≤ h t := fun t _ => by simp only [hh]; split_ifs <;> norm_num
  have hone : ∀ e ∈ (edges Z).filter (fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2),
      (1 : ℝ) ≤ ∑ t ∈ trisAt Z e, h t := by
    intro e he
    obtain ⟨-, hne⟩ := Finset.mem_filter.mp he
    push Not at hne
    obtain ⟨t, ht, hb⟩ := hne
    have : h t = 1 := by simp only [hh, if_pos hb]
    rw [← this]
    exact Finset.single_le_sum (fun t' ht' => h0 t' (trisAt_sub ht').1) ht
  have hb : ∑ t ∈ T Z, h t = (badTris Z).card := by
    simp only [hh]; rw [Finset.sum_boole]; rfl
  calc (((edges Z).filter fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2).card : ℝ)
      = ∑ _e ∈ (edges Z).filter (fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2), (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ (edges Z).filter (fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2),
          ∑ t ∈ trisAt Z e, h t := Finset.sum_le_sum hone
    _ ≤ 3 * ∑ t ∈ T Z, h t := sum_edges_trisAt_le (Finset.filter_subset _ _) h0
    _ = 3 * (badTris Z).card := by rw [hb]

/-- **Step 4(a), (b).** Edges with a bad face contribute at most `240 o S̃`. -/
theorem step4bad {Z : Fin N → Space} (hZ : HullConfig Z) {ϕ : Fin N → ℝ} {o : ℝ} (ho : 0 ≤ o)
    (hbad : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = ϕ t.1)
    (hgood : ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ a b, MemT a t → MemT b t → |ϕ a - ϕ b| ≤ o) :
    ∑ e ∈ (edges Z).filter (fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2),
        epsC Z e.1 e.2 * rhomb Z ϕ e ≤ 240 * o * Stilde Z := by
  classical
  set E' := (edges Z).filter (fun e => ¬ ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2)
  have hterm : ∀ e ∈ E', epsC Z e.1 e.2 * rhomb Z ϕ e ≤ etaS * (4 * o) := by
    intro e he
    have he' := (Finset.mem_filter.mp he).1
    calc epsC Z e.1 e.2 * rhomb Z ϕ e ≤ |epsC Z e.1 e.2 * rhomb Z ϕ e| := le_abs_self _
      _ = |epsC Z e.1 e.2| * |rhomb Z ϕ e| := abs_mul _ _
      _ ≤ etaS * (4 * o) := mul_le_mul (abs_epsC_le_eta Z _ _)
          (rhomb_crude hZ ho hbad hgood he') (abs_nonneg _) etaS_pos.le
  have hc := card_badEdges_le Z
  have hb := card_bad_le Z
  calc ∑ e ∈ E', epsC Z e.1 e.2 * rhomb Z ϕ e ≤ ∑ _e ∈ E', etaS * (4 * o) := Finset.sum_le_sum hterm
    _ = E'.card * (etaS * (4 * o)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (badTris Z).card) * (etaS * (4 * o)) :=
        mul_le_mul_of_nonneg_right hc (by have := etaS_pos; positivity)
    _ ≤ (3 * (400 * Stilde Z)) * (etaS * (4 * o)) := by
        apply mul_le_mul_of_nonneg_right _ (by have := etaS_pos; positivity); linarith
    _ = 240 * o * Stilde Z := by unfold etaS; ring

/-! ## Step 4(c): edges with two good faces -/

/-- `ε̃_e² ≤ Σ_{t ∋ e} |ε_t|²`. -/
theorem epsC_sq_le {Z : Fin N → Space} (hZ : HullConfig Z) {e : Fin N × Fin N}
    (he : e ∈ edges Z) : epsC Z e.1 e.2 ^ 2 ≤ ∑ t ∈ trisAt Z e, triSq Z t := by
  have hpos : 0 < (trisAt Z e).card := by rw [card_trisAt hZ he]; norm_num
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨-, h1, h2⟩ := trisAt_sub ht
  have h3 : epsC Z e.1 e.2 ^ 2 ≤ eps Z e.1 e.2 ^ 2 := sq_le_sq.mpr (abs_epsC_le Z _ _)
  have h4 := eps_sq_le_triSq Z h1 h2 (edges_lt he).ne
  have h5 := Finset.single_le_sum (f := fun t => triSq Z t) (fun t _ => triSq_nonneg Z t) ht
  linarith

/-- On an edge with two good faces, `Σ_{t ∋ e} |ε_t|²` is the truncated strain of its faces. -/
theorem sum_tri_good {Z : Fin N → Space} {e : Fin N × Fin N} (he : e ∈ goodEdges Z) :
    ∑ t ∈ trisAt Z e, triSq Z t = ∑ t ∈ trisAt Z e, min (triSq Z t) (etaS ^ 2) := by
  classical
  have hg := (Finset.mem_filter.mp he).2
  exact Finset.sum_congr rfl fun t ht => (min_eq_left (hg t ht)).symm

theorem sum_tri_good_le {Z : Fin N → Space} :
    ∑ e ∈ goodEdges Z, ∑ t ∈ trisAt Z e, triSq Z t ≤ 3 * Stilde Z := by
  classical
  rw [Finset.sum_congr rfl fun e he => sum_tri_good he]
  exact sum_edges_trisAt_le (Finset.filter_subset _ _)
    fun t _ => le_min (triSq_nonneg Z t) (sq_nonneg _)

theorem norm_mid_le {Z : Fin N → Space} (hZ : HullConfig Z) (e : Fin N × Fin N) :
    ‖mid Z e‖ ≤ 1 := by
  unfold mid
  rw [norm_smul]
  have := norm_add_le (Z e.1) (Z e.2)
  rw [hZ.2.1, hZ.2.1] at this
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Step 4(c).** Edges with two good faces contribute at most
`ρ₀(κ(6S̃ + 4c_K + C₂²c_Kμ²C₃#Y) + 4c_o²c_Kλ²#Y)`, `κ = c_{R1}G + c_{R2}G + c_{R3} + 1`, `λ = c_{R4} + 4`,
`μ = c_{R4} + 8`. Near edges (`|m − y| < λρ₀` for some `y ∈ Y`) use the crude bound `|(Hϕ)_e| ≤ 4c_oρ₀`
and (G3); far edges use Node R with the bound `M_e` on `|D²F|` built from parts 3–5 of Node X. -/
theorem step4good {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {cR₁ cR₂ cR₃ cR₄ : ℝ} (hc1 : 0 < cR₁) (hc2 : 0 < cR₂) (hc3 : 0 < cR₃) (hc4 : 0 < cR₄)
    (hRb : RhombusBound cR₁ cR₂ cR₃ cR₄)
    {cD cK : ℝ} (hcK : 0 < cK) (hKb : GoodFaceBound cD cK)
    {Y : Finset Space} (hYu : ∀ y ∈ Y, ‖y‖ = 1)
    {F : Space → ℝ} (hF : ContDiff ℝ 2 F) {s G C₂' C₃ : ℝ} (hρs : rho0 N ≤ s) (hG : 0 ≤ G)
    (hC2 : 0 ≤ C₂')
    {k₀ K : ℕ} {kf : Space → ℕ} {P : ℕ → Finset Space} (hPY : ∀ j, P j ⊆ Y)
    (hPsum : ((∑ j ∈ Icc k₀ K, (P j).card : ℕ) : ℝ) ≤ C₃ * Y.card)
    (hX : ∀ x : Space, |‖x‖ - 1| ≤ s →
      k₀ ≤ kf x ∧ kf x ≤ K ∧ ‖fderiv ℝ F x‖ ≤ G ∧ (∃ y ∈ Y, ‖x - y‖ ≤ 4 * sk (kf x)) ∧
      ‖iteratedFDeriv ℝ 2 F x‖ ≤ C₂' / sk (kf x) ∧
      (iteratedFDeriv ℝ 2 F x ≠ 0 → ∃ z ∈ P (kf x), ‖x - z‖ ≤ 8 * sk (kf x)))
    {co : ℝ}
    (hcrude : ∀ e ∈ goodEdges Z, |rhomb Z (fun v => F (Z v)) e| ≤ 4 * (co * rho0 N)) :
    ∑ e ∈ goodEdges Z, epsC Z e.1 e.2 * rhomb Z (fun v => F (Z v)) e ≤
      rho0 N * ((cR₁ * G + cR₂ * G + cR₃ + 1) *
          (6 * Stilde Z + 4 * cK + C₂' ^ 2 * cK * (cR₄ + 8) ^ 2 * C₃ * Y.card) +
        4 * co ^ 2 * cK * (cR₄ + 4) ^ 2 * Y.card) := by
  classical
  set ρ := rho0 N with hρdef
  have hN : 0 < N := by have := hZ.1; omega
  have hρ0 : 0 < ρ := rho0_pos hN
  have hρ1 : ρ ≤ 1 := by linarith
  have hρ2s : ρ ^ 2 ≤ s := by
    have := mul_le_mul_of_nonneg_right hρ1 hρ0.le
    rw [pow_two]; linarith
  set κ := cR₁ * G + cR₂ * G + cR₃ + 1 with hκ
  have hG1 : 0 ≤ cR₁ * G := mul_nonneg hc1.le hG
  have hG2 : 0 ≤ cR₂ * G := mul_nonneg hc2.le hG
  have hκ1 : 1 ≤ κ := by linarith
  set lam := cR₄ + 4 with hlam
  set μ := cR₄ + 8 with hμ
  have hsk : ∀ j, 0 < sk j := fun j => by unfold sk; positivity
  set wt : Fin N × Fin N → ℕ → Space → ℝ := fun e j z =>
    if ρ ≤ sk j ∧ ‖mid Z e - z‖ ≤ μ * sk j then 1 / sk j ^ 2 else 0 with hwt
  have hwt0 : ∀ e j z, 0 ≤ wt e j z := fun e j z => by
    simp only [hwt]; split_ifs
    · have := hsk j; positivity
    · exact le_rfl
  set Ssum : Fin N × Fin N → ℝ := fun e => ∑ j ∈ Icc k₀ K, ∑ z ∈ P j, wt e j z with hSsum
  have hS0 : ∀ e, 0 ≤ Ssum e := fun e =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ => hwt0 e j z
  set M : Fin N × Fin N → ℝ := fun e => C₂' * √(Ssum e) with hM
  have hM0 : ∀ e, 0 ≤ M e := fun e => mul_nonneg hC2 (Real.sqrt_nonneg _)
  have hM2 : ∀ e, M e ^ 2 = C₂' ^ 2 * Ssum e := fun e => by
    simp only [hM]; rw [mul_pow, Real.sq_sqrt (hS0 e)]
  set near : Fin N × Fin N → Prop := fun e => ∃ y ∈ Y, ‖mid Z e - y‖ < lam * ρ with hnear
  set tri : Fin N × Fin N → ℝ := fun e => ∑ t ∈ trisAt Z e, triSq Z t with htri
  -- the bound for one edge
  have hedge : ∀ e ∈ goodEdges Z, epsC Z e.1 e.2 * rhomb Z (fun v => F (Z v)) e ≤
      ρ * (κ * (epsC Z e.1 e.2 ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2) +
        4 * co ^ 2 * (if near e then 1 else 0)) := by
    intro e he
    have heE := (Finset.mem_filter.mp he).1
    have hgood := (Finset.mem_filter.mp he).2
    set ε := epsC Z e.1 e.2 with hε
    have hε2 : ε ^ 2 ≤ tri e := epsC_sq_le hZ heE
    have htri0 : 0 ≤ tri e := Finset.sum_nonneg fun t _ => triSq_nonneg Z t
    have hMe2 : 0 ≤ ρ ^ 2 * M e ^ 2 := by positivity
    have habs : ε * rhomb Z (fun v => F (Z v)) e ≤ |ε| * |rhomb Z (fun v => F (Z v)) e| := by
      rw [← abs_mul]; exact le_abs_self _
    have hεa : |ε| ^ 2 = ε ^ 2 := sq_abs ε
    by_cases hn : near e
    · rw [if_pos hn]
      have hc := hcrude e he
      have h1 : |ε| * |rhomb Z (fun v => F (Z v)) e| ≤ |ε| * (4 * (co * ρ)) :=
        mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      have h2 : |ε| * (4 * (co * ρ)) ≤ ρ * (ε ^ 2 + 4 * co ^ 2) := by
        have key : ρ * (ε ^ 2 + 4 * co ^ 2) - |ε| * (4 * (co * ρ)) = ρ * (|ε| - 2 * co) ^ 2 := by
          rw [← hεa]; ring
        linarith [mul_nonneg hρ0.le (sq_nonneg (|ε| - 2 * co))]
      have h3 : ρ * (ε ^ 2 + 4 * co ^ 2) ≤
          ρ * (κ * (ε ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2) + 4 * co ^ 2 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hρ0.le
        have : ε ^ 2 ≤ κ * (ε ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2) := by
          have h0 : 0 ≤ ε ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2 := by positivity
          have h0' : 0 ≤ tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right hκ1 h0
          linarith
        linarith
      linarith
    · rw [if_neg hn]
      simp only [hnear, not_exists, not_and, not_lt] at hn
      obtain ⟨t, t', htt', hpair⟩ := Finset.card_eq_two.mp (card_trisAt hZ heE)
      have ht : t ∈ trisAt Z e := by rw [hpair]; simp
      have ht' : t' ∈ trisAt Z e := by rw [hpair]; simp
      obtain ⟨htT, hu, hw⟩ := trisAt_sub ht
      obtain ⟨htT', hu', hw'⟩ := trisAt_sub ht'
      have hlt := edges_lt heE
      obtain ⟨hhull, hbound⟩ := hRb N Z hZ hρ t htT t' htT' htt' (hgood t ht) (hgood t' ht')
        e.1 e.2 hlt hu hw hu' hw'
      set S4 : Set Space := {Z e.1, Z e.2, Z (third e.1 e.2 t), Z (third e.1 e.2 t')} with hS4
      have hshell : ∀ x ∈ convexHull ℝ S4, |‖x‖ - 1| ≤ s := by
        intro x hx
        obtain ⟨-, h1, h2⟩ := hhull x hx
        rw [abs_le]; constructor <;> linarith
      -- `M e` bounds `D²F` on the hull
      have hMb : ∀ x ∈ convexHull ℝ S4, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M e := by
        intro x hx
        by_cases h0 : iteratedFDeriv ℝ 2 F x = 0
        · rw [h0, norm_zero]; exact hM0 e
        obtain ⟨hk1, hk2, -, ⟨y, hyY, hxy⟩, hD2, hP⟩ := hX x (hshell x hx)
        obtain ⟨z, hzP, hxz⟩ := hP h0
        have hxm := (hhull x hx).1
        set j := kf x with hj
        have hfar := hn y hyY
        have hmx : ‖mid Z e - x‖ ≤ cR₄ * ρ := by rw [norm_sub_rev]; exact hxm
        have hmy : ‖mid Z e - y‖ ≤ ‖mid Z e - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hl : lam * ρ = cR₄ * ρ + 4 * ρ := by rw [hlam]; ring
        have hjρ : ρ ≤ sk j := by linarith
        have hmz : ‖mid Z e - z‖ ≤ μ * sk j := by
          have := norm_sub_le_norm_sub_add_norm_sub (mid Z e) x z
          have h4 := mul_le_mul_of_nonneg_left hjρ hc4.le
          have hm : μ * sk j = cR₄ * sk j + 8 * sk j := by rw [hμ]; ring
          linarith
        have hterm : wt e j z = 1 / sk j ^ 2 := by simp only [hwt]; rw [if_pos ⟨hjρ, hmz⟩]
        have hjI : j ∈ Icc k₀ K := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
        have hle : 1 / sk j ^ 2 ≤ Ssum e := by
          rw [← hterm]
          calc wt e j z ≤ ∑ z' ∈ P j, wt e j z' :=
                Finset.single_le_sum (f := fun z' => wt e j z') (fun z' _ => hwt0 e j z') hzP
            _ ≤ Ssum e := Finset.single_le_sum (f := fun j' => ∑ z' ∈ P j', wt e j' z')
                (fun j' _ => Finset.sum_nonneg fun z' _ => hwt0 e j' z') hjI
        have hsq : 1 / sk j ≤ √(Ssum e) := by
          have e1 : √(1 / sk j ^ 2) = 1 / sk j := by
            rw [one_div, Real.sqrt_inv, Real.sqrt_sq (hsk j).le, one_div]
          rw [← e1]; exact Real.sqrt_le_sqrt hle
        calc ‖iteratedFDeriv ℝ 2 F x‖ ≤ C₂' / sk j := hD2
          _ = C₂' * (1 / sk j) := by ring
          _ ≤ C₂' * √(Ssum e) := mul_le_mul_of_nonneg_left hsq hC2
      have hB := hbound F (M e) hF hMb
      -- the midpoint is on the hull
      have hmh : mid Z (e.1, e.2) ∈ convexHull ℝ S4 := by
        have h := (convex_convexHull ℝ S4) (subset_convexHull ℝ S4 (Set.mem_insert _ _))
          (subset_convexHull ℝ S4 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        unfold mid; rw [smul_add]; exact h
      have hDm : ‖fderiv ℝ F (mid Z (e.1, e.2))‖ ≤ G := (hX _ (hshell _ hmh)).2.2.1
      have hrh : rhomb Z (fun v => F (Z v)) e = (2 / √3) *
          (F (Z (third e.1 e.2 t)) + F (Z (third e.1 e.2 t')) - F (Z e.1) - F (Z e.2)) := by
        unfold rhomb; rw [hpair, Finset.sum_pair htt']; ring
      set E := max √(triSq Z t) √(triSq Z t') with hE
      have hE0 : 0 ≤ E := le_max_of_le_left (Real.sqrt_nonneg _)
      have htri2 : tri e = triSq Z t + triSq Z t' := by
        simp only [htri]; rw [hpair, Finset.sum_pair htt']
      have hE2 : E ^ 2 ≤ tri e := by
        rw [htri2]
        rcases le_total √(triSq Z t) √(triSq Z t') with h | h
        · rw [hE, max_eq_right h, Real.sq_sqrt (triSq_nonneg Z t')]
          linarith [triSq_nonneg Z t]
        · rw [hE, max_eq_left h, Real.sq_sqrt (triSq_nonneg Z t)]
          linarith [triSq_nonneg Z t']
      set Δ := F (Z (third e.1 e.2 t)) + F (Z (third e.1 e.2 t')) - F (Z e.1) - F (Z e.2)
      have h3 : (2 / √3 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have hΔ : |Δ| ≤ (cR₁ * ρ * E + cR₂ * ρ ^ 2) * G + cR₃ * ρ ^ 2 * M e := by
        refine hB.trans ?_
        have : 0 ≤ cR₁ * ρ * E + cR₂ * ρ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hDm this
        linarith
      have hr : |rhomb Z (fun v => F (Z v)) e| ≤
          2 * ((cR₁ * ρ * E + cR₂ * ρ ^ 2) * G + cR₃ * ρ ^ 2 * M e) := by
        rw [hrh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / √3)]
        exact mul_le_mul h3 hΔ (abs_nonneg _) (by norm_num)
      have ha := abs_nonneg ε
      have k1 : 2 * |ε| * E ≤ ε ^ 2 + E ^ 2 := by
        have := two_mul_le_add_sq |ε| E; rw [hεa] at this; exact this
      have k2 : 2 * |ε| * ρ ≤ ε ^ 2 + ρ ^ 2 := by
        have := two_mul_le_add_sq |ε| ρ; rw [hεa] at this; exact this
      have k3 : 2 * |ε| * (ρ * M e) ≤ ε ^ 2 + ρ ^ 2 * M e ^ 2 := by
        have := two_mul_le_add_sq |ε| (ρ * M e); rw [hεa, mul_pow] at this; exact this
      have hmain : |ε| * |rhomb Z (fun v => F (Z v)) e| ≤
          ρ * (cR₁ * G * (ε ^ 2 + E ^ 2) + cR₂ * G * (ε ^ 2 + ρ ^ 2) +
            cR₃ * (ε ^ 2 + ρ ^ 2 * M e ^ 2)) := by
        have hh := mul_le_mul_of_nonneg_left hr ha
        have e1 : |ε| * (2 * ((cR₁ * ρ * E + cR₂ * ρ ^ 2) * G + cR₃ * ρ ^ 2 * M e)) =
            ρ * (cR₁ * G * (2 * |ε| * E) + cR₂ * G * (2 * |ε| * ρ) +
              cR₃ * (2 * |ε| * (ρ * M e))) := by ring
        rw [e1] at hh
        refine hh.trans (mul_le_mul_of_nonneg_left ?_ hρ0.le)
        have := mul_le_mul_of_nonneg_left k1 hG1
        have := mul_le_mul_of_nonneg_left k2 hG2
        have := mul_le_mul_of_nonneg_left k3 hc3.le
        linarith
      have hfin : cR₁ * G * (ε ^ 2 + E ^ 2) + cR₂ * G * (ε ^ 2 + ρ ^ 2) +
          cR₃ * (ε ^ 2 + ρ ^ 2 * M e ^ 2) ≤
          κ * (ε ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2) + 4 * co ^ 2 * 0 := by
        have hε0 := sq_nonneg ε
        have hρ2 := sq_nonneg ρ
        have h5 := mul_le_mul_of_nonneg_left hE2 hG1
        have ha' : 0 ≤ (κ - cR₁ * G - cR₂ * G - cR₃) * ε ^ 2 := mul_nonneg (by linarith) hε0
        have hb' : 0 ≤ (κ - cR₁ * G) * tri e := mul_nonneg (by linarith) htri0
        have hc' : 0 ≤ (κ - cR₂ * G) * ρ ^ 2 := mul_nonneg (by linarith) hρ2
        have hd' : 0 ≤ (κ - cR₃) * (ρ ^ 2 * M e ^ 2) := mul_nonneg (by linarith) hMe2
        linarith
      linarith [mul_le_mul_of_nonneg_left hfin hρ0.le]
  -- the aggregates
  have hA1 : ∑ e ∈ goodEdges Z, epsC Z e.1 e.2 ^ 2 ≤ 3 * Stilde Z :=
    (Finset.sum_le_sum fun e he => epsC_sq_le hZ (Finset.mem_filter.mp he).1).trans sum_tri_good_le
  have hA2 : ∑ e ∈ goodEdges Z, tri e ≤ 3 * Stilde Z := sum_tri_good_le
  -- all good edges: `ρ² #good ≤ 4c_K`
  have hA3 : ρ ^ 2 * (goodEdges Z).card ≤ 4 * cK := by
    obtain ⟨-, hcnt⟩ := hKb N Z hZ hρ
    have hy : ‖Z ⟨0, hN⟩‖ = 1 := hZ.2.1 _
    have h := hcnt (Z ⟨0, hN⟩) hy 2 (by linarith)
    have hf : (goodEdges Z).filter (fun e => ‖mid Z e - Z ⟨0, hN⟩‖ ≤ 2) = goodEdges Z := by
      refine Finset.filter_true_of_mem fun e _ => ?_
      have := norm_sub_le (mid Z e) (Z ⟨0, hN⟩)
      have := norm_mid_le hZ e
      linarith
    rw [hf] at h
    have e1 : ρ ^ 2 * (cK * (2 / ρ) ^ 2) = 4 * cK := by field_simp; ring
    have := mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
    linarith
  -- far edges: `ρ² Σ M_e² ≤ C₂² c_K μ² C₃ #Y`
  have hA4 : ρ ^ 2 * ∑ e ∈ goodEdges Z, M e ^ 2 ≤ C₂' ^ 2 * cK * μ ^ 2 * C₃ * Y.card := by
    obtain ⟨-, hcnt⟩ := hKb N Z hZ hρ
    have hjz : ∀ j, ∀ z ∈ P j, ∑ e ∈ goodEdges Z, wt e j z ≤ cK * μ ^ 2 / ρ ^ 2 := by
      intro j z hz
      have hzu : ‖z‖ = 1 := hYu z (hPY j hz)
      by_cases hj : ρ ≤ sk j
      · have e1 : ∑ e ∈ goodEdges Z, wt e j z =
            ((goodEdges Z).filter fun e => ‖mid Z e - z‖ ≤ μ * sk j).card * (1 / sk j ^ 2) := by
          simp only [hwt, hj, true_and]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [e1]
        have hR : ρ ≤ μ * sk j := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ μ by linarith) (hsk j).le
          linarith
        have h := hcnt z hzu (μ * sk j) hR
        have hs2 : 0 < sk j ^ 2 := by have := hsk j; positivity
        calc (((goodEdges Z).filter fun e => ‖mid Z e - z‖ ≤ μ * sk j).card : ℝ) * (1 / sk j ^ 2)
            ≤ cK * (μ * sk j / ρ) ^ 2 * (1 / sk j ^ 2) :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = cK * μ ^ 2 / ρ ^ 2 := by have := (hsk j).ne'; field_simp
      · have e1 : ∑ e ∈ goodEdges Z, wt e j z = 0 :=
          Finset.sum_eq_zero fun e _ => by simp only [hwt]; rw [if_neg (fun h => hj h.1)]
        rw [e1]; positivity
    have hswap : ∑ e ∈ goodEdges Z, Ssum e =
        ∑ j ∈ Icc k₀ K, ∑ z ∈ P j, ∑ e ∈ goodEdges Z, wt e j z := by
      simp only [hSsum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hbound : ∑ e ∈ goodEdges Z, Ssum e ≤ cK * μ ^ 2 / ρ ^ 2 * (C₃ * Y.card) := by
      rw [hswap]
      calc ∑ j ∈ Icc k₀ K, ∑ z ∈ P j, ∑ e ∈ goodEdges Z, wt e j z
          ≤ ∑ j ∈ Icc k₀ K, ∑ _z ∈ P j, cK * μ ^ 2 / ρ ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z hz => hjz j z hz
        _ = cK * μ ^ 2 / ρ ^ 2 * ((∑ j ∈ Icc k₀ K, (P j).card : ℕ) : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ cK * μ ^ 2 / ρ ^ 2 * (C₃ * Y.card) :=
            mul_le_mul_of_nonneg_left hPsum (by positivity)
    rw [Finset.sum_congr rfl fun e _ => hM2 e, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ ρ ^ 2 * C₂' ^ 2)
    have e2 : ρ ^ 2 * C₂' ^ 2 * (cK * μ ^ 2 / ρ ^ 2 * (C₃ * Y.card)) =
        C₂' ^ 2 * cK * μ ^ 2 * C₃ * Y.card := by field_simp
    linarith
  -- near edges: `#near ≤ c_K λ² #Y`
  have hA5 : ∑ e ∈ goodEdges Z, (if near e then (1 : ℝ) else 0) ≤ cK * lam ^ 2 * Y.card := by
    obtain ⟨-, hcnt⟩ := hKb N Z hZ hρ
    rw [Finset.sum_boole]
    have hsub : (goodEdges Z).filter near ⊆
        Y.biUnion fun y => (goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ lam * ρ := by
      intro e he
      obtain ⟨he1, y, hy, hd⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨he1, hd.le⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ y ∈ Y, ((((goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ lam * ρ).card : ℕ) : ℝ) ≤
        cK * lam ^ 2 := by
      intro y hy
      have h := hcnt y (hYu y hy) (lam * ρ) (by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ lam by linarith) hρ0.le; linarith)
      have e1 : cK * (lam * ρ / ρ) ^ 2 = cK * lam ^ 2 := by field_simp
      linarith
    calc ((((goodEdges Z).filter near).card : ℕ) : ℝ)
        ≤ ((∑ y ∈ Y, ((goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ lam * ρ).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ∑ y ∈ Y, ((((goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ lam * ρ).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _y ∈ Y, cK * lam ^ 2 := Finset.sum_le_sum h2
      _ = cK * lam ^ 2 * Y.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- sum up
  have hsum := Finset.sum_le_sum hedge
  have hsplit : ∑ e ∈ goodEdges Z, ρ * (κ * (epsC Z e.1 e.2 ^ 2 + tri e + ρ ^ 2 + ρ ^ 2 * M e ^ 2) +
        4 * co ^ 2 * (if near e then 1 else 0)) =
      ρ * (κ * (∑ e ∈ goodEdges Z, epsC Z e.1 e.2 ^ 2 + ∑ e ∈ goodEdges Z, tri e +
          ρ ^ 2 * (goodEdges Z).card + ρ ^ 2 * ∑ e ∈ goodEdges Z, M e ^ 2) +
        4 * co ^ 2 * ∑ e ∈ goodEdges Z, (if near e then (1 : ℝ) else 0)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsplit] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hρ0.le)
  have hco2 : 0 ≤ 4 * co ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hA5 hco2
  have hκ0 : 0 ≤ κ := by linarith
  have := mul_le_mul_of_nonneg_left (show ∑ e ∈ goodEdges Z, epsC Z e.1 e.2 ^ 2 +
      ∑ e ∈ goodEdges Z, tri e + ρ ^ 2 * (goodEdges Z).card + ρ ^ 2 * ∑ e ∈ goodEdges Z, M e ^ 2 ≤
      6 * Stilde Z + 4 * cK + C₂' ^ 2 * cK * μ ^ 2 * C₃ * Y.card by linarith) hκ0
  linarith

end SphericalLogEnergy.Strain.SqrtLower
