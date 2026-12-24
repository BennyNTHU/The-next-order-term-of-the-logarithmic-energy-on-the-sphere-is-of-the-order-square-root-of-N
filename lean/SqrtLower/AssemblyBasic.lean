import SqrtLower.Statements
import LowerBound.S3MainSharp

/-!
# Paper 3, lower bound: elementary lemmas for the assembly

Bookkeeping used by `SqrtLower/Assembly.lean` (Steps 1–4).
Nothing here is a node of the paper; everything is elementary and proved from the frozen paper-2 code.

* combinatorics of `T`: vertices of a face, the edges of a face (at most three), double counting
  edges against faces (`sum_edges_trisAt_le`), two faces at every edge (`card_trisAt`);
* the strain of a good face: chords `≤ (21/20)ρ₀`, `ε_e² ≤ |ε_t|²`, the clamp;
* a chord segment stays near the sphere (`segment_norm`), so a function with bounded derivative near the
  sphere is Lipschitz along chords (`lip_on_chord`);
* Step 2 (`remLin_const`, `remCurv_const`) and Step 3 (`remLin_good`, `remCurv_good`).

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace EuclideanGeometry

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

instance areaS_finite : IsFiniteMeasure areaS := by unfold areaS; infer_instance

/-! ## Vertices of a face -/

theorem memT_cases {t : Fin N × Fin N × Fin N} {v : Fin N} (h : MemT v t) :
    v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
  rcases h with h | h | h <;> simp [← h]

theorem memT_fst (t : Fin N × Fin N × Fin N) : MemT t.1 t := Or.inl rfl
theorem memT_snd (t : Fin N × Fin N × Fin N) : MemT t.2.1 t := Or.inr (Or.inl rfl)
theorem memT_thd (t : Fin N × Fin N × Fin N) : MemT t.2.2 t := Or.inr (Or.inr rfl)

theorem memT_third (j k : Fin N) (t : Fin N × Fin N × Fin N) : MemT (third j k t) t := by
  unfold third
  split_ifs
  · exact memT_fst t
  · exact memT_snd t
  · exact memT_thd t

/-- A vertex of a face of a hull configuration is a point of its region. -/
theorem vertex_mem_region' {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (t : Fin N × Fin N × Fin N)
    {v : Fin N} (hv : MemT v t) : Z v ∈ region Z t := by
  rcases memT_cases hv with rfl | rfl | rfl
  · refine ⟨0, 0, le_rfl, le_rfl, by norm_num, ?_⟩
    simp [Smale7.ErrorControl.RouteAGL.Bary, Smale7.ErrorControl.RouteAGL.bary, hZ]
  · refine ⟨1, 0, by norm_num, le_rfl, by norm_num, ?_⟩
    simp [Smale7.ErrorControl.RouteAGL.Bary, Smale7.ErrorControl.RouteAGL.bary, hZ]
  · refine ⟨0, 1, le_rfl, by norm_num, by norm_num, ?_⟩
    simp [Smale7.ErrorControl.RouteAGL.Bary, Smale7.ErrorControl.RouteAGL.bary, hZ]

/-! ## Edges of a face -/

open Classical in
/-- The edges of `T` contained in the face `t`. -/
def edgesOf (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) : Finset (Fin N × Fin N) :=
  (edges Z).filter fun e => MemT e.1 t ∧ MemT e.2 t

theorem card_edgesOf_le {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    (edgesOf Z t).card ≤ 3 := by
  classical
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  have hsub : edgesOf Z t ⊆ {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)} := by
    intro e he
    simp only [edgesOf, edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨hlt, -⟩, ha, hb⟩ := he
    obtain ⟨e1, e2⟩ := e
    simp only at ha hb hlt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases memT_cases ha with rfl | rfl | rfl <;> rcases memT_cases hb with rfl | rfl | rfl <;>
      simp only [Fin.lt_def] at hlt h1 h2 <;> first | (simp; done) | omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- Double counting: a sum over edges and their faces is a sum over faces and their edges. -/
theorem sum_edges_trisAt (Z : Fin N → Space) (g : Fin N × Fin N → Fin N × Fin N × Fin N → ℝ) :
    ∑ e ∈ edges Z, ∑ t ∈ trisAt Z e, g e t = ∑ t ∈ T Z, ∑ e ∈ edgesOf Z t, g e t := by
  classical
  refine Finset.sum_comm' fun e t => ?_
  simp only [trisAt, edgesOf, Finset.mem_filter]
  tauto

theorem trisAt_sub {Z : Fin N → Space} {e : Fin N × Fin N} {t : Fin N × Fin N × Fin N}
    (ht : t ∈ trisAt Z e) : t ∈ T Z ∧ MemT e.1 t ∧ MemT e.2 t := by
  classical
  simpa [trisAt] using ht

/-- For `h ≥ 0` on `T` and `E' ⊆ edges`: `Σ_{e∈E'} Σ_{t∋e} h(t) ≤ 3 Σ_t h(t)`. -/
theorem sum_edges_trisAt_le {Z : Fin N → Space} {E' : Finset (Fin N × Fin N)} (hE : E' ⊆ edges Z)
    {h : Fin N × Fin N × Fin N → ℝ} (h0 : ∀ t ∈ T Z, 0 ≤ h t) :
    ∑ e ∈ E', ∑ t ∈ trisAt Z e, h t ≤ 3 * ∑ t ∈ T Z, h t := by
  have hnn : ∀ e ∈ edges Z, 0 ≤ ∑ t ∈ trisAt Z e, h t := fun e _ =>
    Finset.sum_nonneg fun t ht => h0 t (trisAt_sub ht).1
  calc ∑ e ∈ E', ∑ t ∈ trisAt Z e, h t ≤ ∑ e ∈ edges Z, ∑ t ∈ trisAt Z e, h t :=
        Finset.sum_le_sum_of_subset_of_nonneg hE fun e he _ => hnn e he
    _ = ∑ t ∈ T Z, ∑ _e ∈ edgesOf Z t, h t := sum_edges_trisAt Z fun _ t => h t
    _ = ∑ t ∈ T Z, (edgesOf Z t).card * h t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T Z, 3 * h t := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hc : ((edgesOf Z t).card : ℝ) ≤ 3 := by exact_mod_cast card_edgesOf_le ht
        exact mul_le_mul_of_nonneg_right hc (h0 t ht)
    _ = 3 * ∑ t ∈ T Z, h t := by rw [Finset.mul_sum]

/-- Every edge lies in exactly two faces (`card_edge_tri`). -/
theorem card_trisAt {Z : Fin N → Space} (hZ : HullConfig Z) {e : Fin N × Fin N}
    (he : e ∈ edges Z) : (trisAt Z e).card = 2 := by
  classical
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨hlt, t, ht, hj, hk⟩ := he
  obtain ⟨w, hw, -⟩ := Smale7.ErrorControl.RouteAGL.pair_of_memT ht hj hk hlt.ne
  have hp := Smale7.ErrorControl.RouteAGL.generic_tri_edge hZ1 hinj hpos
    (Smale7.ErrorControl.RouteAGL.has4_fin hN) hw
  have h2 := Smale7.ErrorControl.RouteAGL.card_edge_tri hZ1 hinj hpos hN hp
  rw [← h2]
  unfold trisAt
  congr 1

theorem edges_lt {Z : Fin N → Space} {e : Fin N × Fin N} (he : e ∈ edges Z) : e.1 < e.2 := by
  classical
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he.1

/-! ## Strains -/

theorem eps_sq_le_triSq (Z : Fin N → Space) {t : Fin N × Fin N × Fin N} {a b : Fin N}
    (ha : MemT a t) (hb : MemT b t) (hab : a ≠ b) : eps Z a b ^ 2 ≤ triSq Z t := by
  have h1 := sq_nonneg (eps Z t.1 t.2.1)
  have h2 := sq_nonneg (eps Z t.2.1 t.2.2)
  have h3 := sq_nonneg (eps Z t.1 t.2.2)
  unfold triSq
  rcases memT_cases ha with rfl | rfl | rfl <;> rcases memT_cases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | (simp only [eps_comm Z _ t.1, eps_comm Z t.2.2 t.2.1]; linarith)
    | linarith

theorem sqrt_etaS_sq : √(etaS ^ 2) = 1 / 20 := by
  rw [Real.sqrt_sq etaS_pos.le]; unfold etaS; norm_num

/-- Chords of a good face are at most `(21/20)ρ₀`. -/
theorem chord_le_of_good {Z : Fin N → Space} (hN : 0 < N) {t : Fin N × Fin N × Fin N}
    (hg : triSq Z t ≤ etaS ^ 2) {a b : Fin N} (ha : MemT a t) (hb : MemT b t) :
    ‖Z a - Z b‖ ≤ 21 / 20 * rho0 N := by
  have hρ := rho0_pos hN
  by_cases hab : a = b
  · subst hab; simp; positivity
  have h1 : eps Z a b ^ 2 ≤ etaS ^ 2 := (eps_sq_le_triSq Z ha hb hab).trans hg
  have h2 : |eps Z a b| ≤ 1 / 20 := by
    rw [← sqrt_etaS_sq, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  have h3 := (abs_le.mp h2).2
  unfold eps at h3
  have h4 : ‖Z a - Z b‖ / rho0 N ≤ 21 / 20 := by linarith
  rwa [div_le_iff₀ hρ] at h4

theorem abs_epsC_le (Z : Fin N → Space) (i j : Fin N) : |epsC Z i j| ≤ |eps Z i j| := by
  have he := etaS_pos
  unfold epsC
  rcases le_total (eps Z i j) etaS with h | h <;> rcases le_total (-etaS) (eps Z i j) with h' | h'
  · rw [min_eq_left h, max_eq_right h']
  · rw [min_eq_left h, max_eq_left h', abs_neg, abs_of_pos he, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_pos he, abs_of_nonneg (by linarith)]
    exact h
  · linarith

theorem abs_epsC_le_eta (Z : Fin N → Space) (i j : Fin N) : |epsC Z i j| ≤ etaS := by
  have he := etaS_pos
  unfold epsC
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem epsC_comm (Z : Fin N → Space) (i j : Fin N) : epsC Z i j = epsC Z j i := by
  unfold epsC; rw [eps_comm]

theorem epsC_eq_of_le {Z : Fin N → Space} {i j : Fin N} (h : |eps Z i j| ≤ etaS) :
    epsC Z i j = eps Z i j := by
  unfold epsC
  rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem epsC_eq_of_good {Z : Fin N → Space} {t : Fin N × Fin N × Fin N}
    (hg : triSq Z t ≤ etaS ^ 2) {a b : Fin N} (ha : MemT a t) (hb : MemT b t) (hab : a ≠ b) :
    epsC Z a b = eps Z a b := by
  apply epsC_eq_of_le
  have h1 : eps Z a b ^ 2 ≤ etaS ^ 2 := (eps_sq_le_triSq Z ha hb hab).trans hg
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq etaS_pos.le]
  exact Real.sqrt_le_sqrt h1

/-- The truncated strain of a bad face is `η₁²`, and `#bad ≤ 400 S̃`. -/
theorem card_bad_le (Z : Fin N → Space) : ((badTris Z).card : ℝ) ≤ 400 * Stilde Z := by
  classical
  have hval : ∀ t ∈ badTris Z, min (triSq Z t) (etaS ^ 2) = etaS ^ 2 := fun t ht =>
    min_eq_right (Finset.mem_filter.mp ht).2.le
  have h1 : etaS ^ 2 * ((badTris Z).card : ℝ) = Str Z (badTris Z) := by
    unfold Str; rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : Str Z (badTris Z) ≤ Stilde Z := Str_le_Stilde Z (Finset.filter_subset _ _)
  have he : etaS ^ 2 = 1 / 400 := by unfold etaS; norm_num
  rw [he] at h1
  linarith

/-! ## Chords stay near the sphere -/

theorem segment_norm {a b x : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : x ∈ segment ℝ a b) :
    1 - ‖a - b‖ ^ 2 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
  have hn : ‖p • a + q • b‖ ^ 2 = 1 - p * q * ‖a - b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, ha, hb, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
    have : q = 1 - p := by linarith
    subst this; ring
  have hpq' : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - q)]
  have h0 : 0 ≤ p * q * ‖a - b‖ ^ 2 := by positivity
  have hle : ‖p • a + q • b‖ ≤ 1 := by
    nlinarith [norm_nonneg (p • a + q • b)]
  refine ⟨?_, hle⟩
  have hsq : ‖p • a + q • b‖ ^ 2 ≤ ‖p • a + q • b‖ := by
    have := norm_nonneg (p • a + q • b); nlinarith
  have : p * q * ‖a - b‖ ^ 2 ≤ ‖a - b‖ ^ 2 / 4 := by
    have := sq_nonneg ‖a - b‖; nlinarith
  linarith

/-- A function with `|DF| ≤ G` on the shell `|‖x‖ − 1| ≤ s` is `G`-Lipschitz along chords of length
`≤ 2√s`. -/
theorem lip_on_chord {F : Space → ℝ} (hF : Differentiable ℝ F) {G s : ℝ}
    (hG : ∀ x : Space, |‖x‖ - 1| ≤ s → ‖fderiv ℝ F x‖ ≤ G) {a b : Space} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ‖a - b‖ ^ 2 / 4 ≤ s) : |F a - F b| ≤ G * ‖a - b‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F) (s := segment ℝ a b) (𝕜 := ℝ)
    (fun x _ => hF x) (fun x hx => hG x (by
      obtain ⟨h1, h2⟩ := segment_norm ha hb hx
      rw [abs_le]; constructor <;> linarith))
    (convex_segment a b) (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
  rw [Real.norm_eq_abs] at h
  exact h

/-! ## Angles of a face -/

theorem T_ne {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    Z t.1 ≠ Z t.2.1 ∧ Z t.2.1 ≠ Z t.2.2 ∧ Z t.1 ≠ Z t.2.2 := by
  obtain ⟨h1, h2⟩ := mem_T_lt ht
  have hi := hZ.2.2.1
  exact ⟨fun h => h1.ne (hi h), fun h => h2.ne (hi h), fun h => (h1.trans h2).ne (hi h)⟩

theorem oppPair_snd' {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    oppPair t t.2.1 = (t.1, t.2.2) := oppPair_snd (mem_T_lt ht).1.ne'

theorem oppPair_thd' {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    oppPair t t.2.2 = (t.1, t.2.1) :=
  oppPair_thd ((mem_T_lt ht).1.trans (mem_T_lt ht).2).ne' (mem_T_lt ht).2.ne'

/-- The chord angles of a face sum to `π`. -/
theorem sum_chordAngle {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) : vsum t (chordAngleAt Z t) = π := by
  obtain ⟨n12, n23, n13⟩ := T_ne hZ ht
  unfold vsum chordAngleAt
  rw [oppPair_fst, oppPair_snd' ht, oppPair_thd' ht]
  simp only
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Z t.2.2) n12
  rw [EuclideanGeometry.angle_comm (Z t.2.2) (Z t.2.1) (Z t.1)] at h
  linarith

/-- The linearised deviations of a face sum to `0`. -/
theorem sum_linAt {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    vsum t (linAt Z t) = 0 := by
  unfold vsum linAt
  rw [oppPair_fst, oppPair_snd' ht, oppPair_thd' ht]
  simp only [linA]
  rw [epsC_comm Z t.2.1 t.1, epsC_comm Z t.2.2 t.1, epsC_comm Z t.2.2 t.2.1]
  ring

/-! ## Steps 2 and 3: the remainders -/

/-- Step 2: if `ϕ` is constant on the face, `r_t = 0`. -/
theorem remLin_const {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) {ϕ : Fin N → ℝ} (hc : ∀ v, MemT v t → ϕ v = ϕ t.1) : remLin Z ϕ t = 0 := by
  have h1 := sum_chordAngle hZ ht
  have h2 := sum_linAt ht
  unfold vsum at h1 h2
  simp only [remLin, vsum]
  rw [hc _ (memT_snd t), hc _ (memT_thd t)]
  linear_combination ϕ t.1 * h1 - ϕ t.1 * h2

/-- Step 2: if `ϕ` is constant on the face, `r'_t = 0`. -/
theorem remCurv_const {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} {ϕ : Fin N → ℝ}
    (hc : ∀ v, MemT v t → ϕ v = ϕ t.1) : remCurv Z ϕ t = 0 := by
  have hm : vmean ϕ t = ϕ t.1 := by
    unfold vmean vsum; rw [hc _ (memT_snd t), hc _ (memT_thd t)]; ring
  simp only [remCurv, vsum]
  rw [hm, hc _ (memT_snd t), hc _ (memT_thd t)]
  ring

/-- Step 3: on a good face with `|ϕ_a − ϕ_b| ≤ o`, `|r_t| ≤ 8 o |ε_t|²`. -/
theorem remLin_good {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (hg : triSq Z t ≤ etaS ^ 2) {ϕ : Fin N → ℝ} {o : ℝ}
    (ho : ∀ a b, MemT a t → MemT b t → |ϕ a - ϕ b| ≤ o) :
    |remLin Z ϕ t| ≤ 8 * o * triSq Z t := by
  have hN : 0 < N := by have := hZ.1; omega
  have hρ := rho0_pos hN
  obtain ⟨n12, -, -⟩ := T_ne hZ ht
  obtain ⟨l12, l23⟩ := mem_T_lt ht
  have hS : strainSq (rho0 N) (Z t.1) (Z t.2.1) (Z t.2.2) ≤ etaS ^ 2 := by
    rw [← triSq_eq_strainSq]; exact hg
  have h := null_quad angleGood_holds hρ n12 (ψu := ϕ t.1) (ψv := ϕ t.2.1) (ψw := ϕ t.2.2)
    (ho _ _ (memT_fst t) (memT_snd t)) (ho _ _ (memT_snd t) (memT_thd t)) hS
  rw [← triSq_eq_strainSq] at h
  have e1 : epsC Z t.2.1 t.2.2 = eps Z t.2.1 t.2.2 :=
    epsC_eq_of_good hg (memT_snd t) (memT_thd t) l23.ne
  have e2 : epsC Z t.1 t.2.1 = eps Z t.1 t.2.1 :=
    epsC_eq_of_good hg (memT_fst t) (memT_snd t) l12.ne
  have e3 : epsC Z t.1 t.2.2 = eps Z t.1 t.2.2 :=
    epsC_eq_of_good hg (memT_fst t) (memT_thd t) (l12.trans l23).ne
  have e : remLin Z ϕ t =
      ϕ t.1 * quadRem (rho0 N) (Z t.2.1) (Z t.1) (Z t.2.2) +
        ϕ t.2.1 * quadRem (rho0 N) (Z t.1) (Z t.2.1) (Z t.2.2) +
        ϕ t.2.2 * quadRem (rho0 N) (Z t.1) (Z t.2.2) (Z t.2.1) := by
    simp only [remLin, vsum, linAt, chordAngleAt, quadRem]
    rw [oppPair_fst, oppPair_snd' ht, oppPair_thd' ht]
    simp only
    rw [epsC_comm Z t.2.1 t.1, epsC_comm Z t.2.2 t.1, epsC_comm Z t.2.2 t.2.1, e1, e2, e3]
    unfold sideStrain eps
    rw [norm_sub_rev (Z t.2.1) (Z t.1), norm_sub_rev (Z t.2.2) (Z t.1),
      norm_sub_rev (Z t.2.2) (Z t.2.1)]
  rw [e]
  linarith

/-- On a good face, `0 ≤ A_t(v) − α_t(v)`. -/
theorem sph_sub_chord_nonneg {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) (hg : triSq Z t ≤ etaS ^ 2) {v : Fin N}
    (hv : MemT v t) : 0 ≤ sphAngleAt Z t v - chordAngleAt Z t v := by
  have h := (sphChordGood_sharp N Z hZ hρ t ht hg v hv).1
  have : 0 ≤ 114 / 1000 * rho0 N ^ 2 := by positivity
  linarith

/-- Step 3: on a good face with `|ϕ_a − ϕ_b| ≤ o`, `|r'_t| ≤ o · excess(t)`. -/
theorem remCurv_good {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) (hg : triSq Z t ≤ etaS ^ 2) {ϕ : Fin N → ℝ}
    {o : ℝ} (ho : ∀ a b, MemT a t → MemT b t → |ϕ a - ϕ b| ≤ o) :
    |remCurv Z ϕ t| ≤ o * excess Z t := by
  have hd : ∀ v, MemT v t → |ϕ v - vmean ϕ t| ≤ o := by
    intro v hv
    have e : ϕ v - vmean ϕ t = ((ϕ v - ϕ t.1) + (ϕ v - ϕ t.2.1) + (ϕ v - ϕ t.2.2)) / 3 := by
      unfold vmean vsum; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
    have := abs_add_three (ϕ v - ϕ t.1) (ϕ v - ϕ t.2.1) (ϕ v - ϕ t.2.2)
    have := ho v _ hv (memT_fst t)
    have := ho v _ hv (memT_snd t)
    have := ho v _ hv (memT_thd t)
    linarith
  have hex : excess Z t = (sphAngleAt Z t t.1 - chordAngleAt Z t t.1) +
      (sphAngleAt Z t t.2.1 - chordAngleAt Z t t.2.1) +
      (sphAngleAt Z t t.2.2 - chordAngleAt Z t t.2.2) := by
    have := sum_chordAngle hZ ht
    unfold excess vsum at *; linarith
  have term : ∀ v, MemT v t →
      |(ϕ v - vmean ϕ t) * (sphAngleAt Z t v - chordAngleAt Z t v)| ≤
        o * (sphAngleAt Z t v - chordAngleAt Z t v) := by
    intro v hv
    have h0 := sph_sub_chord_nonneg hZ hρ ht hg hv
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hd v hv) h0
  simp only [remCurv, vsum]
  rw [hex]
  have := term _ (memT_fst t)
  have := term _ (memT_snd t)
  have := term _ (memT_thd t)
  have := abs_add_three ((ϕ t.1 - vmean ϕ t) * (sphAngleAt Z t t.1 - chordAngleAt Z t t.1))
    ((ϕ t.2.1 - vmean ϕ t) * (sphAngleAt Z t t.2.1 - chordAngleAt Z t t.2.1))
    ((ϕ t.2.2 - vmean ϕ t) * (sphAngleAt Z t t.2.2 - chordAngleAt Z t t.2.2))
  linarith

end SphericalLogEnergy.Strain.SqrtLower
