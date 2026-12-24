import SqrtLower.K.G1
import SqrtLower.K.G2

/-!
# Node K, fact (G3): few good edges in a ball

Fact (G3): for unit `y` and `R ≥ ρ₀`, at most `c_K (R/ρ₀)²` good edges have their
chord midpoint within `R` of `y`; here `c_K = 10800`.

Proof. Each such edge lies in a good face `t` with `‖x_{t₁} − y‖ ≤ R + 2ρ₀`, and each face has three
edges. The region of such a face lies in the cap `B(y, 6R)` (`(21/10)ρ₀` from its vertices, as in
(G1)), has area `≥ π(ρ₀/10)²` (`area_tri_ge`, (G2)), and the regions overlap only in a null set
(`ae_sum_indicator`). So `#faces · π ρ₀²/100 ≤ σ(B(y, 6R)) ≤ 36πR²`.
-/

noncomputable section

open MeasureTheory Real Set Metric Finset
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower.NodeGAux

open SphericalLogEnergy (sphereArea sphereArea_total)
open SphericalLogEnergy.Strain (sphereArea_ball)
open Smale7.ErrorControl.RouteAGL (region MemT)

variable {N : ℕ} {Z : Fin N → Space}

/-- Lower chord bound on a good face. -/
lemma chord_ge_of_good (hN : 0 < N) {t : Fin N × Fin N × Fin N}
    (hg : triSq Z t ≤ etaS ^ 2) {a b : Fin N} (ha : MemT a t) (hb : MemT b t) (hab : a ≠ b) :
    19 / 20 * rho0 N ≤ ‖Z a - Z b‖ := by
  have hρ := rho0_pos hN
  have h1 : eps Z a b ^ 2 ≤ etaS ^ 2 := (eps_sq_le_triSq Z ha hb hab).trans hg
  have h2 : |eps Z a b| ≤ 1 / 20 := by
    rw [← sqrt_etaS_sq, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  have h3 := (abs_le.mp h2).1
  unfold eps at h3
  have h4 : 19 / 20 ≤ ‖Z a - Z b‖ / rho0 N := by linarith
  rwa [le_div_iff₀ hρ] at h4

/-- **(G2) for faces.** A good face has area `≥ π(ρ₀/10)²`. -/
theorem area_good (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (hg : triSq Z t ≤ etaS ^ 2) :
    π * (rho0 N / 10) ^ 2 ≤ areaS.real (regionP Z t) := by
  have hN : 0 < N := by have := hZ.1; omega
  obtain ⟨h12, h23⟩ := mem_T_lt ht
  have n12 : t.1 ≠ t.2.1 := h12.ne
  have n13 : t.1 ≠ t.2.2 := (h12.trans h23).ne
  have n23 : t.2.1 ≠ t.2.2 := h23.ne
  rw [regionP_eq hZ ht, halfP, areaS]
  exact area_tri_ge pole (hZ.2.1 _) (hZ.2.1 _) (hZ.2.1 _) (rho0_pos hN) hρ
    (chord_ge_of_good hN hg (memT_fst t) (memT_snd t) n12)
    (chord_le_of_good hN hg (memT_fst t) (memT_snd t))
    (chord_ge_of_good hN hg (memT_fst t) (memT_thd t) n13)
    (chord_le_of_good hN hg (memT_fst t) (memT_thd t))
    (chord_ge_of_good hN hg (memT_snd t) (memT_thd t) n23)
    (chord_le_of_good hN hg (memT_snd t) (memT_thd t))

/-- A point of the region of a good face is within chord `(21/10)ρ₀` of each vertex (as in `g1`). -/
lemma region_near (hN : 0 < N) (hρ : rho0 N ≤ 1 / 100) (hZ1 : ∀ i, ‖Z i‖ = 1) {t : Fin N × Fin N × Fin N}
    (hg : triSq Z t ≤ etaS ^ 2) {x : Space} (hx : x ∈ region Z t) {v : Fin N} (hv : MemT v t) :
    ‖x - Z v‖ ≤ 21 / 10 * rho0 N := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  set B := Smale7.ErrorControl.RouteAGL.Bary Z t a b
  have hB := bary_near_vertex hN hg ha hb hab hv
  have hBn : |1 - ‖B‖| ≤ ‖B - Z v‖ := by
    have h := abs_norm_sub_norm_le (Z v) B
    rw [hZ1 v] at h
    rwa [norm_sub_rev B (Z v)]
  have hBpos : 0 < ‖B‖ := by
    have := (abs_le.mp hBn).2; linarith
  have hxB : ‖‖B‖⁻¹ • B - B‖ = |1 - ‖B‖| := by
    have e : ‖B‖⁻¹ • B - B = (‖B‖⁻¹ - 1) • B := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    have : (‖B‖⁻¹ - 1) * ‖B‖ = 1 - ‖B‖ := by field_simp
    rw [← abs_of_pos hBpos, ← abs_mul, abs_of_pos hBpos, this]
  calc ‖‖B‖⁻¹ • B - Z v‖ ≤ ‖‖B‖⁻¹ • B - B‖ + ‖B - Z v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 21 / 10 * rho0 N := by rw [hxB]; linarith

/-- **Packing.** Faces whose regions lie in `S` have total area `≤ σ(S)`. -/
lemma sum_area_le (hZ : HullConfig Z) {G : Finset (Fin N × Fin N × Fin N)} (hG : G ⊆ T Z)
    {S : Set Point} (hS : MeasurableSet S) (hsub : ∀ t ∈ G, regionP Z t ⊆ S) :
    ∑ t ∈ G, areaS.real (regionP Z t) ≤ areaS.real S := by
  have hm : ∀ t ∈ G, MeasurableSet (regionP Z t) := fun t ht => measurableSet_regionP hZ (hG ht)
  have hi : ∀ t ∈ G, Integrable ((regionP Z t).indicator (1 : Point → ℝ)) areaS :=
    fun t ht => (integrable_const 1).indicator (hm t ht)
  calc ∑ t ∈ G, areaS.real (regionP Z t)
      = ∑ t ∈ G, ∫ x, (regionP Z t).indicator (1 : Point → ℝ) x ∂areaS :=
        Finset.sum_congr rfl fun t ht => (integral_indicator_one (hm t ht)).symm
    _ = ∫ x, ∑ t ∈ G, (regionP Z t).indicator (1 : Point → ℝ) x ∂areaS :=
        (integral_finsetSum _ hi).symm
    _ ≤ ∫ x, S.indicator (1 : Point → ℝ) x ∂areaS := by
        refine integral_mono_ae (integrable_finsetSum _ hi) ((integrable_const 1).indicator hS) ?_
        filter_upwards [ae_sum_indicator hZ pole (1 : Point → ℝ)] with y hy
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS]
          calc ∑ t ∈ G, (regionP Z t).indicator (1 : Point → ℝ) y
              ≤ ∑ t ∈ T Z, (regionP Z t).indicator (1 : Point → ℝ) y :=
                Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ =>
                  indicator_nonneg (fun _ _ => zero_le_one) _
            _ = 1 := hy
        · rw [indicator_of_notMem hyS]
          exact (Finset.sum_eq_zero fun t ht =>
            indicator_of_notMem (fun h => hyS (hsub t ht h)) _).le
    _ = areaS.real S := integral_indicator_one hS

/-- A cap of chord radius `c` has area `≤ πc²`. -/
lemma ball_area_le (x : Point) {c : ℝ} (hc : 0 < c) : areaS.real (ball x c) ≤ π * c ^ 2 := by
  by_cases h2 : c ≤ 2
  · rw [areaS, sphereArea_ball pole x hc h2]
  · calc areaS.real (ball x c) ≤ areaS.real univ := measureReal_mono (subset_univ _)
      _ = 4 * π := by rw [areaS, sphereArea_total]
      _ ≤ π * c ^ 2 := by
          have : 4 ≤ c ^ 2 := by nlinarith
          nlinarith [pi_pos]

/-- The three edges of a face. -/
def edgesTri (t : Fin N × Fin N × Fin N) : Finset (Fin N × Fin N) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

lemma mem_edgesTri {t : Fin N × Fin N × Fin N} (h1 : t.1 < t.2.1) (h2 : t.2.1 < t.2.2)
    {e : Fin N × Fin N} (he : e.1 < e.2) (ha : MemT e.1 t) (hb : MemT e.2 t) : e ∈ edgesTri t := by
  obtain ⟨u, w⟩ := e
  obtain ⟨i, j, k⟩ := t
  simp only [MemT] at ha hb h1 h2 he
  simp only [edgesTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [Fin.lt_def] at h1 h2 he
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- **(G3)** with `c_K = 10800`. -/
theorem g3 (N : ℕ) (Z : Fin N → Space) (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) :
    ∀ y : Space, ‖y‖ = 1 → ∀ R : ℝ, rho0 N ≤ R →
      (((goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ R).card : ℝ) ≤ 10800 * (R / rho0 N) ^ 2 := by
  intro y hy R hR
  classical
  have hN : 0 < N := by have := hZ.1; omega
  have hρ0 := rho0_pos hN
  have hR0 : 0 < R := hρ0.trans_le hR
  set s := rho0 N
  set F := (goodEdges Z).filter fun e => ‖mid Z e - y‖ ≤ R
  set G := (T Z).filter fun t => triSq Z t ≤ etaS ^ 2 ∧ ‖Z t.1 - y‖ ≤ R + 2 * s
  -- edges to faces
  have hFG : F ⊆ G.biUnion edgesTri := by
    intro e he
    simp only [F, goodEdges, edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨⟨hlt, t, ht, h1, h2⟩, hgood⟩, hmid⟩ := he
    have htr : t ∈ trisAt Z e := by
      simp only [trisAt, Finset.mem_filter]; exact ⟨ht, h1, h2⟩
    have hg := hgood t htr
    rw [Finset.mem_biUnion]
    refine ⟨t, ?_, mem_edgesTri (mem_T_lt ht).1 (mem_T_lt ht).2 hlt h1 h2⟩
    simp only [G, Finset.mem_filter]
    refine ⟨ht, hg, ?_⟩
    have c1 := chord_le_of_good hN hg (memT_fst t) h1
    have c2 := chord_le_of_good hN hg h1 h2
    have em : Z e.1 - mid Z e = (1 / 2 : ℝ) • (Z e.1 - Z e.2) := by
      simp only [mid]; module
    have c3 : ‖Z e.1 - mid Z e‖ ≤ 21 / 40 * s := by
      rw [em, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    calc ‖Z t.1 - y‖ ≤ ‖Z t.1 - Z e.1‖ + ‖Z e.1 - mid Z e‖ + ‖mid Z e - y‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (Z t.1) (Z e.1) y
          have := norm_sub_le_norm_sub_add_norm_sub (Z e.1) (mid Z e) y
          linarith
      _ ≤ R + 2 * s := by linarith
  have hcardF : (F.card : ℝ) ≤ 3 * G.card := by
    have h := (Finset.card_le_card hFG).trans Finset.card_biUnion_le
    have h3 : ∑ t ∈ G, (edgesTri t).card ≤ ∑ _t ∈ G, 3 :=
      Finset.sum_le_sum fun t _ => Finset.card_le_three
    rw [Finset.sum_const, smul_eq_mul] at h3
    have : F.card ≤ G.card * 3 := h.trans h3
    exact_mod_cast (show F.card ≤ 3 * G.card by omega)
  -- faces in a cap
  set yP : Point := ⟨y, mem_sphere_zero_iff_norm.2 hy⟩
  have hGT : G ⊆ T Z := Finset.filter_subset _ _
  have hsub : ∀ t ∈ G, regionP Z t ⊆ ball yP (6 * R) := by
    intro t ht x hx
    simp only [G, Finset.mem_filter] at ht
    obtain ⟨_, hg, hd⟩ := ht
    have h1 := region_near hN hρ hZ.2.1 hg hx (memT_fst t)
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    calc ‖(x : Space) - y‖ ≤ ‖(x : Space) - Z t.1‖ + ‖Z t.1 - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 6 * R := by linarith
  have hpack := sum_area_le hZ hGT measurableSet_ball hsub
  have hlow : ∑ t ∈ G, areaS.real (regionP Z t) ≥ G.card * (π * (s / 10) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t ht => by
      simp only [G, Finset.mem_filter] at ht
      exact area_good hZ hρ ht.1 ht.2.1
  have hball := ball_area_le yP (by positivity : 0 < 6 * R)
  have hG : (G.card : ℝ) * (π * (s / 10) ^ 2) ≤ π * (6 * R) ^ 2 := by linarith
  have hGc : (G.card : ℝ) ≤ 3600 * (R / s) ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hπ := pi_pos
    have : π * ((G.card : ℝ) * s ^ 2) ≤ π * (3600 * R ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hπ
  linarith

end SphericalLogEnergy.Strain.SqrtLower.NodeGAux
