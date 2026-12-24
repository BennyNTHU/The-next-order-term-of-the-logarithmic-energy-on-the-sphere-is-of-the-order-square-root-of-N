import SqrtLower.Steps

/-!
# Paper 3, lower bound: Theorem L from the nodes

For hull configurations with `ρ₀ ≤ ρ₁`,
`S̃ ≥ c/ρ₀ − C` (`theoremL`).

* `key_ineq` : for fixed `k₀ ≥ 2` there are `A, B` (independent of `N`) with
  `c_Q − c_I|𝓘| − 4π(2π s_{k₀} + c_D ρ₀) ≤ ρ₀(A S̃ + B)` whenever `ρ₀ ≤ min(1/100, s_{k₀})`.
  The data: `Ψ` from Node Q with `y₀ = pole`, the net `Y = grid ∪ {vertices of bad faces}`
  (grid: a chord-`s_{k₀}`-separated cover, `#grid ≤ 16/s_{k₀}²`), `F` from Node X with `f = Ψ` and
  `L = π/2`, and `ϕ_v = F(x_v)`; then the identity of Node D with Steps 1–4.
* `theoremL` : Step 5. `k₀` is chosen with `8π² s_{k₀} ≤ c_Q/2`; the two alternatives of Node S give
  `c_Q/2 ≤ ρ₀(A′S̃ + B′)` or `S̃ ≥ c_B N/400 ≥ 14.51 c_B/(400 ρ₀)`.

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

open Smale7.ErrorControl.RouteAGL (triAt MemT region third)

variable {N : ℕ}

theorem Stilde_nonneg (Z : Fin N → Space) : 0 ≤ Stilde Z :=
  Finset.sum_nonneg fun t _ => le_min (triSq_nonneg Z t) (sq_nonneg _)

theorem sk_pos (k : ℕ) : 0 < sk k := by unfold sk; positivity

theorem sk_le_one (k : ℕ) : sk k ≤ 1 := by
  unfold sk; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The vertices of the bad faces. -/
def badV (Z : Fin N → Space) : Finset Space :=
  (badTris Z).biUnion fun t => {Z t.1, Z t.2.1, Z t.2.2}

theorem card_badV_le (Z : Fin N → Space) : ((badV Z).card : ℝ) ≤ 3 * (badTris Z).card := by
  have h : (badV Z).card ≤ ∑ t ∈ badTris Z, ({Z t.1, Z t.2.1, Z t.2.2} : Finset Space).card :=
    Finset.card_biUnion_le
  have h2 : ∑ t ∈ badTris Z, ({Z t.1, Z t.2.1, Z t.2.2} : Finset Space).card ≤
      ∑ _t ∈ badTris Z, 3 := Finset.sum_le_sum fun t _ => Finset.card_le_three
  have h3 : (badV Z).card ≤ 3 * (badTris Z).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2; omega
  exact_mod_cast h3

theorem mem_badV {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} (ht : t ∈ badTris Z) {v : Fin N}
    (hv : MemT v t) : Z v ∈ badV Z := by
  refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
  rcases memT_cases hv with rfl | rfl | rfl <;> simp

/-- `|F − Ψ| ≤ 2π s_{k₀}` on the sphere, from the between-values property of Node X. -/
theorem near_values {Ψ : Space → ℝ}
    (hΨ : ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → |Ψ x - Ψ y| ≤ InnerProductGeometry.angle x y)
    {Y : Finset Space} (hYu : ∀ y ∈ Y, ‖y‖ = 1) {s : ℝ} {x : Space} (hx : ‖x‖ = 1) {Fx : ℝ}
    (h : ∃ z₁ ∈ Y, ∃ z₂ ∈ Y, ‖z₁ - x‖ ≤ 4 * s ∧ ‖z₂ - x‖ ≤ 4 * s ∧ Ψ z₁ ≤ Fx ∧ Fx ≤ Ψ z₂) :
    |Fx - Ψ x| ≤ 2 * π * s := by
  obtain ⟨z₁, hz₁, z₂, hz₂, h1, h2, h3, h4⟩ := h
  have b : ∀ z ∈ Y, ‖z - x‖ ≤ 4 * s → |Ψ z - Ψ x| ≤ 2 * π * s := fun z hz hd =>
    (hΨ z x (hYu z hz) hx).trans <| (angle_le_chord (hYu z hz) hx).trans (by nlinarith [pi_pos])
  have b1 := abs_le.mp (b z₁ hz₁ h1)
  have b2 := abs_le.mp (b z₂ hz₂ h2)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The inequality of Steps 1–4** at a fixed scale `k₀`. -/
theorem key_ineq (hG : NodeG) (hD : NodeD) {cQ cI : ℝ} (hQ : QuantBound cQ cI)
    {C₁ C₂ C₃ : ℝ} (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hC3 : 0 < C₃) (hX : InterpBound C₁ C₂ C₃)
    {cR₁ cR₂ cR₃ cR₄ : ℝ} (hc1 : 0 < cR₁) (hc2 : 0 < cR₂) (hc3 : 0 < cR₃) (hc4 : 0 < cR₄)
    (hR : RhombusBound cR₁ cR₂ cR₃ cR₄) {cD cK : ℝ} (hcD : 0 < cD) (hcK : 0 < cK)
    (hK : GoodFaceBound cD cK) {k₀ : ℕ} (hk : 2 ≤ k₀) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z →
      rho0 N ≤ 1 / 100 → rho0 N ≤ sk k₀ →
      cQ - cI * volume.real (shadow Z (pole : Space)) - 4 * π * (2 * π * sk k₀ + cD * rho0 N) ≤
        rho0 N * (A * Stilde Z + B) := by
  classical
  set L : ℝ := π / 2 with hL
  have hL0 : 0 < L := by positivity
  set G := C₁ * L with hGdef
  set C₂' := C₂ * L with hC2'
  set co := C₁ * L * (21 / 20) with hco
  set κ := cR₁ * G + cR₂ * G + cR₃ + 1 with hκ
  set lam := cR₄ + 4 with hlam
  set μ := cR₄ + 8 with hμ
  set nZ := 16 / sk k₀ ^ 2 with hnZ
  set P1 := κ * (C₂' ^ 2 * cK * μ ^ 2 * C₃) + 4 * co ^ 2 * cK * lam ^ 2 with hP1
  have hG0 : 0 ≤ G := by positivity
  have hco0 : 0 ≤ co := by positivity
  have hκ0 : 0 < κ := by positivity
  have hP10 : 0 ≤ P1 := by positivity
  have hs := sk_pos k₀
  refine ⟨6 * κ + 1200 * P1 + 248 * co, 4 * κ * cK + P1 * nZ + 4 * π * co, by positivity,
    by positivity, fun N Z hZ hρ hρs => ?_⟩
  have hN : 0 < N := by have := hZ.1; omega
  set ρ := rho0 N with hρdef
  have hρ0 : 0 < ρ := rho0_pos hN
  have hZ1 := hZ.2.1
  -- Node Q
  obtain ⟨Ψ, hΨlip, hΨbad, hΨQ⟩ := hQ N Z hZ (pole : Space) (norm_point pole)
  -- the net `Y`
  obtain ⟨Y0, hY0sep, hY0cov⟩ := exists_chordSep_cover hs (by linarith [sk_le_one k₀])
  set Y : Finset Space := Y0.image Subtype.val ∪ badV Z with hYdef
  have hYu : ∀ y ∈ Y, ‖y‖ = 1 := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; exact norm_point p
    · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact hZ1 _
  have hYcov : ∀ x : Space, ‖x‖ = 1 → ∃ y ∈ Y, ‖x - y‖ < sk k₀ := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := hY0cov ⟨x, by simpa using hx⟩
    refine ⟨y, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy), ?_⟩
    rwa [Subtype.dist_eq, dist_eq_norm] at hd
  have hY0card : (Y0.card : ℝ) ≤ nZ := by
    have h := chordSep_card_le pole hs (by linarith [sk_le_one k₀]) hY0sep
    rw [hnZ, le_div_iff₀ (by positivity)]
    have e : (Y0.card : ℝ) * (π * (sk k₀ / 2) ^ 2) = π / 4 * ((Y0.card : ℝ) * sk k₀ ^ 2) := by ring
    rw [e] at h
    have := pi_pos
    nlinarith
  have hYcard : (Y.card : ℝ) ≤ nZ + 1200 * Stilde Z := by
    have h1 : Y.card ≤ (Y0.image Subtype.val).card + (badV Z).card := Finset.card_union_le _ _
    have h2 : (Y0.image Subtype.val).card ≤ Y0.card := Finset.card_image_le
    have h3 := card_badV_le Z
    have h4 := card_bad_le Z
    have h5 : (Y.card : ℝ) ≤ Y0.card + (badV Z).card := by exact_mod_cast h1.trans (by omega)
    linarith
  -- Node X with `f = Ψ`
  have hf : ∀ y ∈ Y, ∀ y' ∈ Y, |Ψ y - Ψ y'| ≤ L * ‖y - y'‖ := fun y hy y' hy' =>
    (hΨlip y y' (hYu y hy) (hYu y' hy')).trans (angle_le_chord (hYu y hy) (hYu y' hy'))
  obtain ⟨F, K, kf, P, hFC, hFY, hPY, hPsum, hXp⟩ := hX k₀ hk Y hYu hYcov L hL0 Ψ hf
  have hFd : Differentiable ℝ F := hFC.differentiable (by norm_num)
  set ϕ : Fin N → ℝ := fun v => F (Z v) with hϕ
  have hshellZ : ∀ v, |‖Z v‖ - 1| ≤ sk k₀ := fun v => by rw [hZ1 v]; simp; positivity
  have hϕΨ : ∀ v, |ϕ v - Ψ (Z v)| ≤ 2 * π * sk k₀ := fun v =>
    near_values hΨlip hYu (hZ1 v) (hXp (Z v) (hshellZ v)).2.2.1
  have hϕbad : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = Ψ (Z v) := fun t ht v hv =>
    hFY _ (Finset.mem_union_right _ (mem_badV ht hv))
  have hϕbad' : ∀ t ∈ badTris Z, ∀ v, MemT v t → ϕ v = ϕ t.1 := by
    intro t ht v hv
    rw [hϕbad t ht v hv, hϕbad t ht _ (memT_fst t), hΨbad t ht _ (vertex_mem_region' hZ1 t hv)]
  have hgood : ∀ t ∈ T Z, triSq Z t ≤ etaS ^ 2 → ∀ a b, MemT a t → MemT b t →
      |ϕ a - ϕ b| ≤ co * ρ := by
    intro t _ hg a b ha hb
    have hc := chord_le_of_good hN hg ha hb
    have hc2 : ‖Z a - Z b‖ ^ 2 ≤ (21 / 20 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h := lip_on_chord hFd (G := G) (s := sk k₀) (fun x hx => (hXp x hx).2.2.2.1)
      (hZ1 a) (hZ1 b) (by nlinarith)
    calc |ϕ a - ϕ b| ≤ G * ‖Z a - Z b‖ := h
      _ ≤ G * (21 / 20 * ρ) := mul_le_mul_of_nonneg_left hc hG0
      _ = co * ρ := by rw [hco, hGdef]; ring
  -- Steps 1–4
  have hS1 := step1 hG hZ hρ hcD.le (hK N Z hZ hρ).1 hΨlip hΨbad (by positivity) hϕΨ hϕbad
  have hS23 := steps23 hG hZ hρ (by positivity) hϕbad' hgood
  have hS4b := step4bad hZ (by positivity) hϕbad' hgood
  have hS4g := step4good hZ hρ hc1 hc2 hc3 hc4 hR hcK hK hYu hFC hρs hG0 (by positivity : 0 ≤ C₂')
    hPY hPsum (fun x hx => let h := hXp x hx
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    (co := co) (fun e he => rhomb_crude hZ (by positivity) hϕbad' hgood (Finset.mem_filter.mp he).1)
  -- the identity of Node D, edges split into good and the rest
  have hId := hD N Z hZ ϕ
  have hsplit := Finset.sum_filter_add_sum_filter_not (edges Z)
    (fun e => ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2) (fun e => epsC Z e.1 e.2 * rhomb Z ϕ e)
  have hgoodE : goodEdges Z = (edges Z).filter (fun e => ∀ t ∈ trisAt Z e, triSq Z t ≤ etaS ^ 2) :=
    by unfold goodEdges; congr 1
  rw [← hgoodE] at hsplit
  -- combine
  have hY' := mul_le_mul_of_nonneg_left hYcard (by positivity : (0 : ℝ) ≤ ρ * P1)
  have e1 : ρ * (κ * (6 * Stilde Z + 4 * cK + C₂' ^ 2 * cK * μ ^ 2 * C₃ * Y.card) +
      4 * co ^ 2 * cK * lam ^ 2 * Y.card) =
      ρ * (6 * κ * Stilde Z + 4 * κ * cK) + ρ * P1 * Y.card := by rw [hP1]; ring
  have e2 : ρ * ((6 * κ + 1200 * P1 + 248 * co) * Stilde Z + (4 * κ * cK + P1 * nZ + 4 * π * co)) =
      ρ * (6 * κ * Stilde Z + 4 * κ * cK) + ρ * P1 * (nZ + 1200 * Stilde Z) +
        240 * (co * ρ) * Stilde Z + (8 * (co * ρ) * Stilde Z + 4 * π * (co * ρ)) := by ring
  rw [e1] at hS4g
  rw [e2]
  linarith

/-- **Theorem L.** `S̃ ≥ c/ρ₀ − C` for hull configurations with `ρ₀ ≤ ρ₁`. -/
theorem theoremL (hG : NodeG) (hD : NodeD) (hS : NodeS) (hQ : NodeQ) (hX : NodeX) (hR : NodeR)
    (hK : NodeK) :
    ∃ c C ρ₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < ρ₁ ∧ ∀ (N : ℕ) (Z : Fin N → Space), HullConfig Z →
      rho0 N ≤ ρ₁ → c / rho0 N - C ≤ Stilde Z := by
  obtain ⟨cS, cB, hcS, hcB, hSb⟩ := hS
  obtain ⟨cQ, cI, hcQ, hcI, hQb⟩ := hQ
  obtain ⟨C₁, C₂, C₃, hC1, hC2, hC3, hXb⟩ := hX
  obtain ⟨cR₁, cR₂, cR₃, cR₄, hc1, hc2, hc3, hc4, hRb⟩ := hR
  obtain ⟨cD, cK, hcD, hcK, hKb⟩ := hK
  -- the scale `k₀`
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < cQ / (16 * π ^ 2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set k₀ := max 2 n with hk₀
  have hk : 2 ≤ k₀ := le_max_left _ _
  have hsk : sk k₀ ≤ cQ / (16 * π ^ 2) := by
    have : sk k₀ ≤ sk n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    exact this.trans hn.le
  have hsk' : 4 * π * (2 * π * sk k₀) ≤ cQ / 2 := by
    have := mul_le_mul_of_nonneg_left hsk (by positivity : (0 : ℝ) ≤ 8 * π ^ 2)
    have e : 8 * π ^ 2 * (cQ / (16 * π ^ 2)) = cQ / 2 := by field_simp; ring
    nlinarith
  obtain ⟨A, B, hA, hB, hkey⟩ := key_ineq hG hD hQb hC1 hC2 hC3 hXb hc1 hc2 hc3 hc4 hRb hcD hcK hKb hk
  set A' := A + 400 * cI * cS with hA'
  set B' := B + 4 * π * cD with hB'
  have hA'0 : 0 < A' := by positivity
  have hB'0 : 0 ≤ B' := by positivity
  refine ⟨min (cQ / (2 * A')) (cB * (1451 / 100) / 400), B' / A', min (1 / 100) (sk k₀),
    lt_min (by positivity) (by positivity), by positivity, lt_min (by norm_num) (sk_pos k₀),
    fun N Z hZ hρ => ?_⟩
  have hN : 0 < N := by have := hZ.1; omega
  set ρ := rho0 N with hρdef
  have hρ0 : 0 < ρ := rho0_pos hN
  have hρ1 : ρ ≤ 1 / 100 := hρ.trans (min_le_left _ _)
  have hρs : ρ ≤ sk k₀ := hρ.trans (min_le_right _ _)
  have hS0 := Stilde_nonneg Z
  have hb := card_bad_le Z
  have hC0 : 0 ≤ B' / A' := by positivity
  rcases hSb N Z hZ hρ1 (pole : Space) (norm_point pole) with h1 | h2
  · -- the shadow is small
    have hk := hkey N Z hZ hρ1 hρs
    have hsh : volume.real (shadow Z (pole : Space)) ≤ 400 * cS * ρ * Stilde Z := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ cS * ρ)
      linarith
    have hmain : cQ / 2 ≤ ρ * (A' * Stilde Z + B') := by
      have := mul_le_mul_of_nonneg_left hsh hcI
      have e : ρ * (A' * Stilde Z + B') = ρ * (A * Stilde Z + B) + cI * (400 * cS * ρ * Stilde Z) +
          4 * π * (cD * ρ) := by rw [hA', hB']; ring
      rw [e]; nlinarith
    have hc : min (cQ / (2 * A')) (cB * (1451 / 100) / 400) / ρ ≤ cQ / (2 * A') / ρ :=
      div_le_div_of_nonneg_right (min_le_left _ _) hρ0.le
    have hfin : cQ / (2 * A') / ρ - B' / A' ≤ Stilde Z := by
      have e : cQ / (2 * A') / ρ - B' / A' = (cQ / 2 - ρ * B') / (A' * ρ) := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- many bad faces
    have hNρ : (1451 / 100 : ℝ) ≤ N * ρ := by
      have h := rho0_sq N
      have ha := a_bounds.1
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have e : (N : ℝ) * ρ ^ 2 = 8 * π / √3 := by
        rw [hρdef, h]; field_simp
      have : (N : ℝ) * ρ ^ 2 ≤ N * ρ := by
        apply mul_le_mul_of_nonneg_left _ hNr.le
        nlinarith
      linarith
    have hc : min (cQ / (2 * A')) (cB * (1451 / 100) / 400) / ρ ≤ cB * (1451 / 100) / 400 / ρ :=
      div_le_div_of_nonneg_right (min_le_right _ _) hρ0.le
    have hfin : cB * (1451 / 100) / 400 / ρ ≤ Stilde Z := by
      rw [div_le_iff₀ hρ0]
      have := mul_le_mul_of_nonneg_left hNρ hcB.le
      nlinarith
    linarith

end SphericalLogEnergy.Strain.SqrtLower
