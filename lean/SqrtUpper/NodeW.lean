import SqrtUpper.W.Lens

/-!
# Node W (the wall lemma: low-angle walls on great circles)

Assembly of `Paper3.SqrtUpper.NodeW` from the cores (`W/Cores.lean`) and the lens maps
(`W/Lens.lean`). With the absolute constant `K` of `exists_lens`:
`C₄ = K`, `C₀ = max K (40K/s₀)`, `C₃ = C₀ + K`,
`θ_* = min(1/1000, 1/(100C₀), s₀/(40K))`.
-/

noncomputable section
open Complex

namespace Paper3.SqrtUpper

/-- A continuous function on a preconnected set with `|f| ≥ c > 0` has a constant sign. -/
private theorem W.exists_sign {s : Set ℂ} (hs : IsPreconnected s) {f : ℂ → ℝ}
    (hf : ContinuousOn f s) {c : ℝ} (hc : 0 < c) (h : ∀ z ∈ s, c ≤ |f z|) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ z ∈ s, c ≤ ς * f z := by
  by_cases hp : ∃ z ∈ s, 0 < f z
  · obtain ⟨z₀, hz₀, hz₀p⟩ := hp
    refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
    have hpos : 0 < f z := by
      by_contra hn
      obtain ⟨x, hx, hx0⟩ := hs.intermediate_value hz hz₀ hf ⟨not_lt.1 hn, hz₀p.le⟩
      have := h x hx
      rw [hx0, abs_zero] at this
      linarith
    have := h z hz
    rw [abs_of_pos hpos] at this
    linarith
  · push Not at hp
    refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
    have := h z hz
    rw [abs_of_nonpos (hp z hz)] at this
    linarith

/-- **Node W** (the wall lemma). -/
theorem nodeW : NodeW := by
  intro s₀ hs₀
  obtain ⟨K, hK1, hK⟩ := W.Lens.exists_lens
  have hK0 : 0 < K := by linarith
  set C₀ : ℝ := max K (40 * K / s₀) with hC₀
  have hKC : K ≤ C₀ := le_max_left _ _
  have hC₀p : 0 < C₀ := by linarith
  have hC₀s : 40 * K ≤ C₀ * s₀ := by
    rw [← div_le_iff₀ hs₀]; exact le_max_right _ _
  refine ⟨min (1 / 1000) (min (1 / (100 * C₀)) (s₀ / (40 * K))), C₀ + K, K, by positivity,
    by linarith, hK1, ?_⟩
  intro ρ α θ L a δ δ' Tm Tp hρ hθ hθs hL ha hδ0 hδ hδ' hO hbd
  obtain ⟨hθ1, hθ2⟩ := le_min_iff.1 hθs
  obtain ⟨hθ2, hθ3⟩ := le_min_iff.1 hθ2
  have hD : 0 < ρ / θ := by positivity
  have ha0 : 0 < a := by linarith
  have hCθ : C₀ * θ ≤ 1 / 100 := by
    rw [le_div_iff₀ (by positivity)] at hθ2 ⊢; linarith
  have hKθ : K * θ ≤ s₀ / 40 := by
    rw [le_div_iff₀ (by positivity)] at hθ3 ⊢; linarith
  obtain ⟨O, hOo, hRO, hCm, hCp, hdet⟩ := hO
  -- the sign of `∂_y T_{+,1}`
  have hcont : ContinuousOn (fun z => (fderiv ℝ Tp z I).re) (wallRect a L) := by
    have h1 : ContinuousOn (fderiv ℝ Tp) (wallRect a L) :=
      (hCp.continuousOn_fderiv_of_isOpen hOo (by norm_num)).mono hRO
    exact Complex.continuous_re.comp_continuousOn (h1.clm_apply continuousOn_const)
  obtain ⟨ς, hς, hςbd⟩ := W.exists_sign (W.convex_wallRect a L).isPreconnected hcont
    (half_pos hθ) (fun z hz => (hbd z hz).2.2.2.1)
  -- the generating pairs
  obtain ⟨PM⟩ := W.PairOf.nonempty (η := δ) (κ := δ') ha0 hL (by linarith)
    ⟨O, hOo, hRO, hCm, fun z hz => (hdet z hz).1⟩
    (fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.1⟩)
  obtain ⟨PP⟩ := W.PairOf.nonempty (η := 4 * θ) (κ := θ ^ 2 / ρ) ha0 hL (by linarith)
    ⟨O, hOo, hRO, hCp, fun z hz => (hdet z hz).2⟩
    (fun z hz => ⟨(hbd z hz).2.2.1, (hbd z hz).2.2.2.2⟩)
  let S : W.WallData := ⟨ρ, α, θ, L, a, δ, δ', Tm, Tp, hρ, hθ, hθ1, hL, ha, hδ0, hδ, hδ', O, hOo,
    hRO, hCm, hCp, hdet, hbd, ς, hς, hςbd, PM, PP⟩
  obtain ⟨n, y, lam, hy0, hyn, hyL, hcore⟩ := W.exists_cores S
  have hlens : ∀ i, 1 ≤ i → i ≤ n → ∃ (V : Set ℂ) (T : ℂ → ℂ) (w : ℂ → ℝ),
      W.Lens.LensOut S C₀ K (y (i - 1)) (y i) (lam i) V T w := fun i h1 h2 => by
    obtain ⟨g1, -, -, g4⟩ := hcore i h1 h2
    exact hK S C₀ hKC hCθ _ _ _ g4 (by
      have : 0 < S.D := hD
      linarith)
  choose! V T w hV using hlens
  refine ⟨n, y, lam, V, T, w, hy0, hyn, hyL, fun i h1 h2 => ?_⟩
  obtain ⟨g1, g2, g3, -⟩ := hcore i h1 h2
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV i h1 h2
  refine ⟨g1, g2, g3, v1, v2, v3, v4, v5, fun z hz => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := v6 z hz
  refine ⟨k1, k2, k3, k4, k5, k6, k8, ?_, k9⟩
  have k7' : C₀ * ρ / 2 ≤ w i z := k7
  have hw : 0 < w i z := lt_of_lt_of_le (by positivity) k7'
  have e1 : K * (ρ / w i z) ≤ s₀ / 20 := by
    rw [← mul_div_assoc, div_le_iff₀ hw]
    have := mul_le_mul_of_nonneg_left k7' hs₀.le
    have := mul_le_mul_of_nonneg_right hC₀s hρ.le
    linarith
  have e2 : K * δ ≤ s₀ / 20 := by
    have := mul_le_mul_of_nonneg_left hδ hK0.le
    linarith
  linarith

end Paper3.SqrtUpper
