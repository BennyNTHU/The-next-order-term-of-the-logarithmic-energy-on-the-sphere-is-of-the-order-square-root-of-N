import SqrtUpper.W.LensBounds

/-!
# Node W, one lens, part 4: the lens map

`exists_lens`: for one step `y₀ → y₁` of the core recursion, parts 2–5 of the wall lemma with an absolute
constant `K`, for every `C₀ ≥ K` with `C₀θ ≤ 1/100`. The domain in the coordinates `(x, Y')` is the
rectangle `U = (−4D, 4D) × (Y₀ + C₀ρ, Y₁ − C₀ρ)`; `V = Φ̃(U)`, `T = Ψ̃ ∘ Φ̃⁻¹`, `w = 𝑤 ∘ im ∘ Φ̃⁻¹`.
-/

noncomputable section
open Complex Filter Topology

namespace Paper3.SqrtUpper.W

namespace Lens

/-- Parts 2–5 of the wall lemma for one lens, with `C₃ = C₀ + K`, `C₄ = K` and the lower bound
`w ≥ C₀ρ/2`. -/
def LensOut (S : WallData) (C₀ K y₀ y₁ : ℝ) (l : ℂ) (V : Set ℂ) (T : ℂ → ℂ) (w : ℂ → ℝ) : Prop :=
  IsOpen V ∧
  {z : ℂ | |z.re| < 4 * S.D ∧ (C₀ + K) * S.ρ < gapDist y₀ y₁ z.im} ⊆ V ∧
  V ⊆ {z : ℂ | |z.re| < 4 * S.D ∧ 0 < gapDist y₀ y₁ z.im} ∧
  ContDiffOn ℝ 2 T V ∧ ContDiffOn ℝ 1 w V ∧
  ∀ z ∈ V,
    LinearMap.det (fderiv ℝ T z).toLinearMap = 1 ∧
    (z.re ≤ -(w z) / 8 → T z = S.Tm z) ∧
    (w z / 8 ≤ z.re → T z = S.Tp z - l) ∧
    gapDist y₀ y₁ z.im / 3 ≤ w z ∧ w z ≤ 2 * gapDist y₀ y₁ z.im ∧
    ‖fderiv ℝ w z‖ ≤ 3 ∧ C₀ * S.ρ / 2 ≤ w z ∧
    ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * (S.ρ / w z + S.δ) ∧
    ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ K * (S.ρ / w z ^ 2 + S.δ')

/-- The rectangle `U = (−4D, 4D) × (Y₀ + C₀ρ, Y₁ − C₀ρ)`. -/
def URect (S : WallData) (C₀ y₀ y₁ : ℝ) : Set ℂ :=
  openRect (-(4 * S.D)) (4 * S.D) (S.Yc y₀ + C₀ * S.ρ) (S.Yc y₁ - C₀ * S.ρ)

theorem genΦ_re (p : ℂ → ℝ) (u : ℂ) : (genΦ p u).re = u.re := by simp [genΦ]

theorem genΦ_im (p : ℂ → ℝ) (u : ℂ) : (genΦ p u).im = u.im + p u := by simp [genΦ]

/-- Gluing on the left: where `DG = 0`, the generated map is `T₋`. -/
theorem glue_left (S : WallData) {G : ℂ → ℝ} {u : ℂ} (hu : u ∈ S.PM.W) (h : fderiv ℝ G u = 0) :
    genΨ (qt S G) u = S.Tm (genΦ (pt S G) u) := by
  obtain ⟨h1, h2⟩ := S.PM.gen u hu
  have e1 : genΦ (pt S G) u = genΦ S.PM.p u := by simp [genΦ, pt, h]
  have e2 : genΨ (qt S G) u = genΨ S.PM.q u := by simp [genΨ, qt, h]
  rw [e1, e2, h1, h2]

/-- Gluing on the right: where `DG = P_λ dx + Q_λ dY'`, the generated map is `T₊ − λ`. -/
theorem glue_right (S : WallData) {l : ℂ} {G : ℂ → ℝ} {u : ℂ}
    (hu : u + (l.im : ℂ) * I ∈ S.PP.W) (h : fderiv ℝ G u = Ffield (S.Pl l) (S.Ql l) u) :
    genΨ (qt S G) u = S.Tp (genΦ (pt S G) u) - l := by
  obtain ⟨h1, h2⟩ := S.PP.gen _ hu
  have e1 : genΦ (pt S G) u = genΦ S.PP.p (u + (l.im : ℂ) * I) := by
    unfold genΦ pt
    rw [h, Ffield_apply_one]
    unfold WallData.Pl
    apply Complex.ext <;> simp
    ring
  have e2 : genΨ (qt S G) u = genΨ S.PP.q (u + (l.im : ℂ) * I) - l := by
    unfold genΨ qt
    rw [h, Ffield_apply_I]
    unfold WallData.Ql
    apply Complex.ext <;> simp
    ring
  rw [e1, e2, h1, h2]

/-- Comparison of the two gap distances. -/
theorem gap_compare {s a b a' b' : ℝ} (h1 : |a' - a| ≤ s) (h2 : |b' - b| ≤ s) :
    |min a' b' - min a b| ≤ s := by
  have := abs_min_sub_min_le_max a' b' a b
  exact this.trans (max_le h1 h2)

theorem exists_lens : ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : WallData) (C₀ : ℝ), K ≤ C₀ → C₀ * S.θ ≤ 1 / 100 →
    ∀ (y₀ y₁ : ℝ) (l : ℂ), S.CoreStep y₀ y₁ l → y₀ < y₁ →
      ∃ (V : Set ℂ) (T : ℂ → ℂ) (w : ℂ → ℝ), LensOut S C₀ K y₀ y₁ l V T w := by
  obtain ⟨B, hB0, hB⟩ := exists_glue
  refine ⟨20 * B + 210, by linarith, fun S C₀ hKC hCθ y₀ y₁ l hst hlt => ?_⟩
  obtain ⟨G, hG⟩ := hB S y₀ y₁ l hst hlt
  obtain ⟨cp, cq, hpq⟩ := pair_props S hst hlt hG
  have hshift := fun u (hu : u ∈ Om S y₀ y₁) => shift_bound S hst hlt hG hu
  have hD := D_pos S
  have hρ := S.hρ
  have hθ := S.hθ
  have hθ1 := S.hθ1
  have hδ := S.hδ
  have hδ0 := S.hδ0
  have hℓ1 := hst.2.2.1
  have hδ'0 : 0 ≤ S.δ' := by
    have h0 : (⟨0, 0⟩ : ℂ) ∈ wallRect S.a S.L := by
      have : 0 < S.a := lt_of_lt_of_le (by have := hD; unfold WallData.D at this; positivity) S.ha
      have := S.hL
      exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    exact le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ S.Tm) ⟨0, 0⟩)) (S.hbd _ h0).2.1
  have hC₀ : 0 < C₀ := by linarith
  have hCρ : C₀ * S.ρ ≤ 0.01 * S.D := by
    rw [rho_eq S]
    calc C₀ * (S.θ * S.D) = C₀ * S.θ * S.D := by ring
      _ ≤ _ := by nlinarith
  have hCρ0 : 0 < C₀ * S.ρ := by positivity
  have hBρ : (B + 2) * S.ρ ≤ C₀ * S.ρ / 10 := by
    have : (B + 2) * 10 ≤ C₀ := by linarith
    nlinarith
  set Y₀ := S.Yc y₀ with hY₀
  set Y₁ := S.Yc y₁ with hY₁
  have hY : Y₀ < Y₁ := by linarith
  set U := URect S C₀ y₀ y₁ with hU
  have hUo : IsOpen U := isOpen_openRect _ _ _ _
  have hUc : Convex ℝ U := convex_openRect _ _ _ _
  have hUm : U ⊆ Om S y₀ y₁ := by
    rintro u ⟨h1, h2, h3, h4⟩
    exact ⟨abs_lt.2 ⟨h1, h2⟩, by linarith, by linarith⟩
  -- the width on `U`
  have hwU : ∀ u ∈ U, C₀ * S.ρ / 2 ≤ lensW Y₀ Y₁ u.im ∧
      C₀ * S.ρ ≤ min (u.im - Y₀) (Y₁ - u.im) ∧
      min (u.im - Y₀) (Y₁ - u.im) ≤ 2 * lensW Y₀ Y₁ u.im ∧
      lensW Y₀ Y₁ u.im ≤ min (u.im - Y₀) (Y₁ - u.im) := by
    intro u hu
    have hm := min_le_two_lensW hY (Y := u.im) ⟨(hUm hu).2.1.le, (hUm hu).2.2.le⟩
    have hm2 : C₀ * S.ρ ≤ min (u.im - Y₀) (Y₁ - u.im) :=
      le_min (by linarith [hu.2.2.1]) (by linarith [hu.2.2.2])
    exact ⟨by linarith, hm2, hm, lensW_le_min hY⟩
  have hratio : ∀ u ∈ U, B * (S.ρ / lensW Y₀ Y₁ u.im) ≤ 1 / 10 := by
    intro u hu
    have h := (hwU u hu).1
    have h0 : 0 < lensW Y₀ Y₁ u.im := by linarith
    rw [← mul_div_assoc, div_le_iff₀ h0]
    have : 20 * B * S.ρ ≤ C₀ * S.ρ := by gcongr; linarith
    linarith
  obtain ⟨Ψ, hVo, hΨl, hΨr, hΨ2, hΨn, hT2, hT⟩ := generated_map hUo hUc (cp.mono hUm)
    (cq.mono hUm) (fun u hu => (hpq u (hUm hu)).1) (fun u hu => by
      obtain ⟨-, h1, h2, -, -⟩ := hpq u (hUm hu)
      have := hratio u hu
      constructor <;> linarith)
  -- the gap of `Φ̃(u)` against the gap of `u`
  have hgap : ∀ u ∈ Om S y₀ y₁,
      |gapDist y₀ y₁ (genΦ (pt S G) u).im - min (u.im - Y₀) (Y₁ - u.im)| ≤ (B + 2) * S.ρ := by
    intro u hu
    rw [genΦ_im]
    exact gap_compare (hshift u hu).1 (hshift u hu).2
  refine ⟨genΦ (pt S G) '' U, genΨ (qt S G) ∘ Ψ, fun z => lensW Y₀ Y₁ (Ψ z).im, hVo, ?_, ?_, hT2,
    ?_, ?_⟩
  · -- part 2, first inclusion: intermediate value theorem
    rintro z ⟨hzx, hzg⟩
    have hg1 := hzg.trans_le (min_le_left _ _)
    have hg2 := hzg.trans_le (min_le_right _ _)
    have hKρ : (B + 2) * S.ρ < (20 * B + 210) * S.ρ :=
      mul_lt_mul_of_pos_right (by linarith) hρ
    have hab : Y₀ + C₀ * S.ρ ≤ Y₁ - C₀ * S.ρ := by linarith
    have hin : ∀ t ∈ Set.Icc (Y₀ + C₀ * S.ρ) (Y₁ - C₀ * S.ρ),
        (⟨z.re, t⟩ : ℂ) ∈ Om S y₀ y₁ := fun t ht =>
      ⟨hzx, by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩
    have hcont : ContinuousOn (fun t : ℝ => t + pt S G ⟨z.re, t⟩)
        (Set.Icc (Y₀ + C₀ * S.ρ) (Y₁ - C₀ * S.ρ)) := by
      refine continuousOn_id.add (cp.continuousOn.comp ?_ hin)
      exact (continuous_mk_prod.comp (by fun_prop : Continuous fun t : ℝ => (z.re, t))).continuousOn
    have s1 := (hshift _ (hin _ (Set.left_mem_Icc.2 hab))).1
    have s2 := (hshift _ (hin _ (Set.right_mem_Icc.2 hab))).2
    simp only [abs_le] at s1 s2
    have hlo : Y₀ + C₀ * S.ρ + pt S G ⟨z.re, Y₀ + C₀ * S.ρ⟩ < z.im := by linarith [s1.2]
    have hhi : z.im < Y₁ - C₀ * S.ρ + pt S G ⟨z.re, Y₁ - C₀ * S.ρ⟩ := by linarith [s2.2]
    obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo hab hcont ⟨hlo, hhi⟩
    refine ⟨⟨z.re, t⟩, ⟨(abs_lt.1 hzx).1, (abs_lt.1 hzx).2, ht.1, ht.2⟩, ?_⟩
    apply Complex.ext
    · rw [genΦ_re]
    · rw [genΦ_im]; exact hte
  · -- part 2, second inclusion
    rintro z ⟨u, hu, rfl⟩
    have h := hgap u (hUm hu)
    have h2 := (hwU u hu).2.1
    refine ⟨by rw [genΦ_re]; exact (hUm hu).1, ?_⟩
    rw [abs_le] at h
    linarith [h.1]
  · -- `w` is `C¹`
    exact (contDiff_lensW.comp Complex.imCLM.contDiff).comp_contDiffOn (hΨ2.of_le (by norm_num))
  · intro z hz
    obtain ⟨hu, hzu⟩ := hΨr z hz
    obtain ⟨hdet, hT1, hT2'⟩ := hT z hz
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ z) z :=
      ((hΨ2.contDiffAt (hVo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hΨb := hΨn z hz
    set u := Ψ z with hu_def
    have huO := hUm hu
    obtain ⟨w1, w2, w3, w4⟩ := hwU u hu
    have hw0 : 0 < lensW Y₀ Y₁ u.im := by linarith
    have hre : z.re = u.re := by rw [← hzu, genΦ_re]
    obtain ⟨hWm, hWp⟩ := mem_R1_dom S hst hlt (Om_subset_R1 S y₀ y₁ huO)
    obtain ⟨-, b1, b2, b3, b4⟩ := hpq u huO
    have hg := hgap u huO
    rw [hzu, abs_le] at hg
    refine ⟨hdet, fun hx => ?_, fun hx => ?_, ?_, ?_, ?_, w1, ?_, ?_⟩
    · have := glue_left S hWm (hG.left u huO (by rw [← hre]; exact hx))
      rwa [hzu] at this
    · have := glue_right S hWp (hG.right u huO (by rw [← hre]; exact hx))
      rwa [hzu] at this
    · change _ ≤ lensW Y₀ Y₁ u.im; linarith [hg.2]
    · change lensW Y₀ Y₁ u.im ≤ _; linarith [hg.1]
    · have hd : HasFDerivAt (lensW Y₀ Y₁ ∘ ⇑Complex.imCLM ∘ Ψ) _ z :=
        (hasDerivAt_lensW Y₀ Y₁ u.im).comp_hasFDerivAt z (Complex.imCLM.hasFDerivAt.comp z hΨd)
      change ‖fderiv ℝ (lensW Y₀ Y₁ ∘ ⇑Complex.imCLM ∘ Ψ) z‖ ≤ 3
      rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
      have h1 := abs_deriv_lensW_le hY (Y := u.im) ⟨huO.2.1.le, huO.2.2.le⟩
      have h2 : ‖Complex.imCLM.comp (fderiv ℝ Ψ z)‖ ≤ 1 * 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul Complex.imCLM_norm.le hΨb (norm_nonneg _) zero_le_one)
      calc _ ≤ 1 * (1 * 2 : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ ≤ 3 := by norm_num
    · change _ ≤ (20 * B + 210) * (S.ρ / lensW Y₀ Y₁ u.im + S.δ)
      have hr : 0 ≤ S.ρ / lensW Y₀ Y₁ u.im := by positivity
      have : 0 ≤ B * S.δ := by positivity
      have : 0 ≤ B * (S.ρ / lensW Y₀ Y₁ u.im) := by positivity
      refine hT1.trans ?_
      nlinarith
    · change _ ≤ (20 * B + 210) * (S.ρ / lensW Y₀ Y₁ u.im ^ 2 + S.δ')
      have hr : 0 ≤ S.ρ / lensW Y₀ Y₁ u.im ^ 2 := by positivity
      have : 0 ≤ B * S.δ' := by positivity
      have : 0 ≤ B * (S.ρ / lensW Y₀ Y₁ u.im ^ 2) := by positivity
      refine hT2'.trans ?_
      nlinarith

end Lens

end Paper3.SqrtUpper.W
