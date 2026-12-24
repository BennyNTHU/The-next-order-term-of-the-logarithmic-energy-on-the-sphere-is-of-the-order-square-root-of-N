import SqrtUpper.W.LensPrim

/-!
# Node W, one lens, part 3: the cut-off primitive and the glued pair

The primitive `S'` satisfies on `Ω = {|x| < 4D, Y₀ < Y' < Y₁}` the hypotheses of the cut-off lemma
(`W/Cutoff`) with `A = 600ρ`. With `G = χ(x/𝑤)·S'` the glued pair is
`p̃ = p₋ + ∂_x G`, `q̃ = q₋ + ∂_{Y'} G`.
-/

noncomputable section
open Complex Filter Topology

namespace Paper3.SqrtUpper.W

namespace Lens

/-! ## Partial derivatives of a `C³` function -/

theorem partial_props {G : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hG : ContDiffOn ℝ 3 G s) {e : ℂ}
    (he : ‖e‖ ≤ 1) :
    ContDiffOn ℝ 2 (fun v => fderiv ℝ G v e) s ∧ ∀ u ∈ s,
      (∀ d : ℂ, fderiv ℝ (fun v => fderiv ℝ G v e) u d = fderiv ℝ (fderiv ℝ G) u d e) ∧
      ‖fderiv ℝ (fun v => fderiv ℝ G v e) u‖ ≤ ‖iteratedFDeriv ℝ 2 G u‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun v => fderiv ℝ G v e)) u‖ ≤ ‖iteratedFDeriv ℝ 3 G u‖ := by
  have hF : ContDiffOn ℝ 2 (fderiv ℝ G) s := hG.fderiv_of_isOpen hs (by norm_num)
  set A : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e with hA
  have hAn : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    rw [one_mul, hA, ContinuousLinearMap.apply_apply]
    exact (L.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have heq : (fun v => fderiv ℝ G v e) = ⇑A ∘ fderiv ℝ G := rfl
  have hk : ∀ u ∈ s, ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k (fun v => fderiv ℝ G v e) u‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) G u‖ := fun u hu k hk => by
    rw [heq, ← norm_iteratedFDeriv_fderiv]
    refine (A.norm_iteratedFDeriv_comp_left ((hF.contDiffAt (hs.mem_nhds hu)).of_le
      (by exact_mod_cast hk)) le_rfl).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hAn
  refine ⟨A.contDiff.comp_contDiffOn hF, fun u hu => ⟨fun d => ?_, ?_, ?_⟩⟩
  · have hd := ((hF.contDiffAt (hs.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
    rw [heq, (A.hasFDerivAt.comp u hd).fderiv]
    simp [hA]
  · rw [← norm_iteratedFDeriv_one]; exact hk u hu 1 (by norm_num)
  · rw [← norm_iter_two]; exact hk u hu 2 le_rfl

theorem partial_symm {G : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hG : ContDiffOn ℝ 3 G s) {u : ℂ}
    (hu : u ∈ s) (d e : ℂ) : fderiv ℝ (fderiv ℝ G) u d e = fderiv ℝ (fderiv ℝ G) u e d :=
  (((hG.contDiffAt (hs.mem_nhds hu)).isSymmSndFDerivAt (by simp; norm_num)) d e)

/-! ## The cut-off primitive -/

/-- What the lens needs from the cut-off primitive `G`. -/
structure Glue (S : WallData) (y₀ y₁ : ℝ) (l : ℂ) (B : ℝ) (G : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 3 G (Om S y₀ y₁)
  b1 : ∀ u ∈ Om S y₀ y₁, ‖fderiv ℝ G u‖ ≤ B * S.ρ
  b2 : ∀ u ∈ Om S y₀ y₁,
    ‖iteratedFDeriv ℝ 2 G u‖ ≤ B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im)
  b3 : ∀ u ∈ Om S y₀ y₁,
    ‖iteratedFDeriv ℝ 3 G u‖ ≤ B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im ^ 2)
  left : ∀ u ∈ Om S y₀ y₁, u.re ≤ -(lensW (S.Yc y₀) (S.Yc y₁) u.im) / 8 → fderiv ℝ G u = 0
  right : ∀ u ∈ Om S y₀ y₁, lensW (S.Yc y₀) (S.Yc y₁) u.im / 8 ≤ u.re →
    fderiv ℝ G u = Ffield (S.Pl l) (S.Ql l) u

theorem exists_glue : ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : WallData) (y₀ y₁ : ℝ) (l : ℂ),
    S.CoreStep y₀ y₁ l → y₀ < y₁ → ∃ G : ℂ → ℝ, Glue S y₀ y₁ l B G := by
  obtain ⟨Cχ, hC0, hC⟩ := cutoffMul_bounds
  refine ⟨Cχ * 600, by positivity, fun S y₀ y₁ l hst hlt => ?_⟩
  obtain ⟨S', hd, hz0, hz1⟩ := prim_exists S hst hlt
  have hD := D_pos S
  have hθ := S.hθ
  have hρ := S.hρ
  have hρD := rho_eq S
  have hℓ1 := hst.2.2.1
  have hℓ2 := hst.2.2.2.1
  have hQ0 := hst.2.2.2.2.2.2
  set Y₀ := S.Yc y₀ with hY₀
  set Y₁ := S.Yc y₁ with hY₁
  have hY : Y₀ < Y₁ := by linarith
  have hsub := Om_subset_R1 S y₀ y₁
  have hPQ := fun u (hu : u ∈ R1 S y₀ y₁) => PQ_R1 S hst hlt hu
  obtain ⟨hS3, hSb⟩ := prim_regular (isOpen_Om S y₀ y₁)
    (fun u hu => (hPQ u (hsub hu)).1) (fun u hu => (hPQ u (hsub hu)).2.1)
    (fun u hu => hd u (hsub hu))
  have hF : ∀ u ∈ Om S y₀ y₁, ‖fderiv ℝ S' u‖ ≤ 321 * S.ρ := fun u hu => by
    rw [(hd u (hsub hu)).fderiv]
    have := PQ_values S hst hlt hu
    exact (norm_Ffield_le _ _ _).trans (by linarith [this.1, this.2])
  -- `|S'(0, Y)| ≤ 80ρ min(Y − Y₀, Y₁ − Y)`
  have hline : ∀ t ∈ Set.Icc Y₀ Y₁, HasDerivAt (fun t : ℝ => S' ⟨0, t⟩) (S.Ql l ⟨0, t⟩) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (⟨0, t⟩ : ℂ)) I t := by
      have : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by
        funext t; exact Cores.mk_zero_eq t
      rw [this]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
    have h2 := (hd _ (center_mem_R1 S hst ht)).comp_hasDerivAt t h1
    rwa [Ffield_apply_I] at h2
  have hw : ∀ u ∈ Om S y₀ y₁, 0 < lensW Y₀ Y₁ u.im ∧ lensW Y₀ Y₁ u.im ≤ 3.75 * S.D := by
    intro u hu
    refine ⟨lensW_pos ⟨hu.2.1, hu.2.2⟩, (lensW_le_quarter hY).trans (by linarith)⟩
  have hS0 : ∀ u ∈ Om S y₀ y₁, |u.re| ≤ lensW Y₀ Y₁ u.im →
      |S' u| ≤ 600 * S.ρ * lensW Y₀ Y₁ u.im := by
    intro u hu hx
    obtain ⟨hw0, -⟩ := hw u hu
    have ht : u.im ∈ Set.Icc Y₀ Y₁ := ⟨hu.2.1.le, hu.2.2.le⟩
    have e0 := abs_sub_le_of_deriv hline hQ0 (Set.left_mem_Icc.2 hY.le) ht
    have e1 := abs_sub_le_of_deriv hline hQ0 (Set.right_mem_Icc.2 hY.le) ht
    simp only [hz0, hz1, sub_zero] at e0 e1
    rw [abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ u.im - Y₀)] at e0
    rw [abs_of_nonpos (by linarith [ht.2] : u.im - Y₁ ≤ 0)] at e1
    have hm := min_le_two_lensW hY ht
    have e2 : |S' ⟨0, u.im⟩| ≤ 160 * S.ρ * lensW Y₀ Y₁ u.im := by
      rcases min_le_iff.1 hm with h | h
      · have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 80 * S.ρ)
        linarith
      · have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 80 * S.ρ)
        linarith
    have h0m : (⟨0, u.im⟩ : ℂ) ∈ Om S y₀ y₁ :=
      ⟨by simp; linarith, hu.2.1, hu.2.2⟩
    have e3 := lip_of_convex (convex_Om S y₀ y₁)
      (fun v hv => (hd v (hsub hv)).differentiableAt) hF h0m hu
    have hn : ‖u - ⟨0, u.im⟩‖ ≤ lensW Y₀ Y₁ u.im := by
      refine (norm_sub_mk_le _ _ _).trans ?_
      simpa using hx
    have e4 := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 321 * S.ρ)
    have : 0 ≤ S.ρ * lensW Y₀ Y₁ u.im := by positivity
    rw [abs_le] at e2 e3 ⊢
    constructor <;> linarith
  have hS1 : ∀ u ∈ Om S y₀ y₁, ‖fderiv ℝ S' u‖ ≤ 600 * S.ρ := fun u hu =>
    (hF u hu).trans (by linarith)
  have hS2 : ∀ u ∈ Om S y₀ y₁, ‖iteratedFDeriv ℝ 2 S' u‖ * lensW Y₀ Y₁ u.im ≤ 600 * S.ρ := by
    intro u hu
    obtain ⟨hw0, hw1⟩ := hw u hu
    have h := hPQ u (hsub hu)
    have hb : ‖iteratedFDeriv ℝ 2 S' u‖ ≤ 26 * S.θ :=
      (hSb u hu 1 (by norm_num)).trans (by linarith [h.2.2.2.1, h.2.2.2.2.1])
    calc _ ≤ 26 * S.θ * (3.75 * S.D) := by gcongr
      _ ≤ 600 * (S.θ * S.D) := by nlinarith [mul_pos hθ hD]
      _ = _ := by rw [← hρD]
  have hS3' : ∀ u ∈ Om S y₀ y₁, ‖iteratedFDeriv ℝ 3 S' u‖ * lensW Y₀ Y₁ u.im ^ 2 ≤
      600 * S.ρ := by
    intro u hu
    obtain ⟨hw0, hw1⟩ := hw u hu
    have h := hPQ u (hsub hu)
    have hb : ‖iteratedFDeriv ℝ 3 S' u‖ ≤ 42 * (S.θ ^ 2 / S.ρ) :=
      (hSb u hu 2 le_rfl).trans (by linarith [h.2.2.2.2.2.1, h.2.2.2.2.2.2])
    have e : S.θ ^ 2 / S.ρ * S.D ^ 2 = S.ρ := by
      rw [hρD]; field_simp
    calc _ ≤ 42 * (S.θ ^ 2 / S.ρ) * (3.75 * S.D) ^ 2 := by gcongr
      _ = 590.625 * (S.θ ^ 2 / S.ρ * S.D ^ 2) := by ring
      _ ≤ _ := by rw [e]; linarith
  obtain ⟨hG, hb⟩ := hC Y₀ Y₁ (4 * S.D) (600 * S.ρ) S' hY hS3 hS0 hS1 hS2 hS3'
  refine ⟨cutoffMul Y₀ Y₁ S', hG, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu hx => ((hb u hu).2.2.2.1 hx).2, fun u hu hx => ?_⟩
  · have := (hb u hu).1; linarith
  · rw [← mul_div_assoc, le_div_iff₀ (hw u hu).1]
    have := (hb u hu).2.1; linarith
  · rw [← mul_div_assoc, le_div_iff₀ (pow_pos (hw u hu).1 2)]
    have := (hb u hu).2.2.1; linarith
  · rw [((hb u hu).2.2.2.2 hx).2, (hd u (hsub hu)).fderiv]

/-! ## The glued pair -/

/-- `p̃ = p₋ + ∂_x G`. -/
def pt (S : WallData) (G : ℂ → ℝ) (u : ℂ) : ℝ := S.PM.p u + fderiv ℝ G u 1

/-- `q̃ = q₋ + ∂_{Y'} G`. -/
def qt (S : WallData) (G : ℂ → ℝ) (u : ℂ) : ℝ := S.PM.q u + fderiv ℝ G u I

theorem add_bounds {s : Set ℂ} (hs : IsOpen s) {f g : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f s)
    (hg : ContDiffOn ℝ 2 g s) {u : ℂ} (hu : u ∈ s) :
    fderiv ℝ (fun v => f v + g v) u = fderiv ℝ f u + fderiv ℝ g u ∧
      ‖fderiv ℝ (fderiv ℝ (fun v => f v + g v)) u‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) u‖ + ‖fderiv ℝ (fderiv ℝ g) u‖ := by
  have cf := hf.contDiffAt (hs.mem_nhds hu)
  have cg := hg.contDiffAt (hs.mem_nhds hu)
  refine ⟨(((cf.differentiableAt (by norm_num)).hasFDerivAt).add
    ((cg.differentiableAt (by norm_num)).hasFDerivAt)).fderiv, ?_⟩
  rw [← norm_iter_two, ← norm_iter_two, ← norm_iter_two,
    show (fun v => f v + g v) = f + g from rfl, iteratedFDeriv_add_apply cf cg]
  exact norm_add_le _ _

theorem pair_props (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} {B : ℝ} {G : ℂ → ℝ}
    (hst : S.CoreStep y₀ y₁ l) (hlt : y₀ < y₁) (hG : Glue S y₀ y₁ l B G) :
    ContDiffOn ℝ 2 (pt S G) (Om S y₀ y₁) ∧ ContDiffOn ℝ 2 (qt S G) (Om S y₀ y₁) ∧
    ∀ u ∈ Om S y₀ y₁,
      fderiv ℝ (pt S G) u I = fderiv ℝ (qt S G) u 1 ∧
      ‖fderiv ℝ (pt S G) u‖ ≤ 2 * S.δ + B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im) ∧
      ‖fderiv ℝ (qt S G) u‖ ≤ 4 * S.δ + B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im) ∧
      ‖fderiv ℝ (fderiv ℝ (pt S G)) u‖ ≤
        8 * S.δ' + B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im ^ 2) ∧
      ‖fderiv ℝ (fderiv ℝ (qt S G)) u‖ ≤
        13 * S.δ' + B * (S.ρ / lensW (S.Yc y₀) (S.Yc y₁) u.im ^ 2) := by
  have ho := isOpen_Om S y₀ y₁
  have hW : Om S y₀ y₁ ⊆ S.PM.W := fun u hu =>
    (mem_R1_dom S hst hlt (Om_subset_R1 S y₀ y₁ hu)).1
  have cp := S.PM.cp.mono hW
  have cq := S.PM.cq.mono hW
  obtain ⟨g1, h1⟩ := partial_props ho hG.smooth (e := 1) (by simp)
  obtain ⟨gI, hI⟩ := partial_props ho hG.smooth (e := I) (by simp)
  refine ⟨cp.add g1, cq.add gI, fun u hu => ?_⟩
  obtain ⟨p1, p2⟩ := add_bounds ho cp g1 hu
  obtain ⟨q1, q2⟩ := add_bounds ho cq gI hu
  obtain ⟨b1, b2, b3, b4⟩ := S.PM.bounds u (hW hu)
  have e2 := hG.b2 u hu
  have e3 := hG.b3 u hu
  change fderiv ℝ (fun v => S.PM.p v + fderiv ℝ G v 1) u I =
    fderiv ℝ (fun v => S.PM.q v + fderiv ℝ G v I) u 1 ∧
    ‖fderiv ℝ (fun v => S.PM.p v + fderiv ℝ G v 1) u‖ ≤ _ ∧
    ‖fderiv ℝ (fun v => S.PM.q v + fderiv ℝ G v I) u‖ ≤ _ ∧
    ‖fderiv ℝ (fderiv ℝ (fun v => S.PM.p v + fderiv ℝ G v 1)) u‖ ≤ _ ∧
    ‖fderiv ℝ (fderiv ℝ (fun v => S.PM.q v + fderiv ℝ G v I)) u‖ ≤ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [p1, q1, add_apply, add_apply, S.PM.closed u (hW hu), (h1 u hu).1, (hI u hu).1,
      partial_symm ho hG.smooth hu]
  · rw [p1]; exact (norm_add_le _ _).trans (by linarith [(h1 u hu).2.1])
  · rw [q1]; exact (norm_add_le _ _).trans (by linarith [(hI u hu).2.1])
  · linarith [(h1 u hu).2.2]
  · linarith [(hI u hu).2.2]

/-- **The shift bound** (paper: `|(y − y_{i−1}) − (Y' − Y'_{i−1})| ≤ C₅'ρ`, and at the other
end), `y = Y' + p̃(x, Y')`. -/
theorem shift_bound (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} {B : ℝ} {G : ℂ → ℝ}
    (hst : S.CoreStep y₀ y₁ l) (hlt : y₀ < y₁) (hG : Glue S y₀ y₁ l B G) {u : ℂ}
    (hu : u ∈ Om S y₀ y₁) :
    |(u.im + pt S G u - y₀) - (u.im - S.Yc y₀)| ≤ (B + 2) * S.ρ ∧
      |(y₁ - (u.im + pt S G u)) - (S.Yc y₁ - u.im)| ≤ (B + 2) * S.ρ := by
  have hD := D_pos S
  have hθ := S.hθ
  have ha : 100 * S.D ≤ S.a := S.ha
  have ha0 : 0 < S.a := by linarith
  have hδ := S.hδ
  have hδ0 := S.hδ0
  have h0 := hst.1
  have h1 := hst.2.1
  have hℓ1 := hst.2.2.1
  have hℓ2 := hst.2.2.2.1
  have huR := Om_subset_R1 S y₀ y₁ hu
  have hcv := convex_openRect (-(5 * S.D)) (5 * S.D) (S.Yc y₀ - S.D) (S.Yc y₁ + S.D)
  have hdiff : ∀ v ∈ R1 S y₀ y₁, DifferentiableAt ℝ S.PM.p v := fun v hv =>
    ((S.PM.cp.contDiffAt (S.PM.isOpen.mem_nhds (mem_R1_dom S hst hlt hv).1))).differentiableAt
      (by norm_num)
  have hbd : ∀ v ∈ R1 S y₀ y₁, ‖fderiv ℝ S.PM.p v‖ ≤ 2 * S.δ := fun v hv =>
    (S.PM.bounds v (mem_R1_dom S hst hlt hv).1).1
  have hg : |fderiv ℝ G u 1| ≤ B * S.ρ := by
    have := (fderiv ℝ G u).le_opNorm 1
    rw [norm_one, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hG.b1 u hu)
  obtain ⟨-, hc0⟩ := core_gen S.PM ha0 (y := y₀) (by linarith) (by linarith)
  obtain ⟨-, hc1⟩ := core_gen S.PM ha0 (y := y₁) (by linarith) (by linarith)
  change S.Yc y₀ + S.PM.p ⟨0, S.Yc y₀⟩ = y₀ at hc0
  change S.Yc y₁ + S.PM.p ⟨0, S.Yc y₁⟩ = y₁ at hc1
  have key : ∀ t ∈ Set.Icc (S.Yc y₀) (S.Yc y₁), |S.PM.p u - S.PM.p ⟨0, t⟩| ≤ 2 * S.ρ := by
    intro t ht
    have hl := lip_of_convex hcv hdiff hbd (center_mem_R1 S hst ht) huR
    have hn : ‖u - ⟨0, t⟩‖ ≤ 19 * S.D := by
      refine (norm_sub_mk_le _ _ _).trans ?_
      have e1 := hu.1
      have e2 : |u.im - t| ≤ 15 * S.D := by
        rw [abs_le]; constructor <;> linarith [hu.2.1, hu.2.2, ht.1, ht.2]
      rw [sub_zero]; linarith
    refine hl.trans ?_
    calc 2 * S.δ * ‖u - ⟨0, t⟩‖ ≤ 2 * (S.θ / 20) * (19 * S.D) := by gcongr
      _ ≤ 2 * (S.θ * S.D) := by nlinarith [mul_pos hθ hD]
      _ = 2 * S.ρ := by rw [← rho_eq S]
  have k0 := key _ (Set.left_mem_Icc.2 (by linarith))
  have k1 := key _ (Set.right_mem_Icc.2 (by linarith))
  unfold pt
  rw [abs_le] at hg k0 k1 ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end Lens

end Paper3.SqrtUpper.W
