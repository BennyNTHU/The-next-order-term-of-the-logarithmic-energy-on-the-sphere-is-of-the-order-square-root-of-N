import SqrtUpper.W.Cores
import SqrtUpper.W.Cutoff
import SqrtUpper.W.Primitive

/-!
# Node W, one lens, part 1: domains and the coefficients `P_λ, Q_λ`

For one step `y₀ → y₁` of the core recursion with lattice vector `λ`, the rectangle
`R₁ = (−5D, 5D) × (Y₀ − D, Y₁ + D)` lies in the domain of the pair of `T₋`, and its translate by
`i λ₂` in the domain of the pair of `T₊`. On `R₁` the coefficients `P_λ, Q_λ` are `C²`, closed,
with `‖DP‖ ≤ 9θ`, `‖DQ‖ ≤ 17θ`, `‖D²P‖ ≤ 16θ²/ρ`, `‖D²Q‖ ≤ 26θ²/ρ`.
-/

noncomputable section
open Complex Filter Topology

namespace Paper3.SqrtUpper.W

namespace Lens

/-! ## Generic helpers -/

theorem convex_openRect (a b c d : ℝ) : Convex ℝ (openRect a b c d) := by
  have h : openRect a b c d =
      Complex.reCLM ⁻¹' Set.Ioo a b ∩ Complex.imCLM ⁻¹' Set.Ioo c d := by
    ext z; simp [openRect, and_assoc]
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).inter
    ((convex_Ioo _ _).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ))

theorem norm_iter_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (u : E) :
    ‖iteratedFDeriv ℝ 2 f u‖ = ‖fderiv ℝ (fderiv ℝ f) u‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

theorem norm_sub_mk_le (x y : ℝ) (u : ℂ) :
    ‖u - (⟨x, y⟩ : ℂ)‖ ≤ |u.re - x| + |u.im - y| :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq (by simp))

/-- Mean value inequality on a convex open set for a real function. -/
theorem lip_of_convex {s : Set ℂ} (hs : Convex ℝ s) {f : ℂ → ℝ} {C : ℝ}
    (hd : ∀ u ∈ s, DifferentiableAt ℝ f u) (hb : ∀ u ∈ s, ‖fderiv ℝ f u‖ ≤ C)
    {u v : ℂ} (hu : u ∈ s) (hv : v ∈ s) : |f v - f u| ≤ C * ‖v - u‖ := by
  have := hs.norm_image_sub_le_of_norm_fderiv_le hd hb hu hv
  simpa [Real.norm_eq_abs] using this

/-- The general form of `Cores.mem_W` (any `|x| ≤ a/2`). -/
theorem memW {T : ℂ → ℂ} {a L η κ : ℝ} (P : PairOf T a L η κ) {O : Set ℂ} (hO : IsOpen O)
    (hRO : wallRect a L ⊆ O) (hT : ContDiffOn ℝ 2 T O)
    (hbd : ∀ z ∈ wallRect a L, ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η)
    (hη : η ≤ 1 / 250) (ha : 0 < a) {y₀ x s : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ ≤ L)
    (hx : |x| ≤ a / 2) (hs : |s - (T ⟨0, y₀⟩).im| ≤ 0.49 * a) : (⟨x, s⟩ : ℂ) ∈ P.W := by
  have hmem : ∀ t, -a ≤ t → t ≤ L + a → (⟨0, t⟩ : ℂ) ∈ wallRect a L := fun t h1 h2 =>
    ⟨by simp [ha.le], h1, h2⟩
  have hdiff : ∀ z ∈ wallRect a L, HasFDerivAt (fun z => T z - z)
      (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ) z := fun z hz =>
    ((hT.contDiffAt (hO.mem_nhds (hRO hz))).differentiableAt (by norm_num)).hasFDerivAt.sub
      (hasFDerivAt_id z)
  have hlip : ∀ t₁ t₂, -a ≤ t₁ → t₁ ≤ L + a → -a ≤ t₂ → t₂ ≤ L + a →
      |(T ⟨0, t₂⟩).im - (T ⟨0, t₁⟩).im - (t₂ - t₁)| ≤ η * |t₂ - t₁| := by
    intro t₁ t₂ a1 b1 a2 b2
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z => T z - z) (C := η)
      (fun z hz => (hdiff z hz).differentiableAt)
      (fun z hz => by rw [(hdiff z hz).fderiv]; exact hbd z hz)
      (convex_wallRect a L) (hmem t₁ a1 b1) (hmem t₂ a2 b2)
    have him := Complex.abs_im_le_norm ((T ⟨0, t₂⟩ - ⟨0, t₂⟩) - (T ⟨0, t₁⟩ - ⟨0, t₁⟩))
    have hn : ‖(⟨0, t₂⟩ : ℂ) - ⟨0, t₁⟩‖ = |t₂ - t₁| := by
      rw [← Cores.norm_mk_zero]; congr 1; apply Complex.ext <;> simp
    rw [hn] at this
    simp only [Complex.sub_im] at him
    calc |(T ⟨0, t₂⟩).im - (T ⟨0, t₁⟩).im - (t₂ - t₁)|
        = |(T ⟨0, t₂⟩).im - t₂ - ((T ⟨0, t₁⟩).im - t₁)| := by ring_nf
      _ ≤ _ := him.trans this
  have hup := hlip y₀ (L + a / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hlo := hlip y₀ (-(a / 2)) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L + a / 2 - y₀)] at hup
  rw [abs_of_nonpos (by linarith : -(a / 2) - y₀ ≤ 0)] at hlo
  rw [abs_le] at hup hlo hs
  have e1 := mul_le_mul_of_nonneg_right hη (by linarith : (0 : ℝ) ≤ L + a / 2 - y₀)
  have e2 := mul_le_mul_of_nonneg_right hη (by linarith : (0 : ℝ) ≤ -(-(a / 2) - y₀))
  apply P.dom x s hx
  · nlinarith
  · nlinarith

/-! ## The function `v ↦ f(v + c) + k − g(v)` -/

theorem shift_contDiffAt {f g : ℂ → ℝ} {c u : ℂ} {k : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (u + c)) (hg : ContDiffAt ℝ n g u) :
    ContDiffAt ℝ n (fun v => f (v + c) + k - g v) u := by
  have h1 : ContDiffAt ℝ n (fun v => f (v + c)) u :=
    hf.comp u (contDiffAt_id.add contDiffAt_const)
  exact (h1.add contDiffAt_const).sub hg

theorem shift_hasFDerivAt {f g : ℂ → ℝ} {c u : ℂ} {k : ℝ}
    (hf : DifferentiableAt ℝ f (u + c)) (hg : DifferentiableAt ℝ g u) :
    HasFDerivAt (fun v => f (v + c) + k - g v) (fderiv ℝ f (u + c) - fderiv ℝ g u) u := by
  have h1 : HasFDerivAt (fun v => f (v + c)) (fderiv ℝ f (u + c)) u :=
    (hasFDerivAt_comp_add_right c).2 hf.hasFDerivAt
  exact (h1.add_const k).sub hg.hasFDerivAt

theorem shift_iter_le {f g : ℂ → ℝ} {c u : ℂ} {k : ℝ} {i : ℕ} (hi : i ≠ 0)
    (hf : ContDiffAt ℝ i f (u + c)) (hg : ContDiffAt ℝ i g u) :
    ‖iteratedFDeriv ℝ i (fun v => f (v + c) + k - g v) u‖ ≤
      ‖iteratedFDeriv ℝ i f (u + c)‖ + ‖iteratedFDeriv ℝ i g u‖ := by
  have h1 : ContDiffAt ℝ i (fun v => f (v + c)) u :=
    hf.comp u (contDiffAt_id.add contDiffAt_const)
  have h2 : ContDiffAt ℝ i ((fun v => f (v + c)) + fun _ => k) u := h1.add contDiffAt_const
  have e : (fun v => f (v + c) + k - g v) = ((fun v => f (v + c)) + fun _ => k) - g := rfl
  rw [e, iteratedFDeriv_sub_apply h2 hg,
    iteratedFDeriv_add_apply h1 contDiffAt_const, iteratedFDeriv_const_of_ne hi,
    iteratedFDeriv_comp_add_right]
  simp only [Pi.zero_apply, add_zero]
  exact norm_sub_le _ _

/-! ## The setting of one lens -/

/-- The rectangle `R₁ = (−5D, 5D) × (Y₀ − D, Y₁ + D)`. -/
def R1 (S : WallData) (y₀ y₁ : ℝ) : Set ℂ :=
  openRect (-(5 * S.D)) (5 * S.D) (S.Yc y₀ - S.D) (S.Yc y₁ + S.D)

/-- The strip `Ω = {|x| < 4D, Y₀ < Y < Y₁}`. -/
def Om (S : WallData) (y₀ y₁ : ℝ) : Set ℂ := lensStrip (S.Yc y₀) (S.Yc y₁) (4 * S.D)

theorem D_pos (S : WallData) : 0 < S.D := div_pos S.hρ S.hθ

theorem rho_eq (S : WallData) : S.ρ = S.θ * S.D := by
  unfold WallData.D; field_simp [S.hθ.ne']

theorem Om_subset_R1 (S : WallData) (y₀ y₁ : ℝ) : Om S y₀ y₁ ⊆ R1 S y₀ y₁ := by
  intro u hu
  have hD := D_pos S
  obtain ⟨h1, h2, h3⟩ := hu
  rw [abs_lt] at h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem isOpen_Om (S : WallData) (y₀ y₁ : ℝ) : IsOpen (Om S y₀ y₁) := isOpen_lensStrip _ _ _

theorem mem_R1_dom (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} (hst : S.CoreStep y₀ y₁ l)
    (hlt : y₀ < y₁) {u : ℂ} (hu : u ∈ R1 S y₀ y₁) :
    u ∈ S.PM.W ∧ u + (l.im : ℂ) * I ∈ S.PP.W := by
  obtain ⟨h0, h1, -, h15, hlim, -, -⟩ := hst
  have hD := D_pos S
  have ha : 100 * S.D ≤ S.a := S.ha
  have ha0 : 0 < S.a := by linarith
  have hθ1 := S.hθ1
  have hθ := S.hθ
  have hδ := S.hδ
  have hρ : S.ρ ≤ S.D := by rw [rho_eq S]; nlinarith
  obtain ⟨r1, r2, r3, r4⟩ := hu
  have hx : |u.re| ≤ S.a / 2 := by rw [abs_le]; constructor <;> linarith
  have hy0L : y₀ ≤ S.L := by linarith
  have hYc : S.Yc y₀ = (S.Tm ⟨0, y₀⟩).im := rfl
  refine ⟨?_, ?_⟩
  · have := memW S.PM S.hO S.hRO S.hCm (fun z hz => (S.hbd z hz).1) (by linarith) ha0 h0 hy0L
      hx (s := u.im) (by rw [← hYc, abs_le]; constructor <;> linarith)
    simpa using this
  · have := memW S.PP S.hO S.hRO S.hCp (fun z hz => (S.hbd z hz).2.2.1) (by linarith) ha0 h0
      hy0L hx (s := u.im + l.im) (by
        rw [Complex.sub_im, ← hYc] at hlim
        rw [abs_le] at hlim ⊢; constructor <;> linarith)
    have e : (⟨u.re, u.im + l.im⟩ : ℂ) = u + (l.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rwa [e] at this

/-! ## The coefficients `P_λ`, `Q_λ` on `R₁` -/

theorem Pl_eq (S : WallData) (l : ℂ) :
    S.Pl l = fun v => S.PP.p (v + (l.im : ℂ) * I) + l.im - S.PM.p v := rfl

theorem Ql_eq (S : WallData) (l : ℂ) :
    S.Ql l = fun v => S.PP.q (v + (l.im : ℂ) * I) + (-l.re) - S.PM.q v := by
  funext v; unfold WallData.Ql; ring

theorem PQ_R1 (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} (hst : S.CoreStep y₀ y₁ l)
    (hlt : y₀ < y₁) {u : ℂ} (hu : u ∈ R1 S y₀ y₁) :
    ContDiffAt ℝ 2 (S.Pl l) u ∧ ContDiffAt ℝ 2 (S.Ql l) u ∧
      fderiv ℝ (S.Pl l) u I = fderiv ℝ (S.Ql l) u 1 ∧
      ‖iteratedFDeriv ℝ 1 (S.Pl l) u‖ ≤ 9 * S.θ ∧
      ‖iteratedFDeriv ℝ 1 (S.Ql l) u‖ ≤ 17 * S.θ ∧
      ‖iteratedFDeriv ℝ 2 (S.Pl l) u‖ ≤ 16 * (S.θ ^ 2 / S.ρ) ∧
      ‖iteratedFDeriv ℝ 2 (S.Ql l) u‖ ≤ 26 * (S.θ ^ 2 / S.ρ) := by
  obtain ⟨hm, hp⟩ := mem_R1_dom S hst hlt hu
  set c : ℂ := (l.im : ℂ) * I
  have cpm := S.PM.cp.contDiffAt (S.PM.isOpen.mem_nhds hm)
  have cqm := S.PM.cq.contDiffAt (S.PM.isOpen.mem_nhds hm)
  have cpp := S.PP.cp.contDiffAt (S.PP.isOpen.mem_nhds hp)
  have cqp := S.PP.cq.contDiffAt (S.PP.isOpen.mem_nhds hp)
  have bm := S.PM.bounds u hm
  have bp := S.PP.bounds _ hp
  have hδ := S.hδ
  have hδ' := S.hδ'
  have hθ := S.hθ
  have hcP : ContDiffAt ℝ 2 (S.Pl l) u := by rw [Pl_eq]; exact shift_contDiffAt cpp cpm
  have hcQ : ContDiffAt ℝ 2 (S.Ql l) u := by rw [Ql_eq]; exact shift_contDiffAt cqp cqm
  refine ⟨hcP, hcQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pl_eq, Ql_eq, (shift_hasFDerivAt (cpp.differentiableAt (by norm_num))
      (cpm.differentiableAt (by norm_num))).fderiv,
      (shift_hasFDerivAt (cqp.differentiableAt (by norm_num))
      (cqm.differentiableAt (by norm_num))).fderiv]
    simp only [sub_apply]
    rw [S.PM.closed u hm, S.PP.closed _ hp]
  · rw [Pl_eq]
    refine (shift_iter_le one_ne_zero (cpp.of_le (by norm_num)) (cpm.of_le (by norm_num))).trans ?_
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
    linarith [bm.1, bp.1]
  · rw [Ql_eq]
    refine (shift_iter_le one_ne_zero (cqp.of_le (by norm_num)) (cqm.of_le (by norm_num))).trans ?_
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
    linarith [bm.2.1, bp.2.1]
  · rw [Pl_eq]
    refine (shift_iter_le two_ne_zero cpp cpm).trans ?_
    rw [norm_iter_two, norm_iter_two]
    linarith [bm.2.2.1, bp.2.2.1]
  · rw [Ql_eq]
    refine (shift_iter_le two_ne_zero cqp cqm).trans ?_
    rw [norm_iter_two, norm_iter_two]
    linarith [bm.2.2.2, bp.2.2.2]

end Lens

end Paper3.SqrtUpper.W
