import SqrtUpper.W.LensBasic

/-!
# Node W, one lens, part 2: the primitive `S'` of `P_λ dx + Q_λ dY'`

On `R₁` the closed form `P_λ dx + Q_λ dY'` has a primitive `S'` (`W/Primitive`) with
`S'(0, Y₀) = S'(0, Y₁) = 0`; on the strip `Ω = {|x| < 4D, Y₀ < Y' < Y₁}` it satisfies the
hypotheses of the cut-off lemma (`W/Cutoff`) with `A = 600ρ`.
-/

noncomputable section
open Complex Filter Topology

namespace Paper3.SqrtUpper.W

namespace Lens

/-- The core identity `Y + p(0, Y) = y` for `Y = im T(0, y)`. -/
theorem core_gen {T : ℂ → ℂ} {a L η κ : ℝ} (P : PairOf T a L η κ) (ha : 0 < a) {y : ℝ}
    (hy : -a < y) (hy' : y < L + a) :
    (⟨0, (T ⟨0, y⟩).im⟩ : ℂ) ∈ P.W ∧ (T ⟨0, y⟩).im + P.p ⟨0, (T ⟨0, y⟩).im⟩ = y := by
  have hv : (⟨0, y⟩ : ℂ) ∈ wallRectInt a L := ⟨by simp [ha], hy, hy'⟩
  obtain ⟨hu, hΨ⟩ := P.mem_of _ hv
  have hu' : (⟨0, (T ⟨0, y⟩).im⟩ : ℂ) ∈ P.W := hu
  have hΨ' : P.Ψ ⟨0, (T ⟨0, y⟩).im⟩ = ⟨0, y⟩ := hΨ
  refine ⟨hu', ?_⟩
  have h := (P.gen _ hu').1
  rw [hΨ'] at h
  have := congrArg Complex.im h
  simpa [genΦ] using this

theorem convex_Om (S : WallData) (y₀ y₁ : ℝ) : Convex ℝ (Om S y₀ y₁) := by
  have h : Om S y₀ y₁ = openRect (-(4 * S.D)) (4 * S.D) (S.Yc y₀) (S.Yc y₁) := by
    ext z; simp [Om, lensStrip, openRect, abs_lt, and_assoc]
  rw [h]; exact convex_openRect _ _ _ _

theorem abs_sub_le_of_deriv {g g' : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s) (hb : ∀ s ∈ Set.Icc a b, |g' s| ≤ C)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) : |g t - g s| ≤ C * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := C)
    (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by rw [(hd x hx).deriv, Real.norm_eq_abs]; exact hb x hx)
    (convex_Icc a b) hs ht
  simpa [Real.norm_eq_abs] using this

/-- The map `t ↦ t • L`. -/
def smulR (L : ℂ →L[ℝ] ℝ) : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight L

theorem smulR_apply (L : ℂ →L[ℝ] ℝ) (t : ℝ) : smulR L t = t • L := by
  simp [smulR]

theorem norm_smulR_le {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) : ‖smulR L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
  rw [smulR_apply, norm_smul, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hL

/-- The derivative field `F = P • re + Q • im`. -/
def Ffield (P Q : ℂ → ℝ) (u : ℂ) : ℂ →L[ℝ] ℝ := P u • Complex.reCLM + Q u • Complex.imCLM

theorem Ffield_eq (P Q : ℂ → ℝ) :
    Ffield P Q = (⇑(smulR Complex.reCLM) ∘ P) + (⇑(smulR Complex.imCLM) ∘ Q) := by
  funext u; simp [Ffield, smulR_apply]

theorem norm_Ffield_le (P Q : ℂ → ℝ) (u : ℂ) : ‖Ffield P Q u‖ ≤ |P u| + |Q u| := by
  unfold Ffield
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.reCLM_norm, Complex.imCLM_norm, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one]

theorem Ffield_apply_one (P Q : ℂ → ℝ) (u : ℂ) : Ffield P Q u 1 = P u := by
  simp [Ffield]

theorem Ffield_apply_I (P Q : ℂ → ℝ) (u : ℂ) : Ffield P Q u I = Q u := by
  simp [Ffield]

theorem iter_Ffield_le {P Q : ℂ → ℝ} {u : ℂ} {k : ℕ} (hP : ContDiffAt ℝ k P u)
    (hQ : ContDiffAt ℝ k Q u) :
    ‖iteratedFDeriv ℝ k (Ffield P Q) u‖ ≤
      ‖iteratedFDeriv ℝ k P u‖ + ‖iteratedFDeriv ℝ k Q u‖ := by
  have h1 : ContDiffAt ℝ k (⇑(smulR Complex.reCLM) ∘ P) u :=
    (smulR Complex.reCLM).contDiff.contDiffAt.comp u hP
  have h2 : ContDiffAt ℝ k (⇑(smulR Complex.imCLM) ∘ Q) u :=
    (smulR Complex.imCLM).contDiff.contDiffAt.comp u hQ
  rw [Ffield_eq, iteratedFDeriv_add_apply h1 h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((smulR Complex.reCLM).norm_iteratedFDeriv_comp_left hP le_rfl).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_smulR_le Complex.reCLM_norm.le)
  · refine ((smulR Complex.imCLM).norm_iteratedFDeriv_comp_left hQ le_rfl).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_smulR_le Complex.imCLM_norm.le)

/-- A function with derivative field `F = P • re + Q • im` (with `P, Q` of class `C²`) on an open
set is `C³` there, and `‖D^{k+1} S‖ ≤ ‖D^k P‖ + ‖D^k Q‖`. -/
theorem prim_regular {s : Set ℂ} (hs : IsOpen s) {P Q S' : ℂ → ℝ}
    (hP : ∀ u ∈ s, ContDiffAt ℝ 2 P u) (hQ : ∀ u ∈ s, ContDiffAt ℝ 2 Q u)
    (hd : ∀ u ∈ s, HasFDerivAt S' (Ffield P Q u) u) :
    ContDiffOn ℝ 3 S' s ∧ ∀ u ∈ s, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ (k + 1) S' u‖ ≤ ‖iteratedFDeriv ℝ k P u‖ + ‖iteratedFDeriv ℝ k Q u‖ := by
  have hF : ContDiffOn ℝ 2 (Ffield P Q) s := by
    rw [Ffield_eq]
    exact ((smulR Complex.reCLM).contDiff.comp_contDiffOn
      (fun u hu => (hP u hu).contDiffWithinAt)).add
      ((smulR Complex.imCLM).contDiff.comp_contDiffOn (fun u hu => (hQ u hu).contDiffWithinAt))
  have hev : ∀ u ∈ s, fderiv ℝ S' =ᶠ[𝓝 u] Ffield P Q := fun u hu => by
    filter_upwards [hs.mem_nhds hu] with v hv
    exact (hd v hv).fderiv
  refine ⟨?_, fun u hu k hk => ?_⟩
  · rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hF.congr fun u hu => (hd u hu).fderiv
  · rw [← norm_iteratedFDeriv_fderiv, ((hev u hu).iteratedFDeriv ℝ k).eq_of_nhds]
    exact iter_Ffield_le ((hP u hu).of_le (by exact_mod_cast hk))
      ((hQ u hu).of_le (by exact_mod_cast hk))

/-! ## The primitive on `R₁` -/

theorem center_mem_R1 (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} (_hst : S.CoreStep y₀ y₁ l)
    {t : ℝ} (ht : t ∈ Set.Icc (S.Yc y₀) (S.Yc y₁)) : (⟨0, t⟩ : ℂ) ∈ R1 S y₀ y₁ := by
  have hD := D_pos S
  exact ⟨by simp; linarith, by simp; linarith, by simp; linarith [ht.1], by simp; linarith [ht.2]⟩

theorem prim_exists (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} (hst : S.CoreStep y₀ y₁ l)
    (hlt : y₀ < y₁) : ∃ S' : ℂ → ℝ,
      (∀ u ∈ R1 S y₀ y₁, HasFDerivAt S' (Ffield (S.Pl l) (S.Ql l) u) u) ∧
      S' ⟨0, S.Yc y₀⟩ = 0 ∧ S' ⟨0, S.Yc y₁⟩ = 0 := by
  have hD := D_pos S
  have hℓ := hst.2.2.1
  have hu₀ : (⟨0, S.Yc y₀⟩ : ℂ) ∈ R1 S y₀ y₁ := center_mem_R1 S hst ⟨le_rfl, by linarith⟩
  have hc := fun u (hu : u ∈ R1 S y₀ y₁) => PQ_R1 S hst hlt hu
  obtain ⟨S', h0, hd⟩ := exists_primitive_openRect hu₀
    (fun u hu => ((hc u hu).1.of_le (by norm_num)).contDiffWithinAt)
    (fun u hu => ((hc u hu).2.1.of_le (by norm_num)).contDiffWithinAt)
    (fun u hu => (hc u hu).2.2.1)
  refine ⟨S', hd, ?_, ?_⟩
  · have := h0 (S.Yc y₀) ⟨by linarith, by linarith⟩
    simpa using this
  · have := h0 (S.Yc y₁) ⟨by linarith, by linarith⟩
    simp only at this
    rw [this]
    exact hst.2.2.2.2.2.1

/-! ## Bounds on the strip `Ω` -/

theorem PQ_values (S : WallData) {y₀ y₁ : ℝ} {l : ℂ} (hst : S.CoreStep y₀ y₁ l)
    (hlt : y₀ < y₁) {u : ℂ} (hu : u ∈ Om S y₀ y₁) :
    |S.Pl l u| ≤ 173 * S.ρ ∧ |S.Ql l u| ≤ 148 * S.ρ := by
  have hD := D_pos S
  have hθ := S.hθ
  have hθ1 := S.hθ1
  have hρ := S.hρ
  have hρD := rho_eq S
  have ha : 100 * S.D ≤ S.a := S.ha
  have ha0 : 0 < S.a := by linarith
  obtain ⟨h0, h1, hℓ1, hℓ2, hlim, hint, hQb⟩ := hst
  have hst' : S.CoreStep y₀ y₁ l := ⟨h0, h1, hℓ1, hℓ2, hlim, hint, hQb⟩
  have hc := fun v (hv : v ∈ R1 S y₀ y₁) => PQ_R1 S hst' hlt hv
  have hcv := convex_openRect (-(5 * S.D)) (5 * S.D) (S.Yc y₀ - S.D) (S.Yc y₁ + S.D)
  have huR := Om_subset_R1 S y₀ y₁ hu
  obtain ⟨hx, hy0, hy1⟩ := hu
  set Y₀ := S.Yc y₀ with hY₀
  set Y₁ := S.Yc y₁
  have hx' := abs_lt.1 hx
  constructor
  · -- the value at `(0, Y₀)`
    obtain ⟨hwp, hpp⟩ := core_gen S.PP ha0 (y := y₀) (by linarith) (by linarith)
    obtain ⟨hwm, hpm⟩ := core_gen S.PM ha0 (y := y₀) (by linarith) (by linarith)
    set Yp := (S.Tp ⟨0, y₀⟩).im with hYp
    have hYc : Y₀ = (S.Tm ⟨0, y₀⟩).im := rfl
    rw [← hYc] at hwm hpm
    rw [Complex.sub_im, ← hYc] at hlim
    have hmemP : ∀ s, |s - Yp| ≤ 0.49 * S.a → (⟨0, s⟩ : ℂ) ∈ S.PP.W := fun s hs =>
      memW S.PP S.hO S.hRO S.hCp (fun z hz => (S.hbd z hz).2.2.1) (by linarith) ha0 h0
        (by linarith) (by simp; positivity) hs
    have hYl : |Y₀ + l.im - Yp| ≤ S.ρ := by
      rw [abs_le] at hlim ⊢; constructor <;> linarith
    have hlp := Cores.line_lip S.PP.isOpen S.PP.cp hmemP (fun v hv => (S.PP.bounds v hv).1)
      (s₁ := Yp) (s₂ := Y₀ + l.im) (by simp; positivity)
      (hYl.trans (by nlinarith))
    have hP0 : S.Pl l ⟨0, Y₀⟩ = S.PP.p ⟨0, Y₀ + l.im⟩ + l.im - S.PM.p ⟨0, Y₀⟩ := by
      unfold WallData.Pl
      rw [show ((⟨0, Y₀⟩ : ℂ) + (l.im : ℂ) * I) = ⟨0, Y₀ + l.im⟩ by apply Complex.ext <;> simp]
    have hθρ : 2 * (4 * S.θ) * |Y₀ + l.im - Yp| ≤ 0.008 * S.ρ := by
      have := mul_le_mul_of_nonneg_left hYl (by positivity : (0 : ℝ) ≤ 2 * (4 * S.θ))
      nlinarith
    have hval : |S.Pl l ⟨0, Y₀⟩| ≤ 1.008 * S.ρ := by
      rw [hP0]
      have e := hlp.trans hθρ
      rw [abs_le] at e hYl ⊢
      constructor <;> linarith
    have hlip := lip_of_convex hcv
      (fun v hv => (hc v hv).1.differentiableAt (by norm_num))
      (fun v hv => by rw [← norm_iteratedFDeriv_one]; exact (hc v hv).2.2.2.1)
      (center_mem_R1 S hst' ⟨le_rfl, by linarith⟩) huR
    have hn : ‖u - ⟨0, Y₀⟩‖ ≤ 19 * S.D := by
      refine (norm_sub_mk_le _ _ _).trans ?_
      rw [sub_zero, abs_of_pos (by linarith : (0 : ℝ) < u.im - Y₀)]
      have := abs_lt.1 hx
      rw [abs_lt] at hx
      have : |u.re| ≤ 4 * S.D := (abs_lt.2 hx).le
      linarith
    have e2 : 9 * S.θ * ‖u - ⟨0, Y₀⟩‖ ≤ 171 * S.ρ := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 9 * S.θ)
      rw [hρD]; linarith
    rw [abs_le] at hlip hval ⊢
    constructor <;> linarith
  · -- `Q`: from the line `x = 0`
    have ht : u.im ∈ Set.Icc Y₀ Y₁ := ⟨hy0.le, hy1.le⟩
    have hlip := lip_of_convex hcv
      (fun v hv => (hc v hv).2.1.differentiableAt (by norm_num))
      (fun v hv => by rw [← norm_iteratedFDeriv_one]; exact (hc v hv).2.2.2.2.1)
      (center_mem_R1 S hst' ht) huR
    have hn : ‖u - ⟨0, u.im⟩‖ ≤ 4 * S.D := by
      refine (norm_sub_mk_le _ _ _).trans ?_
      rw [sub_zero, sub_self, abs_zero, add_zero]
      exact hx.le
    have e2 : 17 * S.θ * ‖u - ⟨0, u.im⟩‖ ≤ 68 * S.ρ := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 17 * S.θ)
      rw [hρD]; linarith
    have hq := hQb _ ht
    rw [abs_le] at hlip hq ⊢
    constructor <;> linarith

end Lens

end Paper3.SqrtUpper.W
