import SqrtLimit.X.Finish

/-!
# Node X7, part 20: from the coordinates of the piece to those of the block

`mkPre`: a glued block described in the coordinates of the piece (heights start at `b`), with an arbitrary finite index
type for its rectangles, gives a `Pre`; the budget is the same.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Paper3.SqrtLimit.X.GlueAux

/-- The shift by `ib`. -/
def sh (b : ℝ) (z : ℂ) : ℂ := z + (b : ℂ) * Complex.I

theorem sh_re (b : ℝ) (z : ℂ) : (sh b z).re = z.re := by simp [sh]
theorem sh_im (b : ℝ) (z : ℂ) : (sh b z).im = z.im + b := by simp [sh]
theorem sh_sub (b : ℝ) (z z' : ℂ) : sh b z - sh b z' = z - z' := by simp [sh]
theorem sh_inj (b : ℝ) : Function.Injective (sh b) := fun _ _ h => add_right_cancel h
theorem sh_neg (b : ℝ) (z : ℂ) : sh b (sh (-b) z) = z := by simp [sh]
theorem sh_neg' (b : ℝ) (z : ℂ) : sh (-b) (sh b z) = z := by simp [sh]

theorem sh_mp (b : ℝ) : MeasurePreserving (sh b) := measurePreserving_add_right volume _

theorem sh_emb (b : ℝ) : MeasurableEmbedding (sh b) := (MeasurableEquiv.addRight ((b : ℂ) * Complex.I)).measurableEmbedding

theorem sh_int (b : ℝ) (g : ℂ → ℝ) (X : Set ℂ) : ∫ z in sh b ⁻¹' X, g (sh b z) = ∫ w in X, g w :=
  (sh_mp b).setIntegral_preimage_emb (sh_emb b) g X

theorem sh_int' (b : ℝ) (g : ℂ → ℝ) : ∫ z, g (sh b z) = ∫ w, g w := (sh_mp b).integral_comp (sh_emb b) g

theorem sh_intOn (b : ℝ) {g : ℂ → ℝ} {X : Set ℂ} (h : IntegrableOn g X) : IntegrableOn (fun z => g (sh b z)) (sh b ⁻¹' X) :=
  ((sh_mp b).integrableOn_comp_preimage (sh_emb b)).2 h

theorem sh_grad (b : ℝ) (g : ℂ → ℝ) (z : ℂ) : gradient (fun z => g (sh b z)) z = gradient g (sh b z) := by
  unfold gradient sh; rw [fderiv_comp_add_right]

theorem sh_aesm (b : ℝ) {g : ℂ → ℂ} {X : Set ℂ} (h : AEStronglyMeasurable g (volume.restrict X)) :
    AEStronglyMeasurable (fun z => g (sh b z)) (volume.restrict (sh b ⁻¹' X)) := by
  have := (sh_mp b).restrict_preimage_emb (sh_emb b) X
  exact h.comp_measurePreserving this

theorem sh_ball (b : ℝ) (p : ℂ) (r : ℝ) : sh b ⁻¹' ball (sh b p) r = ball p r := by
  ext z; simp only [mem_preimage, mem_ball, dist_eq_norm, sh_sub]

variable {b : ℝ} {P Q : Finset ℂ} {S : Set ℂ} {Z : ℂ → ℝ}

theorem sh_logPot (h : P = Q.image (sh b)) (z : ℂ) : logPot Q (fun z => Z (sh b z)) z = logPot P Z (sh b z) := by
  rw [logPot, logPot, h, Finset.sum_image fun _ _ _ _ h => sh_inj b h]
  simp only [sh_sub]

theorem sh_regAt (h : P = Q.image (sh b)) (p : ℂ) : regAt Q (fun z => Z (sh b z)) p = regAt P Z (sh b p) := by
  have e : P.erase (sh b p) = (Q.erase p).image (sh b) := by rw [h, Finset.image_erase (sh_inj b)]
  rw [regAt, regAt, e, Finset.sum_image fun _ _ _ _ h => sh_inj b h]
  simp only [sh_sub]

theorem sh_holes (h : P = Q.image (sh b)) (S : Set ℂ) (η : ℝ) :
    sh b ⁻¹' (S \ ⋃ p ∈ P, ball p η) = (sh b ⁻¹' S) \ ⋃ p ∈ Q, ball p η := by
  ext z
  simp only [mem_preimage, Set.mem_sdiff, mem_iUnion, h, Finset.mem_image, exists_prop, not_exists, not_and]
  refine and_congr_right fun _ => ⟨fun h p hp hz => h _ ⟨p, hp, rfl⟩ ?_, ?_⟩
  · rwa [← mem_preimage, sh_ball]
  · rintro h _ ⟨p, hp, rfl⟩ hz
    exact h p hp (by rwa [← mem_preimage, sh_ball] at hz)

theorem sh_hasTrial (h : P = Q.image (sh b)) {τ : ℝ} (ht : HasTrial S P P Z τ) :
    HasTrial (sh b ⁻¹' S) Q Q (fun z => Z (sh b z)) τ := by
  unfold HasTrial at ht ⊢
  refine ht.congr fun η => ?_
  have e1 : ∑ p ∈ P, regAt P Z p = ∑ p ∈ Q, regAt Q (fun z => Z (sh b z)) p := by
    simp only [sh_regAt h]
    conv_lhs => rw [h, Finset.sum_image fun _ _ _ _ h => sh_inj b h]
    rw [← h]
  have e2 : ∫ w in S, logPot P Z w = ∫ z in sh b ⁻¹' S, logPot Q (fun z => Z (sh b z)) z := by
    simp only [sh_logPot h]; exact (sh_int b _ S).symm
  have e3 : ∫ w in S \ ⋃ p ∈ P, ball p η, ‖gradient (logPot P Z) w‖ ^ 2 =
      ∫ z in sh b ⁻¹' S \ ⋃ p ∈ Q, ball p η, ‖gradient (logPot Q fun z => Z (sh b z)) z‖ ^ 2 := by
    rw [← sh_holes h, funext (sh_logPot (Z := Z) h)]
    simp only [sh_grad]
    exact (sh_int b (fun w => ‖gradient (logPot P Z) w‖ ^ 2) _).symm
  have e4 : (P.card : ℝ) = Q.card := by rw [h, Finset.card_image_of_injective _ (sh_inj b)]
  rw [e1, e2, e3, e4]

theorem sh_boxC (x₀ x₁ y₀ y₁ : ℝ) : sh b ⁻¹' boxC x₀ x₁ y₀ y₁ = boxC x₀ x₁ (y₀ - b) (y₁ - b) := by
  ext z
  simp only [mem_preimage, boxC, mem_setOf_eq, sh_re, sh_im]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by linarith, by linarith⟩

/-- **The glued block in the coordinates of the piece gives a `Pre`.** -/
theorem mkPre (b : ℝ) (Sh : Shape) (S : Set ℂ) (P : Finset ℂ) (hS : Sh.S = sh b ⁻¹' S) (hP : P = Sh.pts.image (sh b))
    {ι : Type} [Fintype ι] (E : ℂ → ℂ) (Z : ℂ → ℝ) (M : ℝ≥0) (τ : ℝ) (x₀ x₁ y₀ y₁ : ι → ℝ) (f : ι → ℂ → ℝ)
    (h1 : LipschitzWith M Z) (h2 : HasTrial S P P Z τ) (h3 : AEStronglyMeasurable E (volume.restrict S))
    (h4 : ∀ η > 0, IntegrableOn (fun z => ‖E z‖ ^ 2) (S \ ⋃ p ∈ P, ball p η))
    (h5 : IntegrableOn (fun z => ‖E z - gradient (logPot P Z) z‖ ^ 2) S)
    (h6 : AEStronglyMeasurable (fun z => E z - gradient (logPot P Z) z) (volume.restrict S))
    (h7 : ∃ r > 0, ∃ M : ℝ, ∀ p ∈ P, ∀ z ∈ S, z ≠ p → ‖z - p‖ < r → ‖E z + (z - p) / ((‖z - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ M)
    (h8 : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → IntegrableOn (fun z => ⟪E z, gradient φ z⟫_ℝ) S)
    (h9 : ∀ j, x₀ j < x₁ j) (h10 : ∀ j, y₀ j < y₁ j) (h11 : ∀ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j) ⊆ S)
    (h12 : ∀ w, ∑ j, (boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j)).indicator (fun _ => (1 : ℝ)) w ≤ 4)
    (h13 : ∀ j, Measurable (f j)) (h14 : ∃ M : ℝ, ∀ j w, |f j w| ≤ M)
    (h15 : ∀ j w, w ∉ boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j) → f j w = 0) (h16 : ∀ j, ∫ w, f j w = 0)
    (h17 : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → ∫ z in S, ⟪E z, gradient φ z⟫_ℝ =
      2 * π * (∑ p ∈ P, φ p) - 2 * π * (∫ z in S, φ z) + ∑ j, ∫ w, f j w * φ w) :
    ∃ G : Pre, G.toShape = Sh ∧ G.budget = τ +
      (∫ z in S \ ⋃ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j), ‖E z - gradient (logPot P Z) z‖ ^ 2) / (2 * π) +
      (∫ z in ⋃ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j), ‖E z - gradient (logPot P Z) z‖ ^ 2) / π +
      16 / π * ∑ j, ((x₁ j - x₀ j) ^ 2 + (y₁ j - y₀ j) ^ 2) * ∫ w, f j w ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have gLP : ∀ z, gradient (logPot Sh.pts fun z => Z (sh b z)) z = gradient (logPot P Z) (sh b z) := fun z => by
    rw [funext (sh_logPot (Z := Z) hP), sh_grad]
  have hsum : ∀ g : ℂ → ℝ, ∑ p ∈ P, g p = ∑ p ∈ Sh.pts, g (sh b p) := fun g => by
    rw [hP, Finset.sum_image fun _ _ _ _ h => sh_inj b h]
  -- test functions
  have htest : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → ContDiff ℝ 1 (fun z => φ (sh (-b) z)) := fun φ hφ =>
    hφ.comp (contDiff_id.add contDiff_const)
  have hback : ∀ φ : ℂ → ℝ, ∀ z, gradient (fun z => φ (sh (-b) z)) (sh b z) = gradient φ z := fun φ z => by
    rw [sh_grad, sh_neg']
  refine ⟨{ Sh with
      E₁ := fun z => E (sh b z)
      Z := fun z => Z (sh b z)
      M := M
      τ := τ
      k := Fintype.card ι
      x₀ := fun j => x₀ (e j)
      x₁ := fun j => x₁ (e j)
      y₀ := fun j => y₀ (e j) - b
      y₁ := fun j => y₁ (e j) - b
      f := fun j z => f (e j) (sh b z)
      lipschitz_Z := LipschitzWith.of_dist_le_mul fun z z' => by
        have := h1.dist_le_mul (sh b z) (sh b z')
        rwa [dist_eq_norm (sh b z), sh_sub, ← dist_eq_norm] at this
      hasTrial := by rw [hS]; exact sh_hasTrial hP h2
      aesm := by rw [hS]; exact sh_aesm b h3
      sq_integrable := fun η hη => by rw [hS, ← sh_holes hP]; exact sh_intOn b (h4 η hη)
      sq_mismatch := by simp only [gLP]; rw [hS]; exact sh_intOn b h5
      aesm_mismatch := by simp only [gLP]; rw [hS]; exact sh_aesm b h6
      pole_bound := by
        obtain ⟨r, hr, M, h⟩ := h7
        refine ⟨r, hr, M, fun p hp z hz hne hd => ?_⟩
        have := h (sh b p) (by rw [hP]; exact Finset.mem_image_of_mem _ hp) (sh b z) (by rw [hS] at hz; exact hz)
          (fun h => hne (sh_inj b h)) (by rwa [sh_sub])
        rwa [sh_sub] at this
      integrable := fun φ hφ => by
        have := sh_intOn b (h8 _ (htest φ hφ))
        simp only [hback] at this
        rw [hS]; exact this
      hx := fun j => h9 _
      hy := fun j => by linarith [h10 (e j)]
      box_sub := fun j => by rw [hS, ← sh_boxC]; exact preimage_mono (h11 _)
      overlap := fun w => by
        have := h12 (sh b w)
        rw [← e.sum_comp] at this
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
        rw [← sh_boxC]; rfl
      measurable_f := fun j => (h13 _).comp (sh_mp b).measurable
      bounded_f := by obtain ⟨M, h⟩ := h14; exact ⟨M, fun j w => h _ _⟩
      f_off := fun j w hw => h15 _ _ fun h => hw (by rw [← sh_boxC]; exact h)
      neutral := fun j => by rw [sh_int' b (f (e j))]; exact h16 _
      weak := fun φ hφ => by
        have h := h17 _ (htest φ hφ)
        have a1 : ∫ z in S, ⟪E z, gradient (fun z => φ (sh (-b) z)) z⟫_ℝ = ∫ z in Sh.S, ⟪E (sh b z), gradient φ z⟫_ℝ := by
          rw [← sh_int b, hS]; simp only [hback]
        have a2 : ∫ z in S, φ (sh (-b) z) = ∫ z in Sh.S, φ z := by
          rw [← sh_int b, hS]; simp only [sh_neg']
        have a3 : ∑ j, ∫ w, f j w * φ (sh (-b) w) = ∑ j, ∫ z, f (e j) (sh b z) * φ z := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sh_int' b]; simp only [sh_neg']
        rw [a1, a2, a3, hsum] at h
        simp only [sh_neg'] at h
        exact h }, rfl, ?_⟩
  have hB : (⋃ j, boxC (x₀ (e j)) (x₁ (e j)) (y₀ (e j) - b) (y₁ (e j) - b)) = sh b ⁻¹' ⋃ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j) := by
    rw [preimage_iUnion, ← e.surjective.iUnion_comp]
    exact iUnion_congr fun j => (sh_boxC _ _ _ _).symm
  unfold Pre.budget Pre.mis Pre.boxes
  simp only [gLP]
  have k1 : ∫ z in Sh.S \ sh b ⁻¹' ⋃ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j), ‖E (sh b z) - gradient (logPot P Z) (sh b z)‖ ^ 2 =
      ∫ z in S \ ⋃ j, boxC (x₀ j) (x₁ j) (y₀ j) (y₁ j), ‖E z - gradient (logPot P Z) z‖ ^ 2 := by
    rw [hS, ← preimage_sdiff]
    exact sh_int b (fun w => ‖E w - gradient (logPot P Z) w‖ ^ 2) _
  rw [hB]
  congr 1
  · congr 1
    · congr 2
    · congr 1
      exact sh_int b (fun w => ‖E w - gradient (logPot P Z) w‖ ^ 2) _
  · congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sh_int' b fun w => f (e j) w ^ 2]; ring

end Paper3.SqrtLimit.X.GlueAux
