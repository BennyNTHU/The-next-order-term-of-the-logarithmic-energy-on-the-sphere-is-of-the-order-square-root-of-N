import SqrtLimit.G.Basic

/-!
# Node G, part 8: translation of an `OField`

`shift O z`: the field `O` seen from `z`, an `OField` on `ball 0 (16 L)` if `ball z (16 L) ⊆ ball 0 R`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Paper3.SqrtLimit.G

variable {Λ : ℝ} {κ₀ : ℝ → ℝ} {R : ℝ}

/-- `S + z`. -/
def tr (z : ℂ) (S : Set ℂ) : Set ℂ := (fun w => w - z) ⁻¹' S

lemma tr_ball (z x : ℂ) (r : ℝ) : tr z (ball x r) = ball (x + z) r := by
  ext w; simp only [tr, mem_preimage, mem_ball, dist_eq_norm]; congr! 2; ring

lemma tr_preimage (z : ℂ) (S : Set ℂ) : (fun w => w + z) ⁻¹' tr z S = S := by
  ext w; simp [tr]

lemma measurable_tr (z : ℂ) {S : Set ℂ} (hS : MeasurableSet S) : MeasurableSet (tr z S) :=
  (measurable_id.sub_const z) hS

lemma setIntegral_tr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℂ) (S : Set ℂ) (g : ℂ → E) :
    ∫ w in S, g (w + z) = ∫ w in tr z S, g w := by
  have h := (measurePreserving_add_right (volume : Measure ℂ) z).setIntegral_preimage_emb
    (measurableEmbedding_addRight z) g (tr z S)
  rw [tr_preimage] at h; exact h

/-- The translated measure. -/
def trM (e : Measure ℂ) (z : ℂ) : Measure ℂ := e.map fun w => w - z

lemma trM_real (e : Measure ℂ) (z : ℂ) {S : Set ℂ} (hS : MeasurableSet S) : (trM e z).real S = e.real (tr z S) :=
  map_measureReal_apply (measurable_id.sub_const z) hS

lemma trM_ball (e : Measure ℂ) (z x : ℂ) (r : ℝ) : (trM e z).real (ball x r) = e.real (ball (x + z) r) := by
  rw [trM_real e z measurableSet_ball, tr_ball]

lemma fderiv_sub_right (φ : ℂ → ℝ) (z w : ℂ) : fderiv ℝ (fun w => φ (w - z)) w = fderiv ℝ φ (w - z) := by
  simp only [sub_eq_add_neg]; exact fderiv_comp_add_right _

lemma defect_shift (W : ℂ → ℂ) (H : Fin 2 → Fin 2 → ℂ → ℂ) (z : ℂ) (i : Fin 2) (φ : ℂ → ℝ) :
    defect (fun w => W (w + z)) (fun i j w => H i j (w + z)) i φ = defect W H i (fun w => φ (w - z)) := by
  unfold defect
  have hpd : ∀ j w, pd j (fun w => φ (w - z)) w = pd j φ (w - z) := fun j w => by
    unfold pd; rw [fderiv_sub_right]
  simp only [hpd]
  rw [← integral_add_right_eq_self (fun w => ((pd i φ (w - z) : ℝ) : ℂ) * W w -
    ∑ j, ((pd j φ (w - z) : ℝ) : ℂ) * H i j w) z]
  simp

lemma defect_shift_bound {W : ℂ → ℂ} {H : Fin 2 → Fin 2 → ℂ → ℂ} {z x : ℂ} {r B : ℝ} {i : Fin 2} {ℓ : ℝ}
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball (x + z) r → (∀ w, ‖fderiv ℝ φ w‖ ≤ ℓ) →
      ‖defect W H i φ‖ ≤ B) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ ball x r)
    (hℓ : ∀ w, ‖fderiv ℝ φ w‖ ≤ ℓ) :
    ‖defect (fun w => W (w + z)) (fun i j w => H i j (w + z)) i φ‖ ≤ B := by
  rw [defect_shift]
  refine h _ (hφ.comp (g := φ) (f := fun w => w - z) (by fun_prop)) (fun w hw => ?_) (fun w => ?_)
  · have h1 := tsupport_comp_subset_preimage φ (f := fun w : ℂ => w - z) (by fun_prop) hw
    have h2 := hs h1
    rw [← tr_ball]; exact h2
  · rw [fderiv_sub_right]; exact hℓ _

/-- The field seen from `z`. -/
def shift (O : OField Λ κ₀ R) (z : ℂ) {r : ℝ} (hr : ball z r ⊆ ball 0 R) : OField Λ κ₀ r :=
  have hb : ∀ {S : Set ℂ}, S ⊆ ball 0 r → tr z S ⊆ ball 0 R := fun {S} hS w hw => hr (by
    have := hS hw
    rw [mem_ball_zero_iff] at this
    rwa [mem_ball, dist_eq_norm])
  have hb' : ∀ {x : ℂ} {s : ℝ}, ball x s ⊆ ball 0 r → ball (x + z) s ⊆ ball 0 R := fun {x s} h => by
    rw [← tr_ball]; exact hb h
  { W := fun w => O.W (w + z)
    H := fun i j w => O.H i j (w + z)
    e := trM O.e z
    finite_e := by
      haveI := O.finite_e
      exact Measure.isFiniteMeasure_map _ _
    measurable_W := O.measurable_W.comp (measurable_id.add_const z)
    measurable_H := fun i j => (O.measurable_H i j).comp (measurable_id.add_const z)
    norm_W := fun w => O.norm_W _
    norm_H := fun i j w => O.norm_H i j _
    sq_H := fun S hS hSm => by
      rw [trM_real _ _ hSm, setIntegral_tr z S fun w => ∑ i, ∑ j, ‖O.H i j w‖ ^ 2]
      exact O.sq_H _ (hb hS) (measurable_tr z hSm)
    sq_W := fun S hS hSm => by
      rw [trM_real _ _ hSm, setIntegral_tr z S fun w => (‖O.W w‖ - 1) ^ 2]
      exact O.sq_W _ (hb hS) (measurable_tr z hSm)
    osc := fun x hx => by
      obtain ⟨c, hc⟩ := O.osc (x + z) (hb' hx)
      refine ⟨c, ?_⟩
      rw [trM_ball, setIntegral_tr z (ball x 1) fun w => ‖O.W w - c‖ ^ 2, tr_ball]
      exact hc
    weak1 := fun x hx φ hφ hs ℓ hℓ i => by
      rw [trM_ball]
      exact defect_shift_bound (fun φ h1 h2 h3 => O.weak1 _ (hb' hx) φ h1 h2 ℓ h3 i) hφ hs hℓ
    weakτ := fun τ hτ x hx he φ hφ hs ℓ hℓ i => by
      rw [trM_ball] at he ⊢
      exact defect_shift_bound (fun φ h1 h2 h3 => O.weakτ τ hτ _ (hb' hx) he φ h1 h2 ℓ h3 i) hφ hs hℓ }

end Paper3.SqrtLimit.G
