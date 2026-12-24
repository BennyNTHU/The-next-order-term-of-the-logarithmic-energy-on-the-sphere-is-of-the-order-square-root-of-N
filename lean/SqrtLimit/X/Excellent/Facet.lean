import SqrtLimit.X.Excellent.Trial

/-!
# X3, part 2: facets of a clipped planar cell

`S` is the finite set of sites of a cell, `R = clipRadius`.
* `exit_good`: every ray leaves the cell through the circle or through a facet of positive width.
* `site_lower`: a lower bound for the distance of the physical facets holds for all sites.
* `facet_near`: a facet at the regular distance is centred and has the regular width, if the sites are separated.
* `ray_close`: the trial potential on a ray that leaves through such a facet.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Triangular

section
variable {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {R : ℝ} (hR : 0 < R)
include hn hR

theorem exit_good {u : ℂ} (hu : ‖u‖ = 1) :
    cellExit S R u = R ∨ ∃ a ∈ activeFacets S R u, 0 < facetWidth (↑S) R a := by
  classical
  let C : Set ℂ := circleDirections S R ∪ ⋃ a ∈ S.filter fun a => 0 < facetWidth (↑S) R a, facetDirections S R a
  have hC : IsClosed C := (circleDirections_compact S hR).isClosed.union
    (isClosed_biUnion_finset fun a _ => (facetDirections_compact S hR a).isClosed)
  let E : Set ℂ := ⋃ a ∈ S.filter fun a => ¬ 0 < facetWidth (↑S) R a, facetDirections S R a
  have hE : E.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun a ha => Set.Subsingleton.finite ?_
    obtain ⟨haS, hw⟩ := Finset.mem_filter.1 ha
    intro v hv v' hv'
    obtain ⟨θ, h1, rfl⟩ := facetDirections_parametrized hn hR haS hv
    obtain ⟨θ', h2, rfl⟩ := facetDirections_parametrized hn hR haS hv'
    have h3 : facetUpper (↑S) R a ≤ facetLower (↑S) R a := by unfold facetWidth at hw; linarith
    rw [show θ = θ' by linarith [h1.1, h1.2, h2.1, h2.2]]
  have hcov : ∀ v : ℂ, ‖v‖ = 1 → v ∉ E → v ∈ C := by
    intro v hv hvE
    rcases cellExit_active S hn hR v with h | ⟨a, ha, h⟩
    · exact Or.inl ⟨hv, h⟩
    · right
      by_cases hw : 0 < facetWidth (↑S) R a
      · exact mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, hw⟩, hv, h⟩
      · exact (hvE (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, hw⟩, hv, h⟩)).elim
  have hmem : u ∈ C := by
    let g : ℝ → ℂ := fun t => u * Complex.exp (t * Complex.I)
    have hg : Continuous g := by fun_prop
    have hg0 : g 0 = u := by simp [g]
    have ht : Tendsto g (𝓝[>] 0) (𝓝 u) := by
      have := hg.tendsto 0
      rw [hg0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hC.mem_of_tendsto ht ?_
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e ∈ E, g t ≠ e := by
      rw [Filter.eventually_all_finite hE]
      intro e _
      by_cases he : e = u
      · subst he
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht h
        have hu0 : e ≠ 0 := norm_pos_iff.1 (by rw [hu]; norm_num)
        have h2 : Complex.exp (t * Complex.I) = 1 := mul_left_cancel₀ hu0 (by rw [mul_one]; exact h)
        have h3 := congrArg Complex.im h2
        rw [Complex.exp_ofReal_mul_I_im] at h3
        have := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_gt_three])
        simp at h3; linarith
      · have : ∀ᶠ z in 𝓝 u, z ≠ e := isOpen_ne.mem_nhds (Ne.symm he)
        exact ht.eventually this
    filter_upwards [h1] with t ht
    refine hcov _ ?_ fun h => ht _ h rfl
    simp only [g]; rw [norm_mul, hu, Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases hmem with h | h
  · exact Or.inl h.2
  · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
    obtain ⟨haS, hw⟩ := Finset.mem_filter.1 ha
    exact Or.inr ⟨a, Finset.mem_filter.2 ⟨haS, h.2⟩, hw⟩

/-- On an active facet `r cos θ = d`: `2 exit ⟨u,a⟩ = |a|²`. -/
theorem exit_lower {m : ℝ} (hmR : m ≤ 2 * R) (hm : ∀ a ∈ S, 0 < facetWidth (↑S) R a → m ≤ ‖a‖) {u : ℂ}
    (hu : ‖u‖ = 1) : m / 2 ≤ cellExit S R u := by
  rcases exit_good hn hR hu with h | ⟨a, ha, hw⟩
  · rw [h]; linarith
  · obtain ⟨haS, h⟩ := Finset.mem_filter.1 ha
    have h1 := hm a haS hw
    have h2 := cellExit_pos S hR u
    have h3 : 0 < ‖a‖ := norm_pos_iff.2 (hn a haS)
    rw [real_inner_smul_left] at h
    have h4 : ⟪u, a⟫_ℝ ≤ ‖a‖ := by have := real_inner_le_norm u a; rwa [hu, one_mul] at this
    have h5 : ‖a‖ ^ 2 ≤ 2 * (cellExit S R u * ‖a‖) := by
      rw [← h]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h2.le) (by norm_num)
    have h6 : ‖a‖ ≤ 2 * cellExit S R u := by
      by_contra hc; push Not at hc; nlinarith
    linarith

theorem site_lower {m : ℝ} (hmR : m ≤ 2 * R) (hm : ∀ a ∈ S, 0 < facetWidth (↑S) R a → m ≤ ‖a‖) :
    ∀ b ∈ S, m ≤ ‖b‖ := by
  intro b hb
  have h3 : 0 < ‖b‖ := norm_pos_iff.2 (hn b hb)
  have hu := flatDirection_unit (hn b hb)
  have h1 := exit_lower hn hR hmR hm hu
  have h2 := (clippedPlanarCell_mem.1 (cellExit_mem S hn hR hu)).2 b hb
  have e : ⟪flatDirection b, b⟫_ℝ = ‖b‖ := by
    rw [flatDirection, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  rw [real_inner_smul_left, e] at h2
  have : 2 * cellExit S R (flatDirection b) ≤ ‖b‖ := by
    by_contra hc; push Not at hc; nlinarith
  linarith

end

theorem facetPoint_sq (a : ℂ) (t : ℝ) : ‖facetPoint a t‖ ^ 2 = ‖a‖ ^ 2 * (1 / 4 + t ^ 2) := by
  rw [facetPoint, norm_mul, mul_pow, Complex.sq_norm (⟨1 / 2, t⟩ : ℂ), Complex.normSq_apply]
  dsimp; ring

theorem facetPoint_inner (a k : ℂ) (t : ℝ) : 2 * ⟪facetPoint a t, k * a⟫_ℝ = ‖a‖ ^ 2 * (k.re + 2 * t * k.im) := by
  change 2 * ((k * a) * (starRingEnd ℂ) (facetPoint a t)).re = _
  simp [facetPoint, Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (s := univ) (C := 1) (x := y) (y := x)
    (fun z _ => differentiableAt_arctan z) (fun z _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg z]) convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

theorem arctan_sixth : arctan (2 * (√3 / 6)) = π / 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 2 * (√3 / 6) = tan (π / 6) := by
    rw [Real.tan_pi_div_six]; field_simp; linarith
  rw [this, Real.arctan_tan] <;> linarith [pi_pos]

theorem sqrt3_bds : 1.732 ≤ √3 ∧ √3 ≤ 1.7321 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

theorem num1 {κ s : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (h1 : 1.0744 ≤ s) (h2 : s ≤ 1.0748) :
    s ^ 2 / 3 < (s - κ) ^ 2 * (1 / 3 + 4 * κ) := by
  have h3 : 0 < 4 * s ^ 2 - 2 / 3 * s - 8 * s * κ := by nlinarith
  have h4 := mul_pos hκ h3
  have h5 : 0 < κ ^ 2 := by positivity
  have h6 : 0 < κ ^ 3 := by positivity
  nlinarith

theorem num2 {κ s : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (h1 : 1.0744 ≤ s) :
    (s + κ) ^ 2 * (1 / 3 - 3 * κ) ≤ s ^ 2 / 3 := by
  have h3 : 0 < 3 * s ^ 2 - 2 / 3 * s - κ := by nlinarith
  have h4 := mul_pos hκ h3
  have h5 : 0 < κ ^ 2 := by positivity
  have h6 : 0 < κ ^ 3 := by positivity
  have h7 : 0 < s * κ ^ 2 := by positivity
  nlinarith

theorem num3 {κ s : ℝ} (hκ : 0 < κ) (h1 : 1.0744 ≤ s) :
    (s + κ) ^ 2 * (1 - 4 * κ) ≤ (s - κ) ^ 2 := by
  have h4 : 0 ≤ κ * (s * (s - 1)) := mul_nonneg hκ.le (mul_nonneg (by linarith) (by linarith))
  have h6 : 0 < κ ^ 3 := by positivity
  have h7 : 0 < s * κ ^ 2 := by positivity
  nlinarith

theorem num4 {κ s n x : ℝ} (hκ : 0 < κ) (h1 : 1.0744 ≤ s) (hn : n ^ 2 ≤ (s + κ) ^ 2) (hx : 0 ≤ x)
    (h : (s - κ) ^ 2 ≤ n ^ 2 * x) : 1 - 4 * κ ≤ x := by
  have h5 := h.trans (mul_le_mul_of_nonneg_right hn hx)
  have h6 := (num3 hκ h1).trans h5
  exact le_of_mul_le_mul_left h6 (by have : 0 < s + κ := by linarith
                                     positivity)

theorem site_case {κ t β γ : ℝ} (hκ : 0 < κ) (ht : |t| ≤ √3 / 6 - 6 * κ)
    (g5 : 1 - 4 * κ ≤ β ^ 2 + γ ^ 2) (g6 : 1 - 4 * κ ≤ (β - 1) ^ 2 + γ ^ 2) : β + 2 * t * γ ≤ β ^ 2 + γ ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h3l, h3u⟩ := sqrt3_bds
  have hγ2 : |γ| ^ 2 = γ ^ 2 := sq_abs γ
  have hγ0 := abs_nonneg γ
  have ht0 := (abs_nonneg t).trans ht
  have ht' : 2 * t * γ ≤ 2 * (√3 / 6 - 6 * κ) * |γ| := by
    calc 2 * t * γ ≤ |2 * t * γ| := le_abs_self _
      _ = 2 * |t| * |γ| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ _ := by gcongr
  refine le_trans (add_le_add_right ht' β) ?_
  rcases le_total |γ| (√3 / 2) with h | h
  · have h4 : 2 * (√3 / 6 - 6 * κ) * |γ| ≤ 2 * (√3 / 6 - 6 * κ) * (√3 / 2) :=
      mul_le_mul_of_nonneg_left h (by linarith)
    have e : 2 * (√3 / 6 - 6 * κ) * (√3 / 2) = 1 / 2 - 6 * √3 * κ := by linear_combination h3 / 6
    have e2 : 6 * 1.732 * κ ≤ 6 * √3 * κ := by gcongr
    linarith
  · have h5 : 2 * (√3 / 6 - 6 * κ) * |γ| ≤ √3 / 3 * |γ| := by
      refine mul_le_mul_of_nonneg_right ?_ hγ0; linarith
    have e2 : (√3 / 2) * |γ| ≤ |γ| * |γ| := mul_le_mul_of_nonneg_right h hγ0
    have e3 : (√3 / 6) * (√3 / 2) ≤ (√3 / 6) * |γ| := mul_le_mul_of_nonneg_left h (by positivity)
    have e4 : (√3 / 6) * (√3 / 2) = 1 / 4 := by linear_combination h3 / 12
    have e5 := sq_nonneg (β - 1 / 2)
    have e6 : |γ| * |γ| = γ ^ 2 := by rw [← hγ2]; ring
    rw [e6] at e2
    linarith

set_option maxHeartbeats 1000000 in
/-- **A facet at the regular distance is regular.** -/
theorem facet_near {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) {S : Finset ℂ} {a : ℂ}
    (h1 : ∀ b ∈ S, ‖b‖ ≤ 2 * clipRadius → spacing - κ ≤ ‖b‖)
    (h2 : ∀ b ∈ S, ‖b‖ ≤ 2 * clipRadius → b ≠ a → spacing - κ ≤ ‖b - a‖) (ha : |‖a‖ - spacing| ≤ κ) :
    |facetMid (↑S) clipRadius a| ≤ 20 * κ ∧ |facetWidth (↑S) clipRadius a - π / 6| ≤ 20 * κ := by
  have hs := spacing_bds
  have hc := clip_bds
  have hsq := spacing_sq
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h3l, h3u⟩ := sqrt3_bds
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
  set n := ‖a‖ with hn
  set q := √3 / 6 with hq
  have hq2 : q ^ 2 = 1 / 12 := by rw [hq, div_pow, h3]; norm_num
  have hql : 0.288 ≤ q := by rw [hq]; linarith
  have hqu : q ≤ 0.289 := by rw [hq]; linarith
  set T := facetParameters (↑S) clipRadius a with hT
  have hn2 : (spacing - κ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hn2' : n ^ 2 ≤ (spacing + κ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- upper bound of the parameters
  have hup : ∀ t ∈ T, |t| ≤ q + 8 * κ := by
    intro t ht
    have hm := ((facetParameter_mem_iff ha0 t).1 ht).1
    have h4 := (clippedPlanarCell_mem.1 hm).1
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rw [facetPoint_sq] at h5
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    by_contra hc'
    push Not at hc'
    have h6 : 1 / 3 + 4 * κ < 1 / 4 + t ^ 2 := by nlinarith [sq_nonneg κ]
    have h7 : (spacing - κ) ^ 2 * (1 / 3 + 4 * κ) ≤ clipRadius ^ 2 := by
      refine le_trans ?_ h5
      exact mul_le_mul hn2 h6.le (by positivity) (sq_nonneg _)
    linarith [num1 hκ hκ1 hs.1 hs.2]
  -- lower bound
  have hlow : ∀ t : ℝ, |t| ≤ q - 6 * κ → t ∈ T := by
    intro t ht
    have ht2 : t ^ 2 ≤ (q - 6 * κ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [hT, facetParameter_mem_iff ha0]
    have hb4 : ‖facetPoint a t‖ ≤ clipRadius := by
      refine abs_le_of_sq_le_sq' ?_ clip_pos.le |>.2
      rw [facetPoint_sq]
      have h4 : 1 / 4 + t ^ 2 ≤ 1 / 3 - 3 * κ := by nlinarith
      calc _ ≤ (spacing + κ) ^ 2 * (1 / 3 - 3 * κ) := mul_le_mul hn2' h4 (by positivity) (sq_nonneg _)
        _ ≤ _ := by linarith [num2 hκ hκ1 hs.1]
    refine ⟨clippedPlanarCell_mem.2 ⟨hb4, fun b hb => ?_⟩, facetPoint_bisector a t⟩
    · by_cases hbn : ‖b‖ ≤ 2 * clipRadius
      swap
      · have h5 := real_inner_le_norm (facetPoint a t) b
        have h6 := mul_le_mul_of_nonneg_right hb4 (norm_nonneg b)
        push Not at hbn
        nlinarith [norm_nonneg b]
      by_cases hba : b = a
      · rw [hba, facetPoint_bisector]
      have g1 := h1 b hb hbn
      have g2 := h2 b hb hbn hba
      set k := b / a with hk
      have hka : k * a = b := div_mul_cancel₀ _ ha0
      have e1 : ‖b‖ ^ 2 = n ^ 2 * (k.re ^ 2 + k.im ^ 2) := by
        rw [← hka, norm_mul, mul_pow, Complex.sq_norm k, Complex.normSq_apply]; ring
      have e2 : ‖b - a‖ ^ 2 = n ^ 2 * ((k.re - 1) ^ 2 + k.im ^ 2) := by
        rw [← hka, show k * a - a = (k - 1) * a by ring, norm_mul, mul_pow, Complex.sq_norm (k - 1), Complex.normSq_apply]
        simp; ring
      rw [← hka, facetPoint_inner, hka, e1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have g3 := pow_le_pow_left₀ (by linarith) g1 2
      have g4 := pow_le_pow_left₀ (by linarith) g2 2
      rw [e1] at g3
      rw [e2] at g4
      have g5 := num4 hκ hs.1 hn2' (by positivity) g3
      have g6 := num4 hκ hs.1 hn2' (by positivity) g4
      exact site_case hκ ht g5 g6
  -- the end points
  have h0T : (0 : ℝ) ∈ T := hlow 0 (by rw [abs_zero]; linarith)
  have hTc := facetParameters_compact (↑S) clipRadius a
  have hq0 : 0 ≤ q - 6 * κ := by linarith
  have u1 : q - 6 * κ ≤ sSup T := le_csSup hTc.bddAbove (hlow _ (by rw [abs_of_nonneg hq0]))
  have u2 : sSup T ≤ q + 8 * κ := (le_abs_self _).trans (hup _ (hTc.sSup_mem ⟨_, h0T⟩))
  have l1 : sInf T ≤ -(q - 6 * κ) := csInf_le hTc.bddBelow (hlow _ (by rw [abs_neg, abs_of_nonneg hq0]))
  have l2 : -(q + 8 * κ) ≤ sInf T := (abs_le.1 (hup _ (hTc.sInf_mem ⟨_, h0T⟩))).1
  have U : |facetUpper (↑S) clipRadius a - π / 6| ≤ 16 * κ := by
    rw [← arctan_sixth]
    refine (arctan_lip _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  have L : |facetLower (↑S) clipRadius a + π / 6| ≤ 16 * κ := by
    rw [← arctan_sixth, ← sub_neg_eq_add, ← Real.arctan_neg]
    refine (arctan_lip _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  rw [abs_le] at U L
  unfold facetMid facetWidth
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **The profile on a ray through a regular facet.** -/
theorem ray_close {η : ℝ} (hη : 0 < η) : ∃ κ > 0, κ ≤ 1 / 100 ∧ ∀ (S : Finset ℂ), (∀ a ∈ S, a ≠ 0) → ∀ (u a : ℂ), ‖u‖ = 1 →
    a ∈ activeFacets S clipRadius u → (∀ b ∈ S, ‖b‖ ≤ 2 * clipRadius → spacing - κ ≤ ‖b‖) →
    (∀ b ∈ S, ‖b‖ ≤ 2 * clipRadius → b ≠ a → spacing - κ ≤ ‖b - a‖) → |‖a‖ - spacing| ≤ κ →
    ∀ r : ℝ, 1 / 100 ≤ r → r ≤ cellExit S clipRadius u →
      |clippedTrialRay S clipRadius u r - (Hc r (⟪u, a⟫_ℝ / ‖a‖) - vertexValue)| < η := by
  obtain ⟨κ, hκ, h⟩ := trial_close hη
  refine ⟨min (κ / 20) (1 / 100), by positivity, min_le_right _ _, fun S hn u a hu ha h1 h2 h3 r hr hrL => ?_⟩
  have k1 := min_le_left (κ / 20) (1 / 100)
  have k2 := min_le_right (κ / 20) (1 / 100)
  have k0 : 0 < min (κ / 20) (1 / 100) := by positivity
  obtain ⟨haS, hact⟩ := Finset.mem_filter.1 ha
  obtain ⟨g1, g2⟩ := facet_near k0 k2 h1 h2 h3
  have ha0 := hn a haS
  have hR := clip_pos
  set L := cellExit S clipRadius u with hL
  have hL0 : 0 < L := cellExit_pos S hR u
  have hz : L • u ∈ facetPoints (↑S) clipRadius a := ⟨cellExit_mem S hn hR hu, hact⟩
  obtain ⟨j1, j2⟩ := facet_geometry ha0 hz
  have hnz : ‖L • u‖ = L := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hL0.le]
  rw [hnz] at j2
  have hcos : 0 < cos (facetAngle a (L • u)) := by unfold facetAngle; exact Real.cos_arctan_pos _
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hc : cos (facetAngle a (L • u)) = ⟪u, a⟫_ℝ / ‖a‖ := by
    rw [real_inner_smul_left] at hact
    unfold sectorLength at j2
    rw [eq_div_iff hcos.ne'] at j2
    rw [eq_div_iff hna.ne']
    apply mul_left_cancel₀ hL0.ne'
    nlinarith
  rw [clippedTrialRay_on_facet hn hR hu ha, ← hc]
  unfold facetTrial
  refine h _ _ _ _ _ ?_ (g1.trans (by linarith)) (g2.trans (by linarith)) j1 hr hcos (hrL.trans j2.le) (j2 ▸ ?_)
  · have : ‖a‖ / 2 - inradius = (‖a‖ - spacing) / 2 := by unfold inradius; ring
    rw [this, abs_div, abs_two]; linarith [abs_nonneg (‖a‖ - spacing)]
  · have := (clippedPlanarCell_mem.1 hz.1).1
    rwa [hnz] at this

end Paper3.SqrtLimit.X.ExcAux
