import SqrtLimit.O.Cover

/-!
# Node X2, part 4: planar counting

* `packing`: a `1/2`-separated set in a rectangle has at most `C ·` area points.
* `circle_packing`: at most `8/σ` unit vectors have mutual distance `≥ σ`.
* `sum_radius_le`: disks that are empty of a separated set `P`, each with some points of `P` on its boundary, such that
  every subfamily has at most twice as many members as boundary points: `Σ r ≤ C · area (⋃ half disks)`. Integrate
  `Σ_t 1_{B(c_t, r_t/2)}/r_t` over the plane; at a point `w` the boundary points of the disks through `w` are seen in
  directions with mutual distance `≥ c/r`, so there are `≤ C r` of them.
-/

noncomputable section

open Finset Real MeasureTheory Metric

namespace Paper3.SqrtLimit.X.ChargeAux

open Paper3.SqrtLimit.O (vol_ball)

theorem vol_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} = (b - a) * (d - c) ∧
      volume {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} < ⊤ := by
  have e : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext z; simp [Complex.measurableEquivRealProd]; tauto
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet (s := Set.Icc a b ×ˢ Set.Icc c d)
  rw [e, measureReal_def, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  constructor
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Disjoint disks of radius `r` around the points of `P` inside a set `S`. -/
theorem card_mul_le {P : Finset ℂ} {r : ℝ} (hr : 0 < r) (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 2 * r ≤ ‖p - p'‖)
    {S : Set ℂ} (hS : volume S < ⊤) (h : ∀ p ∈ P, ball p r ⊆ S) : P.card * (π * r ^ 2) ≤ volume.real S := by
  have hd : (P : Set ℂ).PairwiseDisjoint fun p => ball p r := by
    intro p hp p' hp' hpp
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [hsep p hp p' hp' hpp]
  have e : volume.real (⋃ p ∈ P, ball p r) = P.card * (π * r ^ 2) := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball), sum_congr rfl fun p _ => vol_ball p hr.le,
      sum_const, nsmul_eq_mul]
  rw [← e]
  exact measureReal_mono (Set.iUnion₂_subset h) hS.ne

theorem packing {P : Finset ℂ} (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / 2 ≤ ‖p - p'‖) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (h : ∀ p ∈ P, a ≤ p.re ∧ p.re ≤ b ∧ c ≤ p.im ∧ p.im ≤ d) :
    (P.card : ℝ) ≤ 6 * ((b - a + 1) * (d - c + 1)) := by
  obtain ⟨v1, v2⟩ := vol_rect (a := a - 1 / 2) (b := b + 1 / 2) (c := c - 1 / 2) (d := d + 1 / 2) (by linarith) (by linarith)
  have h1 := card_mul_le (r := 1 / 4) (by norm_num) (fun p hp p' hp' hpp => by linarith [hsep p hp p' hp' hpp]) v2
    (fun p hp w hw => by
      rw [mem_ball, dist_eq_norm] at hw
      have a1 := abs_le.1 ((Complex.abs_re_le_norm (w - p)).trans hw.le)
      have a2 := abs_le.1 ((Complex.abs_im_le_norm (w - p)).trans hw.le)
      rw [Complex.sub_re] at a1
      rw [Complex.sub_im] at a2
      obtain ⟨b1, b2, b3, b4⟩ := h p hp
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  rw [v1] at h1
  have h2 : (P.card : ℝ) * (1 / 6) ≤ P.card * (π * (1 / 4) ^ 2) := by
    gcongr; linarith [pi_gt_three]
  have e : (b + 1 / 2 - (a - 1 / 2)) * (d + 1 / 2 - (c - 1 / 2)) = (b - a + 1) * (d - c + 1) := by ring
  rw [e] at h1
  linarith

theorem circle_packing {E : Finset ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h1 : ∀ e ∈ E, ‖e‖ = 1)
    (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → s ≤ ‖e - e'‖) : (E.card : ℝ) ≤ 8 / s := by
  have hv : volume (ball (0 : ℂ) (1 + s / 2)) < ⊤ := measure_ball_lt_top
  have h2 := card_mul_le (r := s / 2) (S := ball 0 (1 + s / 2) \ ball 0 (1 - s / 2)) (by linarith)
    (fun p hp p' hp' hpp => by linarith [hsep p hp p' hp' hpp])
    ((measure_mono Set.sdiff_subset).trans_lt hv) (fun p hp w hw => by
      rw [mem_ball, dist_eq_norm] at hw
      have a := h1 p hp
      have b := norm_sub_norm_le w p
      have c := norm_sub_norm_le p w
      rw [norm_sub_rev] at c
      constructor
      · rw [mem_ball_zero_iff]; linarith
      · rw [mem_ball_zero_iff]; linarith)
  rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball, vol_ball _ (by linarith),
    vol_ball _ (by linarith)] at h2
  rw [le_div_iff₀ hs]
  have h3 : π * s / 4 * (E.card * s) ≤ π * s / 4 * 8 := by nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- Boundary points of two empty disks through `0` are seen in different directions. -/
theorem sep_dir {v v' c c' : ℂ} {r r' M : ℝ} (hr : 3 ≤ r) (hr' : 3 ≤ r') (hM : ‖v‖ ≤ M) (hM' : ‖v'‖ ≤ M)
    (hc : ‖c‖ ≤ r / 2) (hc' : ‖c'‖ ≤ r' / 2) (h1 : ‖v - c‖ ≤ r + 1 / 100) (h1' : ‖v' - c'‖ ≤ r' + 1 / 100)
    (h2 : r - 1 / 100 ≤ ‖v' - c‖) (h2' : r' - 1 / 100 ≤ ‖v - c'‖) (h : 1 / 2 ≤ ‖v - v'‖) :
    1 / (15 * M) ≤ ‖v / (‖v‖ : ℂ) - v' / (‖v'‖ : ℂ)‖ := by
  -- by symmetry `‖v'‖ ≤ ‖v‖`
  have key : ∀ {v v' c : ℂ} {r : ℝ}, 3 ≤ r → ‖v'‖ ≤ M → ‖c‖ ≤ r / 2 → ‖v - c‖ ≤ r + 1 / 100 → r - 1 / 100 ≤ ‖v' - c‖ →
      1 / 2 ≤ ‖v - v'‖ → ‖v'‖ ≤ ‖v‖ → 0 < ‖v'‖ → 1 / (15 * M) ≤ ‖v / (‖v‖ : ℂ) - v' / (‖v'‖ : ℂ)‖ := by
    intro v v' c r hr hM' hc h1 h2 h hvv hv'
    have hv : 0 < ‖v‖ := hv'.trans_le hvv
    set d := ‖v / (‖v‖ : ℂ) - v' / (‖v'‖ : ℂ)‖ with hd
    set l := ‖v'‖ / ‖v‖ with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hv]; exact hvv
    have hvc : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hvc' : (‖v'‖ : ℂ) ≠ 0 := by exact_mod_cast hv'.ne'
    have e1 : (l : ℂ) * v - v' = (‖v'‖ : ℂ) * (v / (‖v‖ : ℂ) - v' / (‖v'‖ : ℂ)) := by
      rw [hl]; push_cast; field_simp
    have n1 : ‖(l : ℂ) * v - v'‖ = ‖v'‖ * d := by
      rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv'.le]
    have a1 : ‖(l : ℂ) * v - c‖ ≤ l * (r + 1 / 100) + (1 - l) * (r / 2) := by
      have : (l : ℂ) * v - c = (l : ℂ) * (v - c) - ((1 - l : ℝ) : ℂ) * c := by push_cast; ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl0,
        Real.norm_of_nonneg (by linarith)]
      have : 0 ≤ 1 - l := by linarith
      gcongr
    have a2 : ‖v' - c‖ ≤ ‖(l : ℂ) * v - c‖ + ‖v'‖ * d := by
      rw [← n1, norm_sub_rev ((l : ℂ) * v) v']
      have := norm_sub_le_norm_sub_add_norm_sub v' ((l : ℂ) * v) c
      linarith
    have a3 : ‖v - v'‖ ≤ (1 - l) * ‖v‖ + ‖v'‖ * d := by
      rw [← n1]
      have : v - v' = ((1 - l : ℝ) : ℂ) * v + ((l : ℂ) * v - v') := by push_cast; ring
      calc ‖v - v'‖ = ‖((1 - l : ℝ) : ℂ) * v + ((l : ℂ) * v - v')‖ := by rw [← this]
        _ ≤ _ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have a4 : ‖v‖ ≤ 2 * r := by
      have := norm_sub_norm_le v c
      linarith
    have a5 : (1 - l) * ‖v‖ ≤ (1 - l) * (2 * r) := mul_le_mul_of_nonneg_left a4 (by linarith)
    have a6 : (1 - l) * (r / 2) ≤ 1 / 50 + ‖v'‖ * d := by nlinarith
    have a7 : 1 / 15 ≤ ‖v'‖ * d := by nlinarith
    have hd0 : 0 ≤ d := norm_nonneg _
    have hM0 : 0 < M := hv'.trans_le hM'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have pos : ∀ {v c : ℂ} {r : ℝ}, 3 ≤ r → ‖c‖ ≤ r / 2 → r - 1 / 100 ≤ ‖v - c‖ → 0 < ‖v‖ := fun {v c r} hr hc h => by
    have := norm_sub_le v c
    linarith
  rcases le_total ‖v'‖ ‖v‖ with hv | hv
  · exact key hr hM' hc h1 h2 h hv (pos hr hc h2)
  · rw [norm_sub_rev]
    exact key hr' hM hc' h1' h2' (by rwa [norm_sub_rev]) hv (pos hr' hc' h2')

variable {ι : Type*}

theorem sum_radius_le (B : Finset ι) (c : ι → ℂ) (r : ι → ℝ) (V : ι → Finset ℂ) (P : Finset ℂ)
    (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / 2 ≤ ‖p - p'‖) (hr : ∀ t ∈ B, 3 ≤ r t)
    (hemp : ∀ t ∈ B, ∀ p ∈ P, r t - 1 / 100 ≤ ‖p - c t‖) (hVP : ∀ t ∈ B, V t ⊆ P) (hVn : ∀ t ∈ B, (V t).Nonempty)
    (hV : ∀ t ∈ B, ∀ p ∈ V t, ‖p - c t‖ ≤ r t + 1 / 100)
    (hE : ∀ B' ⊆ B, (B'.card : ℝ) ≤ 2 * (B'.biUnion V).card) :
    ∑ t ∈ B, r t ≤ 20000 * volume.real (⋃ t ∈ B, ball (c t) (r t / 2)) := by
  classical
  set U := ⋃ t ∈ B, ball (c t) (r t / 2) with hU
  have hUm : MeasurableSet U := B.measurableSet_biUnion fun _ _ => measurableSet_ball
  have hUf : volume U < ⊤ := (measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top)
  -- the pointwise bound
  have key : ∀ w, ∑ t ∈ B, (ball (c t) (r t / 2)).indicator (fun _ => 1 / r t) w ≤ U.indicator (fun _ => 10000) w := by
    intro w
    by_cases hw : w ∈ U
    swap
    · rw [Set.indicator_of_notMem hw]
      refine le_of_eq (sum_eq_zero fun t ht => Set.indicator_of_notMem ?_ _)
      exact fun h => hw (Set.mem_iUnion₂.mpr ⟨t, ht, h⟩)
    rw [Set.indicator_of_mem hw]
    set B' := B.filter fun t => w ∈ ball (c t) (r t / 2) with hB'
    have e1 : ∑ t ∈ B, (ball (c t) (r t / 2)).indicator (fun _ => 1 / r t) w = ∑ t ∈ B', 1 / r t := by
      rw [hB', sum_filter]
      exact sum_congr rfl fun t _ => by simp only [Set.indicator]
    rw [e1]
    have hB'B : B' ⊆ B := filter_subset _ _
    have hcw : ∀ t ∈ B', ‖c t - w‖ ≤ r t / 2 := fun t ht => by
      have := (mem_filter.mp ht).2
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at this; exact this.le
    have hne : B'.Nonempty := by
      obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.mp hw
      exact ⟨t, mem_filter.mpr ⟨ht, h⟩⟩
    obtain ⟨t₁, ht₁⟩ := hne
    set ρ := r t₁ with hρ
    have hρ3 : 3 ≤ ρ := hr _ (hB'B ht₁)
    -- comparable radii
    have comp : ∀ t ∈ B', ∀ t' ∈ B', r t' ≤ 4 * r t := by
      intro t ht t' ht'
      obtain ⟨p, hp⟩ := hVn t (hB'B ht)
      have h1 := hV t (hB'B ht) p hp
      have h2 := hemp t' (hB'B ht') p (hVP t (hB'B ht) hp)
      have h3 := hcw t ht
      have h4 := hcw t' ht'
      have h5 := norm_sub_le_norm_sub_add_norm_sub p (c t) w
      have h6 := norm_sub_le_norm_sub_add_norm_sub p w (c t')
      rw [norm_sub_rev w] at h6
      have := hr t (hB'B ht)
      linarith
    set S := B'.biUnion V with hS
    -- the directions of the boundary points
    have hSn : (S.card : ℝ) ≤ 8 / (1 / (15 * (8 * ρ))) := by
      set g : ℂ → ℂ := fun p => (p - w) / (‖p - w‖ : ℂ) with hg
      have hs : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → 1 / (15 * (8 * ρ)) ≤ ‖g p - g p'‖ := by
        intro p hp p' hp' hpp
        obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp hp
        obtain ⟨t', ht', hpt'⟩ := mem_biUnion.mp hp'
        have hpP := hVP t (hB'B ht) hpt
        have hpP' := hVP t' (hB'B ht') hpt'
        have bd : ∀ t ∈ B', ∀ p ∈ V t, ‖p - w‖ ≤ 8 * ρ := fun t ht p hp => by
          have h1 := hV t (hB'B ht) p hp
          have h3 := hcw t ht
          have h5 := norm_sub_le_norm_sub_add_norm_sub p (c t) w
          have := comp t₁ ht₁ t ht
          have := hr t (hB'B ht)
          linarith
        have tr : ∀ p q : ℂ, (p - w) - (q - w) = p - q := fun p q => by ring
        refine sep_dir (c := c t - w) (c' := c t' - w) (hr t (hB'B ht)) (hr t' (hB'B ht')) (bd t ht p hpt)
          (bd t' ht' p' hpt') (hcw t ht) (hcw t' ht') ?_ ?_ ?_ ?_ ?_ <;> rw [tr]
        · exact hV t (hB'B ht) p hpt
        · exact hV t' (hB'B ht') p' hpt'
        · exact hemp t (hB'B ht) p' hpP'
        · exact hemp t' (hB'B ht') p hpP
        · exact hsep p hpP p' hpP' hpp
      have hpos : 0 < 1 / (15 * (8 * ρ)) := by positivity
      have hinj : Set.InjOn g S := by
        intro p hp p' hp' h
        by_contra hpp
        have := hs p hp p' hp' hpp
        rw [h, sub_self, norm_zero] at this
        linarith
      rw [← card_image_of_injOn hinj]
      refine circle_packing hpos ?_ ?_ ?_
      · rw [div_le_one (by positivity)]; linarith
      · intro e he
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp hp
        have h1 := hemp t (hB'B ht) p (hVP t (hB'B ht) hpt)
        have h3 := hcw t ht
        have h5 := norm_sub_le_norm_sub_add_norm_sub p w (c t)
        rw [norm_sub_rev w] at h5
        have := hr t (hB'B ht)
        have h0 : ‖p - w‖ ≠ 0 := by linarith
        simp only [hg]
        rw [norm_div, Complex.norm_real, norm_norm, div_self h0]
      · intro e he e' he' hee
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        obtain ⟨p', hp', rfl⟩ := mem_image.mp he'
        exact hs p hp p' hp' fun h => hee (by rw [h])
    have hBn : (B'.card : ℝ) ≤ 1920 * ρ := by
      refine (hE B' hB'B).trans ?_
      have : 8 / (1 / (15 * (8 * ρ))) = 960 * ρ := by field_simp; ring
      rw [this] at hSn
      linarith
    calc ∑ t ∈ B', 1 / r t ≤ ∑ _t ∈ B', 4 / ρ := by
          refine sum_le_sum fun t ht => ?_
          have h1 := comp t ht t₁ ht₁
          have h2 := hr t (hB'B ht)
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ = B'.card * (4 / ρ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1920 * ρ * (4 / ρ) := by gcongr
      _ = 7680 := by field_simp; norm_num
      _ ≤ 10000 := by norm_num
  -- integrate
  have hi : ∀ t, Integrable ((ball (c t) (r t / 2)).indicator (fun _ : ℂ => 1 / r t)) := fun t =>
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have h1 := integral_mono (integrable_finsetSum B fun t _ => hi t)
    ((integrableOn_const hUf.ne).integrable_indicator hUm) key
  rw [integral_finsetSum B fun t _ => hi t, integral_indicator hUm, setIntegral_const, smul_eq_mul] at h1
  have h2 : ∑ t ∈ B, r t / 2 ≤ ∑ t ∈ B, ∫ w, (ball (c t) (r t / 2)).indicator (fun _ : ℂ => 1 / r t) w := by
    refine sum_le_sum fun t ht => ?_
    have := hr t ht
    have h0 : 0 < r t := by linarith
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, vol_ball _ (by linarith)]
    have : π * (r t / 2) ^ 2 * (1 / r t) = π / 4 * r t := by field_simp; ring
    rw [this]
    nlinarith [pi_gt_three]
  rw [← sum_div] at h2
  linarith

end Paper3.SqrtLimit.X.ChargeAux
