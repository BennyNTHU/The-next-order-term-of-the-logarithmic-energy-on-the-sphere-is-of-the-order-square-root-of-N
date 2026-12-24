import SqrtLimit.O.Local

/-!
# Node O, part 9: oscillation of `W` on a disk of bounded size

If all faces near `ball x s` are good, `A_t⁶` differs from face to face by `O(√e)`: two faces with a common edge agree up
to the strain (`edge_osc`), and the faces that meet a disk are connected through common edges, because the disk without the
vertices is connected and a common point that is no vertex lies on a common edge (`connect`).
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)

variable {N : ℕ}

theorem ball_diff_preconnected (x : ℂ) {s : ℝ} (hs : 0 < s) {V : Set ℂ} (hV : V.Finite) :
    IsPreconnected (ball x s \ V) := by
  set f := OpenPartialHomeomorph.univBall x s with hf
  have hsrc : f.source = Set.univ := OpenPartialHomeomorph.univBall_source x s
  have htgt : f.target = ball x s := OpenPartialHomeomorph.univBall_target x hs
  have hinj : Function.Injective f := by
    have := f.injOn; rwa [hsrc, Set.injOn_univ] at this
  have hc : Continuous f := by
    have := f.continuousOn; rwa [hsrc, continuousOn_univ] at this
  have hcount : (f ⁻¹' V).Countable := (hV.countable).preimage hinj
  have h1 : IsPreconnected (f ⁻¹' V)ᶜ :=
    (hcount.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).2
  have h2 : ball x s \ V = f '' (f ⁻¹' V)ᶜ := by
    ext z
    constructor
    · rintro ⟨hz, hzV⟩
      rw [← htgt] at hz
      exact ⟨f.symm z, by simp only [Set.mem_compl_iff, Set.mem_preimage, f.right_inv hz]; exact hzV, f.right_inv hz⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨htgt ▸ f.map_source (hsrc ▸ Set.mem_univ w), hw⟩
  rw [h2]
  exact h1.image f hc.continuousOn

/-- Growth of the reached set: a graph-free chain argument. -/
theorem chain_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℂ) {η : ℝ} (hη : 0 ≤ η) {t₀ : ι} (h0 : t₀ ∈ S)
    (h : ∀ P ⊆ S, t₀ ∈ P → P ≠ S → ∃ t ∈ P, ∃ t' ∈ S, t' ∉ P ∧ ‖w t' - w t‖ ≤ η) :
    ∀ t ∈ S, ‖w t - w t₀‖ ≤ S.card * η := by
  set P : ℕ → Finset ι := fun n => S.filter fun t => ‖w t - w t₀‖ ≤ n * η with hP
  have hmem : ∀ n t, t ∈ P n ↔ t ∈ S ∧ ‖w t - w t₀‖ ≤ n * η := fun n t => by simp only [hP, mem_filter]
  have h0' : ∀ n, t₀ ∈ P n := fun n => (hmem n t₀).mpr ⟨h0, by simp; positivity⟩
  have key : ∀ n, P n = S ∨ n + 1 ≤ (P n).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨t₀, h0' 0⟩)
    | succ n ih =>
      have hsub : P n ⊆ P (n + 1) := fun t ht => by
        obtain ⟨a, b⟩ := (hmem n t).mp ht
        refine (hmem _ t).mpr ⟨a, b.trans ?_⟩
        push_cast; nlinarith
      rcases ih with ih | ih
      · exact Or.inl (Finset.Subset.antisymm (filter_subset _ _) (ih ▸ hsub))
      · by_cases hS : P n = S
        · exact Or.inl (Finset.Subset.antisymm (filter_subset _ _) (hS ▸ hsub))
        · obtain ⟨t, ht, t', ht', hn, hd⟩ := h (P n) (filter_subset _ _) (h0' n) hS
          right
          have : insert t' (P n) ⊆ P (n + 1) := by
            refine insert_subset ((hmem _ t').mpr ⟨ht', ?_⟩) hsub
            have h1 := ((hmem n t).mp ht).2
            calc ‖w t' - w t₀‖ ≤ ‖w t' - w t‖ + ‖w t - w t₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ η + n * η := add_le_add hd h1
              _ = _ := by push_cast; ring
          have := card_le_card this
          rw [card_insert_of_notMem hn] at this
          omega
  have hfin : P S.card = S := by
    rcases key S.card with h | h
    · exact h
    · have := card_le_card (filter_subset (fun t => ‖w t - w t₀‖ ≤ S.card * η) S)
      exfalso; change (P S.card).card ≤ _ at this; omega
  intro t ht
  rw [← hfin] at ht
  exact ((hmem _ t).mp ht).2

theorem convex_tri (p q r : ℂ) : Convex ℝ (Tri p q r) := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ w ⟨s', t', hs', ht', hst', rfl⟩ a b ha hb hab
  refine ⟨a * s + b * s', a * t + b * t', by positivity, by positivity, by nlinarith, ?_⟩
  have : (b : ℂ) = 1 - a := by
    have : b = 1 - a := by linarith
    rw [this]; push_cast; ring
  rw [Complex.real_smul, Complex.real_smul]
  push_cast; rw [this]; ring

section Osc

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s : ℝ}
  (hsub : ball x s ⊆ ball (0 : ℂ) R) (hG : Gd X F x s)
include c hsub hG

/-- A face that meets the disk meets it in a point that is no vertex. -/
theorem exists_nonvertex {t : Fin N × Fin N × Fin N} (ht : t ∈ Sf X F x s) :
    ∃ z ∈ ball x s, z ∈ Kt X F t ∧ ∀ i, chartPt N F z ≠ Zc X i := by
  obtain ⟨htT, hg, z, hzb, hz, hK⟩ := Sf_data c F hsub hG ht
  have hT := face_tri c F hg hz hK
  have hconv : Convex ℝ (Kt X F t) := by rw [hT]; exact convex_tri _ _ _
  obtain ⟨l1, l2⟩ := mem_T_lt htT
  -- a vertex different from `z`
  have hv : ∃ g ∈ Kt X F t, g ≠ z := by
    have v1 : Pc X F t.1 ∈ Kt X F t := by rw [hT]; exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    have v2 : Pc X F t.2.1 ∈ Kt X F t := by rw [hT]; exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
    by_cases h1 : Pc X F t.1 = z
    · refine ⟨_, v2, fun h2 => ?_⟩
      have := (side_le c F htT hg hz hK (memT_fst t) (memT_snd t) l1.ne).2
      rw [h1, h2, sub_self, norm_zero] at this; norm_num at this
    · exact ⟨_, v1, h1⟩
  obtain ⟨g, hgK, hgz⟩ := hv
  rw [mem_ball, dist_eq_norm] at hzb
  set ε := min 1 ((s - ‖z - x‖) / 2) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hd := face_diam c F htT hg hz hK hgK hK
  set y := z + (ε : ℂ) * (g - z) with hy
  have hyK : y ∈ Kt X F t := by
    have := hconv hK hgK (by linarith : 0 ≤ 1 - ε) hε0.le (by ring)
    convert this using 1
    rw [Complex.real_smul, Complex.real_smul, hy]; push_cast; ring
  have hyb : y ∈ ball x s := by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖y - z‖ ≤ ε * (11 / 10) := by
      have : y - z = (ε : ℂ) * (g - z) := by rw [hy]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]; gcongr
    have h2 : ε ≤ (s - ‖z - x‖) / 2 := min_le_right _ _
    calc ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < s := by linarith
  have hyz : y ≠ z := by
    intro h
    have : (ε : ℂ) * (g - z) = 0 := by rw [hy] at h; linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hε0.ne' (by exact_mod_cast h)
    · exact hgz (sub_eq_zero.mp h)
  have hpre : IsPreconnected (Kt X F t ∩ ball x s) := (hconv.inter (convex_ball x s)).isPreconnected
  have hinf := hpre.infinite_of_nontrivial ⟨z, ⟨hK, by rwa [mem_ball, dist_eq_norm]⟩, y, ⟨hyK, hyb⟩, hyz.symm⟩
  have hfin : (Set.range (Pc X F)).Finite := Set.finite_range _
  obtain ⟨w, ⟨hwK, hwb⟩, hwV⟩ := hinf.exists_notMem_finite hfin
  refine ⟨w, hwb, hwK, fun i hi => hwV ⟨i, ?_⟩⟩
  have hiT : MemT i t := by
    have hwK' : chartPt N F w ∈ region (Zc X) t := hwK
    rw [hi] at hwK'
    exact vertex_face c.hZ htT hwK'
  have h1 : inv F (chartPt N F w) = (rhoN N : ℂ) * w := by
    have h0 : 0 < ⟪chartPt N F w, F.u⟫ := by
      rw [chartPt, SqrtUpper.A.inner_gnomF_u]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h2 := pln_eq_inv F h0
    have h3 : pln F (chartPt N F w) = _ := pln_gnomF F _
    rw [h2] at h3
    exact mul_left_cancel₀ (by exact_mod_cast h0.ne') h3
  have h2 := rho_Pc c F i
  rw [← hi, h1] at h2
  exact mul_left_cancel₀ (by exact_mod_cast c.ρpos.ne') h2

/-- **The faces that meet a disk are connected through common edges.** -/
theorem connect (hs : 0 < s) {P : Finset (Fin N × Fin N × Fin N)} (hP : P ⊆ Sf X F x s) (hP0 : P.Nonempty)
    (hPS : P ≠ Sf X F x s) : ∃ t ∈ P, ∃ t' ∈ Sf X F x s, t' ∉ P ∧
      ∃ i j, i < j ∧ MemT i t ∧ MemT j t ∧ MemT i t' ∧ MemT j t' := by
  set V : Set ℂ := {z | z ∈ ball x s ∧ ∃ i, chartPt N F z = Zc X i} with hV
  have hVfin : V.Finite := by
    refine (Set.finite_range (Pc X F)).subset ?_
    rintro w ⟨-, i, hi⟩
    refine ⟨i, ?_⟩
    have h0 : 0 < ⟪chartPt N F w, F.u⟫ := by
      rw [chartPt, SqrtUpper.A.inner_gnomF_u]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h2 := pln_eq_inv F h0
    have h3 : pln F (chartPt N F w) = _ := pln_gnomF F _
    rw [h2] at h3
    have h1 := mul_left_cancel₀ (by exact_mod_cast h0.ne') h3
    have h4 := rho_Pc c F i
    rw [← hi, h1] at h4
    exact mul_left_cancel₀ (by exact_mod_cast c.ρpos.ne') h4
  have hpre := ball_diff_preconnected x hs hVfin
  rw [isPreconnected_closed_iff] at hpre
  set Q := Sf X F x s \ P with hQ
  have hQ0 : Q.Nonempty := by
    rw [hQ, sdiff_nonempty]; intro h; exact hPS (Subset.antisymm hP h)
  have hcl : ∀ P' ⊆ Sf X F x s, IsClosed (⋃ t ∈ P', Kt X F t) := fun P' h =>
    isClosed_biUnion_finset fun t ht => isClosed_Kt c.hZ F (mem_Sf.mp (h ht)).1
  have hne : ∀ P' ⊆ Sf X F x s, P'.Nonempty → ((ball x s \ V) ∩ ⋃ t ∈ P', Kt X F t).Nonempty := by
    rintro P' h ⟨t, ht⟩
    obtain ⟨z, h1, h2, h3⟩ := exists_nonvertex c F hsub hG (h ht)
    exact ⟨z, ⟨h1, fun ⟨_, i, hi⟩ => h3 i hi⟩, Set.mem_iUnion₂.mpr ⟨t, ht, h2⟩⟩
  obtain ⟨z, ⟨hzb, hzV⟩, h1, h2⟩ := hpre _ _ (hcl P hP) (hcl Q sdiff_subset) (by
      rintro z ⟨hz, -⟩
      obtain ⟨t, ht, hK⟩ := exists_face c.hZ F z
      have htS : t ∈ Sf X F x s := mem_Sf.mpr ⟨ht, z, hz, hK⟩
      by_cases h : t ∈ P
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, h, hK⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, mem_sdiff.mpr ⟨htS, h⟩, hK⟩)) (hne P hP hP0) (hne Q sdiff_subset hQ0)
  obtain ⟨t, ht, hK⟩ := Set.mem_iUnion₂.mp h1
  obtain ⟨t', ht', hK'⟩ := Set.mem_iUnion₂.mp h2
  obtain ⟨htS, htP⟩ := mem_sdiff.mp ht'
  exact ⟨t, ht, t', htS, htP, share_two c.hZ (mem_Sf.mp (hP ht)).1 (mem_Sf.mp htS).1 hK hK'
    fun i hi => hzV ⟨hzb, i, hi⟩⟩

/-- Two faces with a common edge. -/
theorem edge_osc {t t' : Fin N × Fin N × Fin N} (ht : t ∈ Sf X F x s) (ht' : t' ∈ Sf X F x s) {i j : Fin N}
    (hij : i ≠ j) (h1 : MemT i t) (h2 : MemT j t) (h3 : MemT i t') (h4 : MemT j t') :
    ‖Af X F t' ^ 6 - Af X F t ^ 6‖ ≤ 420 * (Et X R t + Et X R t') := by
  set d := Pc X F j - Pc X F i with hd
  have key : ∀ t ∈ Sf X F x s, MemT i t → MemT j t → ‖Af X F t ^ 6 * d ^ 6 - 1‖ ≤ 210 * Et X R t ∧
      1 / 2 ≤ ‖d ^ 6‖ := by
    intro t ht h1 h2
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hsub hG ht
    obtain ⟨-, -, hb, -, he⟩ := face_ab c F htT hg hz hK
    obtain ⟨hE0, hE, -⟩ := Et_le c hg
    obtain ⟨a1, a2⟩ := side_le c F htT hg hz hK h1 h2 hij
    refine ⟨(a_pow_edge (he i j h1 h2 hij) ?_).trans ?_, ?_⟩
    · calc ‖Bf X F t‖ * ‖d‖ ≤ (3 * Et X R t) * (11 / 10) := by gcongr
        _ ≤ 1 := by linarith
    · calc 63 * (‖Bf X F t‖ * ‖d‖) ≤ 63 * ((3 * Et X R t) * (11 / 10)) := by gcongr
        _ ≤ _ := by linarith
    · rw [norm_pow]
      calc (1 / 2 : ℝ) ≤ (9 / 10) ^ 6 := by norm_num
        _ ≤ ‖d‖ ^ 6 := by gcongr
  obtain ⟨k1, k2⟩ := key t ht h1 h2
  obtain ⟨k3, -⟩ := key t' ht' h3 h4
  have e : (Af X F t' ^ 6 - Af X F t ^ 6) * d ^ 6 =
      (Af X F t' ^ 6 * d ^ 6 - 1) - (Af X F t ^ 6 * d ^ 6 - 1) := by ring
  have h5 : ‖Af X F t' ^ 6 - Af X F t ^ 6‖ * ‖d ^ 6‖ ≤ 210 * Et X R t' + 210 * Et X R t := by
    rw [← norm_mul, e]; exact (norm_sub_le _ _).trans (add_le_add k3 k1)
  nlinarith [norm_nonneg (Af X F t' ^ 6 - Af X F t ^ 6)]

end Osc

/-- **Oscillation.** For `s ≤ 8`, all `A_t⁶` with `t` meeting `ball x s` are within `O(√e)` of one of them. -/
theorem osc_disk {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 8)
    (hsub : ball x (s + 11 / 10) ⊆ ball (0 : ℂ) R) (hG : Gd X F x (s + 11 / 10)) :
    ∃ t₀ ∈ Sf X F x s, ∀ t ∈ Sf X F x s,
      ‖Af X F t ^ 6 - Af X F t₀ ^ 6‖ ^ 2 ≤ 1000 ^ 5 * (eM X F R).real (ball x (s + 11 / 10)) := by
  have hs' : ball x s ⊆ ball (0 : ℂ) R := (ball_subset_ball (by linarith)).trans hsub
  have hG' : Gd X F x s := hG.mono (by linarith)
  obtain ⟨t₀, ht0, hK0⟩ := exists_face c.hZ F x
  have h0 : t₀ ∈ Sf X F x s := mem_Sf.mpr ⟨ht0, x, mem_ball_self hs, hK0⟩
  refine ⟨t₀, h0, ?_⟩
  set m := (eM X F R).real (ball x (s + 11 / 10)) with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hE : ∀ t ∈ Sf X F x s, Et X R t ≤ √(240 * m) := fun t ht =>
    Real.le_sqrt_of_sq_le (Et_mass c F hsub hG' ht hs.le)
  have hch := chain_bound (Sf X F x s) (fun t => Af X F t ^ 6) (η := 840 * √(240 * m)) (by positivity) h0 (by
    intro P hP hP0 hPS
    obtain ⟨t, ht, t', ht', hn, i, j, hij, a, b, c', d⟩ := connect c F hs' hG' hs hP ⟨t₀, hP0⟩ hPS
    refine ⟨t, ht, t', ht', hn, (edge_osc c F hs' hG' (hP ht) ht' hij.ne a b c' d).trans ?_⟩
    linarith [hE t (hP ht), hE t' ht'])
  have hcard := card_Sf c F hsub hG' hs.le hG
  have hcard' : ((Sf X F x s).card : ℝ) ≤ 785 := by
    refine hcard.trans ?_
    have : (s + 11 / 10) ^ 2 ≤ (91 / 10) ^ 2 := by gcongr; linarith
    nlinarith [pi_lt_d2, pi_pos]
  intro t ht
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hch t ht) 2
  refine h1.trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : ((Sf X F x s).card : ℝ) ^ 2 ≤ 785 ^ 2 := by gcongr
  calc ((Sf X F x s).card : ℝ) ^ 2 * (840 ^ 2 * (240 * m)) ≤ 785 ^ 2 * (840 ^ 2 * (240 * m)) := by gcongr
    _ ≤ 1000 ^ 5 * m := by linarith

end Paper3.SqrtLimit.O
