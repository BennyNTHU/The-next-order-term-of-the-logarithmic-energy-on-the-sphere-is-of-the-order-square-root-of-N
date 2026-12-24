import SqrtLimit.O.Mass

/-!
# Node X2, part 2: empty caps, and the number of faces

* `exists_cap`: a face lies in a closed cap whose interior contains no point of the configuration.
* `shrink`: a cap contains a cap of any smaller radius near any of its points.
* `card_faces_le`: at most `2 #S` faces have all their vertices in `S` (Euler).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace Paper3.SqrtLimit.X.ChargeAux

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL

variable {N : ℕ}

theorem norm_sub_sq_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
  rw [norm_sub_sq_real, hx, hy]; ring

theorem exists_cap {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    ∃ (u : Space) (ϱ : ℝ), ‖u‖ = 1 ∧ 0 ≤ ϱ ∧ ϱ ^ 2 < 2 ∧ (∀ i, ϱ ≤ ‖Z i - u‖) ∧ (∀ i, MemT i t → ‖Z i - u‖ = ϱ) ∧
      ∀ x ∈ region Z t, ‖x‖ = 1 ∧ ‖x - u‖ ≤ ϱ := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨v, h1, h2, hh, hmax⟩ := surfTri_weak hZ1 hinj hpos hN ht
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hh)
  set u : Space := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  have hi : ∀ x, ⟪u, x⟫ = ‖v‖⁻¹ * ⟪v, x⟫ := fun x => by rw [hu, real_inner_smul_left]
  set h := ⟪u, Z t.1⟫ with hdef
  have h0 : 0 < h := by rw [hdef, hi]; positivity
  have hm : ∀ i, ⟪u, Z i⟫ ≤ h := fun i => by
    rw [hdef, hi, hi]; exact mul_le_mul_of_nonneg_left (hmax i) (by positivity)
  have hv' : ∀ i, MemT i t → ⟪u, Z i⟫ = h := by
    rintro i (rfl | rfl | rfl)
    · rfl
    · rw [hdef, hi, hi, h1]
    · rw [hdef, hi, hi, h2]
  have sq : ∀ x : Space, ‖x‖ = 1 → ‖x - u‖ ^ 2 = 2 - 2 * ⟪u, x⟫ := fun x hx => by
    rw [norm_sub_sq_unit hx hu1, real_inner_comm]
  have e1 := sq _ (hZ1 t.1)
  rw [← hdef] at e1
  refine ⟨u, ‖Z t.1 - u‖, hu1, norm_nonneg _, by linarith, fun i => ?_, fun i hit => ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [e1, sq _ (hZ1 i)]; linarith [hm i]
  · refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [e1, sq _ (hZ1 i), hv' i hit]
  · rintro x ⟨a, b, ha, hb, hab, he⟩
    have hBu : ⟪u, Bary Z t a b⟫ = h := by
      rw [inner_Bary, hv' _ (memT_snd t), hv' _ (memT_thd t)]; ring
    have hB1 : ‖Bary Z t a b‖ ≤ 1 := norm_Bary_le hZ1 t ha hb hab
    have hB0 : 0 < ‖Bary Z t a b‖ := norm_pos_iff.mpr (by
      intro hx; rw [hx, inner_zero_right] at hBu; linarith)
    have hx1 : ‖x‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hB0.ne']
    refine ⟨hx1, abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2⟩
    rw [e1, sq _ hx1, he, real_inner_smul_right, hBu]
    have : 1 * h ≤ ‖Bary Z t a b‖⁻¹ * h := mul_le_mul_of_nonneg_right ((one_le_inv₀ hB0).mpr hB1) h0.le
    linarith

theorem shrink {u z : Space} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) {r ϱ : ℝ} (hr : 0 < r) (hrϱ : r ≤ ϱ) (hϱ : ϱ ^ 2 < 2)
    (h : ‖u - z‖ ≤ ϱ) : ∃ u' : Space, ‖u'‖ = 1 ∧ ‖u' - z‖ ≤ r ∧ ∀ x : Space, ‖x‖ = 1 → ‖x - u'‖ < r → ‖x - u‖ < ϱ := by
  by_cases hD : ‖u - z‖ ≤ r
  · exact ⟨u, hu, hD, fun x _ hx => hx.trans_le hrϱ⟩
  push Not at hD
  set c := ⟪u, z⟫ with hc
  set c' := 1 - r ^ 2 / 2 with hc'
  have e1 := norm_sub_sq_unit hu hz
  have hcc : c < c' := by nlinarith
  have hc0 : 0 < c := by nlinarith [norm_nonneg (u - z)]
  have hc1 : c' < 1 := by rw [hc']; nlinarith
  have hd : 0 < 1 - c ^ 2 := by nlinarith
  set γ := √((1 - c' ^ 2) / (1 - c ^ 2)) with hγ
  have hq : 0 < (1 - c' ^ 2) / (1 - c ^ 2) := div_pos (by nlinarith) hd
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr hq
  have hγ2 : γ ^ 2 * (1 - c ^ 2) = 1 - c' ^ 2 := by
    rw [hγ, Real.sq_sqrt hq.le, div_mul_cancel₀ _ hd.ne']
  have hγ1 : γ ≤ 1 := by
    rw [hγ, Real.sqrt_le_left zero_le_one, one_pow, div_le_one hd]; nlinarith
  have hβ : 0 ≤ c' - γ * c := by nlinarith
  set u' : Space := (c' - γ * c) • z + γ • u with hu'
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hzu : ⟪z, u⟫ = c := real_inner_comm _ _
  have h1 : ⟪u', z⟫ = c' := by
    rw [hu', inner_add_left, real_inner_smul_left, real_inner_smul_left, hzz, ← hc]; ring
  have h2 : ‖u'‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪u', u⟫ = (c' - γ * c) * c + γ := by
      rw [hu', inner_add_left, real_inner_smul_left, real_inner_smul_left, hzu, huu]; ring
    conv_lhs => rw [hu', inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, this]
    linear_combination hγ2
  refine ⟨u', h2, ?_, fun x hx hxu => ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ hr.le |>.2
    rw [norm_sub_sq_unit h2 hz, h1, hc']; linarith
  · refine lt_of_lt_of_le ?_ h
    refine abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _) |>.2
    have h3 := pow_lt_pow_left₀ hxu (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_unit hx h2] at h3
    rw [norm_sub_sq_unit hx hu, e1]
    have h4 : ⟪x, u'⟫ = (c' - γ * c) * ⟪x, z⟫ + γ * ⟪x, u⟫ := by
      rw [hu', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h5 : ⟪x, z⟫ ≤ 1 := by have := real_inner_le_norm x z; rwa [hx, hz, one_mul] at this
    have h6 := mul_le_mul_of_nonneg_left h5 hβ
    have h7 : γ * c < γ * ⟪x, u⟫ := by rw [hc'] at *; linarith
    have := lt_of_mul_lt_mul_left h7 hγ0.le
    linarith

theorem card_faces_le {Z : Fin N → Space} (hZ : HullConfig Z) {A : Finset (Fin N × Fin N × Fin N)} (hA : A ⊆ T Z)
    {S : Finset (Fin N)} (hS : ∀ t ∈ A, ∀ i, MemT i t → i ∈ S) : A.card ≤ 2 * S.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have h3 : 3 ≤ S.card := by
    obtain ⟨l1, l2⟩ := mem_T_lt (hA ht₀)
    have hsub : ({t₀.1, t₀.2.1, t₀.2.2} : Finset (Fin N)) ⊆ S := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hS _ ht₀ _ (memT_fst _)
      · exact hS _ ht₀ _ (memT_snd _)
      · exact hS _ ht₀ _ (memT_thd _)
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    rw [card_eq_three.mpr ⟨_, _, _, l1.ne, (l1.trans l2).ne, l2.ne, rfl⟩]
  set G := genericRescale Z
  set e := S.equivFin
  set Y : Fin S.card → Space := fun k => G (e.symm k) with hY
  have hE := RouteAExt.delaunay_euler h3 Y
  set E : Finset (Fin N × Fin N) := (S ×ˢ S).filter fun p => strictExposedPair G p.1 p.2 with hEdef
  have hcE : E.card ≤ ∑ i, RouteAExt.delaunayDeg Y i := by
    unfold RouteAExt.delaunayDeg
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => if h : p.1 ∈ S ∧ p.2 ∈ S then ⟨e ⟨p.1, h.1⟩, e ⟨p.2, h.2⟩⟩ else
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩) ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [hEdef, coe_filter, Set.mem_setOf_eq, mem_product] at hp
      obtain ⟨⟨hi, hj⟩, hij, hne, v, hv, hlt⟩ := hp
      simp only [hi, hj, and_self, dif_pos, coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
        Set.mem_setOf_eq, coe_univ, Set.mem_univ]
      refine ⟨?_, ?_, v, ?_, ?_⟩
      · intro h; exact hij (congrArg Subtype.val (e.injective h))
      · simpa [hY] using hne
      · simpa [hY] using hv
      · intro k hk1 hk2
        have q1 : (e.symm k : Fin N) ≠ i := by
          intro h; apply hk1; rw [← e.apply_symm_apply k]; congr 1; exact Subtype.ext h
        have q2 : (e.symm k : Fin N) ≠ j := by
          intro h; apply hk2; rw [← e.apply_symm_apply k]; congr 1; exact Subtype.ext h
        simpa [hY] using hlt _ q1 q2
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
      simp only [hEdef, coe_filter, Set.mem_setOf_eq, mem_product] at hp hp'
      simp only [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2, and_self, dif_pos, Sigma.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
        Subtype.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
  have key := card_mul_le_card_mul (s := A) (t := E) (m := 6) (n := 2)
    (fun t p => MemT p.1 t ∧ MemT p.2 t) ?_ ?_
  · omega
  · rintro ⟨x, y, z⟩ ht
    obtain ⟨l1, l2⟩ := mem_T_lt (hA ht)
    simp only at l1 l2
    have hsub : ({(x, y), (y, x), (y, z), (z, y), (x, z), (z, x)} :
        Finset (Fin N × Fin N)) ⊆ E.bipartiteAbove (fun t p => MemT p.1 t ∧ MemT p.2 t) (x, y, z) := by
      have good : ∀ i j, MemT i (x, y, z) → MemT j (x, y, z) → i ≠ j →
          (i, j) ∈ E.bipartiteAbove (fun t p => MemT p.1 t ∧ MemT p.2 t) (x, y, z) := fun i j hi hj hij => by
        rw [mem_bipartiteAbove]
        exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS _ ht _ hi, hS _ ht _ hj⟩, O.edge_pair hZ (hA ht) hi hj hij⟩, hi, hj⟩
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      have a := memT_fst (x, y, z)
      have b := memT_snd (x, y, z)
      have c := memT_thd (x, y, z)
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact good _ _ a b l1.ne
      · exact good _ _ b a l1.ne'
      · exact good _ _ b c l2.ne
      · exact good _ _ c b l2.ne'
      · exact good _ _ a c (l1.trans l2).ne
      · exact good _ _ c a (l1.trans l2).ne'
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    have a1 := l1.ne
    have a2 := l2.ne
    have a3 := (l1.trans l2).ne
    have b1 := a1.symm
    have b2 := a2.symm
    have b3 := a3.symm
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton] <;> simp [a1, a2, a3, b1, b3]
  · rintro ⟨i, j⟩ hp
    obtain ⟨-, hp⟩ := mem_filter.mp hp
    have hc := card_edge_tri hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 (j := i) (k := j) hp
    rw [← hc]
    refine card_le_card fun t ht => ?_
    rw [mem_bipartiteBelow] at ht
    exact mem_filter.mpr ⟨hA ht.1, ht.2⟩

end Paper3.SqrtLimit.X.ChargeAux
