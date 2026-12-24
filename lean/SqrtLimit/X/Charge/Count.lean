import SqrtLimit.X.Charge.Geom

/-!
# Node X2, part 6: counting faces

* `crosses`: a face with a vertex in a rectangle and one outside meets its boundary.
* `card_near_le`: at most `C (L + 1)` faces meet the neighbourhoods of the columns.
* `row_sum`: the number of faces that cross the rows `y ∈ Y`, summed over a `1`-separated set `Y`, is at most
  `C ((xr − xl) L + e)`. Faces with small caps: `C (xr − xl)` per row. A face with a cap of radius `r ≥ 3` crosses at most
  `3 r` rows, and `Σ r` is paid by the uncovered area (`sum_radius_le`).
-/

noncomputable section

open Real MeasureTheory Metric Finset
open scoped RealInnerProductSpace

namespace Paper3.SqrtLimit.X.ChargeAux

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtLimit.O (Zc)

variable {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ} {D : Piece C₀ δ A L} {xl xr R₁ ε : ℝ}

theorem sph_inj (f : Flat F N L) {w w' : ℂ} (hw : w ∈ Bx L) (hw' : w' ∈ Bx L) (h : sph F N w = sph F N w') :
    w = w' := by
  have h1 := f.lower w hw w' hw'
  rw [h, sub_self, norm_zero, mul_zero] at h1
  have h2 : ‖w - w'‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos f.tpos hc]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

theorem card_faces_planar (c : Ctx X F D) {B : Finset (Fin N × Fin N × Fin N)} (hB : B ⊆ T (Zc X)) (S : Finset ℂ)
    (h : ∀ t ∈ B, ∀ i, MemT i t → ∃ p ∈ S, sph F N p = Zc X i) : (B.card : ℝ) ≤ 2 * S.card := by
  classical
  set I : Finset (Fin N) := univ.filter fun i => ∃ p ∈ S, sph F N p = Zc X i with hI
  have h1 := card_faces_le c.hZ hB (S := I) fun t ht i hi => mem_filter.mpr ⟨mem_univ _, h t ht i hi⟩
  have h2 : I.card ≤ S.card := by
    have hex : ∀ i ∈ I, ∃ p ∈ S, sph F N p = Zc X i := fun i hi => (mem_filter.mp hi).2
    choose! g hg1 hg2 using hex
    refine card_le_card_of_injOn g hg1 fun i hi j hj hij => c.hZ.2.2.1 ?_
    rw [← hg2 i hi, ← hg2 j hj, hij]
  exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)

/-! ## Crossing the boundary of a rectangle -/

theorem region_preconnected {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z) :
    IsPreconnected (region Z t) := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨u, h1, h2, hh, -⟩ := surfTri_weak hZ1 hinj hpos hN ht
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} with hS
  have hconv : Convex ℝ S := by
    rintro ⟨a, b⟩ ⟨a1, a2, a3⟩ ⟨a', b'⟩ ⟨b1, b2, b3⟩ s r hs hr hsr
    simp only [hS, Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    exact ⟨by positivity, by positivity, by nlinarith⟩
  have e : region Z t = (fun p : ℝ × ℝ => ‖Bary Z t p.1 p.2‖⁻¹ • Bary Z t p.1 p.2) '' S := by
    ext x
    constructor
    · rintro ⟨a, b, ha, hb, hab, h⟩
      exact ⟨(a, b), ⟨ha, hb, hab⟩, h.symm⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, h⟩
      exact ⟨a, b, ha, hb, hab, h.symm⟩
  rw [e]
  have hc : Continuous fun p : ℝ × ℝ => Bary Z t p.1 p.2 := by
    unfold Bary bary; fun_prop
  refine hconv.isPreconnected.image _ (ContinuousOn.smul (ContinuousOn.inv₀ hc.norm.continuousOn ?_) hc.continuousOn)
  intro p _ h0
  have h3 := inner_Bary (Z := Z) u t p.1 p.2
  rw [norm_eq_zero.mp h0, inner_zero_right, h1, h2] at h3
  linarith

theorem vertex_region {Z : Fin N → Space} (hZ1 : ∀ i, ‖Z i‖ = 1) {t : Fin N × Fin N × Fin N} {i : Fin N}
    (hi : MemT i t) : Z i ∈ region Z t := by
  rcases hi with rfl | rfl | rfl
  · exact O.mem_region_of_cone (hZ1 _) zero_le_one le_rfl le_rfl (by simp)
  · exact O.mem_region_of_cone (hZ1 _) le_rfl zero_le_one le_rfl (by simp)
  · exact O.mem_region_of_cone (hZ1 _) le_rfl le_rfl zero_le_one (by simp)

theorem isCompact_recC (a b y₀ y₁ : ℝ) : IsCompact (recC a b y₀ y₁) := by
  have e : recC a b y₀ y₁ = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc a b ×ˢ Set.Icc y₀ y₁) := by
    ext z; simp [recC]; tauto
  rw [e]
  exact (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).mpr (isCompact_Icc.prod isCompact_Icc)

theorem crosses (c : Ctx X F D) {a b y₀ y₁ : ℝ} (hsub : recC a b y₀ y₁ ⊆ recC (-A) A 0 L)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) {i j : Fin N} (hi : MemT i t) (hj : MemT j t) {p : ℂ}
    (hp : p ∈ recC a b y₀ y₁) (hpi : sph F N p = Zc X i) (hjn : ∀ w ∈ recC a b y₀ y₁, sph F N w ≠ Zc X j) :
    ∃ z ∈ recC a b y₀ y₁, sph F N z ∈ region (Zc X) t ∧ (z.re = a ∨ z.re = b ∨ z.im = y₀ ∨ z.im = y₁) := by
  have hf := c.fl
  have ht0 := hf.tpos
  have hBx : ∀ w ∈ recC a b y₀ y₁, w ∈ Bx L := fun w hw => mem_Bx c.hAL (hsub hw)
  have hc : ContinuousOn (sph F N) (recC a b y₀ y₁) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (2 * tN N).toNNReal) fun w hw w' hw' => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact (hf.upper w (hBx w hw) w' (hBx w' hw')).trans (le_of_eq (by rw [Real.coe_toNNReal _ (by positivity)]; ring))
  set K := region (Zc X) t with hK
  set T1 := sph F N '' recC a b y₀ y₁ with hT1
  have hT1c : IsClosed T1 := ((isCompact_recC a b y₀ y₁).image_of_continuousOn hc).isClosed
  have hKpre := region_preconnected c.hZ ht
  have hiK : Zc X i ∈ K := vertex_region c.hZ.2.1 hi
  have hjK : Zc X j ∈ K := vertex_region c.hZ.2.1 hj
  have hjT : Zc X j ∉ T1 := by rintro ⟨w, hw, h⟩; exact hjn w hw h
  obtain ⟨x, hxK, ⟨z, hz, rfl⟩, hx2⟩ := isPreconnected_closed_iff.mp hKpre T1 (closure (K \ T1)) hT1c isClosed_closure
    (fun x hx => by
      by_cases h : x ∈ T1
      · exact Or.inl h
      · exact Or.inr (subset_closure ⟨hx, h⟩)) ⟨_, hiK, p, hp, hpi⟩ ⟨_, hjK, subset_closure ⟨hjK, hjT⟩⟩
  refine ⟨z, hz, hxK, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  obtain ⟨z1, z2, z3, z4⟩ := hz
  -- a small disk around `z` lies in the rectangle
  set m := min (min (z.re - a) (b - z.re)) (min (z.im - y₀) (y₁ - z.im)) with hm
  have hm0 : 0 < m := by
    have g1 : 0 < z.re - a := sub_pos.mpr (lt_of_le_of_ne z1 (Ne.symm n1))
    have g2 : 0 < b - z.re := sub_pos.mpr (lt_of_le_of_ne z2 n2)
    have g3 : 0 < z.im - y₀ := sub_pos.mpr (lt_of_le_of_ne z3 (Ne.symm n3))
    have g4 : 0 < y₁ - z.im := sub_pos.mpr (lt_of_le_of_ne z4 n4)
    exact lt_min (lt_min g1 g2) (lt_min g3 g4)
  have hzr : z ∈ recC (-A) A 0 L := hsub ⟨z1, z2, z3, z4⟩
  have hL : 0 < L := by
    have : m ≤ y₁ - z.im := (min_le_right _ _).trans (min_le_right _ _)
    by_contra hL
    push Not at hL
    have e1 : (⟨z.re, y₁⟩ : ℂ) ∈ recC a b y₀ y₁ := ⟨z1, z2, by change y₀ ≤ y₁; linarith, le_rfl⟩
    have e2 := (hsub e1).2.2.2
    have e3 := hzr.2.2.1
    change y₁ ≤ L at e2
    linarith
  obtain ⟨x, ⟨hxK, hxT⟩, hxz⟩ := Metric.mem_closure_iff.mp hx2 (tN N * min L (m / 2)) (by positivity)
  rw [dist_comm, dist_eq_norm] at hxz
  have hx1 : ‖x‖ = 1 := by
    obtain ⟨u, ϱ, -, -, -, -, -, hreg⟩ := exists_cap c.hZ ht
    exact (hreg x hxK).1
  obtain ⟨w, hw, rfl⟩ := hf.surj x hx1 z (mem_L c.hAL hzr) (hxz.le.trans (by gcongr; exact min_le_left _ _))
  have g1 := hf.lower w hw z (mem_Bx c.hAL hzr)
  have g2 : ‖w - z‖ ≤ m := by
    have : tN N * min L (m / 2) ≤ tN N * (m / 2) := by gcongr; exact min_le_right _ _
    have : tN N * ‖w - z‖ ≤ tN N * m := by linarith
    exact le_of_mul_le_mul_left this ht0
  obtain ⟨b1, b2⟩ := re_le g2
  obtain ⟨b3, b4⟩ := im_le g2
  have k1 : m ≤ z.re - a := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : m ≤ b - z.re := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : m ≤ z.im - y₀ := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : m ≤ y₁ - z.im := (min_le_right _ _).trans (min_le_right _ _)
  exact hxT ⟨w, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩

/-! ## Faces near the columns -/

open Classical in
/-- The faces that meet the neighbourhood of a column. -/
def nearF (X : Configuration N) (F : Frame) (L xl xr R₁ : ℝ) : Finset (Fin N × Fin N × Fin N) :=
  (T (Zc X)).filter fun t => ∃ z, Mid L xl xr R₁ z ∧ Near xl xr z ∧ sph F N z ∈ region (Zc X) t

open Classical in
/-- The faces that cross the row `y` away from the columns. -/
def rowF (X : Configuration N) (F : Frame) (L xl xr R₁ y : ℝ) : Finset (Fin N × Fin N × Fin N) :=
  (T (Zc X)).filter fun t => ∃ z, z.im = y ∧ Mid L xl xr R₁ z ∧ ¬ Near xl xr z ∧ sph F N z ∈ region (Zc X) t

theorem card_near_le (c : Ctx X F D) (hL : 0 ≤ L)
    (h : ∀ t ∈ T (Zc X), ∀ z, Mid L xl xr R₁ z → Near xl xr z → sph F N z ∈ region (Zc X) t →
      ∀ i, MemT i t → ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - z‖ ≤ 7) :
    ((nearF X F L xl xr R₁).card : ℝ) ≤ 504 * (L + 1) := by
  classical
  set S₁ := D.P.filter fun p => xl - 7 ≤ p.re ∧ p.re ≤ xl + 13 with hS₁
  set S₂ := D.P.filter fun p => xr - 13 ≤ p.re ∧ p.re ≤ xr + 7 with hS₂
  have h1 := card_faces_planar c (B := nearF X F L xl xr R₁) (filter_subset _ _) (S₁ ∪ S₂) (by
    intro t ht i hi
    obtain ⟨htT, z, hm, hn, hz⟩ := mem_filter.mp ht
    obtain ⟨p, hp, hpi, hpz⟩ := h t htT z hm hn hz i hi
    obtain ⟨a1, a2⟩ := re_le hpz
    refine ⟨p, mem_union.mpr ?_, hpi⟩
    rcases hn with hn | hn
    · exact Or.inl (mem_filter.mpr ⟨hp, by linarith [hm.1], by linarith⟩)
    · exact Or.inr (mem_filter.mpr ⟨hp, by linarith, by linarith [hm.2.1]⟩))
  have pk : ∀ a : ℝ, ((D.P.filter fun p => a ≤ p.re ∧ p.re ≤ a + 20).card : ℝ) ≤ 6 * ((a + 20 - a + 1) * (L - 0 + 1)) :=
    fun a => packing (fun p hp p' hp' => D.sep p (mem_filter.mp hp).1 p' (mem_filter.mp hp').1) (by linarith) hL
      fun p hp => by
        obtain ⟨hp, h1, h2⟩ := mem_filter.mp hp
        exact ⟨h1, h2, (D.mem_P p hp).2.2⟩
  have p1 := pk (xl - 7)
  have p2 := pk (xr - 13)
  rw [show xl - 7 + 20 = xl + 13 by ring] at p1
  rw [show xr - 13 + 20 = xr + 7 by ring] at p2
  have h2 : ((S₁ ∪ S₂).card : ℝ) ≤ S₁.card + S₂.card := by exact_mod_cast card_union_le _ _
  linarith

/-! ## Rows -/

/-- A `1`-separated set of diameter `ℓ` has at most `ℓ + 1` elements. -/
theorem sep_card {Y : Finset ℝ} (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 1 ≤ |y - y'|) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, y - y' ≤ ℓ) : (Y.card : ℝ) ≤ ℓ + 1 := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  set a := Y.min' hne
  have ha : a ∈ Y := Y.min'_mem hne
  have h1 : Y.card ≤ (Finset.range (⌊ℓ⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun y => ⌊y - a⌋₊) ?_ ?_
    · intro y hy
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (h y hy a ha))
    · intro y hy y' hy' hyy
      by_contra hne'
      have e1 := hY y hy y' hy' hne'
      have g1 := Nat.floor_le (sub_nonneg.mpr (Y.min'_le y hy))
      have g2 := Nat.floor_le (sub_nonneg.mpr (Y.min'_le y' hy'))
      have g3 := Nat.lt_floor_add_one (y - a)
      have g4 := Nat.lt_floor_add_one (y' - a)
      have hyy' : (⌊y - a⌋₊ : ℝ) = ⌊y' - a⌋₊ := by exact_mod_cast hyy
      have : |y - y'| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  rw [card_range] at h1
  have h2 : (Y.card : ℝ) ≤ ⌊ℓ⌋₊ + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le hℓ]

/-- Area far from all points is paid by the excess. -/
theorem uncovered_le (c : Ctx X F D) (hA : 0 < A) (hL : 0 ≤ L) {U : Set ℂ} (hU : MeasurableSet U) (hsub : U ⊆ inner A L)
    (h : ∀ w ∈ U, ∀ p ∈ D.P, 3 / 4 < ‖w - p‖) :
    alp / 2 * volume.real U ≤ 2 * D.e.real (recC (-A) A 0 L) + 2 * L := by
  have hf := D.finite_e
  have hK : U \ ⋃ p ∈ D.P, D.K p = U := by
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr fun w hw hw' => ?_)
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw'
    have h3 := D.K_sub p hp hwp
    rw [mem_closedBall, dist_eq_norm] at h3
    linarith [h w hw p hp]
  have hP : ∀ p ∈ D.P, p ∉ U := fun p hp hpU => by
    have := h p hpU p hp
    rw [sub_self, norm_zero] at this; linarith
  have hex := D.excess U hsub hU
  rw [hK, sum_eq_zero fun p hp => Set.indicator_of_notMem (hP p hp) _,
    sum_eq_zero fun p hp => Set.indicator_of_notMem (hP p hp) _] at hex
  have h5 : 0 ≤ (∫ w in U, ‖D.E w - gradient (logPot D.P D.Z) w‖ ^ 2) / (4 * π) :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have hsub2 : U ⊆ recC (-A) A 0 L := fun w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hsub hw
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h6 : D.e.real U ≤ D.e.real (recC (-A) A 0 L) := measureReal_mono hsub2
  obtain ⟨v1, v2⟩ := vol_rect (a := -A) (b := A) (c := 0) (d := L) (by linarith) hL
  have h7 : volume.real U ≤ (A - -A) * (L - 0) := by
    rw [← v1]; exact measureReal_mono hsub2 v2.ne
  have h8 : D.s * volume.real U ≤ 2 * L := by
    calc D.s * volume.real U ≤ D.s * ((A - -A) * (L - 0)) := mul_le_mul_of_nonneg_left h7 D.s_nonneg
      _ = 2 * L * (D.s * A) := by ring
      _ ≤ 2 * L * 1 := by gcongr; exact D.s_mul_le.trans c.hδ
      _ = _ := mul_one _
  have h9 : (1 + δ) * D.e.real U ≤ 2 * D.e.real (recC (-A) A 0 L) := by
    have h0 : 0 ≤ D.e.real U := measureReal_nonneg
    have := c.hδ
    nlinarith
  linarith

theorem row_sum (c : Ctx X F D) (k : Cols D xl xr R₁ ε) (hL : 1 ≤ L) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 1 ≤ |y - y'|) (hH : ∀ y ∈ Y, Ht L xl xr R₁ y) :
    ∑ y ∈ Y, ((rowF X F L xl xr R₁ y).card : ℝ) ≤
      (1000 + 240000 / alp) * ((xr - xl) * L + D.e.real (recC (-A) A 0 L) + 1) := by
  classical
  have hα := alp_pos
  have ht := c.fl.tpos
  have hR := k.hR
  have hkl := k.hl
  have hkr := k.hr
  have hlr := k.hlr
  have hA : 0 < A := by linarith
  have he0 : 0 ≤ D.e.real (recC (-A) A 0 L) := measureReal_nonneg
  have hW0 : 0 < xr - xl := by linarith
  by_cases hW : xr - xl ≤ 12
  · -- the rectangle lies near the columns
    have : ∀ y ∈ Y, ((rowF X F L xl xr R₁ y).card : ℝ) = 0 := by
      intro y _
      rw [Nat.cast_eq_zero, card_eq_zero, rowF, filter_eq_empty_iff]
      rintro t - ⟨z, -, hm, hn, -⟩
      unfold Near at hn
      push Not at hn
      linarith [hn.1, hn.2]
    rw [sum_eq_zero this]
    positivity
  push Not at hW
  -- the caps
  have hcap : ∀ t, ∃ (u : Space) (r : ℝ), t ∈ T (Zc X) → Cap X u (tN N * r) ∧ 0 ≤ r ∧
      (∀ i, MemT i t → ‖Zc X i - u‖ = tN N * r) ∧ ∀ x ∈ region (Zc X) t, ‖x - u‖ ≤ tN N * r := by
    intro t
    by_cases htT : t ∈ T (Zc X)
    · obtain ⟨u, ϱ, h1, h2, h3, h4, h5, h6⟩ := exists_cap c.hZ htT
      have e : tN N * (ϱ / tN N) = ϱ := by field_simp
      exact ⟨u, ϱ / tN N, fun _ => ⟨by rw [e]; exact ⟨h1, h2, h3, h4⟩, by positivity, by rwa [e],
        by rw [e]; exact fun x hx => (h6 x hx).2⟩⟩
    · exact ⟨0, 0, fun h => absurd h htT⟩
  choose u r hur using hcap
  set sm : ℝ → Finset (Fin N × Fin N × Fin N) := fun y => (rowF X F L xl xr R₁ y).filter fun t => r t < 3 with hsm
  set bg : ℝ → Finset (Fin N × Fin N × Fin N) := fun y => (rowF X F L xl xr R₁ y).filter fun t => ¬ r t < 3 with hbg
  have hsplit : ∀ y, ((rowF X F L xl xr R₁ y).card : ℝ) = (sm y).card + (bg y).card := fun y => by
    exact_mod_cast (card_filter_add_card_filter_not (s := rowF X F L xl xr R₁ y) fun t => r t < 3).symm
  -- small caps
  have hsmall : ∀ y ∈ Y, ((sm y).card : ℝ) ≤ 405 * (xr - xl) := by
    intro y hy
    have h1 := card_faces_planar c (B := sm y) ((filter_subset _ _).trans (filter_subset _ _))
      (D.P.filter fun p => xl - 7 ≤ p.re ∧ p.re ≤ xr + 7 ∧ y - 7 ≤ p.im ∧ p.im ≤ y + 7) (by
        intro t ht i hi
        obtain ⟨ht, hrt⟩ := mem_filter.mp ht
        obtain ⟨htT, z, hzy, hm, -, hz⟩ := mem_filter.mp ht
        obtain ⟨-, -, hv, hreg⟩ := hur t htT
        obtain ⟨p, hp, hpi, hpz⟩ := small_vertices c k hv hm (hreg _ hz) (by gcongr) i hi
        obtain ⟨a1, a2⟩ := re_le hpz
        obtain ⟨a3, a4⟩ := im_le hpz
        obtain ⟨m1, m2, -, -⟩ := hm
        exact ⟨p, mem_filter.mpr ⟨hp, by linarith, by linarith, by linarith, by linarith⟩, hpi⟩)
    have h2 := packing (P := D.P.filter fun p => xl - 7 ≤ p.re ∧ p.re ≤ xr + 7 ∧ y - 7 ≤ p.im ∧ p.im ≤ y + 7)
      (fun p hp p' hp' => D.sep p (mem_filter.mp hp).1 p' (mem_filter.mp hp').1) (by linarith) (by linarith)
      fun p hp => (mem_filter.mp hp).2
    have e : (xr + 7 - (xl - 7) + 1) * (y + 7 - (y - 7) + 1) = 15 * (xr - xl + 15) := by ring
    rw [e] at h2
    linarith
  have hYc : (Y.card : ℝ) ≤ 2 * L := by
    have := sep_card hY (ℓ := L) (by linarith) fun y hy y' hy' => by
      have h1 := hH y hy
      have h2 := hH y' hy'
      unfold Ht at h1 h2
      linarith [h1.2, h2.1]
    linarith
  have hS1 : ∑ y ∈ Y, ((sm y).card : ℝ) ≤ 810 * ((xr - xl) * L) := by
    calc _ ≤ ∑ _y ∈ Y, 405 * (xr - xl) := sum_le_sum hsmall
      _ = Y.card * (405 * (xr - xl)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * L * (405 * (xr - xl)) := by gcongr
      _ = _ := by ring
  -- big caps
  set B := Y.biUnion bg with hB
  have hBig : ∀ t, ∃ q : ℂ, t ∈ B → ∃ y, Ht L xl xr R₁ y ∧ |q.im - y| ≤ r t + 1 / 100 ∧
      (∀ p ∈ D.P, r t - 1 / 100 ≤ ‖p - q‖) ∧
      xl - 3 ≤ q.re - r t ∧ q.re + r t ≤ xr + 3 ∧ r t < 2 * (xr - xl) ∧
      ∀ i, MemT i t → ∃ p ∈ D.P, sph F N p = Zc X i ∧ ‖p - q‖ ≤ r t + 1 / 100 := by
    intro t
    by_cases htB : t ∈ B
    · obtain ⟨y, hy, htb⟩ := mem_biUnion.mp htB
      obtain ⟨htr, hr3⟩ := mem_filter.mp htb
      obtain ⟨htT, z, hzy, hm, hn, hz⟩ := mem_filter.mp htr
      obtain ⟨hc, -, hv, hreg⟩ := hur t htT
      obtain ⟨q, -, -, q1, q2, q3, q4, q5, q6⟩ := cap_big c k hc hm hn (by rw [hzy]; exact hH y hy) (hreg _ hz)
      refine ⟨q, fun _ => ⟨y, hH y hy, ?_, q2, q3, q4, q5, fun i hi => q6 i (hv i hi)⟩⟩
      obtain ⟨a1, a2⟩ := im_le q1
      rw [hzy] at a1 a2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact ⟨0, fun h => absurd h htB⟩
  choose q hq using hBig
  have hBT : B ⊆ T (Zc X) := fun t ht => by
    obtain ⟨y, -, h⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp (mem_filter.mp h).1).1
  have hB3 : ∀ t ∈ B, 3 ≤ r t := fun t ht => by
    obtain ⟨y, -, h⟩ := mem_biUnion.mp ht
    exact not_lt.mp (mem_filter.mp h).2
  set V : Fin N × Fin N × Fin N → Finset ℂ := fun t =>
    D.P.filter fun p => (∃ i, MemT i t ∧ sph F N p = Zc X i) ∧ ‖p - q t‖ ≤ r t + 1 / 100 with hV
  have hVi : ∀ t ∈ B, ∀ i, MemT i t → ∃ p ∈ V t, sph F N p = Zc X i := fun t ht i hi => by
    obtain ⟨y, -, -, -, -, -, -, h⟩ := hq t ht
    obtain ⟨p, hp, hpi, hpq⟩ := h i hi
    exact ⟨p, mem_filter.mpr ⟨hp, ⟨i, hi, hpi⟩, hpq⟩, hpi⟩
  have hsum := sum_radius_le B q r V D.P D.sep hB3 (fun t ht => (hq t ht).choose_spec.2.2.1)
    (fun t _ => filter_subset _ _) (fun t ht => by
      obtain ⟨p, hp, -⟩ := hVi t ht _ (memT_fst t); exact ⟨p, hp⟩)
    (fun t _ p hp => (mem_filter.mp hp).2.2) (fun B' hB' => card_faces_planar c (hB'.trans hBT) _ fun t ht i hi => by
      obtain ⟨p, hp, hpi⟩ := hVi t (hB' ht) i hi
      exact ⟨p, mem_biUnion.mpr ⟨t, ht, hp⟩, hpi⟩)
  have hunc := uncovered_le c hA (by linarith) (U := ⋃ t ∈ B, ball (q t) (r t / 2))
    (B.measurableSet_biUnion fun _ _ => measurableSet_ball) (by
      refine Set.iUnion₂_subset fun t ht w hw => ?_
      obtain ⟨y, ⟨y1, y2⟩, hqy, -, q3, q4, q5, -⟩ := hq t ht
      have h3 := hB3 t ht
      rw [mem_ball, dist_eq_norm] at hw
      obtain ⟨a1, a2⟩ := re_le hw.le
      obtain ⟨a3, a4⟩ := im_le hw.le
      obtain ⟨b1, b2⟩ := abs_le.1 hqy
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩) (by
      intro w hw p hp
      obtain ⟨t, ht, hw⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨y, -, -, q2, -⟩ := hq t ht
      have h3 := hB3 t ht
      rw [mem_ball, dist_eq_norm] at hw
      have h4 := norm_sub_le_norm_sub_add_norm_sub p w (q t)
      rw [norm_sub_rev p w] at h4
      linarith [q2 p hp])
  -- the rows crossed by one face
  have hrows : ∀ t ∈ B, ((Y.filter fun y => t ∈ bg y).card : ℝ) ≤ 3 * r t := by
    intro t ht
    have h3 := hB3 t ht
    have := sep_card (Y := Y.filter fun y => t ∈ bg y) (fun y hy y' hy' => hY y (mem_filter.mp hy).1 y' (mem_filter.mp hy').1)
      (ℓ := 2 * r t + 1 / 100) (by linarith) (by
        intro y hy y' hy'
        obtain ⟨htT, z, hzy, hm, -, hz⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hy).2).1
        obtain ⟨-, z', hzy', hm', -, hz'⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hy').2).1
        obtain ⟨-, -, -, hreg⟩ := hur t htT
        have g1 := norm_sub_le_norm_sub_add_norm_sub (sph F N z) (u t) (sph F N z')
        rw [norm_sub_rev (u t)] at g1
        have g2 := iso_le c.fl (mem_Bx c.hAL (hm.rect k)) (mem_Bx c.hAL (hm'.rect k)) (b := 2 * r t)
          (g1.trans (by linarith [hreg _ hz, hreg _ hz']))
        rw [← hzy, ← hzy']
        linarith [(im_le g2).1])
    linarith
  have hS2 : ∑ y ∈ Y, ((bg y).card : ℝ) ≤ 3 * ∑ t ∈ B, r t := by
    have e : ∀ y ∈ Y, ((bg y).card : ℝ) = ∑ t ∈ B, if t ∈ bg y then 1 else 0 := fun y hy => by
      have hs : bg y ⊆ B := subset_biUnion_of_mem bg hy
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.mpr hs]
    rw [sum_congr rfl e, sum_comm, mul_sum]
    refine sum_le_sum fun t ht => ?_
    refine le_trans (le_of_eq ?_) (hrows t ht)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl fun y _ => hsplit y, sum_add_distrib]
  set v := volume.real (⋃ t ∈ B, ball (q t) (r t / 2))
  set e := D.e.real (recC (-A) A 0 L)
  have h1 : v ≤ 4 / alp * (e + L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
  have h2 : L ≤ (xr - xl) * L := by nlinarith
  have h3 : v ≤ 4 / alp * ((xr - xl) * L + e + 1) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h4 : 240000 / alp * ((xr - xl) * L + e + 1) = 60000 * (4 / alp * ((xr - xl) * L + e + 1)) := by ring
  have h5 : 0 ≤ (xr - xl) * L := by positivity
  rw [add_mul, h4]
  linarith

end Paper3.SqrtLimit.X.ChargeAux
