import SqrtLimit.U.Defs

/-!
# Node U, (K), part 1: from raw arcs to a skeleton

`Raw`: finitely many regions and finitely many **open** arcs, each with a block or none, indexed by any finite types. The
condition on the two sides of an arc is local (`Raw.Good.sides`) and different open arcs are disjoint. `exists_skeleton`:
the arcs are shortened by a small `δ` at both ends (the ends and the arcs without block become lump arcs), and compactness
gives the common width `w₀` of the tubes.
-/

noncomputable section

open Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.Skel

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame rad)
open Paper3.SqrtUpper.A3 (wallChart)

theorem arc_eq (F : Frame) (t : ℝ) : arc F t = cos t • F.u + sin t • F.v := by
  have : -Complex.I * ((t : ℂ) * Complex.I) = (t : ℂ) := by
    rw [mul_comm, mul_assoc]; simp
  rw [arc, wallChart, this, Frame.Ψ]
  simp [rad]

theorem continuous_wall (F : Frame) : Continuous (wallChart F) := by
  unfold wallChart Frame.Ψ rad
  fun_prop

/-- Regions and open arcs. -/
structure Raw (R I : Type) where
  Ω : R → Set Point
  H : R → Frame
  F : I → Frame
  a : I → ℝ
  b : I → ℝ
  l : I → R
  r : I → R
  blk : I → Option Block

/-- The price per length of an arc. -/
def dens (K : ℝ) : Option Block → ℝ
  | none => K
  | some b => max 0 (b.eLen + K * b.tol)

structure Raw.Good {R I : Type} (s : Raw R I) (J : ℕ) (m₁ Λ : ℝ) : Prop where
  isOpen_Ω : ∀ i, IsOpen (s.Ω i)
  disj : ∀ i i', i ≠ i' → Disjoint (s.Ω i) (s.Ω i')
  near : ∀ i, ∀ P ∈ s.Ω i, ‖(P : Space) - (s.H i).u‖ ≤ 3 / 2 * (1 / 2) ^ J
  a_ge : ∀ i, -1 ≤ s.a i
  ab : ∀ i, s.a i < s.b i
  b_le : ∀ i, s.b i ≤ 1
  /-- the two sides of an arc, locally -/
  sides : ∀ i, ∀ t ∈ Ioo (s.a i) (s.b i), ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I),
    (z.re < 0 → ∃ P ∈ s.Ω (s.l i), (P : Space) = wallChart (s.F i) z) ∧
      (0 < z.re → ∃ P ∈ s.Ω (s.r i), (P : Space) = wallChart (s.F i) z)
  arcs : ∀ i i', i ≠ i' → ∀ t ∈ Ioo (s.a i) (s.b i), ∀ t' ∈ Ioo (s.a i') (s.b i'), arc (s.F i) t ≠ arc (s.F i') t'
  cover : ∀ P : Point, (∃ i, P ∈ s.Ω i) ∨ ∃ i t, s.a i ≤ t ∧ t ≤ s.b i ∧ (P : Space) = arc (s.F i) t
  fit_r : ∀ i, ∀ b ∈ s.blk i, misor (relAng (s.F i) (s.H (s.r i)) - b.βr - 3 * b.m) ≤ 21 / 20 * b.m
  fit_l : ∀ i, ∀ b ∈ s.blk i, misor (relAng (s.F i) (s.H (s.l i)) - b.βl - 3 * b.m) ≤ 21 / 20 * b.m
  m_le : ∀ i, ∀ b ∈ s.blk i, b.m ≤ m₁
  m_ge : ∀ i, ∀ b ∈ s.blk i, Λ * (1 / 4) ^ J ≤ b.m

/-- The segment `{i t : a ≤ t ≤ b}`. -/
def seg (a b : ℝ) : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc a b

theorem isCompact_seg (a b : ℝ) : IsCompact (seg a b) := isCompact_Icc.image (by fun_prop)

theorem mem_seg_dist {a b : ℝ} {z : ℂ} (h1 : a ≤ z.im) (h2 : z.im ≤ b) :
    ((z.im : ℂ) * Complex.I) ∈ seg a b ∧ dist z ((z.im : ℂ) * Complex.I) = |z.re| := by
  refine ⟨⟨z.im, ⟨h1, h2⟩, rfl⟩, ?_⟩
  have : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by
    apply Complex.ext <;> simp
  rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs]

/-- An open condition on a segment holds in a thin tube around it. -/
theorem eventually_tube {a b : ℝ} {p : ℂ → Prop} (h : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), p z) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ z : ℂ, |z.re| < w → a ≤ z.im → z.im ≤ b → p z := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_seg a b).exists_thickening_subset_open (isOpen_interior (s := {z | p z}))
    (by rintro _ ⟨t, ht, rfl⟩; exact mem_interior_iff_mem_nhds.mpr (h t ht))
  filter_upwards [Ioo_mem_nhdsGT hδ] with w hw z hz h1 h2
  obtain ⟨hm, hd⟩ := mem_seg_dist h1 h2
  exact interior_subset (hsub (mem_thickening_iff.mpr ⟨_, hm, by rw [hd]; exact hz.trans hw.2⟩))

/-- Two disjoint closed arcs have disjoint thin tubes. -/
theorem eventually_tubes {F F' : Frame} {a b a' b' : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a' b', arc F t ≠ arc F' t') :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ z z' : ℂ, |z.re| < w → a ≤ z.im → z.im ≤ b → |z'.re| < w → a' ≤ z'.im → z'.im ≤ b' →
      wallChart F z ≠ wallChart F' z' := by
  have ho : IsOpen {p : ℂ × ℂ | wallChart F p.1 ≠ wallChart F' p.2} :=
    isOpen_ne_fun ((continuous_wall F).comp continuous_fst) ((continuous_wall F').comp continuous_snd)
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_seg a b).prod (isCompact_seg a' b')).exists_thickening_subset_open ho
    (by rintro ⟨_, _⟩ ⟨⟨t, ht, rfl⟩, t', ht', rfl⟩; exact h t ht t' ht')
  filter_upwards [Ioo_mem_nhdsGT hδ] with w hw z z' hz h1 h2 hz' h1' h2'
  obtain ⟨hm, hd⟩ := mem_seg_dist h1 h2
  obtain ⟨hm', hd'⟩ := mem_seg_dist h1' h2'
  refine @hsub (z, z') (mem_thickening_iff.mpr ⟨(_, _), ⟨hm, hm'⟩, ?_⟩)
  rw [Prod.dist_eq, hd, hd']
  exact max_lt (hz.trans hw.2) (hz'.trans hw.2)

/-- **From raw arcs to a skeleton.** -/
theorem exists_skeleton {R I : Type} [Fintype R] [Fintype I] (s : Raw R I) {J : ℕ} {m₁ Λ : ℝ}
    (h : s.Good J m₁ Λ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ sk : Skeleton, sk.Good J m₁ Λ ∧ sk.nR = Fintype.card R ∧
      sk.price K ≤ ∑ i, (s.b i - s.a i) * dens K (s.blk i) + ε := by
  classical
  -- the amount by which the arcs are shortened
  obtain ⟨δ, hδ0, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i, 2 * δ < s.b i - s.a i) ∧
      K * (Fintype.card I * (2 * δ)) ≤ ε := by
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 2 * δ < s.b i - s.a i := by
      rw [eventually_all]
      intro i
      have hc : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually_lt_const (by linarith [h.ab i])
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * (Fintype.card I * (2 * δ)) < ε := by
      have hc : Tendsto (fun δ : ℝ => K * (Fintype.card I * (2 * δ))) (𝓝[>] 0) (𝓝 (K * (Fintype.card I * (2 * 0)))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually_lt_const (by simpa using hε)
    obtain ⟨δ, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and (e1.and e2)).exists
    exact ⟨δ, h0, h1, h2.le⟩
  let IB := {i : I // (s.blk i).isSome}
  let IL := {i : I // ¬ (s.blk i).isSome} ⊕ (I × Bool)
  let eR := (Fintype.equivFin R).symm
  let eB := (Fintype.equivFin IB).symm
  let eL := (Fintype.equivFin IL).symm
  let bl : IB → Block := fun i => (s.blk i.1).get i.2
  have hbl : ∀ i : IB, bl i ∈ s.blk i.1 := fun i => Option.get_mem _
  let Fl : IL → Frame := Sum.elim (fun i => s.F i.1) (fun i => s.F i.1)
  let al : IL → ℝ := Sum.elim (fun i => s.a i.1) (fun i => if i.2 then s.a i.1 else s.b i.1 - δ)
  let bu : IL → ℝ := Sum.elim (fun i => s.b i.1) (fun i => if i.2 then s.a i.1 + δ else s.b i.1)
  let sk : Skeleton :=
    { nR := Fintype.card R
      nB := Fintype.card IB
      nL := Fintype.card IL
      Ω := fun i => s.Ω (eR i)
      H := fun i => s.H (eR i)
      F := fun j => s.F (eB j).1
      a := fun j => s.a (eB j).1 + δ
      b := fun j => s.b (eB j).1 - δ
      l := fun j => eR.symm (s.l (eB j).1)
      r := fun j => eR.symm (s.r (eB j).1)
      blk := fun j => bl (eB j)
      F' := fun j => Fl (eL j)
      a' := fun j => al (eL j)
      b' := fun j => bu (eL j) }
  have hsub : ∀ i : I, Icc (s.a i + δ) (s.b i - δ) ⊆ Ioo (s.a i) (s.b i) :=
    fun i t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨sk, ?_, rfl, ?_⟩
  · constructor
    · exact fun i => h.isOpen_Ω _
    · exact fun i i' hii => h.disj _ _ (fun e => hii (eR.injective e))
    · exact fun i => h.near _
    · intro j
      have := h.a_ge (eB j).1; have := h.b_le (eB j).1; have := hδ (eB j).1
      exact ⟨by change -1 ≤ s.a (eB j).1 + δ; linarith,
        by change s.a (eB j).1 + δ ≤ s.b (eB j).1 - δ; linarith,
        by change s.b (eB j).1 - δ ≤ 1; linarith⟩
    · intro j
      change -1 ≤ al (eL j) ∧ al (eL j) ≤ bu (eL j) ∧ bu (eL j) ≤ 1
      rcases eL j with i | ⟨i, b⟩
      · exact ⟨h.a_ge _, (h.ab _).le, h.b_le _⟩
      · have := h.a_ge i; have := h.b_le i; have := hδ i
        cases b <;> simp only [al, bu, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have e1 : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ j : Fin sk.nB, ∀ z : ℂ, |z.re| < w → sk.a j ≤ z.im → z.im ≤ sk.b j →
          (z.re < 0 → ∃ P ∈ sk.Ω (sk.l j), (P : Space) = wallChart (sk.F j) z) ∧
          (0 < z.re → ∃ P ∈ sk.Ω (sk.r j), (P : Space) = wallChart (sk.F j) z) := by
        rw [eventually_all]
        intro j
        refine eventually_tube fun t ht => ?_
        have := h.sides (eB j).1 t (hsub _ ht)
        simpa only [sk, Equiv.apply_symm_apply] using this
      have e2 : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ j j' : Fin sk.nB, j ≠ j' → ∀ z z' : ℂ, |z.re| < w → sk.a j ≤ z.im →
          z.im ≤ sk.b j → |z'.re| < w → sk.a j' ≤ z'.im → z'.im ≤ sk.b j' →
          wallChart (sk.F j) z ≠ wallChart (sk.F j') z' := by
        rw [eventually_all]
        intro j
        rw [eventually_all]
        intro j'
        rw [eventually_imp_distrib_left]
        intro hjj
        refine eventually_tubes fun t ht t' ht' => ?_
        refine h.arcs (eB j).1 (eB j').1 (fun e => hjj (eB.injective (Subtype.ext e))) t (hsub _ ht) t' (hsub _ ht')
      obtain ⟨w, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and (e1.and e2)).exists
      exact ⟨w, h0, h1, h2⟩
    · intro P
      rcases h.cover P with ⟨i, hi⟩ | ⟨i, t, h1, h2, hP⟩
      · refine Or.inl ⟨eR.symm i, ?_⟩
        change P ∈ s.Ω (eR (eR.symm i))
        rwa [Equiv.apply_symm_apply]
      right
      have lump : ∀ x : IL, al x ≤ t → t ≤ bu x → (P : Space) = arc (Fl x) t →
          ∃ j t, sk.a' j ≤ t ∧ t ≤ sk.b' j ∧ (P : Space) = arc (sk.F' j) t := by
        intro x h1 h2 h3
        refine ⟨eL.symm x, t, ?_⟩
        change al (eL (eL.symm x)) ≤ t ∧ t ≤ bu (eL (eL.symm x)) ∧ (P : Space) = arc (Fl (eL (eL.symm x))) t
        rw [Equiv.apply_symm_apply]
        exact ⟨h1, h2, h3⟩
      by_cases hb : (s.blk i).isSome
      · rcases le_or_gt t (s.a i + δ) with ht | ht
        · exact Or.inr (lump (Sum.inr (i, true)) (by simpa [al] using h1) (by simpa [bu] using ht) hP)
        rcases le_or_gt (s.b i - δ) t with ht' | ht'
        · exact Or.inr (lump (Sum.inr (i, false)) (by simpa [al] using ht') (by simpa [bu] using h2) hP)
        refine Or.inl ⟨eB.symm ⟨i, hb⟩, t, ?_⟩
        change s.a (eB (eB.symm ⟨i, hb⟩)).1 + δ ≤ t ∧ t ≤ s.b (eB (eB.symm ⟨i, hb⟩)).1 - δ ∧
          (P : Space) = arc (s.F (eB (eB.symm ⟨i, hb⟩)).1) t
        rw [Equiv.apply_symm_apply]
        exact ⟨ht.le, ht'.le, hP⟩
      · exact Or.inr (lump (Sum.inl ⟨i, hb⟩) h1 h2 hP)
    · intro j
      have := h.fit_r _ _ (hbl (eB j))
      simpa only [sk, Equiv.apply_symm_apply] using this
    · intro j
      have := h.fit_l _ _ (hbl (eB j))
      simpa only [sk, Equiv.apply_symm_apply] using this
    · exact fun j => h.m_le _ _ (hbl (eB j))
    · exact fun j => h.m_ge _ _ (hbl (eB j))
  · have hd : ∀ i : IB, dens K (s.blk i.1) = max 0 ((bl i).eLen + K * (bl i).tol) := by
      intro i
      have := hbl i
      rw [Option.mem_def] at this
      rw [this, dens]
    have hd' : ∀ i : {i : I // ¬ (s.blk i).isSome}, dens K (s.blk i.1) = K := by
      intro i
      rw [Option.not_isSome_iff_eq_none.mp i.2, dens]
    have p1 : ∑ j, (sk.b j - sk.a j) * max 0 ((sk.blk j).eLen + K * (sk.blk j).tol) ≤
        ∑ i : IB, (s.b i.1 - s.a i.1) * dens K (s.blk i.1) := by
      rw [← Equiv.sum_comp eB]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hd]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      change (s.b (eB j).1 - δ) - (s.a (eB j).1 + δ) ≤ _
      linarith
    have p2 : K * ∑ j, (sk.b' j - sk.a' j) = ∑ i : {i : I // ¬ (s.blk i).isSome}, (s.b i.1 - s.a i.1) * dens K (s.blk i.1)
        + K * (Fintype.card I * (2 * δ)) := by
      have e : ∑ j, (sk.b' j - sk.a' j) = ∑ x : IL, (bu x - al x) := Equiv.sum_comp eL (fun x => bu x - al x)
      rw [e, Fintype.sum_sum_type, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd' i]; simp only [al, bu, Sum.elim_inl]; ring
      · congr 1
        have : ∀ x : I × Bool, bu (Sum.inr x) - al (Sum.inr x) = δ := by
          rintro ⟨i, b⟩
          cases b <;> simp [al, bu]
        rw [Finset.sum_congr rfl fun x _ => this x]
        simp; ring
    rw [Skeleton.price, p2, ← Fintype.sum_subtype_add_sum_subtype (fun i => (s.blk i).isSome = true)]
    linarith

end Paper3.SqrtLimit.U.Skel
