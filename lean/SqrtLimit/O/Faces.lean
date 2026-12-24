import SqrtLower.Assembly
import SqrtLower.S.Hull
import SqrtLower.R.OppositeSides
import SqrtLower.K.G3

/-!
# Node O, part 3: faces of the hull triangulation

* `mem_region_of_cone`: a unit vector in the cone of the vertices lies in the region.
* `share_two`: two different faces whose regions meet in a point that is no vertex share an edge.
* `vertex_face`: `x_i` lies in the region of `t` only if `i` is a vertex of `t`.
* `edge_partner`: at every edge of a face there is exactly one other face.
* `bad_near`: a point `y` of a bad region that is joined to a point `x_i` inside a small set is close to a vertex of a
  bad face.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL

variable {N : ℕ}

theorem bary_comb (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) (a b : ℝ) :
    Bary Z t a b = (1 - a - b) • Z t.1 + a • Z t.2.1 + b • Z t.2.2 := by
  simp only [Bary, bary]; module

theorem mem_region_of_cone {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} {x : Space} (hx : ‖x‖ = 1)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : x = α • Z t.1 + β • Z t.2.1 + γ • Z t.2.2) :
    x ∈ region Z t := by
  set s := α + β + γ with hs
  have hs0 : 0 < s := by
    rcases (by positivity : 0 ≤ s).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have a0 : α = 0 := by linarith
      have b0 : β = 0 := by linarith
      have c0 : γ = 0 := by linarith
      rw [a0, b0, c0] at h
      simp only [zero_smul, add_zero] at h
      rw [h, norm_zero] at hx; norm_num at hx
  have hB : Bary Z t (β / s) (γ / s) = s⁻¹ • x := by
    rw [bary_comb, h]
    have e : 1 - β / s - γ / s = s⁻¹ * α := by field_simp; rw [hs]; ring
    rw [e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  refine ⟨β / s, γ / s, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_le_one hs0]; linarith
  · rw [hB, norm_smul, hx, mul_one, norm_inv, Real.norm_of_nonneg hs0.le, inv_inv, smul_smul,
      mul_inv_cancel₀ hs0.ne', one_smul]

/-- A vertex of `t'` with positive coefficient at a common point of the regions is a vertex of `t`. -/
theorem pos_coef {Z : Fin N → Space} (hZ : HullConfig Z) {t t' : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (ht' : t' ∈ T Z) {x : Space} (hx : x ∈ region Z t) {a' b' : ℝ} (hx' : OnTri Z t' x a' b') :
    (a' + b' < 1 → MemT t'.1 t) ∧ (0 < a' → MemT t'.2.1 t) ∧ (0 < b' → MemT t'.2.2 t) := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ1 hinj hpos)
  have hy0 := hy.1
  set Z' := rescale Z y with hZ'
  have hs := (mem_surfTri.mp ht).2.2
  have hs' := (mem_surfTri.mp ht').2.2
  rw [he] at hs hs'
  have hyi : ∀ i, 0 < (fun i => (y i)⁻¹) i := fun i => inv_pos.mpr (hy0 i)
  have back := rescale_inv (Z := Z) hy0
  have hpos' := hpos_rescale hy0 hpos
  obtain ⟨a, b, hp⟩ := hx
  rw [← back] at hp hx'
  obtain ⟨a₂, b₂, hp₂, -⟩ := onTri_of_rescale hyi hp
  obtain ⟨a₂', b₂', hp₂', p1, p2, p3, -⟩ := onTri_of_rescale hyi hx'
  obtain ⟨u, -, hsu, h0, hju, hku, hlt⟩ := tri_normal hpos' (has4_fin hN) hs
  obtain ⟨u', -, hsu', h0', hju', hku', -⟩ := tri_normal hpos' (has4_fin hN) hs'
  have hB := region_same_point (Z := Z') ⟨u, hju, hku, h0, hsu⟩ ⟨u', hju', hku', h0', hsu'⟩ hp₂ hp₂'
  have e1 : ⟪u, Bary Z' t a₂ b₂⟫ = ⟪u, Z' t.1⟫ := by rw [inner_Bary, hju, hku]; ring
  rw [hB, inner_Bary] at e1
  have hv : ∀ m, ¬ MemT m t → ⟪u, Z' m⟫ < ⟪u, Z' t.1⟫ := by
    intro m hm
    refine hlt m ?_ ?_ ?_
    · rintro rfl; exact hm (Or.inl rfl)
    · rintro rfl; exact hm (Or.inr (Or.inl rfl))
    · rintro rfl; exact hm (Or.inr (Or.inr rfl))
  obtain ⟨ha, hb, hab, -⟩ := hp₂'
  have l1 := mul_le_mul_of_nonneg_left (hsu t'.1) (by linarith : (0 : ℝ) ≤ 1 - a₂' - b₂')
  have l2 := mul_le_mul_of_nonneg_left (hsu t'.2.1) ha
  have l3 := mul_le_mul_of_nonneg_left (hsu t'.2.2) hb
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> by_contra hc
  · have := mul_lt_mul_of_pos_left (hv _ hc) (by linarith [p3 h] : (0 : ℝ) < 1 - a₂' - b₂')
    linarith
  · have := mul_lt_mul_of_pos_left (hv _ hc) (p1 h)
    linarith
  · have := mul_lt_mul_of_pos_left (hv _ hc) (p2 h)
    linarith

theorem share_two {Z : Fin N → Space} (hZ : HullConfig Z) {t t' : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) (ht' : t' ∈ T Z) {x : Space} (hx : x ∈ region Z t) (hx' : x ∈ region Z t')
    (hv : ∀ i, x ≠ Z i) : ∃ i j, i < j ∧ MemT i t ∧ MemT j t ∧ MemT i t' ∧ MemT j t' := by
  obtain ⟨a, b, hp⟩ := hx'
  obtain ⟨p1, p2, p3⟩ := pos_coef hZ ht ht' hx hp
  obtain ⟨l1, l2⟩ := mem_T_lt ht'
  obtain ⟨ha, hb, hab, he⟩ := hp
  have h1 : ∀ i, Bary Z t' a b ≠ Z i := by
    intro i h
    rw [h, hZ.2.1 i, inv_one, one_smul] at he
    exact hv i he
  rw [bary_comb] at h1
  by_cases c1 : a + b < 1
  · by_cases c2 : 0 < a
    · exact ⟨_, _, l1, p1 c1, p2 c2, memT_fst _, memT_snd _⟩
    · have a0 : a = 0 := le_antisymm (not_lt.mp c2) ha
      by_cases c3 : 0 < b
      · exact ⟨_, _, l1.trans l2, p1 c1, p3 c3, memT_fst _, memT_thd _⟩
      · have b0 : b = 0 := le_antisymm (not_lt.mp c3) hb
        exact absurd (by rw [a0, b0]; simp) (h1 t'.1)
  · have hs : 1 - a - b = 0 := by linarith
    by_cases c2 : 0 < a
    · by_cases c3 : 0 < b
      · exact ⟨_, _, l2, p2 c2, p3 c3, memT_snd _, memT_thd _⟩
      · have b0 : b = 0 := le_antisymm (not_lt.mp c3) hb
        have a1 : a = 1 := by linarith
        exact absurd (by rw [a1, b0]; simp) (h1 t'.2.1)
    · have a0 : a = 0 := le_antisymm (not_lt.mp c2) ha
      have b1 : b = 1 := by linarith
      exact absurd (by rw [a0, b1]; simp) (h1 t'.2.2)

/-- A point of the configuration lies only in regions of faces of which it is a vertex. -/
theorem vertex_face {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N}
    (ht : t ∈ T Z) {i : Fin N} (hx : Z i ∈ region Z t) : MemT i t := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨u, h1, h2, hh, hmax⟩ := surfTri_weak hZ1 hinj hpos hN ht
  obtain ⟨a, b, ha, hb, hab, he⟩ := hx
  set B := Bary Z t a b with hB
  have hxu : ⟪u, B⟫ = ⟪u, Z t.1⟫ := by rw [hB, inner_Bary, h1, h2]; ring
  have hB1 : ‖B‖ ≤ 1 := norm_Bary_le hZ1 t ha hb hab
  have hB0 : 0 < ‖B‖ := norm_pos_iff.mpr (by
    intro hx; rw [hx, inner_zero_right] at hxu; linarith)
  have hBn : ‖B‖ = 1 := by
    refine le_antisymm hB1 ?_
    have h3 := hmax i
    rw [he, real_inner_smul_right, hxu, inv_mul_le_iff₀ hB0] at h3
    nlinarith
  rw [hBn, inv_one, one_smul] at he
  -- `⟪Z i, B⟫ = 1` forces a vertex with positive weight to be `Z i`
  have hii : ⟪Z i, B⟫ = 1 := by rw [← he, real_inner_self_eq_norm_sq, hZ1]; norm_num
  rw [hB, inner_Bary] at hii
  have hle : ∀ v, ⟪Z i, Z v⟫ ≤ 1 := fun v => by
    have := real_inner_le_norm (Z i) (Z v); rwa [hZ1, hZ1, one_mul] at this
  have heq : ∀ v, ⟪Z i, Z v⟫ = 1 → i = v := fun v hv =>
    hinj ((inner_eq_one_iff_of_norm_eq_one (hZ1 i) (hZ1 v)).mp hv)
  by_contra hc
  have hlt : ∀ v, MemT v t → ⟪Z i, Z v⟫ < 1 := fun v hv =>
    lt_of_le_of_ne (hle v) fun h => hc (heq v h ▸ hv)
  have g1 := hlt _ (memT_fst t)
  have g2 := hlt _ (memT_snd t)
  have g3 := hlt _ (memT_thd t)
  have l1 := mul_le_mul_of_nonneg_left g1.le (by linarith : (0 : ℝ) ≤ 1 - a - b)
  have l2 := mul_le_mul_of_nonneg_left g2.le ha
  have l3 := mul_le_mul_of_nonneg_left g3.le hb
  rcases ha.lt_or_eq with h | h
  · have := mul_lt_mul_of_pos_left g2 h; linarith
  rcases hb.lt_or_eq with h' | h'
  · have := mul_lt_mul_of_pos_left g3 h'; linarith
  · rw [← h, ← h'] at hii; linarith

/-- The edges of a face are strictly exposed in the generic rescaling. -/
theorem edge_pair {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z)
    {i j : Fin N} (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) :
    Smale7.ErrorControl.ChandlerSpec.strictExposedPair (genericRescale Z) i j := by
  obtain ⟨hN, hZ1, hinj, hpos⟩ := hZ
  obtain ⟨w, hw, -⟩ := pair_of_memT ht hi hj hij
  exact generic_tri_edge hZ1 hinj hpos (has4_fin hN) hw

/-- **Exactly one other face at every edge.** -/
theorem edge_partner {Z : Fin N → Space} (hZ : HullConfig Z) {t : Fin N × Fin N × Fin N} (ht : t ∈ T Z)
    {i j : Fin N} (hi : MemT i t) (hj : MemT j t) (hij : i ≠ j) :
    ∃ t' ∈ T Z, t' ≠ t ∧ MemT i t' ∧ MemT j t' ∧ ∀ t'' ∈ T Z, MemT i t'' → MemT j t'' → t'' = t ∨ t'' = t' := by
  classical
  have hc := card_edge_tri hZ.2.1 hZ.2.2.1 hZ.2.2.2 hZ.1 (edge_pair hZ ht hi hj hij)
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hc
  have hm : ∀ s, (s ∈ T Z ∧ MemT i s ∧ MemT j s) ↔ (s = x ∨ s = y) := by
    intro s
    have : s ∈ (surfTri Z).filter (fun T => MemT i T ∧ MemT j T) ↔ s ∈ ({x, y} : Finset _) := by rw [he]
    simpa using this
  have hx := (hm x).mpr (Or.inl rfl)
  have hy := (hm y).mpr (Or.inr rfl)
  rcases (hm t).mp ⟨ht, hi, hj⟩ with rfl | rfl
  · exact ⟨y, hy.1, hxy.symm, hy.2.1, hy.2.2, fun s h1 h2 h3 => (hm s).mp ⟨h1, h2, h3⟩⟩
  · exact ⟨x, hx.1, hxy, hx.2.1, hx.2.2, fun s h1 h2 h3 => ((hm s).mp ⟨h1, h2, h3⟩).symm⟩

/-- A point `y` of a bad region that is joined to `x_i` inside a set of radius `ρ₀` lies within `5ρ₀` of a vertex of a
bad face. -/
theorem bad_near {Z : Fin N → Space} (hZ : HullConfig Z) (hρ : rho0 N ≤ 1 / 100) {P : Set Point}
    (hP : IsPreconnected P) {y : Point} (hy : y ∈ P) (hyb : y ∈ Wp Z) {i : Fin N} {q : Point} (hq : q ∈ P)
    (hqi : (q : Space) = Z i) (hd : ∀ x ∈ P, ‖(x : Space) - y‖ ≤ rho0 N) :
    ∃ t ∈ T Z, etaS ^ 2 < triSq Z t ∧ ∃ w, MemT w t ∧ ‖Z w - y‖ ≤ 5 * rho0 N := by
  have hN : 0 < N := by have := hZ.1; omega
  have hρ0 := rho0_pos hN
  by_contra hc
  push Not at hc
  have hK : ∀ x ∈ P, x ∉ capK Z := by
    rintro x hx ⟨w, hw, hxw⟩
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
    obtain ⟨htT, hb⟩ := mem_filter.mp ht
    have hwt' : MemT w t := by
      simp only [mem_insert, mem_singleton] at hwt
      rcases hwt with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    have h1 := hc t htT hb w hwt'
    have h2 := hd x hx
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Z w) (x : Space) (y : Space)
    rw [norm_sub_rev (Z w) (x : Space)] at h3
    linarith
  have hqW := clopen_W hZ hρ hP hK ⟨y, hy, hyb⟩ hq
  obtain ⟨t', ht', hqt⟩ := Set.mem_iUnion₂.mp hqW
  obtain ⟨htT, hb⟩ := mem_filter.mp ht'
  have hqt' : (q : Space) ∈ region Z t' := hqt
  rw [hqi] at hqt'
  have h1 := hc t' htT hb i (vertex_face hZ htT hqt')
  have h2 := hd q hq
  rw [hqi] at h2
  linarith

end Paper3.SqrtLimit.O
