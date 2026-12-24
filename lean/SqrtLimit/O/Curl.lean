import SqrtLimit.O.Local

/-!
# Node O, part 10: the weak curl of a piecewise constant matrix field

`curl_sum`: if the real-linear maps `L_t(z) = α_t z + β_t z̄` of two faces with a common edge agree on this edge, then
`Σ_t (∫_{K_t} ∂₁φ · L_t(i) − ∫_{K_t} ∂₂φ · L_t(1)) = 0` for `φ` supported in the disk. By Green's formula on every triangle
the sum is a sum over the edges; the two faces at an edge lie on opposite sides (`side_opp`), so their terms cancel. No
potential is constructed and no topology of the disk is used.
-/

noncomputable section

open Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate Classical

namespace Paper3.SqrtLimit.O

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open SphericalLogEnergy.Strain.SqrtLower.NodeGAux (edgesTri mem_edgesTri)

variable {N : ℕ}

/-- On which side of the edge `ij` the third vertex of `t` lies. -/
def sd (X : Configuration N) (F : Frame) (t : Fin N × Fin N × Fin N) (i j : Fin N) : ℝ :=
  SignType.sign (crs (Pc X F j - Pc X F i) (Pc X F (third i j t) - Pc X F i))

theorem third_12 {t : Fin N × Fin N × Fin N} (h1 : t.1 < t.2.1) (h2 : t.2.1 < t.2.2) :
    third t.1 t.2.1 t = t.2.2 ∧ third t.2.1 t.2.2 t = t.1 ∧ third t.1 t.2.2 t = t.2.1 := by
  unfold third
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [if_pos ⟨h1.ne, (h1.trans h2).ne⟩]
  · simp [h1.ne', h2.ne]

/-- The affine function of the plane that vanishes on the edge. -/
theorem affine_crs {β γ : ℝ} {d p : ℂ} (h : β * d.re + γ * d.im = 0) :
    (γ * d.re - β * d.im) * crs d p = (d.re ^ 2 + d.im ^ 2) * (β * p.re + γ * p.im) := by
  unfold crs
  linear_combination (-(d.im * p.im) - d.re * p.re) * h

/-- **The two faces at an edge lie on opposite sides in the chart.** -/
theorem side_opp {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t t' : Fin N × Fin N × Fin N}
    (ht : t ∈ T (Zc X)) (ht' : t' ∈ T (Zc X)) (hne : t ≠ t') {i j : Fin N} (hij : i ≠ j)
    (h1 : MemT i t) (h2 : MemT j t) (h1' : MemT i t') (h2' : MemT j t')
    (hv : ∀ k, MemT k t → 0 < ⟪Zc X k, F.u⟫) (hv' : ∀ k, MemT k t' → 0 < ⟪Zc X k, F.u⟫)
    (hP : Pc X F j ≠ Pc X F i) : sd X F t i j = -sd X F t' i j := by
  obtain ⟨m, m1, m2, m3, m4⟩ := opposite_sides c.hZ ht ht' hne hij h1 h2 h1' h2'
  have hρ := c.ρpos
  set α := ⟪m, F.u⟫ with hα
  set β := rhoN N * ⟪m, F.v⟫ with hβ
  set γ := rhoN N * ⟪m, F.w⟫ with hγ
  have hf : ∀ k, 0 < ⟪Zc X k, F.u⟫ →
      ⟪m, Zc X k⟫ = ⟪Zc X k, F.u⟫ * (α + β * (Pc X F k).re + γ * (Pc X F k).im) := by
    intro k hk
    have e1 : pln F (Zc X k) = ((⟪Zc X k, F.u⟫ : ℝ) : ℂ) * ((rhoN N : ℂ) * Pc X F k) := by
      rw [rho_Pc c]; exact pln_eq_inv F hk
    have e2 := congrArg Complex.re e1
    have e3 := congrArg Complex.im e1
    simp only [pln, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e2 e3
    conv_lhs => rw [F.expand (Zc X k)]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, e2, e3]
    rw [hα, hβ, hγ]; ring
  have hi := hf i (hv i h1)
  have hj := hf j (hv j h2)
  have h3 := hf _ (hv _ (memT_third i j t))
  have h4 := hf _ (hv' _ (memT_third i j t'))
  change ⟪m, Zc X i⟫ = 0 at m1
  change ⟪m, Zc X j⟫ = 0 at m2
  change ⟪m, Zc X (third i j t)⟫ < 0 at m3
  change 0 < ⟪m, Zc X (third i j t')⟫ at m4
  rw [m1] at hi
  rw [m2] at hj
  have z1 := (mul_eq_zero.mp hi.symm).resolve_left (hv i h1).ne'
  have z2 := (mul_eq_zero.mp hj.symm).resolve_left (hv j h2).ne'
  rw [h3] at m3
  rw [h4] at m4
  have n1 := (pos_iff_neg_of_mul_neg m3).mp (hv _ (memT_third i j t))
  have n2 := (pos_iff_pos_of_mul_pos m4).mp (hv' _ (memT_third i j t'))
  set d := Pc X F j - Pc X F i with hd
  have hd0 : β * d.re + γ * d.im = 0 := by
    rw [hd, Complex.sub_re, Complex.sub_im]; linarith
  have hdp : 0 < d.re ^ 2 + d.im ^ 2 := by
    have : d ≠ 0 := sub_ne_zero.mpr hP
    have h5 := Complex.normSq_pos.mpr this
    rw [Complex.normSq_apply] at h5; nlinarith
  have k1 := affine_crs (p := Pc X F (third i j t) - Pc X F i) hd0
  have k2 := affine_crs (p := Pc X F (third i j t') - Pc X F i) hd0
  have k3 : (γ * d.re - β * d.im) * crs d (Pc X F (third i j t) - Pc X F i) < 0 := by
    rw [k1]; refine mul_neg_of_pos_of_neg hdp ?_
    rw [Complex.sub_re, Complex.sub_im]; linarith
  have k4 : 0 < (γ * d.re - β * d.im) * crs d (Pc X F (third i j t') - Pc X F i) := by
    rw [k2]; refine mul_pos hdp ?_
    rw [Complex.sub_re, Complex.sub_im]; linarith
  unfold sd
  rw [← hd]
  rcases lt_trichotomy (γ * d.re - β * d.im) 0 with h | h | h
  · have c1 := pos_of_mul_neg_right k3 h.le
    have c2 := neg_of_mul_pos_right k4 h.le
    rw [sign_pos c1, sign_neg c2]; simp
  · rw [h, zero_mul] at k3; exact absurd k3 (lt_irrefl _)
  · have c1 := neg_of_mul_neg_right k3 h.le
    have c2 := pos_of_mul_pos_right k4 h.le
    rw [sign_neg c1, sign_pos c2]; simp

theorem edge_in_face {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {t : Fin N × Fin N × Fin N}
    {i j : Fin N} (h1 : MemT i t) (h2 : MemT j t) (hi : 0 < ⟪Zc X i, F.u⟫) (hj : 0 < ⟪Zc X j, F.u⟫) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hij : i ≠ j) : Pc X F i + s * (Pc X F j - Pc X F i) ∈ Kt X F t := by
  set z := Pc X F i + s * (Pc X F j - Pc X F i) with hz
  set ni := ⟪Zc X i, F.u⟫ with hni
  set nj := ⟪Zc X j, F.u⟫ with hnj
  have q : ∀ i, 0 < ⟪Zc X i, F.u⟫ → pln F (Zc X i) = ((⟪Zc X i, F.u⟫ : ℝ) : ℂ) * ((rhoN N : ℂ) * Pc X F i) :=
    fun i hi => by rw [rho_Pc c]; exact pln_eq_inv F hi
  set n := ⟪chartPt N F z, F.u⟫ with hn
  have hn0 : 0 < n := by
    rw [hn, chartPt, SqrtUpper.A.inner_gnomF_u]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have qz : pln F (chartPt N F z) = (n : ℂ) * ((rhoN N : ℂ) * z) := pln_gnomF F _
  have key : chartPt N F z = ((1 - s) * n / ni) • Zc X i + (s * n / nj) • Zc X j := by
    apply frame_ext F
    · simp only [inner_add_left, real_inner_smul_left]
      change n = _ * ni + _ * nj
      field_simp; ring
    · rw [pln_add, pln_smul, pln_smul, q i hi, q j hj, qz, hz, ← hni, ← hnj]
      have h1c : (ni : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      have h2c : (nj : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
      push_cast
      field_simp; ring
  have p1 : 0 ≤ (1 - s) * n / ni := by have : 0 ≤ 1 - s := by linarith
                                       positivity
  have p2 : 0 ≤ s * n / nj := by positivity
  have hx : ‖chartPt N F z‖ = 1 := gnomF_norm F _
  change chartPt N F z ∈ region (Zc X) t
  rcases memT_cases h1 with rfl | rfl | rfl <;> rcases memT_cases h2 with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact mem_region_of_cone hx p1 p2 le_rfl (by rw [key]; simp)
  · exact mem_region_of_cone hx p1 le_rfl p2 (by rw [key]; simp)
  · exact mem_region_of_cone hx p2 p1 le_rfl (by rw [key]; simp [add_comm])
  · exact absurd rfl hij
  · exact mem_region_of_cone hx le_rfl p1 p2 (by rw [key]; simp)
  · exact mem_region_of_cone hx p2 le_rfl p1 (by rw [key]; simp [add_comm])
  · exact mem_region_of_cone hx le_rfl p2 p1 (by rw [key]; simp [add_comm])
  · exact absurd rfl hij

section Curl

variable {X : Configuration N} {R : ℝ} (c : Ctx X R) (F : Frame) {x : ℂ} {s : ℝ}
  (hsub : ball x s ⊆ ball (0 : ℂ) R) (hG : Gd X F x s) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
  (hsupp : tsupport φ ⊆ ball x s)
include c hsub hG hφ hsupp

/-- `D_i(t) = ∫_{K_t} ∂_i φ`. -/
def Dt (X : Configuration N) (F : Frame) (φ : ℂ → ℝ) (i : Fin 2) (t : Fin N × Fin N × Fin N) : ℝ :=
  ∫ z in Kt X F t, pd i φ z

omit hsub hG hsupp c in
theorem Dt_green (c : Ctx X R) {t : Fin N × Fin N × Fin N} (ht : t ∈ T (Zc X)) (hg : triSq (Zc X) t ≤ etaS ^ 2) {z : ℂ}
    (hz : ‖z‖ ≤ R + 5) (hK : z ∈ Kt X F t) (α β : ℂ) :
    (Dt X F φ 0 t : ℂ) * (Complex.I * (α - β)) - (Dt X F φ 1 t : ℂ) * (α + β) =
      ∑ e ∈ edgesTri t, ((sd X F t e.1 e.2 * Eg φ (Pc X F e.1) (Pc X F e.2) : ℝ) : ℂ) *
        (α * (Pc X F e.2 - Pc X F e.1) + β * conj (Pc X F e.2 - Pc X F e.1)) := by
  obtain ⟨l1, l2⟩ := mem_T_lt ht
  obtain ⟨hc, -⟩ := face_ab c F ht hg hz hK
  obtain ⟨g1, g2⟩ := green hφ hc
  have hd1 : t.2.1 ≠ t.1 := l1.ne'
  have hd2 : t.2.2 ≠ t.2.1 := l2.ne'
  have hd3 : t.2.2 ≠ t.1 := (l1.trans l2).ne'
  rw [← face_tri c F hg hz hK] at g1 g2
  have p0 : Dt X F φ 0 t = ∫ z in Kt X F t, fderiv ℝ φ z 1 := by simp [Dt, pd, dirV]
  have p1 : Dt X F φ 1 t = ∫ z in Kt X F t, fderiv ℝ φ z Complex.I := by simp [Dt, pd, dirV]
  rw [p0, p1, g1, g2]
  obtain ⟨t1, t2, t3⟩ := third_12 l1 l2
  set p := Pc X F t.1
  set q := Pc X F t.2.1
  set r := Pc X F t.2.2
  set J := crs (q - p) (r - p) with hJ
  have s1 : sd X F t t.1 t.2.1 = SignType.sign J := by unfold sd; rw [t1]
  have s2 : sd X F t t.2.1 t.2.2 = SignType.sign J := by
    unfold sd; rw [t2]
    have : crs (r - q) (p - q) = J := by rw [hJ]; unfold crs; simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [this]
  have s3 : sd X F t t.1 t.2.2 = -SignType.sign J := by
    unfold sd; rw [t3, crs_swap, Left.sign_neg]; push_cast; rfl
  unfold edgesTri
  rw [sum_insert (by
      simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or, not_and]
      exact ⟨fun h => absurd h hd1.symm, fun _ => hd2.symm⟩),
    sum_insert (by
      simp only [mem_singleton, Prod.ext_iff, not_and]
      exact fun h => absurd h hd1), sum_singleton]
  simp only [s1, s2, s3]
  have hl : ∀ z : ℂ, α * z + β * conj z = (z.re : ℂ) * (α + β) + (z.im : ℂ) * (Complex.I * (α - β)) := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hl, hl, hl]
  push_cast; ring

/-- **The weak curl vanishes.** -/
theorem curl_sum (α β : Fin N × Fin N × Fin N → ℂ)
    (hm : ∀ t ∈ Sf X F x s, ∀ t' ∈ Sf X F x s, ∀ i j, i ≠ j → MemT i t → MemT j t → MemT i t' → MemT j t' →
      α t * (Pc X F j - Pc X F i) + β t * conj (Pc X F j - Pc X F i) =
        α t' * (Pc X F j - Pc X F i) + β t' * conj (Pc X F j - Pc X F i)) :
    ∑ t ∈ Sf X F x s, ((Dt X F φ 0 t : ℂ) * (Complex.I * (α t - β t)) - (Dt X F φ 1 t : ℂ) * (α t + β t)) = 0 := by
  set G : Fin N × Fin N × Fin N → Fin N × Fin N → ℂ := fun t e =>
    ((sd X F t e.1 e.2 * Eg φ (Pc X F e.1) (Pc X F e.2) : ℝ) : ℂ) *
        (α t * (Pc X F e.2 - Pc X F e.1) + β t * conj (Pc X F e.2 - Pc X F e.1)) with hGdef
  have e1 : ∑ t ∈ Sf X F x s, ((Dt X F φ 0 t : ℂ) * (Complex.I * (α t - β t)) - (Dt X F φ 1 t : ℂ) * (α t + β t)) =
      ∑ t ∈ Sf X F x s, ∑ e ∈ edgesTri t, G t e := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hsub hG ht
    exact Dt_green F hφ c htT hg hz hK _ _
  have e2 : ∑ t ∈ Sf X F x s, ∑ e ∈ edgesTri t, G t e =
      ∑ e : Fin N × Fin N, ∑ t ∈ (Sf X F x s).filter fun t => e ∈ edgesTri t, G t e := by
    refine Finset.sum_comm' fun t e => ?_
    simp only [mem_filter, mem_univ, and_true]
  rw [e1, e2]
  refine Finset.sum_eq_zero fun e _ => ?_
  obtain ⟨i, j⟩ := e
  by_cases hE : Eg φ (Pc X F i) (Pc X F j) = 0
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [hGdef, hE, mul_zero, Complex.ofReal_zero, zero_mul]
  rcases ((Sf X F x s).filter fun t => (i, j) ∈ edgesTri t).eq_empty_or_nonempty with hemp | ⟨t, htf⟩
  · rw [hemp, sum_empty]
  obtain ⟨ht, hedge⟩ := mem_filter.mp htf
  have edge_spec : ∀ t ∈ T (Zc X), (i, j) ∈ edgesTri t → i < j ∧ MemT i t ∧ MemT j t := by
    intro t ht h
    obtain ⟨l1, l2⟩ := mem_T_lt ht
    unfold edgesTri at h
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨l1, memT_fst t, memT_snd t⟩
    · exact ⟨l2, memT_snd t, memT_thd t⟩
    · exact ⟨l1.trans l2, memT_fst t, memT_thd t⟩
  obtain ⟨htT, hg, z, -, hz, hK⟩ := Sf_data c F hsub hG ht
  obtain ⟨hlt, hi, hj⟩ := edge_spec t htT hedge
  have hv := fun k hk => (c.vert F hg hz hK (i := k) hk).1
  -- a point of the edge in the support
  have hpt : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ Pc X F i + u * (Pc X F j - Pc X F i) ∈ ball x s := by
    by_contra hcon
    push Not at hcon
    apply hE
    unfold Eg
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    by_contra hne
    exact hcon u hu.1 hu.2 (hsupp (subset_tsupport φ hne))
  obtain ⟨u, hu0, hu1, hub⟩ := hpt
  obtain ⟨t', ht'T, hne, hi', hj', huniq⟩ := edge_partner c.hZ htT hi hj hlt.ne
  have hK' := edge_in_face c F hi' hj' (hv i hi) (hv j hj) hu0 hu1 hlt.ne
  have ht'S : t' ∈ Sf X F x s := mem_Sf.mpr ⟨ht'T, _, hub, hK'⟩
  obtain ⟨-, hg', z', -, hz', hKz'⟩ := Sf_data c F hsub hG ht'S
  have hv' := fun k hk => (c.vert F hg' hz' hKz' (i := k) hk).1
  have hfil : ((Sf X F x s).filter fun t => (i, j) ∈ edgesTri t) = {t, t'} := by
    ext t''
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (mem_Sf.mp h1).1
      obtain ⟨-, a, b⟩ := edge_spec t'' h3 h2
      exact huniq t'' h3 a b
    · rintro (rfl | rfl)
      · exact ⟨ht, hedge⟩
      · exact ⟨ht'S, mem_edgesTri (mem_T_lt ht'T).1 (mem_T_lt ht'T).2 hlt hi' hj'⟩
  rw [hfil, sum_pair hne.symm]
  have hP : Pc X F j ≠ Pc X F i := by
    intro h
    have := (side_le c F htT hg hz hK hi hj hlt.ne).2
    rw [h, sub_self, norm_zero] at this; norm_num at this
  have h1 := side_opp c F htT ht'T hne.symm hlt.ne hi hj hi' hj' hv hv' hP
  have h2 := hm t ht t' ht'S i j hlt.ne hi hj hi' hj'
  simp only [hGdef]
  rw [h1, h2]; push_cast; ring

end Curl

end Paper3.SqrtLimit.O
