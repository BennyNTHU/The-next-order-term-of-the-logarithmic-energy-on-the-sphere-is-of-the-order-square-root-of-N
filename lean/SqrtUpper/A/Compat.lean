import SqrtUpper.A.CompatGeom

/-!
# Node A, sub-prop (a): the charts agree modulo the lattice

`Rel κ κ'`: there is a lattice vector `μ` with `z₁ = z + μ` whenever `Ψ_κ z₁ = Ψ_κ' z`
(`z₁ ∈ W_κ`, `z ∈ W_κ'`). It is symmetric and implies the statement of `CompatProp`. Two distinct
grain charts, and two distinct lens charts, have disjoint images (`CompatGeom`). On the image of the
lens chart `(e,i)` minus the lens middle, the lens chart is the grain chart of `e.left` where
`re z < 0`, and the one of `e.right` shifted by `ωe·lam i` where `re z > 0`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A3.Compat

open SphericalLogEnergy A P1

theorem isLat_zero (A : ℝ) : IsLat A 0 := ⟨0, 0, by simp [latPt]⟩

theorem isLat_neg {A : ℝ} {μ : ℂ} (h : IsLat A μ) : IsLat A (-μ) := by
  obtain ⟨k, l, rfl⟩ := h
  exact ⟨-k, -l, by simp only [latPt]; push_cast; ring⟩

/-- `Ξ F` is a left inverse of `F.Ψ`. -/
theorem Ξ_Ψ (F : Frame) {z : ℂ} (hi : |z.im| < 1) (hr : |z.re| < π / 2) : Ξ F (F.Ψ z) = z := by
  have hrad := rad_pos hi
  rw [abs_lt] at hr
  apply Complex.ext
  · simp only [Ξ, F.inner_Ψ_u, F.inner_Ψ_v, F.inner_Ψ_w, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [mul_div_mul_left _ _ hrad.ne', ← Real.tan_eq_sin_div_cos, Real.arctan_tan hr.1 hr.2]
  · simp only [Ξ, F.inner_Ψ_w, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add]

variable {c : Consts} (S : Setup c)

/-- The two charts differ by a lattice vector on the overlap. -/
def Rel (κ κ' : S.ι) : Prop :=
  ∃ μ : ℂ, IsLat S.A μ ∧ ∀ z₁ ∈ (S.chart κ).W, ∀ z ∈ (S.chart κ').W,
    (S.chart κ).Ψ z₁ = (S.chart κ').Ψ z → z₁ = z + μ

variable {S}

theorem Rel.symm {κ κ' : S.ι} (h : Rel S κ κ') : Rel S κ' κ := by
  obtain ⟨μ, hμ, h⟩ := h
  refine ⟨-μ, isLat_neg hμ, fun z₁ h₁ z hz he => ?_⟩
  rw [h z hz z₁ h₁ he.symm]; ring

theorem rel_self (κ : S.ι) : Rel S κ κ := by
  refine ⟨0, isLat_zero _, fun z₁ h₁ z hz he => ?_⟩
  have hsub : (S.chart κ).W ⊆ (S.chart κ).U := fun z hz =>
    (S.chart κ).ball_subset z hz (mem_ball_self (by linarith [S.ρ_pos]))
  rw [add_zero]
  exact (S.chart κ).injOn (hsub h₁) (hsub hz) he

theorem rel_of_disjoint {κ κ' : S.ι}
    (h : ∀ z₁ ∈ (S.chart κ).W, ∀ z ∈ (S.chart κ').W, (S.chart κ).Ψ z₁ ≠ (S.chart κ').Ψ z) :
    Rel S κ κ' :=
  ⟨0, isLat_zero _, fun z₁ h₁ z hz he => absurd he (h z₁ h₁ z hz)⟩

/-- A point of the domain of a lens chart in the wall coordinates. -/
theorem lens_pt (x : S.LensIx) {ζ : ℂ} (hζ : ζ ∈ (S.chart (Sum.inr x)).W) :
    ∃ z ∈ (S.L x).Vo, S.rot x.1 * ζ = (S.L x).T z ∧
      (S.chart (Sum.inr x)).Ψ ζ = Ψe x.1.1 z := by
  obtain ⟨z, hz, h⟩ := hζ
  refine ⟨z, hz, h.symm, ?_⟩
  show wallChart _ (((S.L x).nearId (S.params x.1)).inv _) = _
  rw [← h, ((S.L x).nearId (S.params x.1)).inv_apply ((S.L x).Vo_sub_Vb (S.params x.1) hz)]
  rfl

theorem Vo_im (x : S.LensIx) {z : ℂ} (hz : z ∈ (S.L x).Vo) :
    (S.W x.1).y x.2 < z.im ∧ z.im < (S.W x.1).y (x.2 + 1) := by
  have := (S.L x).im_mem (S.params x.1) ((S.L x).Vo_sub_Vb (S.params x.1) hz)
  rwa [(S.W x.1).y₀_eq x.2, (S.W x.1).y₁_eq x.2] at this

theorem y_range (e : S.LowE) {k : ℕ} (hk : k ≤ (S.W e).n) :
    0 ≤ (S.W e).y k ∧ (S.W e).y k ≤ e.1.len :=
  ⟨(S.W e).y_zero ▸ S.y_mono e (Nat.zero_le k) hk, (S.y_mono e hk le_rfl).trans (S.W e).y_n⟩

/-- `V_o` lies in the kite of its edge. -/
theorem Vo_kite (x : S.LensIx) {z : ℂ} (hz : z ∈ (S.L x).Vo) :
    0 < z.im ∧ z.im < x.1.1.len ∧ |z.re| < 3 / 10 * z.im ∧
      |z.re| < 3 / 10 * (x.1.1.len - z.im) := by
  have h1 := Vo_im x hz
  have h2 := (y_range x.1 x.2.isLt.le).1
  have h3 := (y_range x.1 (k := x.2 + 1) x.2.isLt).2
  have h4 := hz.1
  rw [(S.L x).gap_eq, (S.W x.1).y₀_eq x.2, (S.W x.1).y₁_eq x.2] at h4
  have h5 := min_le_left (z.im - (S.W x.1).y x.2) ((S.W x.1).y (x.2 + 1) - z.im)
  have h6 := min_le_right (z.im - (S.W x.1).y x.2) ((S.W x.1).y (x.2 + 1) - z.im)
  have hρ : 0 < S.ρ := S.ρ_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

theorem rel_grain_grain {q q' : Sq S.J} (hq : q ≠ q') : Rel S (Sum.inl q) (Sum.inl q') := by
  refine rel_of_disjoint fun z₁ h₁ z hz he => hq ?_
  have h1 : (frameOf c.C' S.J q).Ψ z₁ ∈ sqo q := h₁.2.2.1
  have h2 : (frameOf c.C' S.J q').Ψ z ∈ sqo q' := hz.2.2.1
  have he' : (frameOf c.C' S.J q).Ψ z₁ = (frameOf c.C' S.J q').Ψ z := he
  rw [he'] at h1
  exact sqo_unique h1 h2

theorem rel_lens_lens {x x' : S.LensIx} (hx : x ≠ x') : Rel S (Sum.inr x) (Sum.inr x') := by
  refine rel_of_disjoint fun ζ₁ h₁ ζ hζ he => hx ?_
  obtain ⟨z₁, hz₁, -, e₁⟩ := lens_pt x h₁
  obtain ⟨z, hz, -, e₂⟩ := lens_pt x' hζ
  rw [e₁, e₂] at he
  obtain ⟨a1, a2, a3, a4⟩ := Vo_kite x hz₁
  obtain ⟨b1, b2, b3, b4⟩ := Vo_kite x' hz
  have hd := Ψe_mem_dia S.hJ x.1.1 a1 a2 a3 a4
  have hd' := Ψe_mem_dia S.hJ x'.1.1 b1 b2 b3 b4
  rw [he] at hd
  have hee : x.1 = x'.1 := Subtype.ext (dia_unique hd hd')
  obtain ⟨e, i⟩ := x
  obtain ⟨e', i'⟩ := x'
  simp only at hee
  subst hee
  have hL := len_le S.hJ e.1
  have hε := eps_le S.hJ
  have hzz : z₁ = z := by
    refine wall_injective e.1.frame
      ((S.L ⟨e, i⟩).re_lt_one (S.params e) ((S.L ⟨e, i⟩).Vo_sub_Vb (S.params e) hz₁)) ?_ he
    simp only at a1 a2 b1 b2
    rw [abs_lt]; constructor <;> linarith [pi_gt_three]
  subst hzz
  have c1 := Vo_im ⟨e, i⟩ hz₁
  have c2 := Vo_im ⟨e, i'⟩ hz
  simp only at c1 c2
  have hii : (i : ℕ) = i' := by
    rcases lt_trichotomy (i : ℕ) i' with h | h | h
    · linarith [c1.2, c2.1, S.y_mono e (Nat.succ_le_of_lt h) i'.isLt.le]
    · exact h
    · linarith [c1.1, c2.2, S.y_mono e (Nat.succ_le_of_lt h) i.isLt.le]
  rw [Fin.ext hii]

theorem rel_lens_grain (x : S.LensIx) (q : Sq S.J) : Rel S (Sum.inr x) (Sum.inl q) := by
  classical
  have key : ∀ ζ₁ ∈ (S.chart (Sum.inr x)).W, ∀ ζ ∈ (S.chart (Sum.inl q)).W,
      (S.chart (Sum.inr x)).Ψ ζ₁ = (S.chart (Sum.inl q)).Ψ ζ →
      (q = x.1.1.left ∧ ζ₁ = ζ) ∨
      (q = x.1.1.right ∧ ζ₁ = ζ + -(ωe c.C' x.1.1 * (S.W x.1).lam x.2)) := by
    intro ζ₁ h₁ ζ hζ he
    obtain ⟨z, hz, eT, e₁⟩ := lens_pt x h₁
    rw [e₁] at he
    have he' : Ψe x.1.1 z = (frameOf c.C' S.J q).Ψ ζ := he
    obtain ⟨g1, g2, g3, g4⟩ : ζ ∈ S.grainW q := hζ
    have hε := eps_le S.hJ
    have hΞ : Ξ (frameOf c.C' S.J q) (Ψe x.1.1 z) = ζ := by
      rw [he']
      exact Ξ_Ψ _ (by linarith) (by linarith [pi_gt_three])
    rw [← he'] at g3 g4
    have hw : (S.L x).w z / 8 < |z.re| := by
      by_contra h
      exact g4 x ⟨z, ⟨hz, not_lt.mp h⟩, rfl⟩
    have hVb := (S.L x).Vo_sub_Vb (S.params x.1) hz
    have hw0 := (S.L x).w_pos (S.params x.1) hVb
    have hV := (S.L x).sub hVb
    obtain ⟨a1, a2, a3, a4⟩ := Vo_kite x hz
    obtain ⟨hl, hr⟩ := Ψe_mem_sqo S.hJ x.1.1 a1 a2 a3 a4
    have hrot : ωe c.C' x.1.1 * S.rot x.1 = 1 := by
      rw [Setup.rot, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ωe]; simp
    rcases lt_or_ge z.re 0 with hx | hx
    · left
      have hq := sqo_unique g3 (hl hx)
      refine ⟨hq, ?_⟩
      rw [abs_of_neg hx] at hw
      have hT := (S.W x.1).glue_left x.2 z hV (by linarith)
      rw [Tm, Tq, ← hq, hΞ] at hT
      exact mul_left_cancel₀ (S.rot_ne x.1) (eT.trans hT)
    · right
      rw [abs_of_nonneg hx] at hw
      have hq := sqo_unique g3 (hr (by linarith))
      refine ⟨hq, ?_⟩
      have hT := (S.W x.1).glue_right x.2 z hV hw.le
      rw [Tp, Tq, ← hq, hΞ] at hT
      have h2 : S.rot x.1 * ζ₁ = S.rot x.1 * ζ - (S.W x.1).lam x.2 := eT.trans hT
      linear_combination ωe c.C' x.1.1 * h2 - (ζ₁ - ζ) * hrot
  by_cases hq : q = x.1.1.right
  · refine ⟨_, isLat_neg ((S.W x.1).lam_lat x.2), fun ζ₁ h₁ ζ hζ he => ?_⟩
    rcases key ζ₁ h₁ ζ hζ he with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (h.symm.trans hq) (left_ne_right _)
    · exact h
  · refine ⟨0, isLat_zero _, fun ζ₁ h₁ ζ hζ he => ?_⟩
    rcases key ζ₁ h₁ ζ hζ he with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, add_zero]
    · exact absurd h hq

theorem rel (κ κ' : S.ι) : Rel S κ κ' := by
  by_cases h : κ = κ'
  · subst h; exact rel_self κ
  rcases κ with q | x <;> rcases κ' with q' | x'
  · exact rel_grain_grain fun hq => h (by rw [hq])
  · exact (rel_lens_grain x' q).symm
  · exact rel_lens_grain x q'
  · exact rel_lens_lens fun hx => h (by rw [hx])

end Paper3.SqrtUpper.A3.Compat

namespace Paper3.SqrtUpper.A3

/-- **(a) Compatibility** of the charts modulo the lattice. -/
theorem compatProp : CompatProp := by
  intro c
  refine ⟨0, fun S _ κ κ' => ?_⟩
  obtain ⟨μ, hμ, h⟩ := Compat.rel κ κ'
  refine ⟨μ, hμ, ?_⟩
  rintro z hz ⟨z₁, h₁, he⟩
  rw [← h z₁ h₁ z hz he]
  exact ⟨h₁, he⟩

end Paper3.SqrtUpper.A3
