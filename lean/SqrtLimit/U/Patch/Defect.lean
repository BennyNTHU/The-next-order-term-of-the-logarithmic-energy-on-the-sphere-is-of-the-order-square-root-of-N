import SqrtLimit.U.Patch.Def
import SqrtUpper.A.Defect

/-!
# Node G (`PatchProp`), part 5: away from the defect set every `5ρ`-ball lies in a chart domain

Copy of `SqrtUpper/A/Defect.lean` for the fine atlas `Setup`. The crude lines are cut off at the boundary of their face.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.A3.Defect (norm_pt dist_pt inner_sub_le arctan_lip ratio_lip frame_sq Ξ_re Ξ_im exists_face
  eq_gnomF gnomF_inner_ge gnomF_lip Ψe_dist edge_param exists_step exists_index near_line)

variable {c : Consts} (S : Setup c)

/-! ## The grain chart -/

theorem grain_mem (q : Sq S.J) {P : Space} (hP : ‖P‖ = 1) (hq : P ∈ sqo q)
    (hm : ∀ x, P ∉ S.mid x) :
    P ∈ (S.chart (Sum.inl q)).Ψ '' (S.chart (Sum.inl q)).W := by
  set F := S.fr q with hF
  have hε := eps_pos S.J
  have hε' := eps_le S.hJ
  obtain ⟨ha, hv, hw⟩ := hq
  have hu : 1 - eps S.J ^ 2 ≤ ⟪P, F.u⟫_ℝ := by
    have h1 := gnomF_inner_ge (face q.1)
      ⟨⟪P, (face q.1).v⟫_ℝ / ⟪P, (face q.1).u⟫_ℝ, ⟪P, (face q.1).w⟫_ℝ / ⟪P, (face q.1).u⟫_ℝ⟩
      (centre q)
    rw [← eq_gnomF (face q.1) hP ha, show gnomF (face q.1) (centre q) = F.u from
      (S.fr_u q).symm] at h1
    simp only at h1
    have key : ∀ b t : ℝ, |b - t * ⟪P, (face q.1).u⟫_ℝ| < eps S.J * ⟪P, (face q.1).u⟫_ℝ →
        (b / ⟪P, (face q.1).u⟫_ℝ - t) ^ 2 ≤ eps S.J ^ 2 := by
      intro b t h
      rw [← sq_abs (b / _ - t)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have e : b / ⟪P, (face q.1).u⟫_ℝ - t = (b - t * ⟪P, (face q.1).u⟫_ℝ) / ⟪P, (face q.1).u⟫_ℝ := by
        field_simp
      rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact h.le
    linarith [key _ _ hv, key _ _ hw]
  have hu0 : 1 / 2 < ⟪P, F.u⟫_ℝ := by nlinarith
  have hs := frame_sq F hP
  have hΨ : F.Ψ (Ξ F P) = P := Ψ_Ξ F hP (by linarith)
  have hvw : ⟪P, F.v⟫_ℝ ^ 2 + ⟪P, F.w⟫_ℝ ^ 2 ≤ 2 * eps S.J ^ 2 := by nlinarith
  refine ⟨Ξ F P, ⟨?_, ?_, ?_, ?_⟩, hΨ⟩
  · rw [Ξ_re]
    have h1 := arctan_lip (⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ) 0
    rw [arctan_zero, sub_zero, sub_zero] at h1
    refine h1.trans ?_
    have hu1 : 0.99 ≤ ⟪P, F.u⟫_ℝ := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < ⟪P, F.u⟫_ℝ), div_le_iff₀ (by linarith)]
    have h2 : |⟪P, F.v⟫_ℝ| ≤ 3 / 2 * eps S.J :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ⟪P, F.w⟫_ℝ]) (by positivity)
    nlinarith
  · rw [Ξ_im]
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ⟪P, F.v⟫_ℝ]) (by positivity)
  · rw [← hF, hΨ]; exact ⟨ha, hv, hw⟩
  · rw [← hF, hΨ]; exact hm

/-! ## The lens charts -/

/-- For `z ∈ V_o` the point `Ψe z` is in the image of the lens chart. -/
theorem lens_mem (x : S.LensIx) {z : ℂ} (hz : z ∈ (S.L x).Vo) :
    Ψe x.1.1 z ∈ (S.chart (Sum.inr x)).Ψ '' (S.chart (Sum.inr x)).W := by
  have h : S.rot x.1 * (conj (S.rot x.1) * (S.L x).T z) = (S.L x).T z := by
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rot]; simp
  refine ⟨conj (S.rot x.1) * (S.L x).T z, ⟨z, hz, h.symm⟩, ?_⟩
  show wallChart _ (((S.L x).nearId (S.params x.1)).inv _) = _
  rw [h, ((S.L x).nearId (S.params x.1)).inv_apply ((S.L x).Vo_sub_Vb (S.params x.1) hz)]
  rfl

/-- The core `y k` as a point of `Z`. -/
theorem core_far {C : ℝ} {P : Point} (hZ : ∀ Q ∈ S.Z, C * S.ρ < dist P Q) (e : S.LowE) {k : ℕ}
    (hk : k ≤ (S.W e).n) :
    C * S.ρ < ‖(P : Space) - Ψe e.1 (Complex.I * ((S.W e).y k : ℂ))‖ := by
  have h1 : ‖Ψe e.1 (Complex.I * ((S.W e).y k : ℂ))‖ = 1 := Ψe_unit e.1 (by simp)
  have := hZ ⟨Ψe e.1 (Complex.I * ((S.W e).y k : ℂ)), by simpa using h1⟩
    (Or.inr (Or.inl (mem_iUnion.mpr ⟨e, k, hk, rfl⟩)))
  rwa [dist_pt] at this

/-- **The lens end.** -/
theorem lens_ball {P : Point} (hZ : ∀ Q ∈ S.Z, (2 * c.C₃ + 4000) * S.ρ < dist P Q) (x : S.LensIx)
    {z : ℂ} (h0 : (S.W x.1).y x.2 ≤ z.im) (h1 : z.im ≤ (S.W x.1).y (x.2 + 1))
    (hx : |z.re| ≤ gapDist ((S.W x.1).y x.2) ((S.W x.1).y (x.2 + 1)) z.im / 4)
    (hP : ‖(P : Space) - Ψe x.1.1 z‖ ≤ 20 * S.ρ) (P' : Point) (hP' : dist P' P < 5 * S.ρ) :
    (P' : Space) ∈ (S.chart (Sum.inr x)).Ψ '' (S.chart (Sum.inr x)).W := by
  obtain ⟨e, i⟩ := x
  simp only at h0 h1 hx hP ⊢
  have hρ := S.ρ_pos
  have hρ' := S.ρ_small
  have hC := c.hC₃
  have hi := i.2
  set y₀ := (S.W e).y i with hy₀
  set y₁ := (S.W e).y (i + 1) with hy₁
  set m := gapDist y₀ y₁ z.im with hm
  have hy0 : 0 ≤ y₀ := by
    have := S.y_mono e (Nat.zero_le (i : ℕ)) hi.le
    rwa [(S.W e).y_zero] at this
  have hy1 : y₁ ≤ 1 / 4 := by
    have a1 := S.y_mono e (Nat.succ_le_of_lt hi) le_rfl
    have a2 := (S.W e).y_n
    have a3 := len_le S.hJ e.1
    have a4 := eps_le S.hJ
    exact (a1.trans a2).trans (by linarith)
  have hm1 : m ≤ z.im - y₀ := min_le_left _ _
  have hm2 : m ≤ y₁ - z.im := min_le_right _ _
  have hx1 : |z.re| ≤ 1 / 16 := by linarith
  -- the cores are far
  have hbig : (c.C₃ + 2000) * S.ρ ≤ m := by
    have key : ∀ k ≤ (S.W e).n, |z.im - (S.W e).y k| ≤ m → (c.C₃ + 2000) * S.ρ ≤ m := by
      intro k hk hkm
      have h2 := core_far S hZ e hk
      have h3 := Ψe_dist e.1 (z := z) (z' := Complex.I * ((S.W e).y k : ℂ)) (by linarith) (by simp)
      have e1 : (Complex.I * ((S.W e).y k : ℂ)).re = 0 := by simp
      have e2 : (Complex.I * ((S.W e).y k : ℂ)).im = (S.W e).y k := by simp
      rw [e1, e2, sub_zero] at h3
      have h4 := norm_sub_le_norm_sub_add_norm_sub (P : Space) (Ψe e.1 z)
        (Ψe e.1 (Complex.I * ((S.W e).y k : ℂ)))
      nlinarith
    rcases min_choice (z.im - y₀) (y₁ - z.im) with h | h
    · refine key i hi.le ?_
      rw [abs_of_nonneg (by linarith)]; exact h.ge
    · refine key (i + 1) (Nat.succ_le_of_lt hi) ?_
      rw [abs_of_nonpos (by linarith), neg_sub]; exact h.ge
  -- `P'` in the coordinates of the wall
  set F := e.1.frame with hF
  have hd : ‖(P' : Space) - Ψe e.1 z‖ ≤ 25 * S.ρ := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub (P' : Space) (P : Space) (Ψe e.1 z)
    rw [dist_pt] at hP'; linarith
  have hzu : ⟪Ψe e.1 z, F.u⟫_ℝ = P1.rad z.re * cos z.im := by
    rw [Ψe, F.inner_Ψ_u, negI_im, negI_re]; simp [P1.rad]
  have hzv : ⟪Ψe e.1 z, F.v⟫_ℝ = P1.rad z.re * sin z.im := by
    rw [Ψe, F.inner_Ψ_v, negI_im, negI_re]; simp [P1.rad]
  have hrad : 0.99 ≤ P1.rad z.re := by
    refine Real.le_sqrt_of_sq_le ?_
    have : z.re ^ 2 ≤ (1 / 16) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
    linarith
  have hcos : 0.9 ≤ cos z.im := by
    have := Real.one_sub_sq_div_two_le_cos (x := z.im)
    nlinarith
  have hsin : |sin z.im| ≤ 1 / 4 := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hu1 : 0.89 ≤ ⟪Ψe e.1 z, F.u⟫_ℝ := by rw [hzu]; nlinarith
  have d1 := (inner_sub_le (P' : Space) (Ψe e.1 z) F.u F.uu).trans hd
  have d2 := (inner_sub_le (P' : Space) (Ψe e.1 z) F.v F.vv).trans hd
  have d3 := (inner_sub_le (P' : Space) (Ψe e.1 z) F.w F.ww).trans hd
  have hu' : 1 / 2 ≤ ⟪(P' : Space), F.u⟫_ℝ := by have := (abs_le.mp d1).1; linarith
  have hr := ratio_lip (by norm_num) hu' (by linarith) (by
    rw [hzv, hzu, abs_mul, abs_of_pos (by linarith : 0 < P1.rad z.re)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)) d1 d2
  have ht : ⟪Ψe e.1 z, F.v⟫_ℝ / ⟪Ψe e.1 z, F.u⟫_ℝ = tan z.im := by
    rw [hzv, hzu, mul_div_mul_left _ _ (by linarith), tan_eq_sin_div_cos]
  have hpi := pi_gt_three
  have hat := arctan_lip (⟪(P' : Space), F.v⟫_ℝ / ⟪(P' : Space), F.u⟫_ℝ) (tan z.im)
  rw [arctan_tan (by linarith) (by linarith)] at hat
  rw [ht] at hr
  have hy : |arctan (⟪(P' : Space), F.v⟫_ℝ / ⟪(P' : Space), F.u⟫_ℝ) - z.im| ≤ 100 * S.ρ :=
    (hat.trans hr).trans (by linarith)
  set z' : ℂ := Complex.I * Ξ F P' with hz'
  have hz're : z'.re = -⟪(P' : Space), F.w⟫_ℝ := by
    rw [hz', Complex.I_mul_re, Ξ_im]
  have hz'im : z'.im = arctan (⟪(P' : Space), F.v⟫_ℝ / ⟪(P' : Space), F.u⟫_ℝ) := by
    rw [hz', Complex.I_mul_im, Ξ_re]
  have hPz : Ψe e.1 z' = (P' : Space) := by
    have : -Complex.I * z' = Ξ F P' := by rw [hz', ← mul_assoc]; simp
    rw [Ψe, this]; exact Ψ_Ξ F (norm_pt P') (by linarith)
  have hCρ : 0 ≤ c.C₃ * S.ρ := by positivity
  have hbig' : c.C₃ * S.ρ + 2000 * S.ρ ≤ m := by rw [← add_mul]; exact hbig
  rw [← hPz]
  refine lens_mem S ⟨e, i⟩ ⟨?_, ?_⟩
  all_goals
    have hgl := (S.L ⟨e, i⟩).gap_lip z.im z'.im
    rw [(S.W e).y₀_eq i, (S.W e).y₁_eq i] at hgl ⊢
    rw [abs_sub_comm, hz'im] at hgl
    rw [hz'im]
  · have hxx : |z'.re| ≤ |z.re| + 25 * S.ρ := by
      rw [inner_Ψe_w] at d3
      rw [hz're, abs_neg]
      have := abs_sub_abs_le_abs_sub ⟪(P' : Space), F.w⟫_ℝ (-z.re)
      rw [abs_neg] at this; linarith
    linarith
  · rw [add_mul]; linarith

/-- **The line end.** If the point of parameter `s` of a grid line is within `20ρ` of `P`, then
the line is a low edge there and `B(P, 5ρ)` lies in the chart of one of its lenses. -/
theorem line_ball {P : Point} (hZ : ∀ Q ∈ S.Z, (2 * c.C₃ + 4000) * S.ρ < dist P Q) (f : Fin 6)
    (vert : Bool) {m k : ℕ} (hm : m ≤ 2 ^ S.J) (hk : k < 2 ^ S.J) {s : ℝ}
    (h0 : -1 + 2 * (k : ℝ) / 2 ^ S.J ≤ s) (h1 : s ≤ -1 + 2 * (k : ℝ) / 2 ^ S.J + 2 / 2 ^ S.J)
    (hP : ‖(P : Space) - gnom f (if vert then ⟨-1 + 2 * (m : ℝ) / 2 ^ S.J, s⟩ else
      ⟨s, -1 + 2 * (m : ℝ) / 2 ^ S.J⟩)‖ ≤ 20 * S.ρ) :
    ∃ x : S.LensIx, ∀ P' : Point, dist P' P < 5 * S.ρ →
      (P' : Space) ∈ (S.chart (Sum.inr x)).Ψ '' (S.chart (Sum.inr x)).W := by
  have hρ := S.ρ_pos
  have hC := c.hC₃
  have hfar : ∀ Q ∈ S.Z, 20 * S.ρ < dist P Q := fun Q hQ =>
    lt_trans (mul_lt_mul_of_pos_right (by linarith) hρ) (hZ Q hQ)
  set p : ℂ := if vert then ⟨-1 + 2 * (m : ℝ) / 2 ^ S.J, s⟩ else
      ⟨s, -1 + 2 * (m : ℝ) / 2 ^ S.J⟩ with hp
  have hQ1 : ‖gnom f p‖ = 1 := by
    have : ⟪gnom f p, gnom f p⟫_ℝ = 1 := gnomF_unit _ _
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (gnom f p)]
  have hnot : ¬ S.Crude m := by
    intro hcr
    have hs' : |s| ≤ 1 := by
      have h3 := abs_le.mp (Compat.grid_abs (J := S.J) hk.le)
      have h4 := (abs_le.mp (Compat.grid_abs (J := S.J) (k := k + 1) hk)).2
      have h5 : 2 * ((k + 1 : ℕ) : ℝ) / 2 ^ S.J = 2 * (k : ℝ) / 2 ^ S.J + 2 / 2 ^ S.J := by
        push_cast; ring
      rw [h5] at h4
      rw [abs_le]; constructor <;> linarith [h3.1]
    have hm' := Compat.grid_abs hm
    have hσ : 0 < (√(1 + ‖p‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h2 := hfar ⟨gnom f p, by simpa using hQ1⟩ (Or.inl ⟨f, vert, m, hm, hcr, by
      show |⟪gnom f p, _⟫_ℝ| ≤ ⟪gnom f p, _⟫_ℝ ∧ |⟪gnom f p, _⟫_ℝ| ≤ ⟪gnom f p, _⟫_ℝ
      rw [gnom, inner_gnomF_u, inner_gnomF_v, inner_gnomF_w, abs_mul, abs_mul, abs_of_pos hσ]
      cases vert <;> exact ⟨mul_le_of_le_one_right hσ.le (by simpa [hp] using by assumption),
        mul_le_of_le_one_right hσ.le (by simpa [hp] using by assumption)⟩, by
      show ⟪gnom f p, _⟫_ℝ = _ * ⟪gnom f p, _⟫_ℝ
      rw [gnom, inner_gnomF_u]
      cases vert
      · simp only [Bool.false_eq_true, if_false, inner_gnomF_w, hp]; ring
      · simp only [if_true, inner_gnomF_v, hp]; ring⟩)
    rw [dist_pt] at h2
    exact absurd hP (not_le.mpr h2)
  rw [Setup.Crude, not_or, not_le] at hnot
  obtain ⟨hm0, hlow⟩ := hnot
  have hmlt : m < 2 ^ S.J := by
    refine lt_of_le_of_ne hm fun h => ?_
    have h2 : padicValNat 2 (2 ^ S.J) = S.J := padicValNat.prime_pow _
    rw [h, h2, Nat.sub_self] at hlow
    omega
  let e : Edge S.J := ⟨f, vert, ⟨m, hmlt⟩, ⟨k, hk⟩, Nat.pos_of_ne_zero hm0⟩
  have hep : gnom e.f (e.pt s) = gnom f p := rfl
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := edge_param e S.hJ (s := s) h0 h1
  rw [hep] at hτ
  let e' : S.LowE := ⟨e, hlow⟩
  rw [hτ] at hP hQ1
  have hτn : τ < (S.W e').y (S.W e').n := by
    by_contra h
    have h2 := hfar ⟨Ψe e (Complex.I * (τ : ℂ)), by simpa using hQ1⟩
      (Or.inr (Or.inr (mem_iUnion.mpr ⟨e', τ, not_lt.mp h, hτ1, rfl⟩)))
    rw [dist_pt] at h2
    exact absurd hP (not_le.mpr h2)
  obtain ⟨i, hi, h2, h3⟩ := exists_step (S.W e').y _ ((S.W e').y_zero.trans_le hτ0) hτn
  have him : (Complex.I * (τ : ℂ)).im = τ := by simp
  have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
  refine ⟨⟨e', ⟨i, hi⟩⟩, lens_ball S hZ ⟨e', ⟨i, hi⟩⟩ (z := Complex.I * (τ : ℂ)) ?_ ?_ ?_ hP⟩
  · rw [him]; exact h2
  · rw [him]; exact h3
  · rw [him, hre, abs_zero]
    have : 0 ≤ gapDist ((S.W e').y i) ((S.W e').y (i + 1)) τ :=
      le_min (by linarith) (by linarith)
    exact div_nonneg this (by norm_num)

theorem defect (P : Point) (hZ : ∀ Q ∈ S.Z, (2 * c.C₃ + 4000) * S.ρ < dist P Q) :
    ∃ κ : S.ι, ∀ P' : Point, dist P' P < 5 * S.ρ →
      (P' : Space) ∈ (S.chart κ).Ψ '' (S.chart κ).W := by
  have hρ := S.ρ_pos
  have hρ' := S.ρ_small
  -- a lens middle meets the ball
  by_cases hmid : ∃ P' : Point, dist P' P < 5 * S.ρ ∧ ∃ x, (P' : Space) ∈ S.mid x
  · obtain ⟨P', hP', x, z, ⟨hz, hzw⟩, hzP⟩ := hmid
    have hzb := (S.L x).Vo_sub_Vb (S.params x.1) hz
    have him := (S.L x).im_mem (S.params x.1) hzb
    rw [(S.W x.1).y₀_eq, (S.W x.1).y₁_eq] at him
    have hw := (S.W x.1).w_le x.2 z ((S.L x).sub hzb)
    refine ⟨Sum.inr x, lens_ball S hZ x him.1.le him.2.le ?_ ?_⟩
    · exact hzw.trans (by linarith)
    · rw [hzP, norm_sub_rev, ← dist_pt]; linarith
  push Not at hmid
  obtain ⟨f, hv, hw⟩ := exists_face (P : Space)
  have hs := frame_sq (face f) (norm_pt P)
  set a := ⟪(P : Space), (face f).u⟫_ℝ with ha
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hv
  have ha1 : 0.577 ≤ a := by
    have h1 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
    have h2 := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
    nlinarith
  have hap : 0 < a := by linarith
  have hx : |⟪(P : Space), (face f).v⟫_ℝ / a| ≤ 1 := by
    rw [abs_div, abs_of_pos hap, div_le_one hap]; exact hv
  have hy : |⟪(P : Space), (face f).w⟫_ℝ / a| ≤ 1 := by
    rw [abs_div, abs_of_pos hap, div_le_one hap]; exact hw
  have hPg := eq_gnomF (face f) (norm_pt P) hap
  rw [← ha] at hPg
  obtain ⟨k₁, hk₁, hx0, hx1⟩ := exists_index S.J hx
  obtain ⟨k₂, hk₂, hy0, hy1⟩ := exists_index S.J hy
  let q : Sq S.J := (f, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩)
  by_cases hsq : ∀ P' : Point, dist P' P < 5 * S.ρ → (P' : Space) ∈ sqo q
  · exact ⟨Sum.inl q, fun P' hP' => grain_mem S q (norm_pt P') (hsq P' hP') (hmid P' hP')⟩
  push Not at hsq
  obtain ⟨P', hP', hq⟩ := hsq
  rw [dist_pt] at hP'
  have d1 := (inner_sub_le (P' : Space) P (face f).u (face f).uu).trans hP'.le
  have d2 := (inner_sub_le (P' : Space) P (face f).v (face f).vv).trans hP'.le
  have d3 := (inner_sub_le (P' : Space) P (face f).w (face f).ww).trans hP'.le
  have ha' : 0.56 ≤ ⟪(P' : Space), (face f).u⟫_ℝ := by
    have := (abs_le.mp d1).1; linarith
  have ha'0 : 0 < ⟪(P' : Space), (face f).u⟫_ℝ := by linarith
  have h20 : 2 * (5 * S.ρ) / 0.56 ≤ 20 * S.ρ := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have r1 := (ratio_lip (by norm_num) ha' hap hv d1 d2).trans h20
  have r2 := (ratio_lip (by norm_num) ha' hap hw d1 d3).trans h20
  have hor : ¬ |⟪(P' : Space), (face f).v⟫_ℝ - (centre q).re * ⟪(P' : Space), (face f).u⟫_ℝ| <
        eps S.J * ⟪(P' : Space), (face f).u⟫_ℝ ∨
      ¬ |⟪(P' : Space), (face f).w⟫_ℝ - (centre q).im * ⟪(P' : Space), (face f).u⟫_ℝ| <
        eps S.J * ⟪(P' : Space), (face f).u⟫_ℝ := by
    by_contra h
    push Not at h
    exact hq ⟨ha'0, h.1, h.2⟩
  rw [centre_re, centre_im] at hor
  rcases hor with h | h
  · obtain ⟨m, hm, hmx⟩ := near_line hk₁ ha'0 hx0 hx1 r1 h
    obtain ⟨x, hx⟩ := line_ball S hZ f true hm hk₂ hy0 hy1 (by
      rw [if_pos rfl]
      refine (congrArg (‖· - _‖) hPg).le.trans ?_
      refine (gnomF_lip _ _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      simpa using hmx)
    exact ⟨Sum.inr x, hx⟩
  · obtain ⟨m, hm, hmx⟩ := near_line hk₂ ha'0 hy0 hy1 r2 h
    obtain ⟨x, hx⟩ := line_ball S hZ f false hm hk₁ hx0 hx1 (by
      rw [if_neg (by simp)]
      refine (congrArg (‖· - _‖) hPg).le.trans ?_
      refine (gnomF_lip _ _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      simpa using hmx)
    exact ⟨Sum.inr x, hx⟩

end Paper3.SqrtLimit.U.Patch'
