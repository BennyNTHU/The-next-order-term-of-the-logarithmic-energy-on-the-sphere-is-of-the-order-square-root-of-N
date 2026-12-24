import SqrtUpper.A.AtlasDef

/-!
# Node A, sub-prop (b): `DefectProp` (the defect set)

If `P` is farther than `C₆ρ` from the defect set `Z`, with `C₆ = 2C₃ + 4000`, then the ball `B(P, 5ρ)`
lies in one chart domain.

* `exists_face`, `eq_gnomF`, `gnomF_lip`: `P = gnom f p` with `p ∈ [−1,1]²`, and `gnom f` is
  `1`-Lipschitz (normalisation is a contraction outside the unit ball).
* `grain_mem`: a point of `sqo q` outside every lens middle is in the image of the grain chart.
* `lens_ball`: if a point `Ψe e z` with `|re z| ≤ m/4`, `y i ≤ im z ≤ y (i+1)`, is within `20ρ` of `P`,
  then `B(P, 5ρ)` lies in the image of the chart of the lens `(e, i)` (the cores are far, so
  `m ≥ (C₃ + 2000)ρ`).
* `line_ball`: if a grid line of the closed square passes within `20ρ` of `P`,
  the nearest point of the line is on a low edge and between two cores; `lens_ball` applies.
* `main`: a lens middle meets the ball (`lens_ball`), or the ball leaves the open square
  (`line_ball`), or neither (`grain_mem`).
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A3.Defect

open SphericalLogEnergy A

/-! ## Elementary estimates -/

theorem norm_pt (P : Point) : ‖(P : Space)‖ = 1 := by simp

theorem dist_pt (P Q : Point) : dist P Q = ‖(P : Space) - Q‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

theorem inner_sub_le (P Q n : Space) (hn : ⟪n, n⟫_ℝ = 1) : |⟪P, n⟫_ℝ - ⟪Q, n⟫_ℝ| ≤ ‖P - Q‖ := by
  have h1 : ‖n‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hn
    nlinarith [norm_nonneg n]
  rw [← inner_sub_left]
  have := abs_real_inner_le_norm (P - Q) n
  rwa [h1, mul_one] at this

theorem arctan_lip (s t : ℝ) : |arctan s - arctan t| ≤ |s - t| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (𝕜 := ℝ)
    (fun x _ => Real.differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_one (by positivity)]
      nlinarith [sq_nonneg x]) (mem_univ t) (mem_univ s)
  simpa using this

/-- Quotients: `|b'/a' − b/a| ≤ 2d/α` if `|b| ≤ a` and `a' ≥ α`. -/
theorem ratio_lip {a b a' b' d α : ℝ} (hα : 0 < α) (ha' : α ≤ a') (ha : 0 < a) (hb : |b| ≤ a)
    (h1 : |a' - a| ≤ d) (h2 : |b' - b| ≤ d) : |b' / a' - b / a| ≤ 2 * d / α := by
  have ha0 : 0 < a' := hα.trans_le ha'
  have hd : 0 ≤ d := (abs_nonneg _).trans h1
  have ht : |b / a| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact hb
  have e : b' / a' - b / a = ((b' - b) - b / a * (a' - a)) / a' := by field_simp; ring
  rw [e, abs_div, abs_of_pos ha0]
  have h3 : |(b' - b) - b / a * (a' - a)| ≤ 2 * d := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (a' - a), abs_nonneg (b / a)]
  exact div_le_div₀ (by linarith) h3 hα ha'

theorem frame_sq (F : P1.Frame) {P : Space} (hP : ‖P‖ = 1) :
    ⟪P, F.u⟫_ℝ ^ 2 + ⟪P, F.v⟫_ℝ ^ 2 + ⟪P, F.w⟫_ℝ ^ 2 = 1 := by
  have h := F.norm_comb ⟪P, F.u⟫_ℝ ⟪P, F.v⟫_ℝ ⟪P, F.w⟫_ℝ
  rw [← F.expand P, hP] at h; linarith

theorem Ξ_re (F : P1.Frame) (P : Space) : (Ξ F P).re = arctan (⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ) := by
  simp only [Ξ, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem Ξ_im (F : P1.Frame) (P : Space) : (Ξ F P).im = ⟪P, F.w⟫_ℝ := by
  simp only [Ξ, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]

/-! ## Faces and gnomonic coordinates -/

/-- Every point lies in the closed cone of some face. -/
theorem exists_face (P : Space) : ∃ f : Fin 6,
    |⟪P, (face f).v⟫_ℝ| ≤ ⟪P, (face f).u⟫_ℝ ∧ |⟪P, (face f).w⟫_ℝ| ≤ ⟪P, (face f).u⟫_ℝ := by
  have key : ∀ f, (face f).u = faceU f ∧ (face f).v = P1.cross (faceW f) (faceU f) ∧
      (face f).w = faceW f := fun f => ⟨rfl, rfl, rfl⟩
  simp only [(key _).1, (key _).2.1, (key _).2.2, P1.inner3, P1.cross0, P1.cross1, P1.cross2]
  have h0 := abs_nonneg (P 0)
  rcases le_total |P 0| |P 1| with h01 | h01
  · rcases le_total |P 1| |P 2| with h12 | h12
    · rcases le_total 0 (P 2) with h | h
      · refine ⟨4, ?_⟩; rw [abs_of_nonneg h] at h12
        simp [faceU, faceW, e0, e1, e2]; exact ⟨by linarith, h12⟩
      · refine ⟨5, ?_⟩; rw [abs_of_nonpos h] at h12
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h12, by linarith⟩
    · rcases le_total 0 (P 1) with h | h
      · refine ⟨2, ?_⟩; rw [abs_of_nonneg h] at h12 h01
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h12, h01⟩
      · refine ⟨3, ?_⟩; rw [abs_of_nonpos h] at h12 h01
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h01, h12⟩
  · rcases le_total |P 0| |P 2| with h02 | h02
    · rcases le_total 0 (P 2) with h | h
      · refine ⟨4, ?_⟩; rw [abs_of_nonneg h] at h02
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h02, by linarith⟩
      · refine ⟨5, ?_⟩; rw [abs_of_nonpos h] at h02
        simp [faceU, faceW, e0, e1, e2]; exact ⟨by linarith, h02⟩
    · rcases le_total 0 (P 0) with h | h
      · refine ⟨0, ?_⟩; rw [abs_of_nonneg h] at h02 h01
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h01, h02⟩
      · refine ⟨1, ?_⟩; rw [abs_of_nonpos h] at h02 h01
        simp [faceU, faceW, e0, e1, e2]; exact ⟨h02, h01⟩

/-- A unit vector with `⟨P,u⟩ > 0` is the gnomonic image of its quotients. -/
theorem eq_gnomF (F : P1.Frame) {P : Space} (hP : ‖P‖ = 1) (hu : 0 < ⟪P, F.u⟫_ℝ) :
    P = gnomF F ⟨⟪P, F.v⟫_ℝ / ⟪P, F.u⟫_ℝ, ⟪P, F.w⟫_ℝ / ⟪P, F.u⟫_ℝ⟩ := by
  have hs := frame_sq F hP
  set a := ⟪P, F.u⟫_ℝ with ha
  set b := ⟪P, F.v⟫_ℝ with hb
  set c := ⟪P, F.w⟫_ℝ with hc
  have hr : (√(1 + ‖(⟨b / a, c / a⟩ : ℂ)‖ ^ 2))⁻¹ = a := by
    rw [normSq_eq]
    have : 1 + ((b / a) ^ 2 + (c / a) ^ 2) = (a⁻¹) ^ 2 := by field_simp; linarith
    simp only [this, Real.sqrt_sq (inv_pos.mpr hu).le, inv_inv]
  rw [gnomF, hr]
  simp only
  rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hu.ne', ha, hb, hc]
  exact F.expand P

/-- `2(1 − ⟨gnom p, gnom p'⟩) ≤ |p − p'|²`. -/
theorem gnomF_inner_ge (F : P1.Frame) (p p' : ℂ) :
    2 * (1 - ⟪gnomF F p, gnomF F p'⟫_ℝ) ≤ (p.re - p'.re) ^ 2 + (p.im - p'.im) ^ 2 := by
  rw [inner_gnomF, normSq_eq, normSq_eq]
  set A := √(1 + (p.re ^ 2 + p.im ^ 2)) with hA
  set B := √(1 + (p'.re ^ 2 + p'.im ^ 2)) with hB
  have h1 : 1 ≤ A := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p.re, sq_nonneg p.im])
  have h2 : 1 ≤ B := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p'.re, sq_nonneg p'.im])
  have h3 : A ^ 2 = 1 + (p.re ^ 2 + p.im ^ 2) := Real.sq_sqrt (by positivity)
  have h4 : B ^ 2 = 1 + (p'.re ^ 2 + p'.im ^ 2) := Real.sq_sqrt (by positivity)
  have hAB : 1 ≤ A * B := by nlinarith
  have e : 2 * (1 - A⁻¹ * B⁻¹ * (1 + p.re * p'.re + p.im * p'.im)) =
      ((p.re - p'.re) ^ 2 + (p.im - p'.im) ^ 2 - (A - B) ^ 2) / (A * B) := by
    field_simp; linear_combination h3 + h4
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (A - B), sq_nonneg (p.re - p'.re), sq_nonneg (p.im - p'.im)]

theorem norm_sub_sq_unit {P Q : Space} (hP : ⟪P, P⟫_ℝ = 1) (hQ : ⟪Q, Q⟫_ℝ = 1) :
    ‖P - Q‖ ^ 2 = 2 * (1 - ⟪P, Q⟫_ℝ) := by
  rw [real_inner_self_eq_norm_sq] at hP hQ
  rw [norm_sub_sq_real, hP, hQ]; ring

/-- `gnom` is `1`-Lipschitz. -/
theorem gnomF_lip (F : P1.Frame) (p p' : ℂ) : ‖gnomF F p - gnomF F p'‖ ≤ ‖p - p'‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sub_sq_unit (gnomF_unit _ _) (gnomF_unit _ _), normSq_eq, Complex.sub_re,
    Complex.sub_im]
  exact gnomF_inner_ge F p p'

variable {c : Consts} (S : Setup c)

theorem ρ_le : S.ρ ≤ 1 / 4096 := by
  have h0 := eps_pos S.J
  have h4 : eps S.J ^ 4 ≤ (1 / 16) ^ 4 := pow_le_pow_left₀ h0.le (eps_le S.hJ) 4
  have : S.ρ < 16 * eps S.J ^ 4 := S.hi
  linarith

/-! ## The grain chart -/

theorem grain_mem (q : Sq S.J) {P : Space} (hP : ‖P‖ = 1) (hq : P ∈ sqo q)
    (hm : ∀ x, P ∉ S.mid x) :
    P ∈ (S.chart (Sum.inl q)).Ψ '' (S.chart (Sum.inl q)).W := by
  set F := frameOf c.C' S.J q with hF
  have hε := eps_pos S.J
  have hε' := eps_le S.hJ
  obtain ⟨ha, hv, hw⟩ := hq
  have hu : 1 - eps S.J ^ 2 ≤ ⟪P, F.u⟫_ℝ := by
    have h1 := gnomF_inner_ge (face q.1)
      ⟨⟪P, (face q.1).v⟫_ℝ / ⟪P, (face q.1).u⟫_ℝ, ⟪P, (face q.1).w⟫_ℝ / ⟪P, (face q.1).u⟫_ℝ⟩
      (centre q)
    rw [← eq_gnomF (face q.1) hP ha, show gnomF (face q.1) (centre q) = F.u from
      (frameOf_u c.C' S.J q).symm] at h1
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

theorem Ψe_dist {J : ℕ} (e : Edge J) {z z' : ℂ} (hz : |z.re| ≤ 1 / 2) (hz' : |z'.re| ≤ 1 / 2) :
    ‖Ψe e z - Ψe e z'‖ ≤ 3 / 2 * (|z.re - z'.re| + |z.im - z'.im|) := by
  have h := e.frame.lipschitz_Ψ (z := -Complex.I * z) (z' := -Complex.I * z')
    (by rw [negI_im, abs_neg]; exact hz) (by rw [negI_im, abs_neg]; exact hz')
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp)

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
  have hρ' := ρ_le S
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

/-! ## Low edges -/

section EdgeParam

variable {J : ℕ} (e : Edge J)

theorem inner_pt_u (s : ℝ) : ⟪gnom e.f (e.pt s), e.frame.u⟫_ℝ =
    (√(1 + ‖e.pt s‖ ^ 2))⁻¹ * (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ * (1 + e.c ^ 2 + s * e.s0) := by
  rw [e.frame_u, Edge.v1, gnom, gnom, inner_gnomF]
  cases hv : e.vert <;> simp only [Edge.pt, hv, Bool.false_eq_true, if_false, if_true] <;> ring

theorem inner_pt_v (s : ℝ) : ⟪gnom e.f (e.pt s), e.frame.v⟫_ℝ =
    (√(1 + ‖e.pt s‖ ^ 2))⁻¹ * (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹ * (e.r * (1 + e.c ^ 2)) *
      (s - e.s0) := by
  rw [Edge.frame_v, inner_cross]
  unfold Edge.v1 Edge.nrm gnom gnomF
  cases hv : e.vert
  · simp only [Edge.pt, hv, Bool.false_eq_true, if_false]
    rw [P1.Frame.triple_comb]; ring
  · simp only [Edge.pt, hv, if_true]
    rw [P1.Frame.triple_comb]; ring

theorem inner_axis_u (τ : ℝ) : ⟪Ψe e (Complex.I * (τ : ℂ)), e.frame.u⟫_ℝ = cos τ := by
  rw [Ψe, e.frame.inner_Ψ_u, negI_im, negI_re]; simp [P1.rad]

theorem inner_axis_v (τ : ℝ) : ⟪Ψe e (Complex.I * (τ : ℂ)), e.frame.v⟫_ℝ = sin τ := by
  rw [Ψe, e.frame.inner_Ψ_v, negI_im, negI_re]; simp [P1.rad]

/-- A point of the closed edge is `Ψe (iτ)` with `0 ≤ τ ≤ len`. -/
theorem edge_param (hJ : 4 ≤ J) {s : ℝ} (h0 : e.s0 ≤ s) (h1 : s ≤ e.s1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ e.len ∧ gnom e.f (e.pt s) = Ψe e (Complex.I * (τ : ℂ)) := by
  have hσ : ∀ p : ℂ, 0 < (√(1 + ‖p‖ ^ 2))⁻¹ := fun p =>
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr := e.r_pos
  have hd : e.s1 = e.s0 + 2 * eps J := by rw [Edge.s1, eps_eq]; ring
  have hε := eps_le hJ
  set Q := gnom e.f (e.pt s) with hQ
  have hu : 0 < ⟪Q, e.frame.u⟫_ℝ := by
    rw [hQ, inner_pt_u]
    refine mul_pos (mul_pos (hσ _) (hσ _)) ?_
    nlinarith [sq_nonneg (s + e.s0), sq_nonneg e.c]
  have hv : 0 ≤ ⟪Q, e.frame.v⟫_ℝ := by
    rw [hQ, inner_pt_v]
    have := (hσ (e.pt s)).le
    have := (hσ (e.pt e.s0)).le
    have : 0 ≤ s - e.s0 := by linarith
    positivity
  have hw : ⟪Q, e.frame.w⟫_ℝ = 0 := e.inner_pt_nrm s
  have hQ1 : ‖Q‖ = 1 := by
    have : ⟪Q, Q⟫_ℝ = 1 := gnomF_unit _ _
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg Q]
  set τ := arctan (⟪Q, e.frame.v⟫_ℝ / ⟪Q, e.frame.u⟫_ℝ) with hτ
  have hτ0 : 0 ≤ τ := Real.arctan_nonneg.mpr (div_nonneg hv hu.le)
  have hτ1 : τ < π / 2 := Real.arctan_lt_pi_div_two _
  have hQτ : Q = Ψe e (Complex.I * (τ : ℂ)) := by
    have h2 : -Complex.I * (Complex.I * (τ : ℂ)) = Ξ e.frame Q := by
      apply Complex.ext
      · rw [negI_re, Ξ_re, ← hτ]; simp
      · rw [negI_im, Ξ_im, hw]; simp
    rw [Ψe, h2, Ψ_Ξ e.frame hQ1 hu]
  refine ⟨τ, hτ0, ?_, hQτ⟩
  by_contra hlt
  push Not at hlt
  have hl0 := len_nonneg e
  have hneg : sin (e.len - τ) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have c1 : cos τ = ⟪Q, e.frame.u⟫_ℝ := by rw [hQτ, inner_axis_u]
  have c2 : sin τ = ⟪Q, e.frame.v⟫_ℝ := by rw [hQτ, inner_axis_v]
  have c3 : cos e.len = ⟪gnom e.f (e.pt e.s1), e.frame.u⟫_ℝ := by
    rw [← inner_axis_u e, Ψe_len]; rfl
  have c4 : sin e.len = ⟪gnom e.f (e.pt e.s1), e.frame.v⟫_ℝ := by
    rw [← inner_axis_v e, Ψe_len]; rfl
  rw [sin_sub, c1, c2, c3, c4, hQ, inner_pt_u, inner_pt_u, inner_pt_v, inner_pt_v] at hneg
  have p1 := hσ (e.pt s)
  have p2 := hσ (e.pt e.s0)
  have p3 := hσ (e.pt e.s1)
  set A := (√(1 + ‖e.pt s‖ ^ 2))⁻¹
  set B := (√(1 + ‖e.pt e.s0‖ ^ 2))⁻¹
  set D := (√(1 + ‖e.pt e.s1‖ ^ 2))⁻¹
  have hpos : 0 ≤ D * B * (e.r * (1 + e.c ^ 2)) * (A * B) * ((e.s1 - s) * (1 + e.c ^ 2 + e.s0 ^ 2)) := by
    have : 0 ≤ e.s1 - s := by linarith
    positivity
  nlinarith

end EdgeParam

/-- A number between `y 0` and `y n` lies in some step. -/
theorem exists_step (y : ℕ → ℝ) {t : ℝ} : ∀ n : ℕ, y 0 ≤ t → t < y n →
    ∃ i < n, y i ≤ t ∧ t ≤ y (i + 1)
  | 0, h0, h1 => absurd h1 (not_lt.mpr h0)
  | n + 1, h0, h1 => by
    rcases lt_or_ge t (y n) with h | h
    · obtain ⟨i, hi, h2⟩ := exists_step y n h0 h
      exact ⟨i, by omega, h2⟩
    · exact ⟨n, by omega, h, h1.le⟩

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
    have h2 := hfar ⟨gnom f p, by simpa using hQ1⟩ (Or.inl ⟨f, vert, m, hm, hcr, by
      show ⟪gnom f p, _⟫_ℝ = _ * ⟪gnom f p, _⟫_ℝ
      rw [gnom, inner_gnomF_u]
      cases vert
      · simp only [Bool.false_eq_true, if_false, inner_gnomF_w, hp]; ring
      · simp only [if_true, inner_gnomF_v, hp]; ring⟩)
    rw [dist_pt] at h2
    exact absurd hP (not_le.mpr h2)
  rw [Setup.Crude, not_or, not_lt] at hnot
  obtain ⟨hm0, hlow⟩ := hnot
  have hmlt : m < 2 ^ S.J := by
    refine lt_of_le_of_ne hm fun h => ?_
    have h2 : padicValNat 2 (2 ^ S.J) = S.J := padicValNat.prime_pow _
    rw [h, h2, Nat.sub_self, pow_zero, mul_one] at hlow
    linarith [c.hC', c.θs_le]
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

/-! ## The square of a point -/

theorem exists_index (J : ℕ) {x : ℝ} (hx : |x| ≤ 1) : ∃ k : ℕ, k < 2 ^ J ∧
    -1 + 2 * (k : ℝ) / 2 ^ J ≤ x ∧ x ≤ -1 + 2 * (k : ℝ) / 2 ^ J + 2 / 2 ^ J := by
  have hN : (0 : ℝ) < 2 ^ J := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have e : ∀ k : ℝ, (-1 + 2 * k / 2 ^ J ≤ x ↔ k ≤ (x + 1) / 2 * 2 ^ J) ∧
      (x ≤ -1 + 2 * k / 2 ^ J + 2 / 2 ^ J ↔ (x + 1) / 2 * 2 ^ J ≤ k + 1) := by
    intro k
    constructor
    · rw [← le_sub_iff_add_le', div_le_iff₀ hN]; constructor <;> intro h <;> linarith
    · rw [add_assoc, ← sub_le_iff_le_add', ← add_div, le_div_iff₀ hN]
      constructor <;> intro h <;> linarith
  rcases eq_or_lt_of_le h2 with h | h
  · refine ⟨2 ^ J - 1, Nat.sub_lt (by positivity) one_pos, ?_⟩
    rw [(e _).1, (e _).2, h, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    constructor <;> linarith
  · have h3 : 0 ≤ (x + 1) / 2 * 2 ^ J := by
      have : 0 ≤ x + 1 := by linarith
      positivity
    refine ⟨⌊(x + 1) / 2 * 2 ^ J⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt h3]; push_cast; nlinarith
    · rw [(e _).1, (e _).2]
      exact ⟨Nat.floor_le h3, (Nat.lt_floor_add_one _).le⟩

/-- If `x` lies in the closed interval `k` and a point `x'` within `d` does not lie in the open
one, then `x` is within `d` of an end point. -/
theorem near_line {J k : ℕ} (hk : k < 2 ^ J) {x a' b' d : ℝ} (ha' : 0 < a')
    (h0 : -1 + 2 * (k : ℝ) / 2 ^ J ≤ x) (h1 : x ≤ -1 + 2 * (k : ℝ) / 2 ^ J + 2 / 2 ^ J)
    (hd : |b' / a' - x| ≤ d)
    (hn : ¬ |b' - (-1 + (2 * (k : ℝ) + 1) / 2 ^ J) * a'| < eps J * a') :
    ∃ m : ℕ, m ≤ 2 ^ J ∧ |x - (-1 + 2 * (m : ℝ) / 2 ^ J)| ≤ d := by
  have hb : b' = b' / a' * a' := by field_simp
  set x' := b' / a'
  rw [hb, ← sub_mul, abs_mul, abs_of_pos ha', mul_lt_mul_iff_left₀ ha', not_lt, eps_eq] at hn
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have e1 : (2 * (k : ℝ) + 1) / 2 ^ J = 2 * (k : ℝ) / 2 ^ J + 1 / 2 ^ J := by ring
  have e2 : (2 : ℝ) / 2 ^ J = 2 * (1 / 2 ^ J) := by ring
  rcases le_abs.mp hn with h | h
  · refine ⟨k + 1, hk, ?_⟩
    have e3 : 2 * ((k + 1 : ℕ) : ℝ) / 2 ^ J = 2 * (k : ℝ) / 2 ^ J + 2 * (1 / 2 ^ J) := by
      push_cast; ring
    rw [e3, abs_le]; constructor <;> linarith
  · refine ⟨k, hk.le, ?_⟩
    rw [abs_le]; constructor <;> linarith

theorem main (P : Point) (hZ : ∀ Q ∈ S.Z, (2 * c.C₃ + 4000) * S.ρ < dist P Q) :
    ∃ κ : S.ι, ∀ P' : Point, dist P' P < 5 * S.ρ →
      (P' : Space) ∈ (S.chart κ).Ψ '' (S.chart κ).W := by
  have hρ := S.ρ_pos
  have hρ' := ρ_le S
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

end Paper3.SqrtUpper.A3.Defect

namespace Paper3.SqrtUpper.A3

/-- **(b) The defect set**, with `C₆ = 2C₃ + 4000`. -/
theorem defectProp : DefectProp := fun c =>
  ⟨2 * c.C₃ + 4000, 0, by linarith [c.hC₃], fun S _ P hZ => Defect.main S P hZ⟩

end Paper3.SqrtUpper.A3
