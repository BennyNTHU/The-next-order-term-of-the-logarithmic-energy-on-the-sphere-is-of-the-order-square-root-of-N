import SqrtUpper.P1.Archimedes

/-!
# Node A, part 1: rotations of frames

* `Frame.ofOrtho`: a positive orthonormal triple is a `P1.Frame` (the expansion follows from
  `MMᵀ = 1 ⇒ MᵀM = 1`);
* `refl n`: the reflection in the plane `n^⊥`; it preserves inner products and reverses
  `tripleProduct`;
* `transport F b`: the minimal rotation `P_{u→b} = refl b ∘ refl (u + b)` (Rodrigues) applied to
  the frame `F = (u, v, w)`; on `w ⊥ u` it acts as `w ↦ w − ⟨w,b⟩(u + b)/(1 + ⟨u,b⟩)`;
* `twist F t`: the rotation about `F.u` by the angle `t`,
  `(u, v, w) ↦ (u, cos t v + sin t w, −sin t v + cos t w)`.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Paper3.SqrtUpper.A

open SphericalLogEnergy P1

/-! ### Orthonormal triples are frames -/

theorem inner_self_eq (x : Space) : ⟪x, x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [inner3]; ring

/-- A positive orthonormal triple, packaged as a `Frame`. -/
def Frame.ofOrtho (u v w : Space) (uu : ⟪u, u⟫_ℝ = 1) (vv : ⟪v, v⟫_ℝ = 1) (ww : ⟪w, w⟫_ℝ = 1)
    (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) (det : tripleProduct u v w = 1) :
    Frame where
  u := u
  v := v
  w := w
  uu := uu
  vv := vv
  ww := ww
  uv := uv
  uw := uw
  vw := vw
  det := det
  expand := by
    intro x
    set M : Matrix (Fin 3) (Fin 3) ℝ := !![u 0, u 1, u 2; v 0, v 1, v 2; w 0, w 1, w 2] with hM
    rw [inner3] at uu vv ww uv uw vw
    have h1 : M * M.transpose = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    have h2 := mul_eq_one_comm.mp h1
    have e : ∀ i j : Fin 3, u i * u j + v i * v j + w i * w j = if i = j then 1 else 0 := by
      intro i j
      have := congrFun (congrFun h2 i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
        hM] at this
      fin_cases i <;> fin_cases j <;> simp_all
    apply ext3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner3]
    · have a0 := e 0 0; have a1 := e 0 1; have a2 := e 0 2
      simp at a0 a1 a2
      linear_combination (-x 0) * a0 - x 1 * a1 - x 2 * a2
    · have a0 := e 1 0; have a1 := e 1 1; have a2 := e 1 2
      simp at a0 a1 a2
      linear_combination (-x 0) * a0 - x 1 * a1 - x 2 * a2
    · have a0 := e 2 0; have a1 := e 2 1; have a2 := e 2 2
      simp at a0 a1 a2
      linear_combination (-x 0) * a0 - x 1 * a1 - x 2 * a2

@[simp] theorem Frame.ofOrtho_u {u v w : Space} {a b c d e f g} :
    (Frame.ofOrtho u v w a b c d e f g).u = u := rfl

@[simp] theorem Frame.ofOrtho_v {u v w : Space} {a b c d e f g} :
    (Frame.ofOrtho u v w a b c d e f g).v = v := rfl

@[simp] theorem Frame.ofOrtho_w {u v w : Space} {a b c d e f g} :
    (Frame.ofOrtho u v w a b c d e f g).w = w := rfl

/-- `⟨x, y × z⟩ = det[x, y, z]`. -/
theorem inner_cross (x y z : Space) : ⟪x, cross y z⟫_ℝ = tripleProduct x y z := by
  rw [inner3]; simp only [cross0, cross1, cross2]; unfold tripleProduct; ring

/-! ### Reflections -/

/-- The reflection in the plane `n^⊥`. -/
def refl (n x : Space) : Space := x - (2 * ⟪x, n⟫_ℝ / ⟪n, n⟫_ℝ) • n

theorem inner_refl (n x y : Space) (hn : ⟪n, n⟫_ℝ ≠ 0) :
    ⟪refl n x, refl n y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [refl, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm n x, real_inner_comm y n]
  field_simp
  ring

theorem triple_refl (n a b c : Space) (hn : ⟪n, n⟫_ℝ ≠ 0) :
    tripleProduct (refl n a) (refl n b) (refl n c) = -tripleProduct a b c := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by rwa [inner_self_eq] at hn
  simp only [tripleProduct, refl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner3]
  field_simp
  ring

/-! ### Rotations of frames -/

/-- The image of a frame under `refl m ∘ refl n` (a rotation). -/
def Frame.rot2 (m n : Space) (hm : ⟪m, m⟫_ℝ ≠ 0) (hn : ⟪n, n⟫_ℝ ≠ 0) (F : Frame) : Frame :=
  Frame.ofOrtho (refl m (refl n F.u)) (refl m (refl n F.v)) (refl m (refl n F.w))
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.uu])
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.vv])
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.ww])
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.uv])
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.uw])
    (by rw [inner_refl m _ _ hm, inner_refl n _ _ hn, F.vw])
    (by rw [triple_refl m _ _ _ hm, triple_refl n _ _ _ hn, F.det]; norm_num)

open Classical in
/-- Transport of a frame to the point `b` by the minimal rotation `u ↦ b`. -/
def transport (F : Frame) (b : Space) : Frame :=
  if h : ⟪b, b⟫_ℝ ≠ 0 ∧ ⟪F.u + b, F.u + b⟫_ℝ ≠ 0 then Frame.rot2 b (F.u + b) h.1 h.2 F else F

theorem one_add_pos_of_unit {F : Frame} {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    ⟪b, b⟫_ℝ ≠ 0 ∧ ⟪F.u + b, F.u + b⟫_ℝ ≠ 0 := by
  refine ⟨by rw [hb]; norm_num, ?_⟩
  rw [inner_add_left, inner_add_right, inner_add_right, F.uu, hb, real_inner_comm F.u b]
  intro h; linarith

theorem refl_ub (F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    refl (F.u + b) F.u = -b := by
  have h1 : ⟪F.u, F.u + b⟫_ℝ = 1 + ⟪F.u, b⟫_ℝ := by rw [inner_add_right, F.uu]
  have h2 : ⟪F.u + b, F.u + b⟫_ℝ = 2 * (1 + ⟪F.u, b⟫_ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, F.uu, hb, real_inner_comm b F.u]; ring
  have hne : 1 + ⟪F.u, b⟫_ℝ ≠ 0 := by linarith
  rw [refl, h1, h2, show 2 * (1 + ⟪F.u, b⟫_ℝ) / (2 * (1 + ⟪F.u, b⟫_ℝ)) = 1 by field_simp, one_smul]
  abel

theorem transport_u (F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    (transport F b).u = b := by
  rw [transport, dif_pos (one_add_pos_of_unit hc hb)]
  change refl b (refl (F.u + b) F.u) = b
  rw [refl_ub F hc hb, refl, inner_neg_left, hb]
  simp only [div_one, mul_neg, mul_one, neg_smul, sub_neg_eq_add]
  rw [two_smul]; abel

/-- The transported `w`: `w − ⟨w,b⟩(u + b)/(1 + ⟨u,b⟩)`. -/
theorem transport_w (F : Frame) {b : Space} (hc : -1 < ⟪F.u, b⟫_ℝ) (hb : ⟪b, b⟫_ℝ = 1) :
    (transport F b).w = F.w - (⟪F.w, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
  rw [transport, dif_pos (one_add_pos_of_unit hc hb)]
  change refl b (refl (F.u + b) F.w) = _
  have hne : 1 + ⟪F.u, b⟫_ℝ ≠ 0 := by linarith
  have h2 : ⟪F.u + b, F.u + b⟫_ℝ = 2 * (1 + ⟪F.u, b⟫_ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, F.uu, hb, real_inner_comm b F.u]; ring
  have h3 : ⟪F.w, F.u + b⟫_ℝ = ⟪F.w, b⟫_ℝ := by
    rw [inner_add_right, real_inner_comm, F.uw, zero_add]
  have hy : refl (F.u + b) F.w = F.w - (⟪F.w, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b) := by
    rw [refl, h3, h2]; congr 2; field_simp
  rw [hy]
  have h4 : ⟪F.w - (⟪F.w, b⟫_ℝ / (1 + ⟪F.u, b⟫_ℝ)) • (F.u + b), b⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_add_left, hb, RCLike.conj_to_real]
    field_simp; ring
  rw [refl, h4]; simp

/-- The rotation about `F.u` by the angle `t`. -/
def twist (F : Frame) (t : ℝ) : Frame :=
  Frame.ofOrtho F.u (cos t • F.v + sin t • F.w) (-sin t • F.v + cos t • F.w) F.uu
    (by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, F.vv, F.ww,
        F.vw, real_inner_comm F.v F.w, RCLike.conj_to_real]
      linear_combination sin_sq_add_cos_sq t)
    (by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, F.vv, F.ww,
        F.vw, real_inner_comm F.v F.w, RCLike.conj_to_real]
      linear_combination sin_sq_add_cos_sq t)
    (by simp only [inner_add_right, inner_smul_right, F.uv, F.uw]; ring)
    (by simp only [inner_add_right, inner_smul_right, F.uv, F.uw]; ring)
    (by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, F.vv, F.ww,
        F.vw, real_inner_comm F.v F.w, RCLike.conj_to_real]
      ring)
    (by
      have key : tripleProduct ((1 : ℝ) • F.u + (0 : ℝ) • F.v + (0 : ℝ) • F.w)
          ((0 : ℝ) • F.u + cos t • F.v + sin t • F.w)
          ((0 : ℝ) • F.u + (-sin t) • F.v + cos t • F.w) = 1 := by
        rw [F.triple_comb]; linear_combination sin_sq_add_cos_sq t
      simpa using key)

@[simp] theorem twist_u (F : Frame) (t : ℝ) : (twist F t).u = F.u := rfl
theorem twist_w (F : Frame) (t : ℝ) : (twist F t).w = -sin t • F.v + cos t • F.w := rfl

end Paper3.SqrtUpper.A
