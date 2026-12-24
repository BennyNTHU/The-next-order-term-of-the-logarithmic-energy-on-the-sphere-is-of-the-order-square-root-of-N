import SqrtUpper.A.Rotation

/-!
# Node A, part 2: the dyadic grid, the square frames, the walls and their charts

**Faces.** `face f : Frame` (`f : Fin 6`), `u` = the face centre `n`, `v = a`, `w = b`; the gnomonic
map of a frame `F` is `gnomF F u = (F.u + u₁ F.v + u₂ F.w)/√(1+|u|²)` (`u = u₁ + i u₂ ∈ ℂ`), and
`gnom f = gnomF (face f)`.

**Squares.** `Sq J = Fin 6 × Fin 2^J × Fin 2^J`; the level-`i` ancestor of `q = (f, k₁, k₂)` has
indices `kₘ / 2^{J−i}`, centre `centreAt J q i` (coordinates `−1 + (2⌊kₘ/2^{J−i}⌋ + 1)/2^i`) and
colour `col J q i = (⌊k₁/2^{J−i}⌋ + ⌊k₂/2^{J−i}⌋) mod 2`; `centre q = centreAt J q J`, side `2^{1−J}`,
`sqBox q` the closed square. The frames (change (i) of the plan, an explicit `SO(3)` recursion):
`frameAt 0 = face f`, `frameAt (i+1) = twist (transport (frameAt i) (gnom f c_{i+1})) (C'4^{−(i+1)} col_{i+1})`,
`frameOf C' J q = frameAt J`; `(frameOf C' J q).u = gnom f (centre q)` (`frameOf_u`).

**Edges.** `Edge J`: a common side of two level-`J` squares of one face (`1 ≤ m ≤ 2^J − 1`; the
face boundaries, level 0, are not edges here). `e.vert`: on the line `u₁ = e.c` (else `u₂ = e.c`),
`e.c = −1 + 2m/2^J`, parameter interval `[e.s0, e.s1]`, `e.s1 = e.s0 + 2/2^J`, face point `e.pt s`.
Orientation conventions (checked by `frame_v_v2`): the wall frame `e.frame` has `u = v₁ = e.v1`
(start vertex), `w = e.nrm` = the unit normal of the plane of the edge pointing into the LEFT square,
`v = w × u` (pointing to `v₂`); for a vertical edge left/right = the squares with `k₁ = m − 1 / m`, for a
horizontal edge left/right = `k₂ = m / m − 1`. `level = J − v₂(m) ∈ [1, J]`.

**Charts.** `Ψe e z = e.frame.Ψ (−I z)` (so `⟨Ψe e z, w_e⟩ = −re z`, the wall is `re z = 0`,
`Ψe e 0 = v₁`, `Ψe e (I·len) = v₂`), `Ξ F p = arctan(⟨p,v⟩/⟨p,u⟩) + ⟨p,w⟩ I`, `Tq C' q e = Ξ (frameOf q) ∘ Ψe e`,
`ωe = conj ζ/|ζ|` with `ζ = ⟨w_left, v_e⟩ + i⟨w_left, w_e⟩` (the rotation part of `DTq left` at `0`),
`Tm = conj ωe · Tq left`, `Tp = conj ωe · Tq right`.
-/

noncomputable section

open Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A

open SphericalLogEnergy P1

/-! ### Frames: inner products of combinations -/

theorem Frame.inner_comb2 (F : Frame) (a b c a' b' c' : ℝ) :
    ⟪a • F.u + b • F.v + c • F.w, a' • F.u + b' • F.v + c' • F.w⟫_ℝ = a * a' + b * b' + c * c' := by
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    F.inner_comb_u, F.inner_comb_v, F.inner_comb_w]
  ring

/-! ### Faces -/

def e0 : Space := !₂[1, 0, 0]
def e1 : Space := !₂[0, 1, 0]
def e2 : Space := !₂[0, 0, 1]

def faceU : Fin 6 → Space := ![e0, -e0, e1, -e1, e2, -e2]
def faceW : Fin 6 → Space := ![e2, e1, e0, e2, e1, e0]

theorem faceU_unit (f : Fin 6) : ⟪faceU f, faceU f⟫_ℝ = 1 := by
  fin_cases f <;> (rw [inner3]; simp [faceU, e0, e1, e2])

theorem faceW_unit (f : Fin 6) : ⟪faceW f, faceW f⟫_ℝ = 1 := by
  fin_cases f <;> (rw [inner3]; simp [faceW, e0, e1, e2])

theorem faceUW (f : Fin 6) : ⟪faceU f, faceW f⟫_ℝ = 0 := by
  fin_cases f <;> (rw [inner3]; simp [faceU, faceW, e0, e1, e2])

/-- The frame of a cube face: `u` = the face centre. -/
def face (f : Fin 6) : Frame := P1.frameOf (faceU f) (faceW f) (faceU_unit f) (faceW_unit f) (faceUW f)

/-- The gnomonic map of a frame. -/
def gnomF (F : Frame) (p : ℂ) : Space :=
  (√(1 + ‖p‖ ^ 2))⁻¹ • F.u + ((√(1 + ‖p‖ ^ 2))⁻¹ * p.re) • F.v + ((√(1 + ‖p‖ ^ 2))⁻¹ * p.im) • F.w

def gnom (f : Fin 6) (p : ℂ) : Space := gnomF (face f) p

theorem normSq_eq (p : ℂ) : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem inner_gnomF (F : Frame) (p p' : ℂ) :
    ⟪gnomF F p, gnomF F p'⟫_ℝ =
      (√(1 + ‖p‖ ^ 2))⁻¹ * (√(1 + ‖p'‖ ^ 2))⁻¹ * (1 + p.re * p'.re + p.im * p'.im) := by
  rw [gnomF, gnomF, Frame.inner_comb2]; ring

theorem gnomF_unit (F : Frame) (p : ℂ) : ⟪gnomF F p, gnomF F p⟫_ℝ = 1 := by
  rw [inner_gnomF, ← mul_inv, ← sq, Real.sq_sqrt (by positivity), normSq_eq]
  field_simp
  ring

theorem gnomF_zero (F : Frame) : gnomF F 0 = F.u := by simp [gnomF]

theorem inner_gnomF_u (F : Frame) (p : ℂ) : ⟪gnomF F p, F.u⟫_ℝ = (√(1 + ‖p‖ ^ 2))⁻¹ :=
  F.inner_comb_u _ _ _

theorem inner_gnomF_v (F : Frame) (p : ℂ) :
    ⟪gnomF F p, F.v⟫_ℝ = (√(1 + ‖p‖ ^ 2))⁻¹ * p.re := F.inner_comb_v _ _ _

theorem inner_gnomF_w (F : Frame) (p : ℂ) :
    ⟪gnomF F p, F.w⟫_ℝ = (√(1 + ‖p‖ ^ 2))⁻¹ * p.im := F.inner_comb_w _ _ _

/-- Two gnomonic points of one face are never antipodal. -/
theorem inner_gnomF_gt (F : Frame) (p p' : ℂ) : -1 < ⟪gnomF F p, gnomF F p'⟫_ℝ := by
  rw [inner_gnomF]
  set s := (√(1 + ‖p‖ ^ 2))⁻¹
  set s' := (√(1 + ‖p'‖ ^ 2))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs' : 0 < s' := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have e1 : s ^ 2 * (1 + p.re ^ 2 + p.im ^ 2) = 1 := by
    simp only [s, inv_pow]
    rw [Real.sq_sqrt (by positivity), normSq_eq]; field_simp; ring
  have e2 : s' ^ 2 * (1 + p'.re ^ 2 + p'.im ^ 2) = 1 := by
    simp only [s', inv_pow]
    rw [Real.sq_sqrt (by positivity), normSq_eq]; field_simp; ring
  -- `s s' (1 + p·p') ≥ s s' − (s|p|)(s'|p'|) > −1` by Cauchy–Schwarz
  nlinarith [sq_nonneg (s * p.re + s' * p'.re), sq_nonneg (s * p.im + s' * p'.im),
    mul_pos hs hs', sq_nonneg (s - s')]

/-! ### Squares and their frames -/

abbrev Sq (J : ℕ) := Fin 6 × Fin (2 ^ J) × Fin (2 ^ J)

/-- The centre coordinate of the level-`i` ancestor of the level-`J` index `k`. -/
def coord (J i k : ℕ) : ℝ := -1 + (2 * ((k / 2 ^ (J - i) : ℕ) : ℝ) + 1) / 2 ^ i

/-- The centre (in the face coordinates `u ∈ [−1,1]²`) of the level-`i` ancestor of `q`. -/
def centreAt (J : ℕ) (q : Sq J) (i : ℕ) : ℂ := ⟨coord J i q.2.1, coord J i q.2.2⟩

def centre {J : ℕ} (q : Sq J) : ℂ := centreAt J q J

/-- The colour of the level-`i` ancestor of `q`. -/
def col (J : ℕ) (q : Sq J) (i : ℕ) : ℝ :=
  (((q.2.1 : ℕ) / 2 ^ (J - i) + (q.2.2 : ℕ) / 2 ^ (J - i)) % 2 : ℕ)

/-- The closed square `q` in the face coordinates (side `2^{1−J}`). -/
def sqBox {J : ℕ} (q : Sq J) : Set ℂ :=
  {p | |p.re - (centre q).re| ≤ 1 / 2 ^ J ∧ |p.im - (centre q).im| ≤ 1 / 2 ^ J}

theorem centreAt_zero (J : ℕ) (q : Sq J) : centreAt J q 0 = 0 := by
  have h1 : (q.2.1 : ℕ) / 2 ^ J = 0 := Nat.div_eq_of_lt q.2.1.isLt
  have h2 : (q.2.2 : ℕ) / 2 ^ J = 0 := Nat.div_eq_of_lt q.2.2.isLt
  apply Complex.ext <;> simp [centreAt, coord, h1, h2]

theorem centre_re {J : ℕ} (q : Sq J) : (centre q).re = -1 + (2 * (q.2.1 : ℝ) + 1) / 2 ^ J := by
  simp [centre, centreAt, coord]

theorem centre_im {J : ℕ} (q : Sq J) : (centre q).im = -1 + (2 * (q.2.2 : ℝ) + 1) / 2 ^ J := by
  simp [centre, centreAt, coord]

/-- The frame of the level-`i` ancestor of `q` (`C'` the twist constant). -/
def frameAt (C' : ℝ) (J : ℕ) (q : Sq J) : ℕ → Frame
  | 0 => face q.1
  | i + 1 => twist (transport (frameAt C' J q i) (gnom q.1 (centreAt J q (i + 1))))
      (C' * (1 / 4) ^ (i + 1) * col J q (i + 1))

/-- The frame of the level-`J` square `q`. -/
def frameOf (C' : ℝ) (J : ℕ) (q : Sq J) : Frame := frameAt C' J q J

theorem frameAt_u (C' : ℝ) (J : ℕ) (q : Sq J) (i : ℕ) :
    (frameAt C' J q i).u = gnom q.1 (centreAt J q i) := by
  induction i with
  | zero => rw [centreAt_zero, gnom, gnomF_zero]; rfl
  | succ i ih =>
      rw [frameAt, twist_u, transport_u]
      · rw [ih]; exact inner_gnomF_gt _ _ _
      · exact gnomF_unit _ _

theorem frameOf_u (C' : ℝ) (J : ℕ) (q : Sq J) : (frameOf C' J q).u = gnom q.1 (centre q) :=
  frameAt_u C' J q J

/-! ### Edges -/

/-- A common side of two level-`J` squares of one face. -/
structure Edge (J : ℕ) where
  f : Fin 6
  vert : Bool
  m : Fin (2 ^ J)
  k : Fin (2 ^ J)
  pos : 0 < (m : ℕ)
  deriving DecidableEq

instance (J : ℕ) : Fintype (Edge J) :=
  Fintype.ofInjective (fun e : Edge J => (e.f, e.vert, e.m, e.k)) (by
    rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl)

namespace Edge

variable {J : ℕ} (e : Edge J)

/-- The face coordinate of the line of `e`. -/
def c : ℝ := -1 + 2 * (e.m : ℝ) / 2 ^ J

def s0 : ℝ := -1 + 2 * (e.k : ℝ) / 2 ^ J

def s1 : ℝ := e.s0 + 2 / 2 ^ J

/-- The face point with parameter `s` on the line of `e`. -/
def pt (s : ℝ) : ℂ := if e.vert then ⟨e.c, s⟩ else ⟨s, e.c⟩

def v1 : Space := gnom e.f (e.pt e.s0)

def v2 : Space := gnom e.f (e.pt e.s1)

/-- `√(1 + c²)⁻¹`. -/
def r : ℝ := (√(1 + e.c ^ 2))⁻¹

/-- The unit normal of the plane of `e`, pointing into the left square. -/
def nrm : Space :=
  if e.vert then (e.r * e.c) • (face e.f).u + (-e.r) • (face e.f).v + (0 : ℝ) • (face e.f).w
  else (-(e.r * e.c)) • (face e.f).u + (0 : ℝ) • (face e.f).v + e.r • (face e.f).w

def level : ℕ := J - padicValNat 2 e.m

def mPred : Fin (2 ^ J) := ⟨(e.m : ℕ) - 1, by omega⟩

def left : Sq J := if e.vert then (e.f, e.mPred, e.k) else (e.f, e.k, e.m)

def right : Sq J := if e.vert then (e.f, e.m, e.k) else (e.f, e.k, e.mPred)

theorem r_pos : 0 < e.r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem r_sq : e.r ^ 2 * (1 + e.c ^ 2) = 1 := by
  rw [r, inv_pow, Real.sq_sqrt (by positivity)]; field_simp

theorem nrm_unit : ⟪e.nrm, e.nrm⟫_ℝ = 1 := by
  have := e.r_sq
  unfold nrm; split_ifs <;> rw [Frame.inner_comb2] <;> linear_combination this

theorem inner_pt_nrm (s : ℝ) : ⟪gnom e.f (e.pt s), e.nrm⟫_ℝ = 0 := by
  unfold gnom gnomF nrm pt
  split_ifs <;> rw [Frame.inner_comb2] <;> ring

theorem v1_unit : ⟪e.v1, e.v1⟫_ℝ = 1 := gnomF_unit _ _

theorem v2_unit : ⟪e.v2, e.v2⟫_ℝ = 1 := gnomF_unit _ _

/-- The wall frame: `u = v₁`, `w` = the normal into the left square, `v = w × u`. -/
def frame : Frame := P1.frameOf e.v1 e.nrm e.v1_unit e.nrm_unit (e.inner_pt_nrm _)

@[simp] theorem frame_u : e.frame.u = e.v1 := rfl
@[simp] theorem frame_w : e.frame.w = e.nrm := rfl

theorem frame_v : e.frame.v = cross e.nrm e.v1 := rfl

/-- The length of `e` (an arc of a great circle). -/
def len : ℝ := Real.arccos ⟪e.v2, e.v1⟫_ℝ

end Edge

/-! ### The charts of the walls and the transitions -/

/-- The inverse chart of a wall: `re z = 0` is the great circle of `e`, `im z` the arc length from
`v₁`, `re z < 0` on the left. -/
def Ψe {J : ℕ} (e : Edge J) (z : ℂ) : Space := e.frame.Ψ (-Complex.I * z)

/-- Archimedes' chart of a frame (on `⟨p, u⟩ > 0`). -/
def Ξ (F : Frame) (p : Space) : ℂ :=
  (arctan (⟪p, F.v⟫_ℝ / ⟪p, F.u⟫_ℝ) : ℂ) + (⟪p, F.w⟫_ℝ : ℂ) * Complex.I

/-- The transition from the wall chart of `e` to the chart of the square `q`. -/
def Tq (C' : ℝ) {J : ℕ} (q : Sq J) (e : Edge J) (z : ℂ) : ℂ := Ξ (frameOf C' J q) (Ψe e z)

/-- `ζ = ⟨w_q, v_e⟩ + i⟨w_q, w_e⟩` (the projection of `w_q` to `T_{v₁}S²` in the basis `v_e, w_e`). -/
def zeta (C' : ℝ) {J : ℕ} (q : Sq J) (e : Edge J) : ℂ :=
  ⟨⟪(frameOf C' J q).w, e.frame.v⟫_ℝ, ⟪(frameOf C' J q).w, e.frame.w⟫_ℝ⟩

open Classical in
/-- The rotation part of `D(Tq left)` at `0`. -/
def ωe (C' : ℝ) {J : ℕ} (e : Edge J) : ℂ :=
  if zeta C' e.left e = 0 then 1 else conj (zeta C' e.left e) / (‖zeta C' e.left e‖ : ℂ)

def Tm (C' : ℝ) {J : ℕ} (e : Edge J) (z : ℂ) : ℂ := conj (ωe C' e) * Tq C' e.left e z

def Tp (C' : ℝ) {J : ℕ} (e : Edge J) (z : ℂ) : ℂ := conj (ωe C' e) * Tq C' e.right e z

theorem norm_ωe (C' : ℝ) {J : ℕ} (e : Edge J) : ‖ωe C' e‖ = 1 := by
  unfold ωe
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr h)]

theorem inner_Ψe_w {J : ℕ} (e : Edge J) (z : ℂ) : ⟪Ψe e z, e.frame.w⟫_ℝ = -z.re := by
  rw [Ψe, Frame.inner_Ψ_w]; simp

theorem Ψe_zero {J : ℕ} (e : Edge J) : Ψe e 0 = e.v1 := by
  simp [Ψe, Frame.Ψ, rad]

theorem Ψe_unit {J : ℕ} (e : Edge J) {z : ℂ} (hz : |z.re| < 1) : ‖Ψe e z‖ = 1 :=
  e.frame.norm_Ψ (by simpa using hz)

/-! ### The wall frame points from `v₁` to `v₂`, and `Ψe e (I·len) = v₂` -/

namespace Edge

variable {J : ℕ} (e : Edge J)

theorem s1_sub_s0 : e.s1 - e.s0 = 2 / 2 ^ J := by simp [s1]

theorem frame_v_v2 : 0 < ⟪e.v2, e.frame.v⟫_ℝ := by
  rw [frame_v, inner_cross]
  have hσ : ∀ p : ℂ, 0 < (√(1 + ‖p‖ ^ 2))⁻¹ := fun p => inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr := e.r_pos
  have hd : 0 < e.s1 - e.s0 := by rw [s1_sub_s0]; positivity
  have hc : 0 < 1 + e.c ^ 2 := by positivity
  unfold v2 v1 nrm gnom gnomF
  cases hv : e.vert
  · simp only [pt, hv, Bool.false_eq_true, if_false]
    rw [Frame.triple_comb]
    have := mul_pos (mul_pos (mul_pos (mul_pos (hσ ⟨e.s1, e.c⟩) (hσ ⟨e.s0, e.c⟩)) hr) hc) hd
    linarith [this]
  · simp only [pt, hv, if_true]
    rw [Frame.triple_comb]
    have := mul_pos (mul_pos (mul_pos (mul_pos (hσ ⟨e.c, e.s1⟩) (hσ ⟨e.c, e.s0⟩)) hr) hc) hd
    linarith [this]

theorem v2_sq : ⟪e.v2, e.frame.u⟫_ℝ ^ 2 + ⟪e.v2, e.frame.v⟫_ℝ ^ 2 + ⟪e.v2, e.frame.w⟫_ℝ ^ 2 = 1 := by
  have h := e.frame.norm_comb ⟪e.v2, e.frame.u⟫_ℝ ⟪e.v2, e.frame.v⟫_ℝ ⟪e.v2, e.frame.w⟫_ℝ
  rw [← e.frame.expand, ← real_inner_self_eq_norm_sq, e.v2_unit] at h
  exact h.symm

theorem v2_w : ⟪e.v2, e.frame.w⟫_ℝ = 0 := e.inner_pt_nrm _

end Edge

theorem Ψe_len {J : ℕ} (e : Edge J) : Ψe e (Complex.I * (e.len : ℂ)) = e.v2 := by
  have hx : |⟪e.v2, e.v1⟫_ℝ| ≤ 1 := by
    have := e.v2_sq; rw [e.v2_w, e.frame_u] at this
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪e.v2, e.frame.v⟫_ℝ]
  have hv := e.frame_v_v2
  have hsq := e.v2_sq
  rw [e.v2_w, e.frame_u] at hsq
  have hsin : Real.sin e.len = ⟪e.v2, e.frame.v⟫_ℝ := by
    rw [Edge.len, Real.sin_arccos, show 1 - ⟪e.v2, e.v1⟫_ℝ ^ 2 = ⟪e.v2, e.frame.v⟫_ℝ ^ 2 by linarith,
      Real.sqrt_sq hv.le]
  have hcos : Real.cos e.len = ⟪e.v2, e.v1⟫_ℝ := by
    rw [Edge.len, Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2]
  have hz : -Complex.I * (Complex.I * (e.len : ℂ)) = (e.len : ℂ) := by
    rw [← mul_assoc, show -Complex.I * Complex.I = 1 by simp]; ring
  rw [Ψe, hz]
  conv_rhs => rw [e.frame.expand e.v2]
  simp only [Frame.Ψ, Complex.ofReal_im, Complex.ofReal_re, rad, hsin, hcos, e.v2_w, e.frame_u]
  simp

end Paper3.SqrtUpper.A
