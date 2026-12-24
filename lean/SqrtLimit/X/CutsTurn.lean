import SqrtLimit.X.Assembly

/-!
# Node X4: a lattice turned by `π/3`

`Lat`, `hexCell` are invariant under `α ↦ α + π/3`, `latE` and `latZ` are so off the lattice points. Hence
`Piece.Close` depends on `α` modulo `π/3` only (`close_turn`), and the angle can be chosen within `π/6` of a given `β`
(`exists_near`). An angle that is still at distance `> m` from `β` has a sixth power far from that of `β`
(`exp_six_far`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open Real hiding lattice
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X.CutsAux

open SphericalLogEnergy SphericalLogEnergy.Triangular
open Paper3.SqrtUpper (rhoOf hexAt triLattice)

theorem norm_tau : ‖tau‖ = 1 := by rw [tau_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem exp_turn (α : ℝ) :
    Complex.exp (((α + π / 3 : ℝ) : ℂ) * Complex.I) = Complex.exp (α * Complex.I) * tau := by
  rw [tau_eq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_turn_neg (α : ℝ) :
    tau * Complex.exp (-(((α + π / 3 : ℝ) : ℂ) * Complex.I)) = Complex.exp (-(α * Complex.I)) := by
  rw [tau_eq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem triLattice_eq : triLattice (rhoOf 1) 0 = lattice := by
  ext z; simp [triLattice, lattice, rhoOf_one]

theorem lat_turn (α : ℝ) (o : ℂ) : Lat (α + π / 3) o = Lat α o := by
  have h (l : ℂ) : (∃ p ∈ lattice, l = o + Complex.exp (((α + π / 3 : ℝ) : ℂ) * Complex.I) * p) ↔
      ∃ p ∈ lattice, l = o + Complex.exp (α * Complex.I) * p := by
    have ht0 : tau ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_tau]; exact one_ne_zero)
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨tau * p, (rotate_lattice p).2 hp, by rw [exp_turn]; ring⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨tau⁻¹ * p, (rotate_lattice _).1 (by rwa [mul_inv_cancel_left₀ ht0]), ?_⟩
      rw [exp_turn, mul_assoc, mul_inv_cancel_left₀ ht0]
  ext l
  simp only [Lat, triLattice_eq, mem_setOf_eq]
  exact h l

theorem hexCell_turn (α : ℝ) (l : ℂ) : hexCell (α + π / 3) l = hexCell α l := by
  ext w
  simp only [hexCell, hexAt, mem_setOf_eq, sub_zero, Real.sqrt_one, Complex.ofReal_one, div_one]
  rw [← referenceHexagon_rotate, ← mul_assoc, exp_turn_neg]

theorem isClosed_lattice : IsClosed lattice := by
  have : lattice = {z | thetaRatio z = 0} := Set.ext fun z => (thetaRatio_zero_iff z).symm
  rw [this]
  exact isClosed_eq thetaRatio_differentiable.continuous continuous_const

/-- Off the lattice the gradient of the potential turns with the point. -/
theorem gradient_theta_rotate {z : ℂ} (hz : z ∉ lattice) :
    gradient thetaPotential (tau * z) = tau * gradient thetaPotential z := by
  have hc : conj tau * tau = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_tau]; norm_num
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (⟨tau, mem_sphere_zero_iff_norm.2 norm_tau⟩ : Circle)
  have hR (v : ℂ) : R v = tau * v := rfl
  have h1 : thetaPotential =ᶠ[𝓝 z] thetaPotential ∘ R := by
    filter_upwards [isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact (thetaPotential_rotate hw).symm
  have h2 : fderiv ℝ thetaPotential z = (fderiv ℝ thetaPotential (tau * z)).comp
      (R.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := by
    rw [h1.fderiv_eq]
    exact R.toContinuousLinearEquiv.comp_right_fderiv
  refine ext_inner_right ℝ fun w => ?_
  have hw : w = R (conj tau * w) := by rw [hR, ← mul_assoc, mul_comm tau, hc, one_mul]
  have h3 (x v : ℂ) : ⟪gradient thetaPotential x, v⟫_ℝ = fderiv ℝ thetaPotential x v := by
    unfold gradient; exact InnerProductSpace.toDual_symm_apply
  calc ⟪gradient thetaPotential (tau * z), w⟫_ℝ = fderiv ℝ thetaPotential (tau * z) (R (conj tau * w)) := by
        rw [h3, ← hw]
    _ = ⟪gradient thetaPotential z, conj tau * w⟫_ℝ := by rw [h3, h2]; rfl
    _ = ⟪R (gradient thetaPotential z), R (conj tau * w)⟫_ℝ := (R.inner_map_map _ _).symm
    _ = _ := by rw [← hw, hR]

/-- A point off the balls around the lattice points, in the coordinate of the lattice. -/
theorem not_mem_lattice_of {α : ℝ} {o w : ℂ} (hw : w ∉ Lat α o) :
    Complex.exp (-(((α + π / 3 : ℝ) : ℂ) * Complex.I)) * (w - o) ∉ lattice := by
  intro h
  apply hw
  rw [← lat_turn, Lat, mem_setOf_eq, triLattice_eq]
  refine ⟨_, h, ?_⟩
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring

theorem latE_turn {α : ℝ} {o w : ℂ} (hw : w ∉ Lat α o) : latE (α + π / 3) o w = latE α o w := by
  unfold latE
  rw [exp_turn, mul_assoc, ← gradient_theta_rotate (not_mem_lattice_of hw), ← mul_assoc, exp_turn_neg]

theorem latZ_turn {α : ℝ} {o w : ℂ} (hw : w ∉ Lat α o) : latZ (α + π / 3) o w = latZ α o w := by
  unfold latZ
  rw [← thetaPotential_rotate (not_mem_lattice_of hw), ← mul_assoc, exp_turn_neg]

theorem off_balls {α : ℝ} {o w₀ w : ℂ} {R : ℝ} (h : w ∈ ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10)) : w ∉ Lat α o :=
  fun hw => h.2 (mem_iUnion₂.2 ⟨w, hw, mem_ball_self (by norm_num)⟩)

/-- The balls around the lattice points form a Borel set, in the shape of `Piece.Close`. -/
theorem measurableSet_offBalls (α : ℝ) (o w₀ : ℂ) (R : ℝ) :
    MeasurableSet (ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10)) :=
  measurableSet_ball.diff (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet

variable {C₀ δ A L : ℝ}

theorem close_step (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (η : ℝ) :
    D.Close w₀ R (α + π / 3) o η ↔ D.Close w₀ R α o η := by
  have hm := measurableSet_offBalls α o w₀ R
  have e1 : ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), ‖D.E w - latE (α + π / 3) o w‖ ^ 2 =
      ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), ‖D.E w - latE α o w‖ ^ 2 :=
    setIntegral_congr_fun hm fun w hw => by simp only [latE_turn (off_balls hw)]
  have e2 : ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), (logPot D.P D.Z w - latZ (α + π / 3) o w) ^ 2 =
      ∫ w in ball w₀ R \ ⋃ l ∈ Lat α o, ball l (1 / 10), (logPot D.P D.Z w - latZ α o w) ^ 2 :=
    setIntegral_congr_fun hm fun w hw => by simp only [latZ_turn (off_balls hw)]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [lat_turn] at h1 h2 h3 h4 h5
    rw [e1] at h3
    rw [e2] at h4
    simp only [hexCell_turn] at h5
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    constructor
    · rwa [lat_turn]
    · rwa [lat_turn]
    · rwa [lat_turn, e1]
    · rwa [lat_turn, e2]
    · rw [lat_turn]; simpa only [hexCell_turn] using h5

/-- **`Close` depends on the angle modulo `π/3` only.** -/
theorem close_turn (D : Piece C₀ δ A L) (w₀ : ℂ) (R α : ℝ) (o : ℂ) (η : ℝ) (k : ℤ) :
    D.Close w₀ R (α + k * (π / 3)) o η ↔ D.Close w₀ R α o η := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← close_step D w₀ R (α + ((k : ℤ) : ℝ) * (π / 3))]
    congr! 1; push_cast; ring
  | pred k ih =>
    rw [← ih, ← close_step D w₀ R (α + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (π / 3))]
    congr! 1; push_cast; ring

theorem close_mono {D : Piece C₀ δ A L} {w₀ : ℂ} {R α : ℝ} {o : ℂ} {η η' : ℝ} (h : D.Close w₀ R α o η) (hη : η ≤ η') :
    D.Close w₀ R α o η' where
  near_lattice p hp hpw := let ⟨l, hl, h'⟩ := h.near_lattice p hp hpw; ⟨l, hl, h'.trans hη⟩
  near_point l hl hlw := let ⟨p, hp, h'⟩ := h.near_point l hl hlw; ⟨p, hp, h'.trans hη⟩
  field := h.field.trans hη
  pot := h.pot.trans hη
  cells p hp hpw l hl h' := (h.cells p hp hpw l hl h').trans hη

/-! ## Angles -/

theorem exists_near (α β : ℝ) : ∃ k : ℤ, |α + k * (π / 3) - β| ≤ π / 6 := by
  have h3 : 0 < π / 3 := by positivity
  refine ⟨round ((β - α) / (π / 3)), ?_⟩
  have h := abs_sub_round ((β - α) / (π / 3))
  have e : α + round ((β - α) / (π / 3)) * (π / 3) - β =
      -(π / 3) * ((β - α) / (π / 3) - round ((β - α) / (π / 3))) := by field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos h3]
  nlinarith

theorem exp_six_turn (α : ℝ) (k : ℤ) :
    Complex.exp ((6 * (α + k * (π / 3)) : ℝ) * Complex.I) = Complex.exp ((6 * α : ℝ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- Angles at distance in `(m, π/6]` have sixth powers at distance `≥ 3m`. -/
theorem exp_six_far {α β m : ℝ} (h1 : m < |α - β|) (h2 : |α - β| ≤ π / 6) :
    3 * m ≤ ‖Complex.exp ((6 * α : ℝ) * Complex.I) - Complex.exp ((6 * β : ℝ) * Complex.I)‖ := by
  have e : ‖Complex.exp ((6 * α : ℝ) * Complex.I) - Complex.exp ((6 * β : ℝ) * Complex.I)‖ =
      ‖Complex.exp (((6 * (α - β) : ℝ) : ℂ) * Complex.I) - 1‖ := by
    have : Complex.exp ((6 * α : ℝ) * Complex.I) - Complex.exp ((6 * β : ℝ) * Complex.I) =
        Complex.exp ((6 * β : ℝ) * Complex.I) * (Complex.exp (((6 * (α - β) : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [e, mul_comm (((6 * (α - β) : ℝ) : ℂ)), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h3 : |6 * (α - β) / 2| ≤ π / 2 := by
    rw [abs_div, abs_mul, abs_two, show |(6 : ℝ)| = 6 by norm_num]; linarith
  have h4 := Real.mul_abs_le_abs_sin h3
  have h5 : |6 * (α - β) / 2| = 3 * |α - β| := by
    rw [abs_div, abs_mul, abs_two, show |(6 : ℝ)| = 6 by norm_num]; ring
  rw [h5] at h4
  have h6 : 1 / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_le_four]
  have h7 : 1 / 2 * (3 * |α - β|) ≤ 2 / π * (3 * |α - β|) := by gcongr
  linarith

end Paper3.SqrtLimit.X.CutsAux
