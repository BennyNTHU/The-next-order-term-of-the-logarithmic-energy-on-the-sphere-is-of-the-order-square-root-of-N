import SqrtLimit.U.Patch.Hol
import SqrtUpper.A.CompatGeom
import SqrtUpper.P1.Chart
import SqrtUpper.P1.Null

/-!
# Node G (`PatchProp`), part 3: the fine atlas (definitions)

Adapted from `SqrtUpper/A/AtlasDef.lean`; the constants `Consts`, the edges, the squares `sqo` and `Lens` are used from there.
**`Setup c`**: `N`, `J = 4n`, `t = 2^{−n}`, `ε = t⁴ = 2^{−J}`, `t^15 ≤ ρ ≤ 2^15 t^15`, the crude level `M` (with `t` small against
`2^{−M}`), frames `fr q` centred at the squares, and a `Wall` for every edge of level `> M`, `θ_l = (C'/2) 4^{−l} (3/2)^{l−M}`.

**Defect set** `Z`: the parts in the faces of the crude grid lines (level `≤ M`, and the face boundaries), the cores, and the end
segments of the walls.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)

/-! ## The angles -/

/-- `θ_l = (C'/2) 4^{−l} (3/2)^{l−L}`. -/
def thl (c : Consts) (L l : ℕ) : ℝ := c.C' / 2 * (1 / 4) ^ l * (3 / 2) ^ (l - L)

theorem tw_eq (c : Consts) {L l : ℕ} (hl : L < l) : tw c.C' L l = 2 * thl c L l := by
  rw [tw, if_pos hl, thl]; ring

theorem thl_pos (c : Consts) (L l : ℕ) : 0 < thl c L l := by
  have := c.hC'; unfold thl; positivity

theorem thl_ge (c : Consts) (L l : ℕ) : c.C' / 2 * (1 / 4) ^ l ≤ thl c L l := by
  have := c.hC'
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

/-- `θ_l ≥ (C'/2) (3/8)^l 2^{−L}`. -/
theorem thl_ge' (c : Consts) {L l : ℕ} (hl : L < l) : c.C' / 2 * (3 / 8) ^ l ≤ thl c L l * 2 ^ L := by
  have := c.hC'
  have h1 : ((3 : ℝ) / 2) ^ (l - L) * (3 / 2) ^ L = (3 / 2) ^ l := by
    rw [← pow_add]; congr 1; omega
  have h2 : ((3 : ℝ) / 2) ^ L ≤ 2 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have h3 : ((3 : ℝ) / 8) ^ l = (1 / 4) ^ l * (3 / 2) ^ l := by rw [← mul_pow]; norm_num
  rw [h3, ← h1, thl]
  have h4 : (0 : ℝ) ≤ c.C' / 2 * (1 / 4) ^ l * (3 / 2) ^ (l - L) := by positivity
  calc _ = c.C' / 2 * (1 / 4) ^ l * (3 / 2) ^ (l - L) * (3 / 2) ^ L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h4

/-- `θ_l ≥ 8 t^6 2^{−L}` for `l ≤ 4n`, `t = 2^{−n}`. -/
theorem thl_ge6' (c : Consts) {n L l : ℕ} (hl : L < l) (hln : l ≤ 4 * n) :
    8 * ((1 / 2 : ℝ) ^ n) ^ 6 ≤ thl c L l * 2 ^ L := by
  refine le_trans ?_ (thl_ge' c hl)
  have h1 : ((3 : ℝ) / 8) ^ (4 * n) ≤ (3 / 8) ^ l :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hln
  have h2 : ((1 / 2 : ℝ) ^ n) ^ 6 ≤ (3 / 8) ^ (4 * n) := by
    rw [pow_mul, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h3 := c.hC'
  have h4 : 0 < ((1 / 2 : ℝ) ^ n) ^ 6 := by positivity
  exact mul_le_mul (by linarith) (h2.trans h1) h4.le (by linarith)

/-- The output of `NodeW` for the edge `e` between the frames `Fl, Fr`, with angle `θ`. -/
structure Wall (c : Consts) (A θ : ℝ) {J : ℕ} (e : Edge J) (Fl Fr : Frame) where
  n : ℕ
  y : ℕ → ℝ
  rot : ℂ
  norm_rot : ‖rot‖ = 1
  lam : Fin n → ℂ
  lens : Fin n → Lens (rhoOf A) (rhoOf A / θ) c.C₃ c.C₄ (c.K * eps J ^ 2) c.K c.s₀
  y_zero : y 0 = 0
  y_n : y n ≤ e.len
  y_end : e.len - 16 * (rhoOf A / θ) ≤ y n
  y₀_eq : ∀ i, (lens i).y₀ = y i
  y₁_eq : ∀ i, (lens i).y₁ = y (i + 1)
  gap_ge : ∀ i < n, 0.35 * (rhoOf A / θ) ≤ y (i + 1) - y i
  gap_le : ∀ i < n, y (i + 1) - y i ≤ 16 * (rhoOf A / θ)
  lam_lat : ∀ i, IsLat A (conj rot * lam i)
  glue_left : ∀ i, ∀ z ∈ (lens i).V, z.re ≤ -((lens i).w z) / 8 → (lens i).T z = TT rot e Fl z
  glue_right : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z / 8 ≤ z.re →
    (lens i).T z = TT rot e Fr z - lam i
  w_le : ∀ i, ∀ z ∈ (lens i).V, (lens i).w z ≤ 2 * gapDist (y i) (y (i + 1)) z.im

/-- All the data for one `N`. -/
structure Setup (c : Consts) where
  n : ℕ
  J : ℕ
  /-- the crude level -/
  M : ℕ
  N : ℕ
  hJn : J = 4 * n
  hN : 0 < N
  hJ : 4 ≤ J
  hM : M ≤ J
  lo : ((1 / 2 : ℝ) ^ n) ^ 15 ≤ rhoOf (cellArea N)
  hi : rhoOf (cellArea N) ≤ 2 ^ 15 * ((1 / 2 : ℝ) ^ n) ^ 15
  sm : 2 ^ 20 * 2 ^ M * (1 / 2 : ℝ) ^ n ≤ 1
  hθ : ∀ l, M < l → thl c M l ≤ c.θs
  fr : Sq J → Frame
  fr_u : ∀ q, (fr q).u = gnom q.1 (centre q)
  wall : ∀ e : Edge J, M < e.level → Wall c (cellArea N) (thl c M e.level) e (fr e.left) (fr e.right)

namespace Setup

variable {c : Consts} (S : Setup c)

/-- The cell area. -/
abbrev A : ℝ := cellArea S.N

/-- The lattice spacing. -/
abbrev ρ : ℝ := rhoOf (cellArea S.N)

theorem A_pos : 0 < S.A := cellArea_pos S.hN

theorem ρ_pos : 0 < S.ρ := P1.rhoOf_pos S.A_pos

/-- `t = 2^{−n}`, so `ε = t⁴` and `ρ ≈ t^15`. -/
abbrev t : ℝ := (1 / 2 : ℝ) ^ S.n

theorem t_pos : 0 < S.t := by positivity

theorem eps_t : eps S.J = S.t ^ 4 := by
  rw [eps, ← pow_mul, S.hJn, mul_comm]

theorem two_pow_M : (1 : ℝ) ≤ 2 ^ S.M := one_le_pow₀ (by norm_num)

theorem t_le : S.t ≤ 1 / 2 ^ 20 := by
  have h := S.sm
  have h1 := mul_le_mul_of_nonneg_right S.two_pow_M S.t_pos.le
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem lo' : eps S.J ^ 4 ≤ S.ρ := by
  refine le_trans ?_ S.lo
  have h := pow_le_pow_of_le_one S.t_pos.le (S.t_le.trans (by norm_num)) (show 15 ≤ 16 by norm_num)
  rw [S.eps_t, ← pow_mul]; exact h

/-- `ρ ≤ 2^{−5} t^14 ≤ ε³`. -/
theorem ρ_le14 : S.ρ ≤ S.t ^ 14 / 32 := by
  have h1 := S.hi
  have h2 := mul_le_mul_of_nonneg_left S.t_le (pow_pos S.t_pos 14).le
  have h3 : S.t ^ 14 * S.t = S.t ^ 15 := by ring
  rw [h3] at h2
  have h4 : S.ρ ≤ 2 ^ 15 * S.t ^ 15 := h1
  norm_num at h2 h4 ⊢; linarith

/-- The edges with a wall. -/
abbrev LowE := {e : Edge S.J // S.M < e.level}

instance : Fintype S.LowE := by classical exact Subtype.fintype _

/-- The angle of an edge. -/
abbrev θ (e : S.LowE) : ℝ := thl c S.M e.1.level

theorem θ_pos (e : S.LowE) : 0 < S.θ e := thl_pos c _ _

/-- The wall of a low edge. -/
abbrev W (e : S.LowE) : Wall c S.A (S.θ e) e.1 (S.fr e.1.left) (S.fr e.1.right) := S.wall e.1 e.2

/-- The dislocation distance `D_e = ρ/θ_e` of a low edge. -/
abbrev D (e : S.LowE) : ℝ := S.ρ / S.θ e

theorem D_pos (e : S.LowE) : 0 < S.D e := div_pos S.ρ_pos (S.θ_pos e)

theorem thl_ge6 {l : ℕ} (hl : S.M < l) (hlJ : l ≤ S.J) : 8 * S.t ^ 6 ≤ thl c S.M l * 2 ^ S.M :=
  thl_ge6' c hl (S.hJn ▸ hlJ)

theorem θ_ge (e : S.LowE) : 8 * S.t ^ 6 ≤ S.θ e * 2 ^ S.M := S.thl_ge6 e.2 (level_le e.1)

/-- `D ≤ 2^12 2^M t^9`. -/
theorem D_le' (e : S.LowE) : S.D e ≤ 2 ^ 12 * 2 ^ S.M * S.t ^ 9 := by
  rw [D, div_le_iff₀ (S.θ_pos e)]
  have h1 := S.θ_ge e
  have h2 := mul_le_mul_of_nonneg_left h1 (by have := S.t_pos; positivity : 0 ≤ 2 ^ 12 * S.t ^ 9)
  have h3 : S.ρ ≤ 2 ^ 15 * S.t ^ 15 := S.hi
  have e1 : 2 ^ 12 * S.t ^ 9 * (8 * S.t ^ 6) = 2 ^ 15 * S.t ^ 15 := by ring
  linarith

theorem D_le_eps (e : S.LowE) : S.D e ≤ 2 * eps S.J ^ 2 := by
  refine (S.D_le' e).trans ?_
  have h1 := mul_le_mul_of_nonneg_right S.sm (pow_pos S.t_pos 8).le
  rw [S.eps_t]
  have e1 : 2 ^ 20 * 2 ^ S.M * S.t * S.t ^ 8 = 2 ^ 8 * (2 ^ 12 * 2 ^ S.M * S.t ^ 9) := by ring
  have h2 : 0 ≤ 2 ^ 12 * 2 ^ S.M * S.t ^ 9 := by have := S.t_pos; positivity
  have h3 := pow_pos S.t_pos 8
  have h4 : 2 ^ 20 * 2 ^ S.M * S.t * S.t ^ 8 ≤ 1 * S.t ^ 8 := h1
  rw [e1] at h4
  nlinarith

theorem ρ_small : S.ρ ≤ 1 / 4096 := by
  refine S.ρ_le14.trans ?_
  have := pow_le_pow_left₀ S.t_pos.le (S.t_le.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2)) 14
  norm_num at this ⊢; linarith

theorem params (e : S.LowE) :
    LensParams S.ρ (S.D e) c.C₃ c.C₄ (c.K * eps S.J ^ 2) c.K c.s₀ where
  ρ_pos := S.ρ_pos
  D_le := by
    have h1 := S.D_le_eps e
    have h2 := eps_le S.hJ
    have h3 := eps_pos S.J
    have h4 : S.D e ≤ 1 / 100 := by nlinarith
    exact h4
  C₃_ge := c.hC₃
  C₄_ge := c.hC₄
  δ_nonneg := by have := c.hK; positivity
  δ'_nonneg := by linarith [c.hK]
  s₀_pos := c.s₀_pos
  s₀_le := c.s₀_le

/-- The index type of the lenses. -/
abbrev LensIx := Σ e : S.LowE, Fin (S.W e).n

/-- The lens `x`. -/
abbrev L (x : S.LensIx) :
    Lens S.ρ (S.D x.1) c.C₃ c.C₄ (c.K * eps S.J ^ 2) c.K c.s₀ := (S.W x.1).lens x.2

/-- The middle `{z ∈ V_o : |re z| ≤ w/8}` of the lens `x`, on the sphere. -/
def mid (x : S.LensIx) : Set Space :=
  Ψe x.1.1 '' {z | z ∈ (S.L x).Vo ∧ |z.re| ≤ (S.L x).w z / 8}

/-! ## The charts -/

/-- The domain of the grain chart of `q`. -/
def grainW (q : Sq S.J) : Set ℂ :=
  {z | |z.re| ≤ 2 * eps S.J ∧ |z.im| ≤ 2 * eps S.J ∧ (S.fr q).Ψ z ∈ sqo q ∧
    ∀ x, (S.fr q).Ψ z ∉ S.mid x}

/-- The grain chart of `q`: Archimedes' chart of the frame of `q`, `s = 8ε²`, `o = 8ρε`. -/
def grainChart (q : Sq S.J) : ChartData S.A where
  Ψ := (S.fr q).Ψ
  U := P1.chartU
  W := S.grainW q
  s := fun _ => 8 * eps S.J ^ 2
  o := fun _ => 8 * S.ρ * eps S.J
  isOpen_U := P1.isOpen_chartU
  contDiffOn := fun z hz =>
    ((S.fr q).contDiffAt_Ψ (by linarith [hz.2])).contDiffWithinAt
  injOn := fun z hz z' hz' h => (S.fr q).injective_Ψ (by linarith [hz.2])
    (by
      have := abs_sub (z.re) (z'.re)
      have := pi_gt_three
      linarith [hz.1, hz'.1]) h
  norm_eq_one := fun z hz => (S.fr q).norm_Ψ (by linarith [hz.2])
  area_preserving := fun z hz => (S.fr q).triple_Ψ (by linarith [hz.2])
  norm_fderiv_le := by
    intro z hz
    have hz1 : |z.im| < 1 := by linarith [hz.2]
    have hy : z.im ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im, hz.2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [(S.fr q).fderiv_Ψ hz1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [(S.fr q).norm_dΨ_sq hz1, mul_pow, normSq_eq v]
    have h1 : v.im ^ 2 / (1 - z.im ^ 2) ≤ 4 / 3 * v.im ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg v.im]
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, mul_nonneg (sq_nonneg z.im) (sq_nonneg v.re)]
  ball_subset := by
    intro z hz z' hz'
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hρ : S.ρ ≤ 1 / 1000 := S.ρ_small.trans (by norm_num)
    rw [mem_ball, dist_eq_norm] at hz'
    have hz2 : ‖z' - z‖ < 2 * S.ρ := hz'
    have hre := (Complex.abs_re_le_norm (z' - z)).trans hz2.le
    have him := (Complex.abs_im_le_norm (z' - z)).trans hz2.le
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    have a1 := abs_sub_abs_le_abs_sub z'.re z.re
    have a2 := abs_sub_abs_le_abs_sub z'.im z.im
    have b1 := hz.1
    have b2 := hz.2.1
    exact ⟨by linarith, by linarith⟩
  s_nonneg := fun _ => by positivity
  o_nonneg := fun _ => by have := S.ρ_pos; have := eps_pos S.J; positivity
  strain := by
    intro p _ hW z hz v
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hy := (hW hz).2.1
    have hy2 : z.im ^ 2 ≤ (2 * eps S.J) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [(S.fr q).fderiv_Ψ (by linarith)]
    refine ((S.fr q).strain_Ψ (by nlinarith) v).trans ?_
    nlinarith [sq_nonneg ‖v‖]
  strain_lip := by
    intro p _ hW z hz z' hz' v
    have h0 := eps_pos S.J
    have h1 := eps_le S.hJ
    have hy := (hW hz).2.1
    have hy' := (hW hz').2.1
    have hρ := S.ρ_pos
    rw [(S.fr q).fderiv_Ψ (by linarith), (S.fr q).fderiv_Ψ (by linarith)]
    have h2 : z.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have h2' : z'.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z'.im]
    refine ((S.fr q).strain_lip_Ψ h2 h2' v).trans ?_
    have e1 : |z.im - z'.im| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have e2 : |z.im + z'.im| ≤ 4 * eps S.J := (abs_add_le _ _).trans (by linarith)
    rw [show 8 * S.ρ * eps S.J / rhoOf S.A = 8 * eps S.J by
      show 8 * S.ρ * eps S.J / S.ρ = _; field_simp]
    calc 2 * |z.im - z'.im| * |z.im + z'.im| * ‖v‖ ^ 2
        ≤ 2 * ‖z - z'‖ * (4 * eps S.J) * ‖v‖ ^ 2 := by gcongr
      _ = 8 * eps S.J * ‖z - z'‖ * ‖v‖ ^ 2 := by ring

/-- The rotation `a` of the lens charts of `e`. -/
abbrev rot (e : S.LowE) : ℂ := (S.W e).rot

theorem norm_rot (e : S.LowE) : ‖S.rot e‖ = 1 := (S.W e).norm_rot

theorem rot_ne (e : S.LowE) : S.rot e ≠ 0 := by
  intro h; have := S.norm_rot e; rw [h, norm_zero] at this; norm_num at this

/-- The chart of the lens `x`: `ζ ↦ Ψe (T⁻¹ (conj ωe · ζ))`. -/
def lensChart (x : S.LensIx) : ChartData S.A where
  Ψ := (S.L x).chart x.1.1.frame (S.params x.1) (S.rot x.1)
  U := (S.L x).U (S.rot x.1)
  W := (S.L x).W (S.rot x.1)
  s := (S.L x).sL (S.params x.1) (S.rot x.1)
  o := (S.L x).oL (S.params x.1) (S.rot x.1)
  isOpen_U := (S.L x).isOpen_U (S.params x.1) _
  contDiffOn := (S.L x).contDiffOn_chart _ (S.params x.1) _
  injOn := (S.L x).injOn_chart _ (S.params x.1) (S.rot_ne x.1)
  norm_eq_one := fun _ hz => (S.L x).norm_chart _ (S.params x.1) hz
  area_preserving := fun _ hz => (S.L x).area_chart _ (S.params x.1) (S.norm_rot x.1) hz
  norm_fderiv_le := fun _ hz => (S.L x).norm_fderiv_chart _ (S.params x.1) (S.norm_rot x.1) hz
  ball_subset := fun _ hz => (S.L x).ball_subset_U (S.params x.1) (S.norm_rot x.1) hz
  s_nonneg := (S.L x).sL_nonneg (S.params x.1) _
  o_nonneg := (S.L x).oL_nonneg (S.params x.1) _
  strain := fun _ _ hW _ hz v =>
    (S.L x).strain_chart _ (S.params x.1) S.A_pos rfl (S.norm_rot x.1) hW hz v
  strain_lip := fun _ _ hW _ hz _ hz' v =>
    (S.L x).strain_lip_chart _ (S.params x.1) S.A_pos rfl (S.norm_rot x.1) hW hz hz' v

/-- The index type of the charts. -/
abbrev ι := Sq S.J ⊕ S.LensIx

/-- The charts. -/
def chart : S.ι → ChartData S.A := Sum.elim S.grainChart S.lensChart

@[simp] theorem chart_inl (q : Sq S.J) : S.chart (Sum.inl q) = S.grainChart q := rfl

@[simp] theorem chart_inr (x : S.LensIx) : S.chart (Sum.inr x) = S.lensChart x := rfl

theorem bounded_W (κ : S.ι) : Bornology.IsBounded (S.chart κ).W := by
  rcases κ with q | x
  · refine (isBounded_iff_forall_norm_le).mpr ⟨4 * eps S.J, fun z hz => ?_⟩
    have h1 := hz.1
    have h2 := hz.2.1
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  · set hP := S.params x.1
    have hsub := (S.L x).Vo_sub_Vb hP
    rcases (S.L x).Vo.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · refine (isBounded_iff_forall_norm_le).mpr ⟨0, fun ζ hζ => ?_⟩
      obtain ⟨z, hz, -⟩ := hζ
      rw [h0] at hz; exact absurd hz (notMem_empty _)
    · refine (isBounded_iff_forall_norm_le).mpr
        ⟨11 / 10 * (24 * S.D x.1) + ‖(S.L x).T z₀‖, fun ζ hζ => ?_⟩
      obtain ⟨z, hz, hzζ⟩ := hζ
      have h1 := ((S.L x).nearId hP).dist_le (hsub hz) (hsub hz₀)
      have h2 : ‖z - z₀‖ ≤ 24 * S.D x.1 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.sub_im]
        have a1 := (hsub hz).1
        have a2 := (hsub hz₀).1
        have a3 := (S.L x).im_mem hP (hsub hz)
        have a4 := (S.L x).im_mem hP (hsub hz₀)
        have a5 := (S.L x).span
        have a6 := abs_sub (z.re) (z₀.re)
        have a7 : |z.im - z₀.im| ≤ 16 * S.D x.1 := by
          rw [abs_le]; constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
        linarith
      have h3 : ‖ζ‖ = ‖(S.L x).T z‖ := by rw [hzζ, norm_mul, S.norm_rot, one_mul]
      have h4 := norm_sub_norm_le ((S.L x).T z) ((S.L x).T z₀)
      rw [h3]; linarith

/-- The lattice points whose hexagon lies in the domain of the chart `κ`. -/
def pts (κ : S.ι) : Finset ℂ := (finite_lat S.A_pos (S.bounded_W κ)).toFinset

theorem mem_pts {κ : S.ι} {p : ℂ} : p ∈ S.pts κ ↔ IsLat S.A p ∧ hexAt S.A p ⊆ (S.chart κ).W := by
  simp [pts]

/-! ## The defect set -/

/-- The grid lines `m/2^J` that belong to the defect set: the face boundaries and the lines of level `≤ M`. -/
def Crude (m : ℕ) : Prop := m = 0 ∨ S.J - padicValNat 2 m ≤ S.M

/-- The part in the closed face `f` of the great circle of the grid line `u₁ = −1 + 2m/2^J` (`vert`) or
`u₂ = −1 + 2m/2^J`. -/
def circ (f : Fin 6) (vert : Bool) (m : ℕ) : Set Point :=
  {P | (|⟪(P : Space), (face f).v⟫_ℝ| ≤ ⟪(P : Space), (face f).u⟫_ℝ ∧
      |⟪(P : Space), (face f).w⟫_ℝ| ≤ ⟪(P : Space), (face f).u⟫_ℝ) ∧
    ⟪(P : Space), if vert then (face f).v else (face f).w⟫_ℝ =
      (-1 + 2 * (m : ℝ) / 2 ^ S.J) * ⟪(P : Space), (face f).u⟫_ℝ}

/-- The cores of the low edge `e`. -/
def cores (e : S.LowE) : Set Point :=
  {P | ∃ k ≤ (S.W e).n, (P : Space) = Ψe e.1 (Complex.I * ((S.W e).y k : ℂ))}

/-- The end segment of the low edge `e`. -/
def endSeg (e : S.LowE) : Set Point :=
  {P | ∃ t : ℝ, (S.W e).y (S.W e).n ≤ t ∧ t ≤ e.1.len ∧ (P : Space) = Ψe e.1 (Complex.I * (t : ℂ))}

/-- The defect set. -/
def Z : Set Point :=
  {P | ∃ f vert, ∃ m ≤ 2 ^ S.J, S.Crude m ∧ P ∈ S.circ f vert m} ∪
    ((⋃ e, S.cores e) ∪ ⋃ e, S.endSeg e)

/-- The number of lenses of a wall: `n ≤ len/(0.35 D)`. -/
theorem n_le (e : S.LowE) : 0.35 * S.D e * (S.W e).n ≤ e.1.len := by
  have h : ∀ k ≤ (S.W e).n, 0.35 * S.D e * k ≤ (S.W e).y k := by
    intro k hk
    induction k with
    | zero => simp [(S.W e).y_zero]
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : 0.35 * S.D e ≤ _ := (S.W e).gap_ge k (by omega)
      push_cast; linarith
  exact (h _ le_rfl).trans (S.W e).y_n

theorem y_mono (e : S.LowE) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ (S.W e).n) :
    (S.W e).y i ≤ (S.W e).y k := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have h2 : 0.35 * S.D e ≤ _ := (S.W e).gap_ge k (by omega)
    have := ih (by omega)
    have := S.D_pos e
    linarith

/-- Sums over the low edges in a set `E`, level by level. -/
theorem sum_level_le {E : Finset (Edge S.J)} {Q : ℝ}
    (hE : ∀ l, S.M < l → ((E.filter fun e => e.level = l).card : ℝ) ≤ Q * 2 ^ l * 2 ^ S.J)
    {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E), g e.1.level ≤
      ∑ l ∈ Finset.Ioc S.M S.J, Q * 2 ^ l * 2 ^ S.J * g l := by
  classical
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E), g e.1.level =
      ∑ l ∈ Finset.Ioc S.M S.J, ∑ e ∈ (Finset.univ.filter (fun e : S.LowE => e.1 ∈ E)).filter
        (fun e => e.1.level = l), g e.1.level :=
    (Finset.sum_fiberwise_of_maps_to
      (fun e _ => Finset.mem_Ioc.mpr ⟨e.2, level_le e.1⟩) _).symm
  rw [h1]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g l) fun e he => by rw [(Finset.mem_filter.mp he).2],
    Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hE l (Finset.mem_Ioc.mp hl).1)) (hg l)
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  refine Nat.cast_le.mpr (Finset.card_le_card fun e he => ?_)
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h2, h3⟩ := Finset.mem_filter.mp he'
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).2, h3⟩

end Setup

end Paper3.SqrtLimit.U.Patch'
