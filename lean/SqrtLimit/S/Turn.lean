import SqrtLimit.O.Axioms
import SqrtLimit.S.Chart
import SqrtLimit.U.CubeMis
import SqrtLimit.S.BV

/-!
# Node S: the direction field in two frames

`dir6_turn`: if the base points of `G`, `G'` are within `r` of `y`, then `dir6 X G' y = e^{6iψ} dir6 X G y` up to `O(r² + ρ)`,
where `ψ` is the angle of the transported frame (`turn` for the frames of two squares). The error is quadratic in `r`: the
lattice direction at `y` is a chord vector of a small face over `y`, so its component along `y` is `O(ρ)` (`latDir_spec`).
A linear error would not be enough for `TraceStatement`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy SphericalLogEnergy.Strain SphericalLogEnergy.Strain.SqrtLower
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A
open Paper3.SqrtLimit.O
open Smale7.ErrorControl.RouteAGL (MemT)

/-- **The lattice direction is nearly tangent.** -/
theorem latDir_spec : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ y : Space, ‖y‖ = 1 →
    ‖latDir X y‖ ≤ 2 ∧ |⟪latDir X y, y⟫_ℝ| ≤ 200 * rhoN N := by
  obtain ⟨N₁, -, hsm⟩ := rho_small (show (0 : ℝ) < 1 / 220 by norm_num)
  refine ⟨max N₁ (2 ^ 21), le_trans (by norm_num) (le_max_right _ _), fun N hN X hX y hy => ?_⟩
  have hN2 : 2 ^ 21 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := le_trans (by norm_num) hN2
  have hN0 : 0 < N := by omega
  obtain ⟨hρ, hρ1, hp⟩ := hsm N ((le_max_left _ _).trans hN)
  have hρ220 : rhoN N ≤ 1 / 220 := by
    have := hp 1 (by norm_num)
    rwa [Real.rpow_one] at this
  have hρ220' := hρ220
  rw [O.rhoN_eq] at hρ220'
  have hρ' := hρ
  rw [O.rhoN_eq] at hρ'
  have c : Ctx X 1 :=
    { hN := hN0
      hs := KeptMargin.separated_of_minimizer hN3 hX
      hZ := hull_of_minimizer hN2 X hX
      hρ := by linarith
      herr := by
        have h1 := six_errB3c_le
        have h2 := errB3c_nonneg
        have h3 : rho0 N ^ 4 ≤ (1 / 220) ^ 4 := pow_le_pow_left₀ hρ'.le hρ220' 4
        have h4 : errB3c * rho0 N ^ 4 ≤ 16 * (1 / 220) ^ 4 := by gcongr; linarith
        refine h4.trans ?_
        unfold etaS; norm_num
      hR := le_rfl
      hRρ := by nlinarith }
  rw [O.latDir_eq]
  rcases faceFn_cases X y with ⟨t, ht, hg, hy', hf⟩ | ⟨-, hf⟩
  swap
  · rw [hf]; simp; positivity
  rw [hf]
  -- a frame at `y`
  obtain ⟨F, hF⟩ := Paper3.SqrtUpper.P1.exists_frame y hy
  have hK : chartPt N F 0 ∈ Smale7.ErrorControl.RouteAGL.region (Zc X) t := by
    rw [chartPt, mul_zero, gnomF_zero, hF]; exact hy'
  have hv := fun i (hi : MemT i t) => c.vert F hg (z := 0) (by rw [norm_zero]; norm_num) hK hi
  have key : ∀ i, MemT i t → |⟪Zc X i, y⟫_ℝ - 1| ≤ 81 * rhoN N ^ 2 := by
    intro i hi
    obtain ⟨-, h2, h3⟩ := hv i hi
    have h3' : ‖Pc X F i‖ ≤ 9 := by linarith
    have e : ⟪Zc X i, y⟫_ℝ = (√(1 + ‖(rhoN N : ℂ) * Pc X F i‖ ^ 2))⁻¹ := by
      rw [← h2, chartPt, ← hF, inner_gnomF_u]
    set u := ‖(rhoN N : ℂ) * Pc X F i‖ ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 81 * rhoN N ^ 2 := by
      rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_pow]
      have : ‖Pc X F i‖ ^ 2 ≤ 9 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3' 2
      nlinarith [sq_nonneg (rhoN N)]
    have hs1 : 1 ≤ √(1 + u) := Real.one_le_sqrt.2 (by linarith)
    have hs2 : √(1 + u) ≤ 1 + u := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h4 : (√(1 + u))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have h5 : 1 - u ≤ (√(1 + u))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      rcases le_or_gt u 1 with h | h
      · nlinarith
      · nlinarith
    rw [e, abs_le]; constructor <;> linarith
  have k1 := key _ (memT_snd t)
  have k2 := key _ (memT_fst t)
  constructor
  · -- the length
    obtain ⟨l1, -⟩ := mem_T_lt ht
    have he2 := (eps_sq_le_triSq (Z := Zc X) (t := t) (a := t.2.1) (b := t.1) (memT_snd t) (memT_fst t) l1.ne').trans hg
    set e := SphericalLogEnergy.Strain.eps (Zc X) t.2.1 t.1 with he
    have hS : ‖Zc X t.2.1 - Zc X t.1‖ = rhoN N * (1 + e) := by
      rw [he, SphericalLogEnergy.Strain.eps, O.rhoN_eq]; field_simp; ring
    have he1 : e ≤ 1 := by
      unfold etaS at he2; nlinarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, hS]
    gcongr; linarith
  · rw [inner_smul_left, inner_sub_left, abs_mul]
    simp only [RCLike.conj_to_real]
    rw [abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ]
    have : |⟪Zc X t.2.1, y⟫_ℝ - ⟪Zc X t.1, y⟫_ℝ| ≤ 162 * rhoN N ^ 2 := by
      have e : ⟪Zc X t.2.1, y⟫_ℝ - ⟪Zc X t.1, y⟫_ℝ = (⟪Zc X t.2.1, y⟫_ℝ - 1) - (⟪Zc X t.1, y⟫_ℝ - 1) := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    nlinarith [sq_nonneg (rhoN N)]

theorem pow_six_sub {a b : ℂ} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) : ‖a ^ 6 - b ^ 6‖ ≤ 192 * ‖a - b‖ := by
  have e : a ^ 6 - b ^ 6 = (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by ring
  rw [e, norm_mul, mul_comm]
  gcongr
  have t : ∀ i j : ℕ, i + j = 5 → ‖a ^ i * b ^ j‖ ≤ 32 := by
    intro i j h
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖a‖ ^ i * ‖b‖ ^ j ≤ 2 ^ i * 2 ^ j := by gcongr
      _ = 32 := by rw [← pow_add, h]; norm_num
  have t0 := t 5 0 rfl
  have t1 := t 4 1 rfl
  have t2 := t 3 2 rfl
  have t3 := t 2 3 rfl
  have t4 := t 1 4 rfl
  have t5 := t 0 5 rfl
  simp only [pow_zero, one_mul, mul_one, pow_one] at t0 t1 t2 t3 t4 t5
  refine (norm_add_le _ _).trans (le_trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _) ?_)
  linarith

/-- **The direction field in two frames.** -/
theorem dir6_turn : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N, IsMinimizer X → ∀ (G G' : Frame) (y : Space)
    (r : ℝ), ‖y‖ = 1 → ‖G.u - y‖ ≤ r → ‖G'.u - y‖ ≤ r → r ≤ 1 / 5 →
    ‖dir6 X G' y - Complex.exp ((6 * angleIn G' (transport G G'.u).v : ℝ) * Complex.I) * dir6 X G y‖ ≤
      10 ^ 5 * (r ^ 2 + rhoN N) := by
  obtain ⟨N₀, hN₀, h⟩ := latDir_spec
  refine ⟨N₀, hN₀, fun N hN X hX G G' y r hy h1 h2 hr => ?_⟩
  obtain ⟨g1, g2⟩ := h N hN X hX y hy
  set g := latDir X y
  have hρ : 0 ≤ rhoN N := by rw [Paper3.SqrtUpper.rhoN]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h1
  -- both sixth powers are powers of `zE`
  have ez : ∀ F : Frame, dir6 X F y = Hol.zE F g ^ 6 := fun F => by
    unfold dir6
    congr 1
    apply Complex.ext <;> simp [Hol.zE, g]
  obtain ⟨v, hv0, hvy⟩ := exists_tan y
  have hin := (U.CubeMis.norm_zE_transport_sub (G := G) (n := ‖v‖⁻¹ • v) (x := y) (b := G'.u)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)])
    (by rw [inner_smul_left, hvy, mul_zero]) G'.uu h1 h2 hr).1
  set T := transport G G'.u with hT
  have hTu : T.u = G'.u := transport_u G (by linarith) G'.uu
  have hsame := U.CubeMis.zE_same_u hTu g
  -- `zE G' T.v` is a unit number
  have hunit : ‖Hol.zE G' T.v‖ = 1 := by
    have a := Hol.norm_zE_sq G' T.v
    have b : ⟪T.v, G'.u⟫_ℝ = 0 := by rw [← hTu, real_inner_comm, T.uv]
    rw [b, U.CubeMis.norm_v] at a
    have : ‖Hol.zE G' T.v‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hexp : Hol.zE G' T.v = Complex.exp ((angleIn G' T.v : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (Hol.zE G' T.v)
    rw [hunit, Complex.ofReal_one, one_mul] at this
    rw [U.CubeMis.angleIn_eq]; exact this.symm
  have hpow : Hol.zE G' T.v ^ 6 = Complex.exp ((6 * angleIn G' T.v : ℝ) * Complex.I) := by
    rw [hexp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- the transport changes the coordinates of `g` by `O(r² + ρ)`
  have hdiff : ‖Hol.zE T g - Hol.zE G g‖ ≤ 500 * (r ^ 2 + rhoN N) := by
    set c := ⟪g, y⟫_ℝ with hc
    set w := g - c • y with hw
    have hwy : ⟪w, y⟫_ℝ = 0 := by
      rw [hw, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hy]; simp [hc]
    have hwn : ‖w‖ ≤ 4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
      have : |c| ≤ ‖g‖ := by
        have := abs_real_inner_le_norm g y
        rwa [hy, mul_one] at this
      linarith
    have e : Hol.zE T g - Hol.zE G g = (Hol.zE T w - Hol.zE G w) + (c : ℂ) * (Hol.zE T y - Hol.zE G y) := by
      have : g = w + c • y := by rw [hw]; abel
      rw [this, Hol.zE_add, Hol.zE_add, Hol.zE_smul, Hol.zE_smul]; ring
    have a1 : ‖Hol.zE T w - Hol.zE G w‖ ≤ 32 * r ^ 2 := by
      rcases eq_or_ne w 0 with h0 | h0
      · rw [h0]
        have : ∀ F : Frame, Hol.zE F 0 = 0 := fun F => by apply Complex.ext <;> simp [Hol.zE]
        rw [this, this, sub_zero, norm_zero]; positivity
      · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
        have b := (U.CubeMis.norm_zE_transport_sub (G := G) (n := ‖w‖⁻¹ • w) (x := y) (b := G'.u)
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
          (by rw [inner_smul_left, hwy, mul_zero]) G'.uu h1 h2 hr).2
        rw [Hol.zE_smul, Hol.zE_smul, ← mul_sub, norm_mul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_le_iff₀ hn] at b
        calc _ ≤ ‖w‖ * (8 * r ^ 2) := b
          _ ≤ 4 * (8 * r ^ 2) := by gcongr
          _ = _ := by ring
    have a2 : ‖(c : ℂ) * (Hol.zE T y - Hol.zE G y)‖ ≤ 400 * rhoN N := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have b : ‖Hol.zE T y - Hol.zE G y‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have b1 := Hol.norm_zE_le T y
        have b2 := Hol.norm_zE_le G y
        rw [hy] at b1 b2; linarith
      calc |c| * _ ≤ 200 * rhoN N * 2 := by gcongr
        _ = _ := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith [sq_nonneg r]
  rw [ez, ez, ← hpow, hsame, mul_pow, ← mul_sub, norm_mul, norm_pow, hunit, one_pow, one_mul]
  have n1 := (Hol.norm_zE_le T g).trans g1
  have n2 := (Hol.norm_zE_le G g).trans g1
  calc _ ≤ 192 * ‖Hol.zE T g - Hol.zE G g‖ := pow_six_sub n1 n2
    _ ≤ 192 * (500 * (r ^ 2 + rhoN N)) := by gcongr
    _ ≤ _ := by have : 0 ≤ r ^ 2 + rhoN N := by positivity
                linarith
where
  exists_tan (x : Space) : ∃ v : Space, v ≠ 0 ∧ ⟪v, x⟫_ℝ = 0 := by
    obtain ⟨F, hF⟩ : ∃ F : Frame, ⟪F.v, x⟫_ℝ = 0 := by
      by_cases h : x = 0
      · exact ⟨face 0, by rw [h, inner_zero_right]⟩
      · obtain ⟨F, hF⟩ := Paper3.SqrtUpper.P1.exists_frame (‖x‖⁻¹ • x)
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])
        refine ⟨F, ?_⟩
        have h1 := F.uv
        rw [hF, inner_smul_left, real_inner_comm] at h1
        exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h))
    exact ⟨F.v, by rw [← norm_pos_iff, U.CubeMis.norm_v]; norm_num, hF⟩

end Paper3.SqrtLimit.S
