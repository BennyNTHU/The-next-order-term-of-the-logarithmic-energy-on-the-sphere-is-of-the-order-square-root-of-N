import SqrtLimit.X.Excellent.Pot
import SqrtLimit.O.Alg

/-!
# X3, part 14: the lattice direction

`dir_close`: the edge of the face chosen by `latDir` joins two points next to neighbouring lattice points, so its sixth
power is close to `e^{6iα}`.
-/

noncomputable section

open Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector SphericalLogEnergy.Strain
open SphericalLogEnergy.Strain.SqrtLower
open SphericalLogEnergy.Triangular (spacing tau)
open Smale7.ErrorControl.RouteAGL
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (gnomF)
open Paper3.SqrtLimit.O (Zc cB pow_sub_one_le rhoN_eq)

theorem Lf_v (F : Frame) (v : ℂ) : ⟪Lf F v, F.v⟫_ℝ = v.re := F.inner_comb_v _ _ _
theorem Lf_w (F : Frame) (v : ℂ) : ⟪Lf F v, F.w⟫_ℝ = v.im := F.inner_comb_w _ _ _

theorem unit_of (v : Space) (h : ⟪v, v⟫_ℝ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem pow_six_close {g u : ℂ} (hu : ‖u‖ = 1) (h : ‖g - u‖ ≤ 1) : ‖g ^ 6 - u ^ 6‖ ≤ 63 * ‖g - u‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; norm_num)
  have e1 : g / u - 1 = (g - u) / u := by field_simp
  have e2 : ‖g / u - 1‖ = ‖g - u‖ := by rw [e1, norm_div, hu, div_one]
  have h1 := pow_sub_one_le 6 (x := g / u) (by rw [e2]; exact h)
  rw [e2] at h1
  have e3 : g ^ 6 - u ^ 6 = ((g / u) ^ 6 - 1) * u ^ 6 := by field_simp
  rw [e3, norm_mul, norm_pow, hu, one_pow, mul_one]
  norm_num at h1; exact h1

variable {N : ℕ} {X : Configuration N} {F : Frame} {C₀ δ A L : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Closeness of the lattice direction.** -/
theorem dir_close {D : Piece C₀ δ A L} {w₀ : ℂ} {R θ ε κ α : ℝ} {o : ℂ} (c : Cx X F D w₀ R θ ε) (G : Reg D X F w₀ R α o κ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hθκ : θ ≤ κ / 10000) (hθ1 : errB3c * (2 * θ) ^ 4 ≤ etaS ^ 2 / 6) (hε : ε < cB)
    {w z : ℂ} (hw : ‖w - w₀‖ < R) (hz : gnomF F z = sph F N w) :
    ‖dir6 X F (gnomF F z) - Complex.exp ((6 * α : ℝ) * Complex.I)‖ ≤ 200 * κ := by
  have hR := c.hR
  have hs := spacing_bds
  have ht := c.tpos
  have hθ0 := c.S.θpos
  have hθs := c.S.hθ
  have hw10 : ‖w - w₀‖ < 3 * R + 10 := by linarith
  have tri : ∀ a b e : ℂ, ‖a - e‖ ≤ ‖a - b‖ + ‖b - e‖ := fun a b e => norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [hz]
  -- the face
  obtain ⟨t₀, ht₀, hK₀⟩ := c.face hw10
  have hex : ∃ t ∈ T (Zc X), triSq (Zc X) t ≤ etaS ^ 2 ∧ sph F N w ∈ region (Zc X) t :=
    ⟨t₀, ht₀, c.good hθ1 hε (by linarith) ht₀ hK₀, hK₀⟩
  obtain ⟨hT, hg, hK⟩ := hex.choose_spec
  have hld : latDir X (sph F N w) = (rhoN N)⁻¹ • ((X hex.choose.2.1 : Space) - X hex.choose.1) := by
    unfold latDir; exact dif_pos hex
  set t := hex.choose with htdef
  have hρ : rhoN N = spacing * tN N := by rw [rhoN_eq, rho_eq]
  have hρ0 : 0 < spacing * tN N := mul_pos spacing_pos ht
  have hρ1 : rho0 N ≤ 1 / 100 := c.rho_le.trans (by linarith)
  -- the end points
  have pt : ∀ i, MemT i t → ∃ q, sph F N q = X i ∧ ‖q - w‖ ≤ 23 / 10 ∧ ‖q - w₀‖ < 3 * R + 10 ∧ ∃ m, ‖q - lp α o m‖ ≤ κ := by
    intro i hi
    have h1 := NodeGAux.region_near c.N0 hρ1 c.hZ.2.1 hg hK hi
    rw [rho_eq, norm_sub_rev] at h1
    obtain ⟨q, h2, h3⟩ := c.preim hw10 (norm_eq_of_mem_sphere (X i)) (r := 21 / 10 * spacing) (by linarith) (by
      rw [mul_assoc]; exact h1)
    have h4 : ‖q - w‖ ≤ 23 / 10 := by
      have b1 : 1 + 700 * θ ≤ 1.01 := by linarith
      calc _ ≤ _ := h3
        _ ≤ 1.01 * (21 / 10 * 1.0748) := mul_le_mul b1 (by linarith) (by linarith) (by norm_num)
        _ ≤ _ := by norm_num
    have h5 : ‖q - w₀‖ ≤ R + 23 / 10 := by linarith [tri q w w₀]
    exact ⟨q, h2, h4, by linarith, G.lat.lat q (c.idx' (by linarith) h2) (by linarith)⟩
  obtain ⟨l1, l2⟩ := mem_T_lt hT
  obtain ⟨q₁, a1, a2, a3, m₁, a4⟩ := pt t.1 (memT_fst t)
  obtain ⟨q₂, b1, b2, b3, m₂, b4⟩ := pt t.2.1 (memT_snd t)
  -- the distance of the end points
  have hq5 : ‖q₂ - q₁‖ ≤ 5 := by have := tri q₂ w q₁; rw [norm_sub_rev w q₁] at this; linarith
  have hd := abs_le.1 (c.dq b3 a3 hq5 b1 a1)
  have he : eps (Zc X) t.2.1 t.1 ^ 2 ≤ (1 / 20) ^ 2 :=
    (eps_sq_le_triSq (Zc X) (memT_snd t) (memT_fst t) l1.ne').trans (hg.trans (le_of_eq (by unfold etaS; norm_num)))
  have he' := abs_le.1 (abs_le_of_sq_le_sq he (by norm_num))
  have hd2 : dist (X t.2.1) (X t.1) / tN N = spacing * (1 + eps (Zc X) t.2.1 t.1) := by
    have : dist (X t.2.1) (X t.1) = ‖(X t.2.1 : Space) - X t.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    rw [this, eps, rho_eq]
    have := spacing_pos.ne'
    have := ht.ne'
    field_simp; ring
  rw [hd2] at hd
  have hnb : ‖lp α o m₂ - lp α o m₁‖ = spacing := by
    refine nb_of_near ?_
    have h1 : |‖lp α o m₂ - lp α o m₁‖ - ‖q₂ - q₁‖| ≤ 2 * κ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show lp α o m₂ - lp α o m₁ - (q₂ - q₁) = (q₁ - lp α o m₁) - (q₂ - lp α o m₂) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    have h2 := abs_le.1 h1
    have h3 : -(6 / 100) ≤ spacing * eps (Zc X) t.2.1 t.1 := by nlinarith
    have h4 : spacing * eps (Zc X) t.2.1 t.1 ≤ 6 / 100 := by nlinarith
    rw [abs_le]; constructor <;> linarith [hd.1, hd.2]
  obtain ⟨k, hk⟩ := nb_dir (Nq_of_dist hnb)
  set u : ℂ := Complex.exp (α * Complex.I) * tau ^ k with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_tau', one_pow]
  have hlu : lp α o m₂ - lp α o m₁ = (spacing : ℂ) * u := by
    rw [hu, ← hk]; unfold lp g1 g2; simp; ring
  -- the direction
  have hlin := c.S.sph_lin' F (c.box' b3) (c.box' a3)
  rw [b1, a1] at hlin
  set d : Space := (X t.2.1 : Space) - X t.1 with hdd
  set e : Space := d - Lf F ((tN N : ℂ) * (q₂ - q₁)) with hee
  have hq2 : ‖q₂ - q₁‖ ≤ 2 := by
    have h1 : ‖q₂ - q₁‖ ≤ spacing + 2 * κ := by
      rw [← hnb, show q₂ - q₁ = (lp α o m₂ - lp α o m₁) + ((q₂ - lp α o m₂) - (q₁ - lp α o m₁)) by ring]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (by linarith)))
    linarith
  have hen : ‖e‖ ≤ 120 * θ * tN N := by
    refine hlin.trans ?_
    calc 60 * θ * (tN N * ‖q₂ - q₁‖) ≤ 60 * θ * (tN N * 2) := by gcongr
      _ = _ := by ring
  set g : ℂ := (⟪latDir X (sph F N w), F.v⟫_ℝ : ℂ) + (⟪latDir X (sph F N w), F.w⟫_ℝ : ℂ) * Complex.I with hgd
  have hde : d = Lf F ((tN N : ℂ) * (q₂ - q₁)) + e := by rw [hee]; abel
  have hg2 : g = (((spacing * tN N)⁻¹ : ℝ) : ℂ) * ((tN N : ℂ) * (q₂ - q₁) + ((⟪e, F.v⟫_ℝ : ℂ) + (⟪e, F.w⟫_ℝ : ℂ) * Complex.I)) := by
    rw [hgd, hld, hρ, hde]
    simp only [real_inner_smul_left, inner_add_left, Lf_v, Lf_w]
    have h1 : (tN N : ℂ) * (q₂ - q₁) = (((tN N : ℂ) * (q₂ - q₁)).re : ℂ) + (((tN N : ℂ) * (q₂ - q₁)).im : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    conv_rhs => rw [h1]
    push_cast; ring
  have hstc : (spacing : ℂ) ≠ 0 := by exact_mod_cast spacing_pos.ne'
  have httc : (tN N : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hgu : g - u = (((spacing)⁻¹ : ℝ) : ℂ) * ((q₂ - lp α o m₂) - (q₁ - lp α o m₁)) +
      (((spacing * tN N)⁻¹ : ℝ) : ℂ) * ((⟪e, F.v⟫_ℝ : ℂ) + (⟪e, F.w⟫_ℝ : ℂ) * Complex.I) := by
    have h1 : u = (((spacing)⁻¹ : ℝ) : ℂ) * (lp α o m₂ - lp α o m₁) := by rw [hlu]; push_cast; field_simp
    rw [hg2, h1]; push_cast; field_simp; ring
  have hsi : spacing⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsi0 : 0 < spacing⁻¹ := inv_pos.2 spacing_pos
  have hgu' : ‖g - u‖ ≤ 3 * κ := by
    rw [hgu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsi0.le,
      Real.norm_of_nonneg (inv_pos.2 hρ0).le]
    have h1 : ‖(q₂ - lp α o m₂) - (q₁ - lp α o m₁)‖ ≤ 2 * κ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖(⟪e, F.v⟫_ℝ : ℂ) + (⟪e, F.w⟫_ℝ : ℂ) * Complex.I‖ ≤ 2 * ‖e‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      have c1 := norm_inner_le_norm (𝕜 := ℝ) e F.v
      have c2 := norm_inner_le_norm (𝕜 := ℝ) e F.w
      rw [unit_of _ F.vv, mul_one] at c1
      rw [unit_of _ F.ww, mul_one] at c2
      linarith
    have h3 : (spacing * tN N)⁻¹ * ‖(⟪e, F.v⟫_ℝ : ℂ) + (⟪e, F.w⟫_ℝ : ℂ) * Complex.I‖ ≤ 240 * θ := by
      rw [inv_mul_le_iff₀ hρ0]
      refine h2.trans ?_
      have : 240 * θ * tN N ≤ spacing * tN N * (240 * θ) := by
        have h0 : 0 ≤ 240 * θ * tN N := by positivity
        nlinarith
      linarith
    have h4 : spacing⁻¹ * ‖(q₂ - lp α o m₂) - (q₁ - lp α o m₁)‖ ≤ 1 * (2 * κ) := mul_le_mul hsi h1 (norm_nonneg _) zero_le_one
    linarith
  have hu6 : u ^ 6 = Complex.exp ((6 * α : ℝ) * Complex.I) := by
    rw [hu, mul_pow, ← pow_mul, mul_comm k 6, pow_mul, Paper3.SqrtUpper.H.tau_pow_six, one_pow, mul_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hfin := pow_six_close hun (hgu'.trans (by linarith))
  rw [hu6] at hfin
  change ‖g ^ 6 - _‖ ≤ _
  linarith

end Paper3.SqrtLimit.X.ExcAux
