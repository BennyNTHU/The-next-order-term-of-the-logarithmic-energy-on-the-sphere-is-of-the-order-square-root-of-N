import SqrtLimit.X.Excellent.Plane

/-!
# X3, part 6: the potential of the lattice near a lattice point

`latZ_nb`: at distance `< s` from the lattice point `l`, `latZ` depends only on the distance and on the angle with any
neighbour of `l`. `exists_nb`: some neighbour makes an angle `≤ π/6`.
-/

noncomputable section

open Metric Set Real
open scoped ComplexConjugate InnerProductSpace

namespace Paper3.SqrtLimit.X.ExcAux

open SphericalLogEnergy SphericalLogEnergy.Sector
open SphericalLogEnergy.Triangular

theorem norm_tau' : ‖tau‖ = 1 := Paper3.SqrtUpper.H.norm_tau

theorem latt_mem (a b : ℤ) : (spacing : ℂ) * ((a : ℂ) + (b : ℂ) * tau) ∈ Triangular.lattice := ⟨a, b, rfl⟩

theorem theta_add {z p : ℂ} (hz : z ∉ Triangular.lattice) (hp : p ∈ Triangular.lattice) :
    z + p ∉ Triangular.lattice ∧ thetaPotential (z + p) = thetaPotential z := by
  have h1 : z + p ∉ Triangular.lattice := by
    intro h
    obtain ⟨a, b, h⟩ := h
    obtain ⟨c, d, rfl⟩ := hp
    exact hz ⟨a - c, b - d, by push_cast; linear_combination h⟩
  have h2 := patchedPotential_period hp z
  classical
  simp only [patchedPotential, if_neg hz, if_neg h1] at h2
  exact ⟨h1, h2⟩

theorem theta_pow (k : ℕ) {z : ℂ} (hz : z ∉ Triangular.lattice) :
    tau ^ k * z ∉ Triangular.lattice ∧ thetaPotential (tau ^ k * z) = thetaPotential z := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ⟨(rotate_lattice _).not.2 ih.1, (thetaPotential_rotate ih.1).trans ih.2⟩

/-- The coordinate at the lattice point `m`. -/
def fr (α : ℝ) (o : ℂ) (m : ℤ × ℤ) (w : ℂ) : ℂ := Complex.exp (-(α * Complex.I)) * (w - lp α o m)

theorem norm_fr (α : ℝ) (o : ℂ) (m : ℤ × ℤ) (w : ℂ) : ‖fr α o m w‖ = ‖w - lp α o m‖ := by
  rw [fr, norm_mul, norm_expneg, one_mul]

theorem exp_mul_exp (α : ℝ) : Complex.exp (-(α * Complex.I)) * Complex.exp (α * Complex.I) = 1 := by
  rw [← Complex.exp_add]; simp

theorem fr_eq (α : ℝ) (o : ℂ) (m : ℤ × ℤ) (w : ℂ) :
    Complex.exp (-(α * Complex.I)) * (w - o) = fr α o m w + spacing * ((m.1 : ℂ) + (m.2 : ℂ) * tau) := by
  unfold fr lp g1 g2
  linear_combination ((spacing : ℂ) * (m.1 + m.2 * tau)) * exp_mul_exp α

theorem fr_not_lat {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {w : ℂ} (h0 : 0 < ‖w - lp α o m‖) (hs : ‖w - lp α o m‖ < spacing) :
    fr α o m w ∉ Triangular.lattice := by
  rw [← norm_fr] at h0 hs
  exact not_lattice (norm_pos_iff.1 h0) hs

theorem latZ_fr {α : ℝ} {o : ℂ} {m : ℤ × ℤ} {w : ℂ} (h0 : 0 < ‖w - lp α o m‖) (hs : ‖w - lp α o m‖ < spacing) :
    latZ α o w = thetaPotential (fr α o m w) - vertexValue := by
  rw [latZ, fr_eq α o m, (theta_add (fr_not_lat h0 hs) (latt_mem _ _)).2]

/-- The directions of the six neighbours. -/
theorem nb_dir {d : ℤ × ℤ} (h : Nq d = 1) : ∃ k : ℕ, ((d.1 : ℂ) + (d.2 : ℂ) * tau) = tau ^ k := by
  obtain ⟨a, b⟩ := d
  unfold Nq at h
  dsimp only at h ⊢
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (b + 2 * a)]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg (b + 2 * a)]
  have h2 := tau_sq
  have h3 : tau ^ 3 = -1 := by linear_combination (tau + 1) * tau_sq
  interval_cases a <;> interval_cases b <;> simp at h
  · exact ⟨3, by rw [h3]; push_cast; ring⟩
  · exact ⟨2, by rw [h2]; push_cast; ring⟩
  · exact ⟨4, by rw [show tau ^ 4 = tau ^ 3 * tau by ring, h3]; push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨5, by rw [show tau ^ 5 = tau ^ 3 * tau ^ 2 by ring, h3, h2]; push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

theorem Nq_of_dist {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : ‖lp α o m' - lp α o m‖ = spacing) : Nq (m' - m) = 1 := by
  have h1 := norm_lp_sub α o m' m
  rw [h] at h1
  have h2 : spacing ^ 2 * 1 = spacing ^ 2 * (Nq (m' - m) : ℝ) := by linarith
  have := mul_left_cancel₀ (by have := spacing_pos; positivity) h2
  exact_mod_cast this.symm

theorem dist_of_Nq {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : Nq (m' - m) = 1) : ‖lp α o m' - lp α o m‖ = spacing := by
  have h1 := norm_lp_sub α o m' m
  rw [h, Int.cast_one, mul_one] at h1
  exact (pow_left_inj₀ (norm_nonneg _) spacing_pos.le two_ne_zero).1 h1

/-- Lattice points at approximately the distance `s` are neighbours. -/
theorem nb_of_near {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : |‖lp α o m' - lp α o m‖ - spacing| ≤ 1 / 4) :
    ‖lp α o m' - lp α o m‖ = spacing := by
  refine dist_of_Nq ?_
  have h1 := norm_lp_sub α o m' m
  have hs := spacing_bds
  obtain ⟨a, b⟩ := abs_le.1 h
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ spacing - 1 / 4) (by linarith : spacing - 1 / 4 ≤ ‖lp α o m' - lp α o m‖) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖lp α o m' - lp α o m‖ ≤ spacing + 1 / 4) 2
  rw [h1] at h3 h4
  have k1 : (0 : ℝ) < Nq (m' - m) := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg spacing, mul_nonneg (sq_nonneg spacing) (neg_nonneg.2 hc)]
  have k2 : (Nq (m' - m) : ℝ) < 2 := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg spacing)]
  have k1' : 0 < Nq (m' - m) := by exact_mod_cast k1
  have k2' : Nq (m' - m) < 2 := by exact_mod_cast k2
  omega

/-- The cosine of the angle at `p` between `w` and `p'`. -/
def cosA (p w p' : ℂ) : ℝ := ⟪w - p, p' - p⟫_ℝ / (‖w - p‖ * ‖p' - p‖)

theorem cosA_mem (p w p' : ℂ) : cosA p w p' ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_div_norm_mul_norm_le_one (w - p) (p' - p)
  exact abs_le.1 h

theorem cosA_dir {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} (h : ‖lp α o m' - lp α o m‖ = spacing) (w : ℂ) {k : ℕ}
    (hk : (((m' - m).1 : ℂ) + ((m' - m).2 : ℂ) * tau) = tau ^ k) :
    cosA (lp α o m) w (lp α o m') = (conj (tau ^ k) * fr α o m w).re / ‖w - lp α o m‖ := by
  have e : lp α o m' - lp α o m = Complex.exp (α * Complex.I) * (spacing * tau ^ k) := by
    rw [← hk]; unfold lp g1 g2; simp; ring
  have hs := spacing_pos
  rw [cosA, h]
  have e2 : ⟪w - lp α o m, lp α o m' - lp α o m⟫_ℝ = spacing * (conj (tau ^ k) * fr α o m w).re := by
    change ((lp α o m' - lp α o m) * conj (w - lp α o m)).re = _
    rw [e, fr]
    have e3 : Complex.exp (α * Complex.I) * (spacing * tau ^ k) * conj (w - lp α o m) =
        spacing * conj (conj (tau ^ k) * (Complex.exp (-(α * Complex.I)) * (w - lp α o m))) := by
      simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I]
      rw [mul_neg, neg_neg]; ring
    rw [e3, Complex.re_ofReal_mul, Complex.conj_re]
  rw [e2]
  by_cases h0 : ‖w - lp α o m‖ = 0
  · rw [h0]; simp
  · field_simp

theorem conj_pow_mul (k : ℕ) : tau ^ k * conj (tau ^ k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_tau']; simp

/-- **The lattice potential in terms of a neighbour.** -/
theorem latZ_nb {α : ℝ} {o : ℂ} {m m' : ℤ × ℤ} {w : ℂ} (h : ‖lp α o m' - lp α o m‖ = spacing)
    (h0 : 0 < ‖w - lp α o m‖) (hs : ‖w - lp α o m‖ < spacing) :
    latZ α o w = Hc ‖w - lp α o m‖ (cosA (lp α o m) w (lp α o m')) - vertexValue := by
  obtain ⟨k, hk⟩ := nb_dir (Nq_of_dist h)
  rw [latZ_fr h0 hs, cosA_dir h w hk]
  congr 1
  set z := conj (tau ^ k) * fr α o m w with hz
  have hn : ‖z‖ = ‖w - lp α o m‖ := by
    rw [hz, norm_mul, Complex.norm_conj, norm_pow, norm_tau', one_pow, one_mul, norm_fr]
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact h0)
  have e : fr α o m w = tau ^ k * z := by rw [hz, ← mul_assoc, conj_pow_mul, one_mul]
  rw [e, (theta_pow k (not_lattice hz0 (by rw [hn]; exact hs))).2, theta_eq_Hc hz0 (by rw [hn]; exact hs), hn]

set_option maxHeartbeats 1000000 in
/-- Some neighbour makes an angle `≤ π/6`. -/
theorem exists_nb (α : ℝ) (o : ℂ) (m : ℤ × ℤ) {w : ℂ} (h0 : 0 < ‖w - lp α o m‖) :
    ∃ m', ‖lp α o m' - lp α o m‖ = spacing ∧ √3 / 2 ≤ cosA (lp α o m) w (lp α o m') := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 := tau_sq
  have ht3 : tau ^ 3 = -1 := by linear_combination (tau + 1) * tau_sq
  set z := fr α o m w with hz
  have hn : ‖z‖ = ‖w - lp α o m‖ := norm_fr _ _ _ _
  set a := z.re with ha
  set b := z.re / 2 + √3 / 2 * z.im with hb
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- a neighbour with large projection gives the claim
  have fin : ∀ (d : ℤ × ℤ) (k : ℕ) (x : ℝ), Nq d = 1 → ((d.1 : ℂ) + (d.2 : ℂ) * tau) = tau ^ k →
      (conj (tau ^ k) * z).re = x → 0 ≤ x → 3 / 4 * ‖z‖ ^ 2 ≤ x ^ 2 →
      ∃ m', ‖lp α o m' - lp α o m‖ = spacing ∧ √3 / 2 ≤ cosA (lp α o m) w (lp α o m') := by
    intro d k x hd hk hx hx0 hx2
    have e : m + d - m = d := by ring
    have h := dist_of_Nq (α := α) (o := o) (m := m) (m' := m + d) (by rw [e]; exact hd)
    refine ⟨m + d, h, ?_⟩
    rw [cosA_dir h w (k := k) (by rw [e]; exact hk), hx, le_div_iff₀ h0, ← hn]
    refine abs_le_of_sq_le_sq' ?_ hx0 |>.2
    rw [mul_pow, div_pow, h3]; linarith
  have tr : tau.re = 1 / 2 := rfl
  have ti : tau.im = √3 / 2 := rfl
  have key : b ^ 2 + a ^ 2 - a * b = 3 / 4 * ‖z‖ ^ 2 := by
    rw [← hsq, hb, ha]; linear_combination (z.im ^ 2 / 4) * h3
  have k0 : (conj (tau ^ 0) * z).re = a := by simp [ha]
  have k1 : (conj (tau ^ 1) * z).re = b := by
    rw [pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im, tr, ti, hb]; ring
  have k2 : (conj (tau ^ 2) * z).re = b - a := by
    rw [h2, map_sub, map_one, sub_mul, one_mul, Complex.sub_re]; rw [pow_one] at k1; rw [k1]
  have k3 : (conj (tau ^ 3) * z).re = -a := by rw [ht3]; simp [ha]
  have k4 : (conj (tau ^ 4) * z).re = -b := by
    rw [show tau ^ 4 = -tau ^ 1 by rw [show tau ^ 4 = tau ^ 3 * tau by ring, ht3]; ring, map_neg, neg_mul, Complex.neg_re, k1]
  have k5 : (conj (tau ^ 5) * z).re = a - b := by
    rw [show tau ^ 5 = -tau ^ 2 by rw [show tau ^ 5 = tau ^ 3 * tau ^ 2 by ring, ht3]; ring, map_neg, neg_mul, Complex.neg_re, k2]
    ring
  have f0 := fin (1, 0) 0 a (by decide) (by simp) k0
  have f1 := fin (0, 1) 1 b (by decide) (by simp) k1
  have f2 := fin (-1, 1) 2 (b - a) (by decide) (by rw [h2]; push_cast; ring) k2
  have f3 := fin (-1, 0) 3 (-a) (by decide) (by rw [ht3]; push_cast; ring) k3
  have f4 := fin (0, -1) 4 (-b) (by decide) (by rw [show tau ^ 4 = tau ^ 3 * tau by ring, ht3]; push_cast; ring) k4
  have f5 := fin (1, -1) 5 (a - b) (by decide) (by rw [show tau ^ 5 = tau ^ 3 * tau ^ 2 by ring, ht3, h2]; push_cast; ring) k5
  -- the largest of the three projections
  by_cases c1 : 0 ≤ a * (b - a)
  · rcases le_total 0 b with hb0 | hb0
    · exact f1 hb0 (by nlinarith)
    · exact f4 (by linarith) (by nlinarith)
  · push Not at c1
    by_cases c2 : 0 ≤ b * (a - b)
    · rcases le_total 0 a with hb0 | hb0
      · exact f0 hb0 (by nlinarith)
      · exact f3 (by linarith) (by nlinarith)
    · push Not at c2
      have c3 : a * b ≤ 0 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos_of_neg_of_neg c1 c2, sq_nonneg (a - b)]
      rcases le_total a b with hb0 | hb0
      · exact f2 (by linarith) (by nlinarith)
      · exact f5 (by linarith) (by nlinarith)

theorem inner_dist (p w p' : ℂ) : ⟪w - p, p' - p⟫_ℝ = (‖w - p‖ ^ 2 + ‖p' - p‖ ^ 2 - ‖w - p'‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real (w - p) (p' - p)
  rw [show w - p - (p' - p) = w - p' by ring] at h; linarith

/-- The law of cosines as a function. -/
def Cs (r d e : ℝ) : ℝ := (r ^ 2 + d ^ 2 - e ^ 2) / 2 / (r * d)

theorem cosA_eq (p w p' : ℂ) : cosA p w p' = Cs ‖w - p‖ ‖p' - p‖ ‖w - p'‖ := by rw [cosA, inner_dist]; rfl

theorem Cs_uc {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∀ r r' d d' e e' : ℝ, r ∈ Icc (1 / 100 : ℝ) 1 → r' ∈ Icc (1 / 100 : ℝ) 1 →
    d ∈ Icc (1 / 2 : ℝ) 2 → d' ∈ Icc (1 / 2 : ℝ) 2 → e ∈ Icc (0 : ℝ) 4 → e' ∈ Icc (0 : ℝ) 4 →
    |r - r'| ≤ κ → |d - d'| ≤ κ → |e - e'| ≤ κ → |Cs r d e - Cs r' d' e'| < η := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => Cs p.1 p.2.1 p.2.2) (Icc (1 / 100) 1 ×ˢ Icc (1 / 2) 2 ×ˢ Icc 0 4) := by
    unfold Cs
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro ⟨r, d, e⟩ ⟨hr, hd, -⟩
    have h1 : 0 < r := by linarith [hr.1]
    have h2 : 0 < d := by linarith [hd.1]
    exact (mul_pos h1 h2).ne'
  have hu := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hc
  obtain ⟨κ, hκ, h⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  refine ⟨κ / 2, by positivity, fun r r' d d' e e' hr hr' hd hd' he he' h1 h2 h3 => ?_⟩
  have := h (r, d, e) ⟨hr, hd, he⟩ (r', d', e') ⟨hr', hd', he'⟩ (by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith)))
  rwa [Real.dist_eq] at this

end Paper3.SqrtLimit.X.ExcAux
