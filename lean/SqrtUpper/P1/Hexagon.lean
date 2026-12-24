import SqrtUpper.Statements

/-!
# Tools for the atlas: the hexagons of the triangular lattice

In unit coordinates (Chandler's `referenceHexagon`, spacing `s`, lattice `s(k + lτ)`):
* `‖w‖ ≤ (4/5)s` on the hexagon;
* the translates `s(k + lτ) + 𝓗` cover `ℂ` (a nearest lattice point is a Voronoi centre);
* two distinct translates meet only on the six side lines.
Then the same for `hexAt A p` with `p = ρ(k + lτ)`.
-/

noncomputable section

open Real Complex
open scoped ComplexConjugate

namespace Paper3.SqrtUpper.P1

open SphericalLogEnergy SphericalLogEnergy.Triangular

theorem spacing_pos' : 0 < spacing := by unfold spacing; positivity

theorem sqrt3_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

theorem tau_re' : tau.re = 1 / 2 := rfl
theorem tau_im' : tau.im = √3 / 2 := rfl

theorem latU_re (k l : ℤ) : ((spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau)).re = spacing * (k + l / 2) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, tau_re', tau_im']
  ring

theorem latU_im (k l : ℤ) : ((spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau)).im = spacing * (l * √3 / 2) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, tau_re', tau_im']
  ring

theorem mem_refHex {w : ℂ} : w ∈ referenceHexagon ↔
    |w.re| ≤ spacing / 2 ∧ |w.re + √3 * w.im| ≤ spacing ∧ |w.re - √3 * w.im| ≤ spacing := Iff.rfl

theorem norm_le_of_mem_refHex {w : ℂ} (hw : w ∈ referenceHexagon) : ‖w‖ ≤ 4 / 5 * spacing := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hs := spacing_pos'
  have h3' := sqrt3_sq
  rw [abs_le] at h1 h2 h3
  have hy : (√3 * w.im) ^ 2 ≤ spacing ^ 2 := by nlinarith
  have hsq : ‖w‖ ^ 2 ≤ (4 / 5 * spacing) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [mul_pow, h3'] at hy
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- `‖w − s(k + lτ)‖²` in coordinates. -/
theorem normSq_sub_lat (w : ℂ) (k l : ℤ) :
    ‖w - (spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau)‖ ^ 2 =
      (w.re - spacing * (k + l / 2)) ^ 2 + (w.im - spacing * (l * √3 / 2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, latU_re, latU_im]
  ring

/-- Every point lies in a lattice translate of the reference hexagon. -/
theorem exists_mem_refHex (w : ℂ) :
    ∃ k l : ℤ, w - (spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau) ∈ referenceHexagon := by
  classical
  have hs : 0 < spacing := spacing_pos'
  have h3 := sqrt3_sq
  let g : ℤ × ℤ → ℝ := fun q => ‖w - (spacing : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * tau)‖ ^ 2
  set M : ℤ := ⌈3 * ‖w‖ / spacing⌉
  let B : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  have hB : ∀ q : ℤ × ℤ, g q ≤ g (0, 0) → q ∈ B := by
    intro q hq
    have hq' : ‖(spacing : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * tau)‖ ≤ 2 * ‖w‖ := by
      have e1 : ‖w - (spacing : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * tau)‖ ≤ ‖w‖ := by
        have : g (0, 0) = ‖w‖ ^ 2 := by simp [g]
        rw [this] at hq
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hq
      calc _ = ‖w - (w - (spacing : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * tau))‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - (spacing : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * tau)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖w‖ := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq' 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, latU_re, latU_im] at hsq
    have e : spacing * (q.1 + q.2 / 2) * (spacing * (q.1 + q.2 / 2)) + spacing * (q.2 * √3 / 2) * (spacing * (q.2 * √3 / 2))
        = spacing ^ 2 * ((q.1 : ℝ) ^ 2 + q.1 * q.2 + (q.2 : ℝ) ^ 2) := by
      linear_combination (spacing ^ 2 * (q.2 : ℝ) ^ 2 / 4) * h3
    rw [e] at hsq
    have hn : 0 ≤ 3 * ‖w‖ := by positivity
    have hk : ((q.1 : ℝ) * spacing) ^ 2 ≤ (3 * ‖w‖) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg spacing) (sq_nonneg ((q.2 : ℝ) + q.1 / 2))]
    have hl : ((q.2 : ℝ) * spacing) ^ 2 ≤ (3 * ‖w‖) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg spacing) (sq_nonneg ((q.1 : ℝ) + q.2 / 2))]
    have hk' := abs_le_of_sq_le_sq hk hn
    have hl' := abs_le_of_sq_le_sq hl hn
    rw [abs_mul, abs_of_pos hs, ← le_div_iff₀ hs] at hk' hl'
    have hc := Int.le_ceil (3 * ‖w‖ / spacing)
    simp only [B, Finset.mem_product, Finset.mem_Icc]
    have e1 : |(q.1 : ℝ)| ≤ (M : ℝ) := hk'.trans hc
    have e2 : |(q.2 : ℝ)| ≤ (M : ℝ) := hl'.trans hc
    rw [abs_le] at e1 e2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> [skip; skip; skip; skip] <;>
      first | exact_mod_cast e1.1 | exact_mod_cast e1.2 | exact_mod_cast e2.1 | exact_mod_cast e2.2
  have h0B : ((0 : ℤ), (0 : ℤ)) ∈ B := hB _ le_rfl
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image B g ⟨_, h0B⟩
  have hglob : ∀ q, g q₀ ≤ g q := by
    intro q
    by_cases hq : g q ≤ g (0, 0)
    · exact hmin q (hB q hq)
    · exact (hmin _ h0B).trans (le_of_not_ge hq)
  refine ⟨q₀.1, q₀.2, ?_⟩
  set X := w.re - spacing * (q₀.1 + q₀.2 / 2)
  set Y := w.im - spacing * (q₀.2 * √3 / 2)
  have hg : ∀ a b : ℤ, X ^ 2 + Y ^ 2 ≤
      (X - spacing * (a + b / 2)) ^ 2 + (Y - spacing * (b * √3 / 2)) ^ 2 := by
    intro a b
    have := hglob (q₀.1 + a, q₀.2 + b)
    simp only [g] at this
    rw [normSq_sub_lat, normSq_sub_lat] at this
    push_cast at this
    convert this using 2 <;> ring
  have e1 := hg 1 0
  have e2 := hg (-1) 0
  have e3 := hg 0 1
  have e4 := hg 0 (-1)
  have e5 := hg 1 (-1)
  have e6 := hg (-1) 1
  push_cast at e1 e2 e3 e4 e5 e6
  have f1 : 0 ≤ spacing * (spacing - 2 * X) := by linear_combination e1
  have f2 : 0 ≤ spacing * (spacing + 2 * X) := by linear_combination e2
  have f3 : 0 ≤ spacing * (spacing - X - √3 * Y) := by linear_combination e3 + (spacing ^ 2 / 4) * h3
  have f4 : 0 ≤ spacing * (spacing + X + √3 * Y) := by linear_combination e4 + (spacing ^ 2 / 4) * h3
  have f5 : 0 ≤ spacing * (spacing - X + √3 * Y) := by linear_combination e5 + (spacing ^ 2 / 4) * h3
  have f6 : 0 ≤ spacing * (spacing + X - √3 * Y) := by linear_combination e6 + (spacing ^ 2 / 4) * h3
  replace f1 := (mul_nonneg_iff_of_pos_left hs).mp f1
  replace f2 := (mul_nonneg_iff_of_pos_left hs).mp f2
  replace f3 := (mul_nonneg_iff_of_pos_left hs).mp f3
  replace f4 := (mul_nonneg_iff_of_pos_left hs).mp f4
  replace f5 := (mul_nonneg_iff_of_pos_left hs).mp f5
  replace f6 := (mul_nonneg_iff_of_pos_left hs).mp f6
  rw [mem_refHex, sub_re, sub_im, latU_re, latU_im]
  change |X| ≤ spacing / 2 ∧ |X + √3 * Y| ≤ spacing ∧ |X - √3 * Y| ≤ spacing
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- The six unit outer normals of the reference hexagon. -/
def nrm : Fin 6 → ℂ := ![1, -1, tau, -tau, conj tau, -conj tau]

theorem norm_nrm (j : Fin 6) : ‖nrm j‖ = 1 := by
  have ht : ‖tau‖ = 1 := by rw [tau_eq, Complex.norm_exp_ofReal_mul_I]
  fin_cases j <;> simp [nrm, ht]

/-- Two distinct lattice translates of the reference hexagon meet only on the side lines
`⟨w, n⟩ = s/2`. -/
theorem refHex_inter {w : ℂ} (hw : w ∈ referenceHexagon) {k l : ℤ}
    (hw' : w - (spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau) ∈ referenceHexagon)
    (hkl : ¬ (k = 0 ∧ l = 0)) : ∃ j : Fin 6, (w * conj (nrm j)).re = spacing / 2 := by
  by_contra hne
  push Not at hne
  have hs := spacing_pos'
  have h3 := sqrt3_sq
  have n0 := hne 0
  have n1 := hne 1
  have n2 := hne 2
  have n3 := hne 3
  have n4 := hne 4
  have n5 := hne 5
  simp only [nrm, Matrix.cons_val] at n0 n1 n2 n3 n4 n5
  simp at n0 n1 n2 n3 n4 n5
  rw [tau_re', tau_im'] at n2 n3 n4 n5
  rw [mem_refHex] at hw hw'
  rw [sub_re, sub_im, latU_re, latU_im] at hw'
  obtain ⟨a1, a2, a3⟩ := hw
  obtain ⟨b1, b2, b3⟩ := hw'
  rw [abs_le] at a1 a2 a3 b1 b2 b3
  set X := w.re
  set Y := w.im
  have c1 : X < spacing / 2 := lt_of_le_of_ne a1.2 n0
  have c2 : -(spacing / 2) < X := by
    rcases lt_or_eq_of_le a1.1 with h | h
    · exact h
    · exact absurd (by linarith) n1
  have c3 : X + √3 * Y < spacing := lt_of_le_of_ne a2.2 (fun h => n2 (by linarith))
  have c4 : -spacing < X + √3 * Y := by
    rcases lt_or_eq_of_le a2.1 with h | h
    · exact h
    · exact absurd (by linarith) n3
  have c5 : X - √3 * Y < spacing := lt_of_le_of_ne a3.2 (fun h => n4 (by linarith))
  have c6 : -spacing < X - √3 * Y := by
    rcases lt_or_eq_of_le a3.1 with h | h
    · exact h
    · exact absurd (by linarith) n5
  have e2 : X - spacing * (k + l / 2) + √3 * (Y - spacing * (l * √3 / 2)) =
      X + √3 * Y - spacing * (k + 2 * l) := by linear_combination (-(spacing * l / 2)) * h3
  have e3 : X - spacing * (k + l / 2) - √3 * (Y - spacing * (l * √3 / 2)) =
      X - √3 * Y - spacing * (k - l) := by linear_combination (spacing * l / 2) * h3
  rw [e2] at b2
  rw [e3] at b3
  have i1 : spacing * ((2 * k + l : ℤ) : ℝ) < spacing * 2 := by push_cast; linarith
  have i2 : spacing * (-2) < spacing * ((2 * k + l : ℤ) : ℝ) := by push_cast; linarith
  have i3 : spacing * ((k + 2 * l : ℤ) : ℝ) < spacing * 2 := by push_cast; linarith
  have i4 : spacing * (-2) < spacing * ((k + 2 * l : ℤ) : ℝ) := by push_cast; linarith
  have i5 : spacing * ((k - l : ℤ) : ℝ) < spacing * 2 := by push_cast; linarith
  have i6 : spacing * (-2) < spacing * ((k - l : ℤ) : ℝ) := by push_cast; linarith
  have j1 := lt_of_mul_lt_mul_left i1 hs.le
  have j2 := lt_of_mul_lt_mul_left i2 hs.le
  have j3 := lt_of_mul_lt_mul_left i3 hs.le
  have j4 := lt_of_mul_lt_mul_left i4 hs.le
  have j5 := lt_of_mul_lt_mul_left i5 hs.le
  have j6 := lt_of_mul_lt_mul_left i6 hs.le
  have k1 : 2 * k + l < 2 := by exact_mod_cast j1
  have k2 : -2 < 2 * k + l := by exact_mod_cast j2
  have k3 : k + 2 * l < 2 := by exact_mod_cast j3
  have k4 : -2 < k + 2 * l := by exact_mod_cast j4
  have k5 : k - l < 2 := by exact_mod_cast j5
  have k6 : -2 < k - l := by exact_mod_cast j6
  exact hkl (by omega)

/-! ## Scaled hexagons -/

theorem rhoOf_eq {A : ℝ} (hA : 0 ≤ A) : rhoOf A = √A * spacing := by
  rw [rhoOf, spacing, ← Real.sqrt_mul hA]; congr 1; ring

theorem rhoOf_pos {A : ℝ} (hA : 0 < A) : 0 < rhoOf A := by
  rw [rhoOf_eq hA.le]; exact mul_pos (sqrt_pos.mpr hA) spacing_pos'

/-- The lattice point `ρ(k + lτ)`. -/
def latPt (A : ℝ) (k l : ℤ) : ℂ := (rhoOf A : ℂ) * ((k : ℂ) + (l : ℂ) * tau)

theorem latPt_div {A : ℝ} (hA : 0 < A) (k l : ℤ) :
    latPt A k l / (√A : ℂ) = (spacing : ℂ) * ((k : ℂ) + (l : ℂ) * tau) := by
  have h : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  rw [latPt, rhoOf_eq hA.le, div_eq_iff h]; push_cast; ring

theorem norm_sub_le_of_mem_hexAt {A : ℝ} (hA : 0 < A) {p z : ℂ} (hz : z ∈ hexAt A p) :
    ‖z - p‖ ≤ 4 / 5 * rhoOf A := by
  have h := norm_le_of_mem_refHex hz
  have hs : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  have e : z - p = (√A : ℂ) * ((z - p) / (√A : ℂ)) := by field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), rhoOf_eq hA.le]
  nlinarith [sqrt_nonneg A]

theorem exists_hexAt {A : ℝ} (hA : 0 < A) (z : ℂ) : ∃ k l : ℤ, z ∈ hexAt A (latPt A k l) := by
  obtain ⟨k, l, h⟩ := exists_mem_refHex (z / (√A : ℂ))
  refine ⟨k, l, ?_⟩
  show (z - latPt A k l) / (√A : ℂ) ∈ referenceHexagon
  rw [sub_div, latPt_div hA]; exact h

theorem hexAt_inter {A : ℝ} (hA : 0 < A) {k l k' l' : ℤ} {z : ℂ}
    (hz : z ∈ hexAt A (latPt A k l)) (hz' : z ∈ hexAt A (latPt A k' l'))
    (hne : ¬ (k = k' ∧ l = l')) :
    ∃ j : Fin 6, ∃ t : ℝ, |t| ≤ 4 / 5 * rhoOf A ∧
      z = latPt A k l + ((rhoOf A / 2 : ℝ) : ℂ) * nrm j + (t : ℂ) * (I * nrm j) := by
  set w := (z - latPt A k l) / (√A : ℂ)
  have hw : w ∈ referenceHexagon := hz
  have hw' : w - (spacing : ℂ) * (((k' - k : ℤ) : ℂ) + ((l' - l : ℤ) : ℂ) * tau) ∈
      referenceHexagon := by
    have : w - (spacing : ℂ) * (((k' - k : ℤ) : ℂ) + ((l' - l : ℤ) : ℂ) * tau) =
        (z - latPt A k' l') / (√A : ℂ) := by
      simp only [w, sub_div, latPt_div hA]; push_cast; ring
    rw [this]; exact hz'
  obtain ⟨j, hj⟩ := refHex_inter hw hw' (by omega)
  have hsA : (√A : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hA).ne'
  have hn := norm_nrm j
  have hnn : nrm j * conj (nrm j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  refine ⟨j, √A * (w * conj (nrm j)).im, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), rhoOf_eq hA.le]
    have h1 : |(w * conj (nrm j)).im| ≤ ‖w‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, hn, mul_one]
    have h2 := norm_le_of_mem_refHex hw
    nlinarith [sqrt_nonneg A]
  · have e1 : w = (w * conj (nrm j)) * nrm j := by
      rw [mul_assoc, mul_comm (conj _), hnn, mul_one]
    have e2 : w * conj (nrm j) = ((spacing / 2 : ℝ) : ℂ) + ((w * conj (nrm j)).im : ℂ) * I := by
      apply Complex.ext <;> simp [hj]
    have e3 : z = latPt A k l + (√A : ℂ) * w := by simp only [w]; field_simp; ring
    rw [e3]
    conv_lhs => rw [e1, e2]
    rw [rhoOf_eq hA.le]; push_cast; ring

end Paper3.SqrtUpper.P1
