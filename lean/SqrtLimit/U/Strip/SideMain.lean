import SqrtLimit.U.Strip.SideCover
import SqrtLimit.U.Strip.Strain
import SqrtUpper.NodeW

/-!
# Strips, part 11: one side of a strip

`side_prop`: the packing on the right of the copies of a block, with constants in front of `h(m)` and `m^{-4} R^{-1/2}` that
depend on `s₀` only. The left side follows by the rotation `flipF`.
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.StripAux

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

/-- What one side delivers: a packing of the region `x ≥ Xr − ρ`, the set `Def` of the points that are left over, and
the bounds. `Y i = Y0 + iℓ` is the beginning of the segment `i`. -/
structure SideOut (A : ℝ) (F G : Frame) (s₀ W T ℓ Y0 Xr : ℝ) (J : ℕ) (a o : ℕ → ℂ) (bad : ℕ → Prop)
    (pk : CellPacking A) (Def : Set Point) : Prop where
  s_le : ∀ j, (pk.chart j).s ≤ s₀
  /-- the cells of the segment lattices, and the others -/
  kind : ∀ j, (∃ i < J, ¬ bad i ∧ ∃ q, IsLat A q ∧ Xr ≤ (o i + a i * q).re ∧ ∀ P ∈ (pk.chart j).image, ∃ Z : ℂ,
      conj (a i) * (Z - o i) ∈ hexAt A q ∧ (P : Space) = wallChart F Z ∧ |Z.re| ≤ 1 / 50 ∧ |Z.im| ≤ 1 / 50 ∧
      Y0 + i * ℓ + 4 * rhoOf A < Z.im ∧ Z.im < Y0 + i * ℓ + ℓ - 4 * rhoOf A) ∨
    ∀ P ∈ (pk.chart j).image, ∃ Z : ℂ, |Z.re| ≤ 1 / 50 ∧ |Z.im| ≤ 1 / 50 ∧ (P : Space) = wallChart F Z ∧
      Xr + 3 * rhoOf A ≤ Z.re
  pos : ∀ j, ∀ P ∈ (pk.chart j).image, ∃ Z : ℂ, |Z.re| ≤ 1 / 50 ∧ |Z.im| ≤ 1 / 50 ∧ (P : Space) = wallChart F Z ∧
      Xr - rhoOf A ≤ Z.re
  cells_in : ∀ j, (pk.chart j).image ⊆ tube F (W - 5 * rhoOf A) (5 * rhoOf A) (T - 5 * rhoOf A) ∨
    ∃ p z, 5 * rhoOf A ≤ z.im ∧ z.im ≤ T - 5 * rhoOf A ∧ 0 < z.re ∧ z.re ≤ W ∧ CentreAt A F G p z ∧
      (pk.chart j).image = latCell A G p
  complete : ∀ p z, CentreAt A F G p z → W - 5 * rhoOf A ≤ z.re → z.re ≤ W →
    10 * rhoOf A ≤ z.im → z.im ≤ T - 10 * rhoOf A → ∃ j, (pk.chart j).image = latCell A G p
  cover : ∀ (Z : ℂ) (P : Point), Xr - 2 * rhoOf A ≤ Z.re → Z.re ≤ W - 2 * rhoOf A → 0 ≤ Z.im → Z.im ≤ T →
    (P : Space) = wallChart F Z → P ∈ Def ∨ (∃ j, P ∈ (pk.chart j).image) ∨
      ∃ i < J, ¬ bad i ∧ (Y0 + i * ℓ + 4 * rhoOf A < Z.im ∧ Z.im < Y0 + i * ℓ + ℓ - 4 * rhoOf A) ∧
        ∃ q, IsLat A q ∧ (o i + a i * q).re < Xr ∧ conj (a i) * (Z - o i) ∈ hexAt A q

namespace Side

variable {C₃ C₄ s₀ : ℝ} (S : Side C₃ C₄ s₀)

/-- The packing of a `Side`. -/
theorem exists_out (hr : 36 * S.r ^ 2 ≤ s₀) : ∃ pk : CellPacking S.A,
    SideOut S.A S.F S.G s₀ S.W S.T S.ℓ S.Y0 S.Xr S.J S.a S.o S.bad pk
      (S.im {Z | Z ∈ S.DefOut ∨ ∃ i, Z ∈ S.SegDef i}) ∧
    ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤ S.T / S.ρ * (202176 * C₄ ^ 2 * hRS S.m + 31736 * S.r ^ 4 / S.m) +
      2352 * S.r ^ 3 * (S.W / S.ρ) * (2 * (S.T / S.ρ) + 42) := by
  obtain ⟨pk, h1, h2, h3⟩ := exists_packing_keep S.atlas S.hA S.Keep
  have hbx : ∀ Z ∈ S.Box, |Z.re| ≤ 1 / 50 ∧ |Z.im| ≤ 1 / 50 := fun Z hZ =>
    ⟨by linarith [hZ.1, S.r2_le], by linarith [hZ.2, S.r_le]⟩
  refine ⟨pk, ⟨fun j => ?_, fun j => ?_, fun j P hP => ?_, fun j => ?_, fun p z hc a1 a2 a3 a4 => ?_,
    fun Z P a1 a2 a3 a4 hP => ?_⟩, h3.trans S.strain_sum⟩
  · obtain ⟨κ, p, hadm, hk, hs, him⟩ := h1 j
    rw [hs]; exact S.s_le hr hadm
  · obtain ⟨κ, p, hadm, hk, hs, him⟩ := h1 j
    rw [him]
    rcases κ with i | κ
    · refine Or.inl ⟨i.1, i.1.isLt, i.2, p, hadm.1, hk, fun P hP => ?_⟩
      obtain ⟨Z, b1, b2⟩ := S.win_image hadm hP
      have hD := S.win_cell hadm b1
      have hb := hbx Z (S.Dom_box (Sum.inl i) hD)
      exact ⟨Z, b1, b2, hb.1, hb.2, hD.2.1.1, hD.2.1.2⟩
    · refine Or.inr fun P hP => ?_
      obtain ⟨Z, hZ, b1, b2, b3⟩ := S.keep_pos hadm hk hP
      rcases b3 with ⟨i, hi⟩ | b3
      · exact absurd hi (by simp)
      · exact ⟨Z, (hbx Z hZ).1, (hbx Z hZ).2, b1, b3⟩
  · obtain ⟨κ, p, hadm, hk, hs, him⟩ := h1 j
    rw [him] at hP
    obtain ⟨Z, hZ, b1, b2, b3⟩ := S.keep_pos hadm hk hP
    exact ⟨Z, (hbx Z hZ).1, (hbx Z hZ).2, b1, b2⟩
  · obtain ⟨κ, p, hadm, hk, hs, him⟩ := h1 j
    rw [him]; exact S.keep_in hadm hk
  · obtain ⟨b1, b2, b3⟩ := S.complete hc a1 a2 a3 a4
    obtain ⟨j, hj⟩ := h2 _ _ b1 b2
    exact ⟨j, hj.trans b3⟩
  · rcases S.coverage a1 a2 a3 a4 hP with h | ⟨κ, p, b1, b2, b3⟩ | ⟨i, b1, b2⟩
    · exact Or.inl ⟨Z, h, hP⟩
    · obtain ⟨j, hj⟩ := h2 κ p b1 b2
      exact Or.inr (Or.inl ⟨j, by rw [hj]; exact b3⟩)
    · exact Or.inr (Or.inr ⟨i.1, i.1.isLt, i.2, b1, b2⟩)

end Side

/-- The number of bad segments. -/
def nbad (bad : ℕ → Prop) (J : ℕ) : ℝ := by classical exact ((Finset.univ.filter fun i : Fin J => bad i).card : ℝ)

theorem nbad_nonneg (bad : ℕ → Prop) (J : ℕ) : 0 ≤ nbad bad J := by unfold nbad; positivity

/-! ## The choice of the constants -/

theorem exists_r {s₁ m κ w : ℝ} (h1 : 0 < s₁) (hm : 0 < m) (hκ : 0 < κ) (hw : 0 < w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 100 ∧ r ≤ m / 200 ∧ 36 * r ≤ s₁ ∧ 100000 * r ≤ κ * m ∧ 10000 * w * r ≤ κ := by
  obtain ⟨r, h0, h⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ min (1 / 100) (min (m / 200) (min (s₁ / 36) (min (κ * m / 100000) (κ / (10000 * w))))) :=
    ⟨_, lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), le_rfl⟩
  simp only [le_min_iff] at h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  rw [le_div_iff₀ (by positivity)] at a5
  exact ⟨r, h0, a1, a2, by linarith, by linarith, by linarith⟩

theorem exists_eta {r w K K₂ q : ℝ} (hr : 0 < r) (hw : 0 < w) (hK : 0 < K) (hK₂ : 0 < K₂) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r / 100 ∧ (w + 20) * η ≤ r ^ 2 ∧ K * η ≤ 1 / 100 ∧ K₂ * η ≤ q := by
  obtain ⟨η, h0, h⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ min (r / 100) (min (r ^ 2 / (w + 20)) (min (1 / 100 / K) (q / K₂))) :=
    ⟨_, lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))), le_rfl⟩
  simp only [le_min_iff] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  rw [le_div_iff₀ (by positivity)] at a2 a3 a4
  exact ⟨η, h0, a1, by linarith, by linarith, by linarith⟩

theorem rect_bounds {ρ m r w η Xr Y0 T ℓ : ℝ} {i J : ℕ} {z : ℂ} (hρ : 0 < ρ) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hη1 : η ≤ r / 100) (hT : T ≤ 8 * η) (hℓ : 0 ≤ ℓ) (hY0 : 10 * ρ ≤ Y0) (hYe : Y0 + J * ℓ ≤ T - 10 * ρ)
    (hXw : |Xr| + 100 * (ρ / m) ≤ w * ρ) (hwρ : w * ρ ≤ r ^ 2) (hi : i < J)
    (hz : z ∈ wallRect (100 * (ρ / (7 / 5 * m))) (ℓ - 10 * ρ)) :
    |(z + (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I)).re| ≤ r ^ 2 ∧
      |(z + (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I)).im| ≤ r := by
  obtain ⟨h1, h2, h3⟩ := hz
  have e1 : 100 * (ρ / (7 / 5 * m)) = 500 / 7 * (ρ / m) := by field_simp; ring
  rw [e1] at h1 h2 h3
  have e2 : (z + (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I)).re =
      z.re + (Xr + 10 * (ρ / m)) := by simp
  have e3 : (z + (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I)).im =
      z.im + (Y0 + i * ℓ + 5 * ρ) := by simp
  rw [e2, e3]
  have hHp : 0 < ρ / m := by positivity
  have hXa := abs_nonneg Xr
  have hr2 : r ^ 2 ≤ 1 / 100 * r := by nlinarith
  constructor
  · have a1 := abs_add_le z.re (Xr + 10 * (ρ / m))
    have a2 := abs_add_le Xr (10 * (ρ / m))
    rw [abs_of_pos (by positivity : 0 < 10 * (ρ / m))] at a2
    linarith
  · have hiJ : ((i : ℝ) + 1) * ℓ ≤ J * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hℓ
    have hi0 : 0 ≤ (i : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ
    rw [abs_le]; constructor <;> linarith

/-- The small terms: `1/(m e)`, `1/√e ≤ C m^{-4} R^{-1/2}`. -/
theorem small_terms {m R e : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 200) (hR : 16 ≤ R) (he : 14 ≤ e) (he2 : R ≤ 108 / 100 * e) :
    1 / m * (1 / e) ≤ 108 / 100 * (1 / (m ^ 4 * √R)) ∧ 1 / √e ≤ 104 / 100 * (1 / (m ^ 4 * √R)) := by
  have hR0 : 0 < R := by linarith
  have he0 : 0 < e := by linarith
  have hsR : 1 ≤ √R := by rw [Real.one_le_sqrt]; linarith
  have hsR2 : √R * √R = R := Real.mul_self_sqrt hR0.le
  have hh : 1 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have hm4 : 1 / m ≤ 1 / m ^ 4 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := pow_le_pow_of_le_one hm.le (by linarith) (by norm_num : 1 ≤ 4)
    rwa [pow_one] at this
  have etl : 1 / (m ^ 4 * √R) = 1 / m ^ 4 * (1 / √R) := by field_simp
  rw [etl]
  constructor
  · have a1 : 1 / e ≤ 108 / 100 * (1 / √R) := by
      rw [mul_one_div, div_le_div_iff₀ he0 (by positivity)]; nlinarith
    calc 1 / m * (1 / e) ≤ 1 / m ^ 4 * (108 / 100 * (1 / √R)) :=
          mul_le_mul hm4 a1 (by positivity) (by positivity)
      _ = _ := by ring
  · have hse : 0 < √e := sqrt_pos.mpr he0
    have a1 : √R ≤ 104 / 100 * √e := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt he0.le]; linarith
    have a2 : 1 / √e ≤ 104 / 100 * (1 / √R) := by
      rw [mul_one_div, div_le_div_iff₀ hse (by positivity)]; linarith
    have a3 : 1 / √R ≤ 1 / m ^ 4 * (1 / √R) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith

/-- Collecting the covering numbers. -/
theorem cover_arith {m R e K t j b c₂ Q L : ℝ} (hm : 0 < m) (hm1 : m ≤ 1 / 200) (hR : 16 ≤ R) (he : 14 ≤ e)
    (he1 : e ≤ R) (he2 : R ≤ 108 / 100 * e) (hK : 1 ≤ K) (ht : 0 ≤ t) (hj : j * e ≤ t) (hb : 0 ≤ b) (hQ : 0 ≤ Q)
    (hL : 0 ≤ L) {w : ℝ} (hw : 0 ≤ w) :
    j * (144 * e * hRS m + 14 * (1 / m) + 92 * √e) + b * (10 * (1 / m) * e) +
        (t + 2 * K) * (2 * (10 * (1 / m) + 2 * K + 2) / e ^ 2 + 2 / e) + c₂ * (4 * (1 + L)) ≤
      t * ((300 + 2 * K + Q) * (hRS m + 1 / (m ^ 4 * √R))) + (300 + 2 * K + Q) * (b * R / m) +
        (2 * K * ((2 * K + 15) * (1 / (m ^ 4 * √R))) + 4 * c₂ + 98784 * w) * (1 + L) := by
  obtain ⟨t1, t2⟩ := small_terms hm hm1 hR he he2
  have hR0 : 0 < R := by linarith
  have he0 : 0 < e := by linarith
  have hh : 200 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have hh0 : 0 ≤ hRS m := mul_nonneg hm.le (by linarith [Real.log_nonneg (by linarith : 1 ≤ 1 / m)])
  set tl := 1 / (m ^ 4 * √R) with htl
  have htl0 : 0 < tl := by have := sqrt_pos.mpr hR0; positivity
  set H := hRS m
  have b1 : j * (144 * e * H + 14 * (1 / m) + 92 * √e) ≤ t * (144 * H + 112 * tl) := by
    have hse : √e * √e = e := Real.mul_self_sqrt he0.le
    have hse0 : 0 < √e := sqrt_pos.mpr he0
    have e1 : 144 * e * H + 14 * (1 / m) + 92 * √e = e * (144 * H + 14 * (1 / m * (1 / e)) + 92 * (1 / √e)) := by
      have h3 : e * (1 / √e) = √e := by rw [mul_one_div, div_eq_iff hse0.ne', hse]
      have h4 : e * (1 / m * (1 / e)) = 1 / m := by field_simp
      linear_combination (-92) * h3 + (-14) * h4
    rw [e1, ← mul_assoc]
    exact mul_le_mul hj (by linarith) (by positivity) ht
  have b2 : 2 * (10 * (1 / m) + 2 * K + 2) / e ^ 2 + 2 / e ≤ (2 * K + 15) * tl := by
    have hie : 0 < 1 / e := by positivity
    have hie14 : 1 / e ≤ 1 / 14 := one_div_le_one_div_of_le (by norm_num) he
    have c1 : 1 / e ≤ 1 / 200 * (108 / 100 * tl) := by
      have := mul_le_mul_of_nonneg_right hh hie.le
      linarith
    have c2 : 10 * (1 / m) + 2 * K + 2 ≤ (2 * K + 12) * (1 / m) := by nlinarith
    have e1 : 2 * (10 * (1 / m) + 2 * K + 2) / e ^ 2 + 2 / e =
        2 * ((10 * (1 / m) + 2 * K + 2) * (1 / e)) * (1 / e) + 2 * (1 / e) := by field_simp
    rw [e1]
    have c3 : (10 * (1 / m) + 2 * K + 2) * (1 / e) ≤ (2 * K + 12) * (108 / 100 * tl) := by
      refine (mul_le_mul_of_nonneg_right c2 hie.le).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t1 (by positivity)
    have c4 : 2 * ((10 * (1 / m) + 2 * K + 2) * (1 / e)) * (1 / e) ≤ 2 * ((2 * K + 12) * (108 / 100 * tl)) * (1 / 14) :=
      mul_le_mul (by linarith) hie14 hie.le (by positivity)
    have c5 : 0 < K * tl := by positivity
    linarith
  have b3 : b * (10 * (1 / m) * e) ≤ 10 * (b * R / m) := by
    have : 1 / m * e ≤ 1 / m * R := mul_le_mul_of_nonneg_left he1 (by positivity)
    have := mul_le_mul_of_nonneg_left this hb
    calc b * (10 * (1 / m) * e) = 10 * (b * (1 / m * e)) := by ring
      _ ≤ 10 * (b * (1 / m * R)) := by linarith
      _ = _ := by ring
  have b5 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ t + 2 * K)
  have f1 : 0 ≤ (156 + 2 * K + Q) * (t * H) := by positivity
  have f2 : 0 ≤ (173 + Q) * (t * tl) := by positivity
  have f3 : 0 ≤ (290 + 2 * K + Q) * (b * R / m) := by positivity
  have f4 : 0 ≤ (2 * K * ((2 * K + 15) * tl) + 98784 * w) * L := by positivity
  linarith

/-- Collecting the strain. -/
theorem strain_arith {m r κ w t Q K c : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hr4 : 100000 * r ≤ κ * m)
    (hr5 : 10000 * w * r ≤ κ) (hw : 0 ≤ w) (ht : 0 ≤ t) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    t * (Q * hRS m + 31736 * r ^ 4 / m) + 2352 * r ^ 3 * w * (2 * t + 42) ≤
      t * ((300 + 2 * K + Q) * hRS m + κ) + (c + 98784 * w) := by
  have hh0 : 0 ≤ hRS m := mul_nonneg hm.le (by linarith [Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith : 1 ≤ 1 / m)])
  have a1 : r ^ 4 ≤ r := by
    have := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num : 1 ≤ 4); rwa [pow_one] at this
  have a2 : r ^ 3 ≤ r := by
    have := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num : 1 ≤ 3); rwa [pow_one] at this
  have a3 : 31736 * r ^ 4 / m ≤ κ / 2 := by
    rw [div_le_iff₀ hm]; linarith
  have hwr := mul_le_mul_of_nonneg_left a2 hw
  have hκ : 0 ≤ κ := le_trans (by positivity) hr5
  have a4 : 2352 * r ^ 3 * w * 2 ≤ κ / 2 := by linarith
  have a5 : 2352 * r ^ 3 * w * 42 ≤ 98784 * w := by
    have : r ^ 3 ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_left this hw
    linarith
  have b1 := mul_le_mul_of_nonneg_left a3 ht
  have b2 := mul_le_mul_of_nonneg_left a4 ht
  have f1 : 0 ≤ (300 + 2 * K) * (t * hRS m) := by positivity
  linarith

/-- **One side of a strip.** -/
theorem side_prop {s₀ : ℝ} (hs₀ : 0 < s₀) : ∃ C K₀ m₁ : ℝ, 0 ≤ C ∧ 1 ≤ K₀ ∧ 0 < m₁ ∧ m₁ ≤ 1 / 200 ∧
    ∀ m R xb cY κ w : ℝ, 0 < m → m ≤ m₁ → 16 ≤ R → 0 ≤ xb → 0 ≤ cY → 0 < κ → xb + 200 * (1 / m) ≤ w →
    ∃ C₁ η : ℝ, 0 ≤ C₁ ∧ 0 < η ∧ η ≤ 1 / 100 ∧ ∀ N : ℕ, 2 ≤ N → rhoN N < η →
    ∀ (F G : Frame) (T Y0 Xr : ℝ) (J : ℕ) (a o : ℕ → ℂ) (bad : ℕ → Prop), T ≤ 8 * η → ‖F.u - G.u‖ ≤ 2 * η →
      |Xr| ≤ xb * rhoN N → 10 * rhoN N ≤ Y0 → Y0 ≤ cY * rhoN N → Y0 + J * (R * √(cellArea N)) ≤ T - 10 * rhoN N →
      T - (Y0 + J * (R * √(cellArea N))) ≤ cY * rhoN N → (∀ i, ‖a i‖ = 1) →
      (∀ i < J, ¬ bad i → ∃ d : ℝ, 17 / 20 * m ≤ d ∧ d ≤ 103 / 20 * m ∧
        a i * conj (zt F G) = Complex.exp (-(d : ℂ) * Complex.I) * (‖zt F G‖ : ℂ)) →
      ∃ (pk : CellPacking (cellArea N)) (Def : Set Point),
        SideOut (cellArea N) F G s₀ (w * rhoN N) T (R * √(cellArea N)) Y0 Xr J a o bad pk Def ∧
        Spread (3 * K₀) (rhoN N) Def (T / rhoN N * (C * (hRS m + 1 / (m ^ 4 * √R))) + C * (nbad bad J * R / m) +
          C₁ * (1 + log (1 / rhoN N))) ∧
        ∑ j, ((pk.chart j).s ^ 2 + (pk.chart j).o) ≤ T / rhoN N * (C * hRS m + κ) + C₁ := by
  obtain ⟨θs, C₃, C₄, hθs, hC₃, hC₄, hW⟩ := nodeW (min s₀ 1) (lt_min hs₀ one_pos)
  obtain ⟨K₂, hK₂, hK⟩ := Tr.exists_second_bound
  have hWA : NodeWAt (min s₀ 1) θs C₃ C₄ := hW
  set K := C₃ + 620 with hKdef
  have hKpos : 0 < K := by linarith
  refine ⟨300 + 2 * K + 202176 * C₄ ^ 2, K, min (1 / 200) (5 / 7 * θs), by positivity, by linarith,
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro m R xb cY κ w hm hm1 hR hxb hcY hκ hw
  have hm200 : m ≤ 1 / 200 := hm1.trans (min_le_left _ _)
  have hmθ : 7 / 5 * m ≤ θs := by have := hm1.trans (min_le_right _ _); linarith
  have hh : 200 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have hw0 : 0 < w := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨r, hr0, hr1, hr2, hr3, hr4, hr5⟩ := exists_r (lt_min hs₀ one_pos) hm hκ hw0
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ := exists_eta hr0 hw0 hKpos (lt_of_lt_of_le one_pos hK₂)
    (by positivity : 0 < (7 / 5 * m) ^ 2)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 2 * (10 * (1 / m) + 2 * K + 2) + 1 + 2 * ((2 * w + 3) * (cY + 1)) := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  refine ⟨2 * K * ((2 * K + 15) * (1 / (m ^ 4 * √R))) + 4 * c₂ + 98784 * w, η, by positivity, hη0, by linarith, ?_⟩
  intro N hN hρη F G T Y0 Xr J a o bad hT hu hXr hY0 hY0' hYe hYe' ha hd
  have hA : 0 < cellArea N := cellArea_pos (by omega)
  have hρ : 0 < rhoN N := P1.rhoOf_pos hA
  have eρ : rhoN N = rhoOf (cellArea N) := rfl
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  rw [← eρ] at l1 l2 l3
  set ρ := rhoN N with hρdef
  set ℓ := R * √(cellArea N) with hℓ
  have hℓ1 : 14 * ρ ≤ ℓ := by
    have := mul_le_mul_of_nonneg_right hR l0.le; linarith
  have hwρ' : (w + 20) * ρ ≤ r ^ 2 := (mul_le_mul_of_nonneg_left hρη.le (by linarith)).trans hη2
  have hwρ : w * ρ + 20 * ρ ≤ r ^ 2 := by linarith [show (w + 20) * ρ = w * ρ + 20 * ρ by ring]
  have hu' : ‖G.u - F.u‖ ≤ r := by rw [norm_sub_rev]; linarith
  have hXw : |Xr| + 100 * (ρ / m) ≤ w * ρ := by
    have h1 := mul_le_mul_of_nonneg_right hw hρ.le
    have h2 : 0 ≤ ρ / m := by positivity
    linarith [show (xb + 200 * (1 / m)) * ρ = xb * ρ + 200 * (ρ / m) by ring]
  have hr2' : 1296 * r ^ 2 ≤ m / 20 := by
    have := pow_le_pow_left₀ hr0.le hr2 2
    have h3 : m ^ 2 ≤ 1 / 200 * m := by rw [sq]; exact mul_le_mul_of_nonneg_right hm200 hm.le
    linarith [show (m / 200) ^ 2 = m ^ 2 / 40000 by ring]
  have hKρ' : K₂ ≤ (7 / 5 * m) ^ 2 / rhoOf (cellArea N) := by
    rw [← eρ, le_div_iff₀ hρ]
    exact (mul_le_mul_of_nonneg_left hρη.le (by linarith)).trans hη4
  have hwall : ∀ i, i < J → ¬ bad i → SWall (cellArea N) (7 / 5 * m) (ℓ - 10 * ρ) C₃ C₄ (min s₀ 1) F G
      (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I) (a i)
      (((Xr + 10 * (ρ / m) : ℝ) : ℂ) + ((Y0 + i * ℓ + 5 * ρ : ℝ) : ℂ) * Complex.I - o i) := by
    intro i hi hb
    have hd' := hd i hi hb
    exact (exists_swall hWA hK hA hm hm200 hmθ (by linarith) (by linarith : r ≤ 1 / 40) hu' hr2' (ha i)
      (fun z hz => rect_bounds hρ hm hr0 hr1 hη1 hT (by linarith) hY0 hYe hXw (by linarith) hi hz)
      hKρ' hd'.choose_spec.1 hd'.choose_spec.2.1 hd'.choose_spec.2.2).some
  let S : Side C₃ C₄ (min s₀ 1) :=
    { A := cellArea N, F := F, G := G, m := m, r := r, ℓ := ℓ, Y0 := Y0, T := T, W := w * ρ, Xr := Xr, J := J,
      a := a, o := o, bad := bad, hC₃ := hC₃, hC₄ := hC₄, s₀_pos := lt_min hs₀ one_pos, s₀_le := min_le_right _ _,
      hA := hA, m_pos := hm, m_le := hm200, r_le := hr1, hu := hu', norm_a := ha, ℓ_ge := hℓ1, Y0_ge := hY0,
      Y_end := hYe, T_le := by rw [← eρ]; linarith, W_ge := hXw, W_le := hwρ, wall := hwall }
  have hsr : 36 * r ^ 2 ≤ min s₀ 1 := by
    have : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr0.le (by linarith)
    linarith
  obtain ⟨pk, hout, hstr⟩ := S.exists_out hsr
  have hKρ : K * ρ ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hρη.le hKpos.le).trans hη3
  have hsp := S.spread_def hKρ (cY := cY) hY0' hYe'
  have hJℓ : 0 ≤ (J : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have ht0 : 0 ≤ T / ρ := by positivity
  have hL : 0 ≤ log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have b4 : w * ρ / ρ = w := by field_simp
  refine ⟨pk, _, ⟨fun j => (hout.s_le j).trans (min_le_left _ _), hout.kind, hout.pos, hout.cells_in, hout.complete,
    hout.cover⟩, spread_mono hsp le_rfl hρ subset_rfl ?_, hstr.trans ?_⟩
  · have he1 : ℓ / ρ ≤ R := by rw [div_le_iff₀ hρ, hℓ]; exact mul_le_mul_of_nonneg_left l1 hR0.le
    have he2 : R ≤ 108 / 100 * (ℓ / ρ) := by
      rw [mul_div_assoc', le_div_iff₀ hρ, hℓ]
      have := mul_le_mul_of_nonneg_left l2 hR0.le; linarith
    have hJe : (J : ℝ) * (ℓ / ρ) ≤ T / ρ := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ]; linarith
    have key := cover_arith (c₂ := c₂) (Q := 202176 * C₄ ^ 2) (w := w) hm hm200 hR S.e_ge he1 he2 (by linarith : 1 ≤ K) ht0 hJe
      (nbad_nonneg bad J) (by positivity) hL hw0.le
    refine le_trans (le_of_eq ?_) key
    show (J : ℝ) * (144 * (ℓ / ρ) * hRS m + 14 * (1 / m) + 92 * √(ℓ / ρ)) + nbad bad J * (10 * (1 / m) * (ℓ / ρ)) +
        (T / ρ + 2 * K) * (2 * (10 * (1 / m) + 2 * K + 2) / (ℓ / ρ) ^ 2 + 2 / (ℓ / ρ)) +
        (2 * (10 * (1 / m) + 2 * K + 2) + 1 + 2 * ((2 * (w * ρ / ρ) + 3) * (cY + 1))) * (4 * (1 + log (1 / ρ))) = _
    rw [b4, ← hc₂]; rfl
  · have key := strain_arith (Q := 202176 * C₄ ^ 2) (K := K) (c := 2 * K * ((2 * K + 15) * (1 / (m ^ 4 * √R))) + 4 * c₂)
      hm (by linarith) hr0 hr1 hr4 hr5 hw0.le ht0 hKpos.le (by positivity)
    refine le_trans (le_of_eq ?_) key
    show T / ρ * (202176 * C₄ ^ 2 * hRS m + 31736 * r ^ 4 / m) + 2352 * r ^ 3 * (w * ρ / ρ) * (2 * (T / ρ) + 42) = _
    rw [b4]

end Paper3.SqrtLimit.U.StripAux
