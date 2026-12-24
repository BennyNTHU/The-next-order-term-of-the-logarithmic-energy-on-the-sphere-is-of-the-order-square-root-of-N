import SqrtLimit.U.Strip.Glue

/-!
# Node U, sub-prop (S): strips

`stripProp : StripProp`. Copies of the block lie end to end along the arc; on each side the exact lattice of every good window
is continued up to a wall line at distance `10ρ/m` from the block, where `NodeW` (with `θ = 1.4 m`) glues it to the lattice of `Gr`,
resp. `Gl`; the rest are lumps. Files in `U/Strip/`:

| File | Content |
|---|---|
| `ShiftLens` | the charts of a lens, for a wall line `x = x₀` |
| `Packing` | packing lemma with a *keep* predicate, union of packings |
| `Plane` | the plane of the wall chart, frames, block sides on the scale `√A`, the angle condition |
| `Wall` | `NodeW` for one window |
| `Side` | the charts of the right side, compatibility, the atlas |
| `Defect` | what the charts leave over |
| `Cells` | the cells that are kept |
| `Strain` | the strain sum |
| `Spread`, `SideCover` | covering numbers |
| `SideMain` | one side, choice of the constants |
| `Blocks`, `Middle` | the copies of the block, their joints |
| `Glue` | right side + left side (turned by `π`) + copies |
-/

noncomputable section

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U

open SphericalLogEnergy Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame rad)

namespace StripAux

/-- An arc whose ends are within `2η` is short. -/
theorem arc_short {F : Frame} {t₀ t₁ η : ℝ} (h0 : -1 ≤ t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ ≤ 1)
    (h : ‖arc F t₁ - arc F t₀‖ ≤ 2 * η) : t₁ - t₀ ≤ 4 * η := by
  have hη : 0 ≤ η := by linarith [norm_nonneg (arc F t₁ - arc F t₀)]
  have e := norm_wall_sub_sq F (Z := (t₁ : ℂ) * Complex.I) (Z' := (t₀ : ℂ) * Complex.I) (by simp) (by simp)
  have hr : rad ((t₁ : ℂ) * Complex.I).re = 1 := by simp [rad]
  have hr' : rad ((t₀ : ℂ) * Complex.I).re = 1 := by simp [rad]
  have hi : ((t₁ : ℂ) * Complex.I).im - ((t₀ : ℂ) * Complex.I).im = t₁ - t₀ := by simp
  rw [hr, hr', hi] at e
  have hz : ((t₁ : ℂ) * Complex.I).re * ((t₀ : ℂ) * Complex.I).re = 0 := by simp
  rw [hz] at e
  have h2 : ‖arc F t₁ - arc F t₀‖ ^ 2 ≤ (2 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have e' : ‖arc F t₁ - arc F t₀‖ ^ 2 = 2 - 2 * (1 * 1 * cos (t₁ - t₀) + 0) := e
  have hc := Real.cos_le_one_sub_mul_cos_sq (x := t₁ - t₀) (by
    rw [abs_of_nonneg (by linarith)]; linarith [pi_gt_three])
  have hpi : (1 : ℝ) / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_four, pi_pos]
  have h3 : 1 / 8 * (t₁ - t₀) ^ 2 ≤ 2 / π ^ 2 * (t₁ - t₀) ^ 2 := mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  nlinarith

theorem tol_eq (b : Block) : b.tol = hRS b.m + 1 / (b.m ^ 4 * √b.R) + tl3 b := rfl

theorem tol_parts (b : Block) : 0 ≤ hRS b.m ∧ 0 ≤ 1 / (b.m ^ 4 * √b.R) ∧ 0 ≤ tl3 b := by
  have hm := b.m_pos
  have hR := b.R_ge
  have hl := len_ge b
  have hx := b.xl_lt
  refine ⟨mul_nonneg hm.le ?_, by positivity, ?_⟩
  · linarith [Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith [b.m_le] : 1 ≤ 1 / b.m)]
  · unfold tl3
    have : 0 ≤ (b.bad.card : ℝ) * b.R := by positivity
    exact div_nonneg (by linarith) (mul_nonneg hm.le (by linarith))

/-- The bad windows of all copies. -/
theorem bad_arith (b : Block) {k t n : ℝ} (ht : 0 ≤ t) (hkl : k * b.len ≤ 108 / 100 * t) (hn : n ≤ k * b.bad.card) :
    n * b.R / b.m ≤ t * (108 / 100 * tl3 b) := by
  have hm := b.m_pos
  have hR := b.R_ge
  have hl0 : 0 < b.len := by linarith [len_ge b]
  have hx := b.xl_lt
  have h1 : (b.bad.card : ℝ) * b.R / (b.m * b.len) ≤ tl3 b := by
    unfold tl3
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc n * b.R / b.m ≤ k * b.bad.card * b.R / b.m := by
        refine div_le_div_of_nonneg_right ?_ hm.le
        exact mul_le_mul_of_nonneg_right hn (by linarith)
    _ = (k * b.len) * (b.bad.card * b.R / (b.m * b.len)) := by field_simp
    _ ≤ (108 / 100 * t) * (b.bad.card * b.R / (b.m * b.len)) := mul_le_mul_of_nonneg_right hkl (by positivity)
    _ ≤ (108 / 100 * t) * tl3 b := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem final_rest {C t q1 q2 q3 κ l w Lg C₁ cm n1 n2 : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h3 : 0 ≤ q3) (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hw : 40000 ≤ w) (hL : 0 ≤ Lg) (nr : n1 ≤ t * (108 / 100 * q3))
    (nl : n2 ≤ t * (108 / 100 * q3)) :
    t * (C * (q1 + q2)) + C * n1 + C₁ * (1 + Lg) + (t * (C * (q1 + q2)) + C * n2 + C₁ * (1 + Lg) +
        (t * (44 * (q2 + q3)) + cm * (1 + Lg))) ≤
      t * ((3 * C + 44) * (q1 + q2 + q3) + κ) + (2 * C₁ + cm + (30 + l) + (2 * w + 1) * 84) * (1 + Lg) := by
  have a1 := mul_le_mul_of_nonneg_left nr hC
  have a2 := mul_le_mul_of_nonneg_left nl hC
  have z1 : 0 ≤ t * q1 := by positivity
  have z4 : 0 ≤ C * (t * q1) := by positivity
  have z5 : 0 ≤ C * (t * q2) := by positivity
  have z6 : 0 ≤ C * (t * q3) := by positivity
  have z7 : 0 ≤ t * κ := by positivity
  have z8 : 0 ≤ ((30 + l) + (2 * w + 1) * 84) * (1 + Lg) := by
    have : 0 ≤ w := by linarith
    positivity
  linarith

theorem final_strain {C t q1 q2 q3 κ l w C₁ cm : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h3 : 0 ≤ q3) (hl : 0 ≤ l) (hw : 40000 ≤ w) (hcm : 0 ≤ cm) :
    t * (C * q1 + κ / 2) + C₁ + (t * (C * q1 + κ / 2) + C₁) ≤
      t * ((3 * C + 44) * (q1 + q2 + q3) + κ) + (2 * C₁ + cm + (30 + l) + (2 * w + 1) * 84) := by
  have z1 : 0 ≤ t * q1 := by positivity
  have z2 : 0 ≤ t * q2 := by positivity
  have z3 : 0 ≤ t * q3 := by positivity
  have z4 : 0 ≤ C * (t * q1) := by positivity
  have z5 : 0 ≤ C * (t * q2) := by positivity
  have z6 : 0 ≤ C * (t * q3) := by positivity
  linarith

end StripAux

open StripAux

set_option maxHeartbeats 1000000 in
/-- **(S) Strips.** -/
theorem stripProp : StripProp := by
  intro s₀ hs₀
  obtain ⟨C, K₀, m₁, hC, hK₀, hm₁, hm₁', hside⟩ := side_prop hs₀
  refine ⟨3 * C + 44, 3 * K₀, m₁, by linarith, by linarith, hm₁, ?_⟩
  intro b hbm κ hκ
  have hm := b.m_pos
  have hR := b.R_ge
  have hl := len_ge b
  have hl0 : 0 < b.len := by linarith
  have hxx := b.xl_lt
  have hh : 200 ≤ 1 / b.m := by rw [le_div_iff₀ hm]; linarith
  obtain ⟨p1, p2, p3⟩ := tol_parts b
  obtain ⟨xb, hxb⟩ : ∃ xb, xb = |b.xl| + |b.xr| := ⟨_, rfl⟩
  have hxb0 : 0 ≤ xb := by rw [hxb]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = xb + 200 * (1 / b.m) := ⟨_, rfl⟩
  have hw0 : 40000 ≤ w := by linarith
  obtain ⟨C₁, η₁, hC₁, hη₁, hη₁', hmain⟩ := hside b.m b.R xb (20 + b.len) (κ / 2) w hm hbm hR hxb0 (by linarith)
    (by linarith) hw.ge
  obtain ⟨cm, hcm⟩ : ∃ cm, cm = ((3 * (b.xr - b.xl) + 1) + (b.xr - b.xl + 1) * ((20 + b.len) + 12)) * 4 := ⟨_, rfl⟩
  have hcm0 : 0 ≤ cm := by
    rw [hcm]
    have h1 : 0 ≤ b.xr - b.xl := by linarith
    positivity
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ min η₁ (min (b.m / 200) (min (1 / 1000) (1 / 100 / (w + xb + 3)))) :=
    ⟨_, lt_min hη₁ (lt_min (by positivity) (lt_min (by norm_num) (by positivity))), le_rfl⟩
  simp only [le_min_iff] at hη
  obtain ⟨hηa, hηb, hηc, hηd⟩ := hη
  rw [le_div_iff₀ (by positivity)] at hηd
  refine ⟨w, 2 * C₁ + cm + (30 + b.len) + (2 * w + 1) * 84, η, by linarith, by positivity, hη0, ?_⟩
  intro N hN hρη F Gl Gr t₀ t₁ h0 h01 h1 hnear hfr hfl
  have hA : 0 < cellArea N := cellArea_pos (by omega)
  have eρ : rhoN N = rhoOf (cellArea N) := rfl
  have hρ : 0 < rhoN N := P1.rhoOf_pos hA
  obtain ⟨l0, l1, l2, l3⟩ := lam_bounds hA
  have hρ1 : rhoN N ≤ 1 / 1000 := hρη.le.trans hηc
  have hsmall : (w + xb + 3) * rhoN N ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_left hρη.le (by positivity : 0 ≤ w + xb + 3)
    linarith
  have hsw : w * rhoN N ≤ 1 / 100 := by
    have h2 : 0 ≤ (xb + 3) * rhoN N := by positivity
    linarith [show (w + xb + 3) * rhoN N = w * rhoN N + (xb + 3) * rhoN N by ring]
  have hsx : (|b.xl| + |b.xr| + 3) * rhoN N ≤ 1 / 100 := by
    rw [← hxb]
    have h2 : 0 ≤ w * rhoN N := by positivity
    linarith [show (w + xb + 3) * rhoN N = w * rhoN N + (xb + 3) * rhoN N by ring]
  have htol : 0 ≤ b.tol := by rw [tol_eq]; linarith
  rcases lt_or_ge (t₁ - t₀) (20 * rhoN N) with hT20 | hT20
  · exact empty_strip hA (by rw [← eρ]; linarith) hK₀ h01 hT20 (by linarith) (by rw [← eρ]; linarith) (by linarith) hκ.le htol
      (by linarith [show 0 ≤ (2 * w + 1) * 84 by positivity]) (by linarith)
  -- the length of the arc
  have hT4 : t₁ - t₀ ≤ 4 * η := by
    refine arc_short (F := F) h0 h01 h1 ?_
    have a1 := (hnear t₀ le_rfl h01).2
    have a2 := (hnear t₁ h01 le_rfl).2
    have a3 := norm_sub_le_norm_sub_add_norm_sub (arc F t₁) Gr.u (arc F t₀)
    rw [norm_sub_rev Gr.u] at a3
    linarith
  obtain ⟨T, hT⟩ : ∃ T, t₁ = t₀ + T := ⟨t₁ - t₀, by ring⟩
  subst hT
  rw [show t₀ + T - t₀ = T by ring] at hT20 hT4
  have hT10 : T ≤ 1 / 10 := by linarith
  have ht0 : 0 ≤ T / rhoN N := by apply div_nonneg _ hρ.le; linarith
  -- the number of copies
  set A := cellArea N with hAdef
  have hlA : 0 < b.len * √A := by positivity
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, Tau b A k ≤ T - 10 * rhoOf A ∧ T - Tau b A k ≤ (20 + b.len) * rhoOf A := by
    refine ⟨⌊(T - 20 * rhoOf A) / (b.len * √A)⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg (by rw [← eρ]; linarith : 0 ≤ T - 20 * rhoOf A) hlA.le)
      rw [le_div_iff₀ hlA] at this
      unfold Tau; linarith
    · have := (Nat.lt_floor_add_one ((T - 20 * rhoOf A) / (b.len * √A))).le
      rw [div_le_iff₀ hlA] at this
      have h2 := mul_le_mul_of_nonneg_left l1 hl0.le
      unfold Tau; linarith
  have hkT : Tau b A k ≤ T := by rw [eρ] at hρ; linarith
  have hkJ : ((k * b.win : ℕ) : ℝ) * (b.R * √A) = k * (b.len * √A) := by
    unfold Block.len; push_cast; ring
  have hTau : Tau b A k = 10 * rhoOf A + k * (b.len * √A) := rfl
  have hxa : ∀ x : ℝ, |√A * x| ≤ |x| * rhoOf A := fun x => by
    rw [abs_mul, abs_of_pos l0, mul_comm]; exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
  have hxl0 : 0 ≤ |b.xl| * rhoOf A := by positivity
  have hxr0 : 0 ≤ |b.xr| * rhoOf A := by positivity
  have hxbρ : xb * rhoOf A = |b.xl| * rhoOf A + |b.xr| * rhoOf A := by rw [hxb]; ring
  -- the angles
  have hu0 : ‖(shiftF F t₀).u - Gr.u‖ ≤ η := by rw [shiftF_u]; exact (hnear t₀ le_rfl h01).2
  have hu1 : ‖(shiftF F (t₀ + T)).u - Gl.u‖ ≤ η := by rw [shiftF_u]; exact (hnear _ h01 le_rfl).1
  obtain ⟨kr, hkr⟩ := angle_rot (β := b.βr) hm hu0 hηb b.m_le (by rw [relAng_shift]; exact hfr)
  obtain ⟨kl, hkl⟩ := angle_rot (β := b.βl) hm hu1 hηb b.m_le (by rw [relAng_shift]; exact hfl)
  -- the right side
  obtain ⟨pkr, Dr, outr, spr, str⟩ := hmain N hN (hρη.trans_le hηa) (shiftF F t₀) Gr T (10 * rhoN N) (√A * b.xr) (k * b.win)
    (fun i => uk (b.αr (vw b i)) kr)
    (fun i => (√A : ℂ) * b.or (vw b i) + (Tau b A (i / b.win) : ℂ) * Complex.I) (fun i => vw b i ∈ b.bad)
    (by linarith) (by linarith) (by rw [eρ, hxbρ]; linarith [hxa b.xr]) le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) hρ.le) (by rw [hkJ, eρ]; linarith) (by rw [hkJ, eρ]; linarith)
    (fun i => norm_uk _ _) (fun i _ hb => hkr _ (b.right _ hb).1)
  -- the left side
  obtain ⟨pkl, Dl, outl, spl, stl⟩ := hmain N hN (hρη.trans_le hηa) (flipF (shiftF F (t₀ + T))) Gl T
    (T - 10 * rhoN N - (k * b.win : ℕ) * (b.R * √A)) (-(√A * b.xl)) (k * b.win)
    (fun i => -uk (b.αl (vw b (k * b.win - 1 - i))) kl)
    (fun i => (T : ℂ) * Complex.I - ((√A : ℂ) * b.ol (vw b (k * b.win - 1 - i)) +
      (Tau b A ((k * b.win - 1 - i) / b.win) : ℂ) * Complex.I)) (fun i => vw b (k * b.win - 1 - i) ∈ b.bad)
    (by linarith) (by rw [flipF_u]; linarith) (by rw [abs_neg, eρ, hxbρ]; linarith [hxa b.xl])
    (by rw [hkJ, eρ]; linarith) (by rw [hkJ, eρ]; linarith) (by linarith)
    (by
      have := mul_le_mul_of_nonneg_right (by linarith : 10 ≤ 20 + b.len) hρ.le
      linarith)
    (fun i => by rw [norm_neg]; exact norm_uk _ _) (fun i _ hb => by
      obtain ⟨d, d1, d2, d3⟩ := hkl _ (b.left _ hb).1
      refine ⟨d, d1, d2, ?_⟩
      rw [zt_flip, map_neg, neg_mul_neg, norm_neg]; exact d3)
  -- the joints
  have hmid := mid_spread (F := F) (t₀ := t₀) (K₀ := K₀) hA (by rw [← eρ]; linarith) hT10 hkT
    (by
      rw [eρ] at hsx hρ
      linarith [show (|b.xl| + |b.xr| + 3) * rhoOf A = (|b.xl| + |b.xr|) * rhoOf A + 3 * rhoOf A by ring])
    (by linarith : (0 : ℝ) ≤ 20 + b.len) hk2 hK₀
  rw [← hcm] at hmid
  have hL : 0 ≤ log (1 / rhoN N) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have hkl' := k_len hA hkT
  have nr := bad_arith b ht0 hkl' (nbad_le b k (fun i => i) (fun i hi => hi) (fun i _ i' _ h => h))
  have nl := bad_arith b ht0 hkl' (nbad_le b k (fun i => k * b.win - 1 - i) (fun i hi => by omega)
    (fun i hi i' hi' h => by omega))
  refine glue (s₀ := s₀) (W := w * rhoN N) hA hT10 hk1 (by rw [← eρ]; exact hsx) ?_ (by linarith) hρ1 outr outl
    (right_side hA hT10 hkT kr) (left_side hA hT10 hkT kl rfl) (fun i => norm_uk _ _)
    (fun i => by rw [norm_neg]; exact norm_uk _ _) ?_ (spread_union spr (spread_union spl hmid)) ?_ (add_le_add str stl) ?_
  · rw [← hxb]; exact mul_le_mul_of_nonneg_right (by linarith) (by rw [← eρ]; exact hρ.le)
  · refine hk2.trans (mul_le_mul_of_nonneg_right ?_ (by rw [← eρ]; exact hρ.le))
    have : 0 ≤ (2 * w + 1) * 84 := by positivity
    linarith
  · rw [tol_eq, ← eρ]
    exact final_rest hC ht0 p1 p2 p3 hκ.le (by linarith) hw0 hL nr nl
  · rw [tol_eq, ← eρ]
    exact final_strain hC ht0 p1 p2 p3 (by linarith) hw0 hcm0

end Paper3.SqrtLimit.U
