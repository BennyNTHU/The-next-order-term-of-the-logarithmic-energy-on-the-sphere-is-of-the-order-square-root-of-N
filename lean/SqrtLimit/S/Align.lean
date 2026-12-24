import SqrtLimit.S.AlignChart
import SqrtLimit.S.AlignBi

/-!
# Node S, sub-node (A): alignment

`alignStatement : BVStatement → NodeB → AlignStatement`. The levels are `J₀ + i j`, `i < m`, with `j`, `m` independent of
`N`. On every square `Q₀` of level `J₀` one function `u` (`chart_fun`) is used on all levels; `V_J = lev u J` is nondecreasing
and bounded by the energy, so at most a quarter of the steps of `V` are large (`pigeon`). At a level with a small step the
gradient cancels on few squares only (`bad_card`); on the others Node B applies, its hypothesis (h2) being the `L¹` Poincaré
inequality of `S/Poincare.lean`, and `dev_le` gives the `Bi`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

namespace Al

open SphericalLogEnergy
open Paper3.SqrtLimit.B
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A

/-- (h2) of Node B, with the mean values. -/
theorem h2_of {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) {n : ℕ} (hn : 1 ≤ n) : ∃ c : Fin n → Fin n → ℂ,
    ∑ a : Fin n, ∑ b : Fin n, (bdryDist u n a b (c a b) + n * ∫ z in cellQ n a b, ‖u z - c a b‖) ≤
      10 * ∫ z in unitQ, ‖fderiv ℝ u z‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := 1 / (2 * n) with hh
  have h0 : 0 < h := by positivity
  let p : Fin n → Fin n → ℂ := fun a b => ⟨(a : ℝ) / n + h, (b : ℝ) / n + h⟩
  have hadd : ∀ x : ℝ, x / n + h + h = (x + 1) / n := fun x => by rw [hh]; field_simp; ring
  have hcell : ∀ a b, cellQ n a b = Poin.sq (p a b) h := by
    intro a b
    ext z
    rw [Poin.mem_sq]
    simp only [cellQ, mem_setOf_eq, mem_Icc, p, add_sub_cancel_right, hadd, and_assoc]
  refine ⟨fun a b => ⨍ w in cellQ n a b, u w, ?_⟩
  rw [sum_cells hn ((hu.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact isCompact_unitQ),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hP := Poin.poincare (u := u) (p := p a b) h0 fun z _ => hu.contDiffAt
  rw [← hcell, show (2 * h)⁻¹ = n by rw [hh]; field_simp] at hP
  refine le_trans (le_of_eq ?_) hP
  congr 1
  set c := ⨍ w in cellQ n a b, u w
  have ii : ∀ (f : ℝ → ℂ) (x y : ℝ), Continuous f → IntervalIntegrable (fun t => ‖u (f t) - c‖) volume x y :=
    fun f x y hf => ((hu.continuous.comp hf).sub continuous_const).norm.intervalIntegrable _ _
  have cm : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous fun t => (⟨f t, g t⟩ : ℂ) :=
    fun f g hf hg => Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  have side : ∀ (g : ℝ → ℝ) (x : ℝ), h * ∫ t in (-1 : ℝ)..1, g (x / n + h + h * t) = ∫ t in x / n..(x + 1) / n, g t := by
    intro g x
    rw [intervalIntegral.mul_integral_comp_add_mul, mul_one, hadd, show x / n + h + h * -1 = x / n by ring]
  have s1 := fun x y r r' : ℝ => intervalIntegral.integral_add (ii (fun t => ⟨t, r⟩) x y (cm _ _ continuous_id continuous_const))
    (ii (fun t => ⟨t, r'⟩) x y (cm _ _ continuous_id continuous_const))
  have s2 := fun x y r r' : ℝ => intervalIntegral.integral_add (ii (fun t => ⟨r, t⟩) x y (cm _ _ continuous_const continuous_id))
    (ii (fun t => ⟨r', t⟩) x y (cm _ _ continuous_const continuous_id))
  change bdryDist u n a b c = _
  rw [bdryDist, s1, s2, Fin.sum_univ_four]
  have e0 : ∀ t : ℝ, Poin.sidePt (p a b) h 0 t = ⟨((a : ℝ) + 1) / n, (b : ℝ) / n + h + h * t⟩ := fun t => by
    rw [← hadd]; apply Complex.ext <;> simp [Poin.sidePt, p]
  have e1 : ∀ t : ℝ, Poin.sidePt (p a b) h 1 t = ⟨(a : ℝ) / n, (b : ℝ) / n + h + h * t⟩ := fun t => by
    apply Complex.ext <;> simp [Poin.sidePt, p]
  have e2 : ∀ t : ℝ, Poin.sidePt (p a b) h 2 t = ⟨(a : ℝ) / n + h + h * t, ((b : ℝ) + 1) / n⟩ := fun t => by
    rw [← hadd]; apply Complex.ext <;> simp [Poin.sidePt, p]
  have e3 : ∀ t : ℝ, Poin.sidePt (p a b) h 3 t = ⟨(a : ℝ) / n + h + h * t, (b : ℝ) / n⟩ := fun t => by
    apply Complex.ext <;> simp [Poin.sidePt, p]
  simp only [e0, e1, e2, e3]
  rw [side (fun t => ‖u ⟨((a : ℝ) + 1) / n, t⟩ - c‖), side (fun t => ‖u ⟨(a : ℝ) / n, t⟩ - c‖),
    side (fun t => ‖u ⟨t, ((b : ℝ) + 1) / n⟩ - c‖), side (fun t => ‖u ⟨t, (b : ℝ) / n⟩ - c‖)]
  ring

/-- Many levels in the range. -/
theorem exists_levels {x : ℝ} (hx : 0 < x) (m : ℕ) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → 0 < rhoN N ∧ rhoN N ≤ x ∧
    ∃ J₀ : ℕ, (1 / 2 : ℝ) ^ J₀ ≤ x ∧ ∀ i ≤ m, InR N (J₀ + i) := by
  obtain ⟨N₀, hN₀, h⟩ := rho_small (show (0 : ℝ) < min x ((1 / 2) ^ (m + 1)) by positivity)
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  obtain ⟨hρ, hρ1, hp⟩ := h N hN
  have h1 := hp 1 (by norm_num)
  rw [Real.rpow_one] at h1
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := rhoN N ^ (2 / 5 : ℝ)) (y := 1 / 2) (Real.rpow_pos_of_pos hρ _)
    (Real.rpow_le_one hρ.le hρ1 (by norm_num)) (by norm_num) (by norm_num)
  have h2 : ∀ i, (1 / 2 : ℝ) ^ (k + 1 + i) ≤ rhoN N ^ (2 / 5 : ℝ) := fun i =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)).trans hk1.le
  refine ⟨hρ, h1.trans (min_le_left _ _), k + 1, ?_, fun i hi => ⟨?_, h2 i⟩⟩
  · exact (h2 0).trans ((hp _ (by norm_num)).trans (min_le_left _ _))
  · have e : (21 / 50 : ℝ) = 2 / 5 + 1 / 50 := by norm_num
    rw [e, Real.rpow_add hρ]
    calc _ ≤ (1 / 2) ^ k * (1 / 2) ^ (m + 1) := by
          gcongr
          exact (hp _ (by norm_num)).trans (min_le_right _ _)
      _ = (1 / 2 : ℝ) ^ (k + 1 + m) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem enQ_nonneg {N : ℕ} (hN : 3 ≤ N) {X : Configuration N} (hX : IsMinimizer X) (R : Frame) {J : ℕ} (q : Sq J) :
    0 ≤ enQ X R q := (enB_mono hN hX _ le_rfl).1

end Al

open Al
open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A

set_option maxHeartbeats 2000000 in
/-- **(A) Alignment.** -/
theorem alignStatement (hV : BVStatement) (hB : NodeB) : AlignStatement := by
  classical
  obtain ⟨C, hC, hV⟩ := chart_fun hV
  intro η₂ T₀ C₃ θ hη hT₀ hC₃ hθ
  have hC0 : 0 < C := by linarith
  obtain ⟨ε₁, n₀, hε, hn₀, hB⟩ := hB (η₂ / 16) (10 * C * (T₀ + 1)) (by positivity) (by nlinarith)
  -- the steps
  set j := n₀ with hj
  have hjn : n₀ ≤ 2 ^ j := Nat.lt_two_pow_self.le
  have hd : 0 < ε₁ * θ := by positivity
  set B : ℝ := C * (C₃ + 6) with hBdef
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (4 * B / (ε₁ * θ)))
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hm2 : 4 * B ≤ ε₁ * θ * m := by
    have := (le_max_right _ _).trans hm
    rw [div_le_iff₀ hd] at this; linarith
  -- the small constants
  set δ : ℝ := min 1 (min (η₂ / 4) ε₁ / (T₀ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (T₀ + 1) ≤ min (η₂ / 4) ε₁ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hδη := hδ2.trans (min_le_left _ _)
  have hδε := hδ2.trans (min_le_right _ _)
  obtain ⟨N₁, hV⟩ := hV δ hδ0
  obtain ⟨N₂, -, hD⟩ := dev_le
  obtain ⟨N₃, hN₃, hL⟩ := exists_levels (x := min (1 / 10) (η₂ / 10 ^ 7)) (by positivity) (m * j)
  refine ⟨max N₁ (max N₂ N₃), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3' : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 3 ≤ N := hN₃.trans hN3'
  obtain ⟨hρ, hρx, J₀, hJ₀, hR⟩ := hL N hN3'
  have hJ10 := hJ₀.trans (min_le_left _ _)
  have hJη := hJ₀.trans (min_le_right _ _)
  have hρη := hρx.trans (min_le_right _ _)
  have hinj : Function.Injective fun i => J₀ + i * j := by
    intro a b hab
    have h1 : a * j = b * j := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_right hn₀ h1
  have hInR : ∀ i < m, InR N (J₀ + i * j) := fun i hi => hR _ (Nat.mul_le_mul_right _ hi.le)
  refine ⟨J₀, (Finset.range m).image fun i => J₀ + i * j, by simpa using hR 0 (Nat.zero_le _),
    (Finset.nonempty_range_iff.2 (by omega)).image _, ?_, fun X hX R hen => ?_⟩
  · intro J hJ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hJ
    exact hInR i (Finset.mem_range.1 hi)
  have hR0 : InR N J₀ := by simpa using hR 0 (Nat.zero_le _)
  choose u hu huq using fun Q₀ => hV N hN1 X hX R J₀ hR0 Q₀
  -- the bound of `V`
  have hVB : ∀ k, lev u (J₀ + k) (Nat.le_add_right J₀ k) ≤ B := by
    intro k
    refine (lev_le hu k).trans ?_
    calc _ ≤ ∑ q : Sq J₀, C * (enQ X R q + δ * ((1 / 2) ^ J₀) ^ 2) :=
          Finset.sum_le_sum fun q _ => (huq q J₀ le_rfl hR0 q (by simp [up])).2.2.1
      _ = C * (∑ q : Sq J₀, enQ X R q + δ * 6) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          have e : (2 : ℝ) ^ J₀ * (1 / 2) ^ J₀ = 1 := by rw [← mul_pow]; norm_num
          congr 2; push_cast
          linear_combination (6 * δ * ((2 : ℝ) ^ J₀ * (1 / 2) ^ J₀ + 1)) * e
      _ ≤ _ := by rw [hBdef]; gcongr; linarith
  -- a level with a small step is good
  have good : ∀ i < m, lev u (J₀ + i * j + j) ((Nat.le_add_right J₀ _).trans (Nat.le_add_right _ j)) -
      lev u (J₀ + i * j) (Nat.le_add_right J₀ _) ≤ ε₁ * θ → GoodLevel X R η₂ T₀ θ (J₀ + i * j) := by
    intro i hi hstep
    set J := J₀ + i * j with hJ
    have hJJ : J₀ ≤ J := Nat.le_add_right J₀ _
    have hRJ : InR N J := hInR i hi
    set s : ℝ := (1 / 2) ^ J with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let W : Sq J → ℂ → ℂ := fun q z => u (up J₀ hJJ q) (par q z)
    let 𝒳 : Finset (Sq J) := Finset.univ.filter fun q => ¬(∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
      gradNorm (W q) (cellQ (2 ^ j) a b) ≤ gradNorm (W q) unitQ + ε₁)
    have hbad := bad_card hu hJJ j (ε := ε₁) 𝒳 fun q hq => (not_le.1 (Finset.mem_filter.1 hq).2).le
    refine ⟨𝒳, le_of_mul_le_mul_left (hbad.trans hstep) hε, fun q hq hqT => ?_⟩
    have hali : ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j), gradNorm (W q) (cellQ (2 ^ j) a b) ≤ gradNorm (W q) unitQ + ε₁ := by
      by_contra h; exact hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    set v := u (up J₀ hJJ q) with hv
    have hvc : ContDiff ℝ 1 v := hu _
    have hWc : ContDiff ℝ 1 (W q) := contDiff_aff hvc _ _
    obtain ⟨c1, c2, c3, c4⟩ := huq (up J₀ hJJ q) J hJJ hRJ q rfl
    have en0 := enQ_nonneg hN3 hX R q
    have t0 : 0 < 2 * s := by positivity
    have hsmall : δ * s * (enQ X R q + s ^ 2) ≤ δ * (T₀ + 1) * s ^ 2 := by
      calc _ ≤ δ * s * (T₀ * s + 1 * s) := by gcongr; nlinarith
        _ = _ := by ring
    -- the hypotheses of Node B
    have d2 : ∫ z in unitQ, |‖W q z‖ - 1| ≤ ε₁ := by
      have h1 := integral_aff (fun z => |‖v z‖ - 1|) (corner q) t0 measurableSet_unitQ (measurableSet_sqBox q) (par_mem q)
      rw [h1, smul_eq_mul] at c2
      have h2 : (2 * s) ^ 2 * ∫ z in unitQ, |‖W q z‖ - 1| ≤ ε₁ * s ^ 2 := by
        refine c2.trans (hsmall.trans ?_); gcongr
      have h3 : 0 ≤ ∫ z in unitQ, |‖W q z‖ - 1| := integral_nonneg fun _ => abs_nonneg _
      have h4 : 0 < s ^ 2 := by positivity
      nlinarith
    have d3 : ∫ z in unitQ, ‖fderiv ℝ (W q) z‖ ≤ C * (T₀ + 1) := by
      have h1 := integral_aff (fun z => ‖fderiv ℝ v z‖) (corner q) t0 measurableSet_unitQ (measurableSet_sqBox q) (par_mem q)
      have h2 : ∫ z in unitQ, ‖fderiv ℝ (W q) z‖ = 2 * s * ∫ z in unitQ, ‖fderiv ℝ v (corner q + ((2 * s : ℝ) : ℂ) * z)‖ := by
        rw [← integral_const_mul]
        congr 1; funext z
        rw [show W q = fun z => v (corner q + ((2 * s : ℝ) : ℂ) * z) from rfl, fderiv_aff hvc, norm_smul,
          Real.norm_of_nonneg t0.le]
      rw [h1, smul_eq_mul] at c3
      have h3 : 2 * s * ∫ z in unitQ, ‖fderiv ℝ (W q) z‖ ≤ C * (T₀ * s + 1 * s) := by
        rw [h2]
        have : δ * s ^ 2 ≤ 1 * s := by nlinarith
        refine le_trans (le_of_eq ?_) (c3.trans (mul_le_mul_of_nonneg_left (add_le_add hqT this) hC0.le))
        rw [← mul_assoc, sq]
      have h4 : 0 ≤ ∫ z in unitQ, ‖fderiv ℝ (W q) z‖ := integral_nonneg fun _ => norm_nonneg _
      have h5 : 2 * s * ∫ z in unitQ, ‖fderiv ℝ (W q) z‖ ≤ 2 * s * (C * (T₀ + 1)) := by
        refine h3.trans ?_
        have : 0 < C * (T₀ + 1) * s := by positivity
        linarith
      exact le_of_mul_le_mul_left h5 t0
    obtain ⟨c, hc⟩ := h2_of hWc (n := 2 ^ j) Nat.one_le_two_pow
    obtain ⟨ν, w₁, w₂, s₀, hν, hw₁, hw₂, hbi⟩ := hB (2 ^ j) hjn (W q) hWc
      (fun z hz => (c1 _ ((par_mem q z).2 hz)).trans (by nlinarith)) d2 hali
      ⟨c, hc.trans (by linarith)⟩
    obtain ⟨b, hb1, hb2⟩ := hD N hN2 X hX R hJJ q hvc.continuous s₀ hν hw₁ hw₂ hJ10
    refine ⟨b, hb1, hb2.trans ?_⟩
    have g1 := c4.trans hsmall
    have g2 : (10 : ℝ) ^ 5 * ((2 * (1 / 2) ^ J₀) ^ 2 + rhoN N) ≤ η₂ / 16 := by
      have : (0 : ℝ) < (1 / 2) ^ J₀ := by positivity
      have : ((1 / 2 : ℝ) ^ J₀) ^ 2 ≤ (1 / 2) ^ J₀ := by nlinarith
      nlinarith
    calc _ ≤ δ * (T₀ + 1) * s ^ 2 + (2 * s) ^ 2 * (η₂ / 16) + (2 * s) ^ 2 * (η₂ / 16) := by gcongr
      _ ≤ η₂ / 4 * s ^ 2 + (2 * s) ^ 2 * (η₂ / 16) + (2 * s) ^ 2 * (η₂ / 16) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hη (pow_pos hs0 2)]
  -- the pigeonhole
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcongr : ∀ (a b : ℕ) (hab : a = b) (ha : J₀ ≤ a), lev u a ha = lev u b (hab ▸ ha) := by
    rintro a _ rfl _; rfl
  have hstep : ∀ i, lev u (J₀ + (i + 1) * j) (Nat.le_add_right J₀ _) =
      lev u (J₀ + i * j + j) ((Nat.le_add_right J₀ _).trans (Nat.le_add_right _ j)) := fun i => hcongr _ _ (by ring) _
  refine pigeon (v := fun i => lev u (J₀ + i * j) (Nat.le_add_right J₀ _)) (lev_nonneg _ _ _) (fun i => ?_)
    (fun i => hVB _) hd hm2 _ fun i hi => ?_
  · rw [hstep]; exact lev_mono hu _ j
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    refine ⟨Finset.mem_range.1 h1, ?_⟩
    rw [hstep]
    by_contra h
    exact h2 (good i (Finset.mem_range.1 h1) (not_lt.1 h))

end Paper3.SqrtLimit.S
