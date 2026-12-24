import SqrtLimit.S.Sum
import Proof.TwoSided

/-!
# Node S, assembly, part 4: `NodeS` from the sub-nodes

Order of the constants: absolute constants → `ε₀` → scales `m_i, n_i` (`WindowStatement`) → `ε₁` → `η, δ` → `t`
(`LightStatement`) → `n'` → `T₀, κ` → `η₂, m₁` (`BlockStatement`) → `θ` → `N`. For given `N` and a minimiser `X`: the
rotation `R` and the level `J` (`RotStatement`, `AlignStatement`), the functions `β` of the squares, the index `i` of the
scale (pigeonhole over the windows), the offset `ω` (`macro_bound`), the pattern (`WriteStatement`).
-/

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_eq rhoN_pos kappa0 kappa0_pos)
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A (Sq gnom gnomF centre)

/-! ## Finite minima and maxima of constants -/

theorem exists_pos_le (f : ℕ → ℝ) (I : ℕ) (h : ∀ i < I, 0 < f i) : ∃ c > 0, ∀ i < I, c ≤ f i := by
  induction I with
  | zero => exact ⟨1, one_pos, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ I ih =>
    obtain ⟨c, hc, h1⟩ := ih fun i hi => h i (hi.trans (Nat.lt_succ_self _))
    refine ⟨min c (f I), lt_min hc (h I (Nat.lt_succ_self _)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    exacts [(min_le_left _ _).trans (h1 i h2), min_le_right _ _]

theorem exists_ge (f : ℕ → ℝ) (I : ℕ) : ∃ c, 1 ≤ c ∧ ∀ i < I, f i ≤ c := by
  induction I with
  | zero => exact ⟨1, le_rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ I ih =>
    obtain ⟨c, hc, h1⟩ := ih
    refine ⟨max c (f I), hc.trans (le_max_left _ _), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    exacts [(h1 i h2).trans (le_max_left _ _), le_max_right _ _]

theorem exists_natGe (f : ℕ → ℕ) (I : ℕ) : ∃ c, ∀ i < I, f i ≤ c :=
  ⟨(Finset.range I).sup f, fun _ hi => Finset.le_sup (f := f) (Finset.mem_range.2 hi)⟩

/-! ## `ρ_N → 0` and the energy -/

theorem tendsto_rho : Tendsto rhoN atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => √kappa0 / √(N : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact h.congr fun N => rhoN_eq.symm

theorem rho_nonneg (N : ℕ) : 0 ≤ rhoN N := by rw [rhoN_eq]; positivity

/-- `ρ μ(S²) ≤ E` and `ρ μ(S²) ≤ ρ D_N + 124 ρ`. -/
theorem energy_bound : ∃ E : ℝ, 1 ≤ E ∧ ∀ N : ℕ, 3 ≤ N → ∀ X : Configuration N, IsMinimizer X →
    rhoN N * (Excess.excessMeasure X).real univ ≤ rhoN N * (Vstar N - AN N) + 124 * rhoN N ∧
    rhoN N * (Excess.excessMeasure X).real univ ≤ E := by
  obtain ⟨c, C, hc, hC, h⟩ := twoSidedBounds
  have hk := Real.sqrt_pos.2 kappa0_pos
  refine ⟨√kappa0 * C + 124 * √kappa0 + 1, by nlinarith, fun N hN X hX => ?_⟩
  have h1 := Excess.excess_le hN hX
  have h2 := rho_nonneg N
  have hN1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  have h4 : rhoN N * (Vstar N - AN N) ≤ √kappa0 * C := by
    calc _ ≤ rhoN N * (C * √(N : ℝ)) := mul_le_mul_of_nonneg_left (h N (by omega)).2 h2
      _ = _ := by rw [rhoN_eq]; field_simp
  have h5 : rhoN N ≤ √kappa0 := by rw [rhoN_eq]; exact div_le_self hk.le hN1
  constructor <;> nlinarith

/-! ## The families of balls -/

/-- Index types: the squares, and the collar nets. `nn 0 = n'`, `nn (i+1) = n_i`. -/
def IdxT (nn : ℕ → ℕ) (J : ℕ) : ℕ → Type
  | 0 => Sq J
  | k + 1 => Sq J × (Fin 4 × Fin 3 × Fin (2 * nn k + 1))

instance (nn : ℕ → ℕ) (J : ℕ) : ∀ k, Fintype (IdxT nn J k)
  | 0 => inferInstanceAs (Fintype (Sq J))
  | k + 1 => inferInstanceAs (Fintype (Sq J × (Fin 4 × Fin 3 × Fin (2 * nn k + 1))))

def IdxY (nn : ℕ → ℕ) (J : ℕ) : ∀ k, IdxT nn J k → Space
  | 0, q => (frameQ (J := J) q).u
  | k + 1, a => gnom a.1.1 (centre a.1 + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * netPt (nn k) a.2)

def IdxR (nn : ℕ → ℕ) (J : ℕ) : ℕ → ℝ
  | 0 => 100 * (1 / 2) ^ J
  | k + 1 => 10 * (1 / 2) ^ J / nn k

theorem norm_gnom (f : Fin 6) (z : ℂ) : ‖gnom f z‖ = 1 := by
  have h := Paper3.SqrtUpper.A.gnomF_unit (Paper3.SqrtUpper.A.face f) z
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem card_Sq (J : ℕ) : (Fintype.card (Sq J) : ℝ) * ((1 / 2) ^ J) ^ 2 = 6 := by
  have : Fintype.card (Sq J) = 6 * (2 ^ J * 2 ^ J) := by simp [Sq]
  rw [this]; push_cast
  have h : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
  calc _ = 6 * ((2 : ℝ) ^ J * (1 / 2) ^ J) ^ 2 := by ring
    _ = 6 := by rw [h]; ring

variable {N : ℕ}

/-- **Choice of the rotation and of the level.** -/
theorem exists_rot_level (hH : RotStatement) {X : Configuration N} (hN : 3 ≤ N) (hX : IsMinimizer X) {E : ℝ}
    (hE : rhoN N * (Excess.excessMeasure X).real univ ≤ E) (nn : ℕ → ℕ) (hnn : ∀ k, 1 ≤ nn k) (I J₀ : ℕ) (𝒥 : Finset ℕ)
    (h𝒥 : 𝒥.Nonempty) (Bad : Frame → ℕ → Prop) (hbad : ∀ R : Frame, ∑ q : Sq J₀, enQ X R q ≤ 480000 * E →
      4 * (open Classical in 𝒥.filter fun J => Bad R J).card ≤ 𝒥.card) :
    ∃ R : Frame, ∃ J ∈ 𝒥, ¬Bad R J ∧ ∑ q : Sq J, enQ X R q ≤ 480000 * E ∧
      ∀ k < I, ∑ q : Sq J, coll X R (nn k) q ≤ 2 ^ (k + 4) * (21600 / nn k) * E := by
  classical
  haveI := Excess.excessMeasure_isFinite (by omega) (KeptMargin.separated_of_minimizer hN hX)
  set μ := Excess.excessMeasure X
  have hρ := rho_nonneg N
  have h1 := hH μ (Sq J₀) (fun q => (frameQ q).u) (100 * (1 / 2) ^ J₀) 𝒥 (I + 1) (fun J k => IdxT nn J k)
    (fun J k => IdxY nn J k) (fun J k => IdxR nn J k) (fun q => U.CubeMis.norm_u _) (fun J k i => by
      cases k
      · exact U.CubeMis.norm_u _
      · exact norm_gnom _ _) (by positivity) (fun J k => by cases k <;> simp only [IdxR] <;> positivity)
  obtain ⟨R, hR1, hR2⟩ := h1
  have e0 : ∀ J : ℕ, ∑ q : Sq J, enQ X R q = rhoN N * ∑ q : Sq J,
      μ.real {p : Point | ‖(p : Space) - act R (frameQ q).u‖ ≤ 100 * (1 / 2) ^ J} := fun J => by
    rw [Finset.mul_sum]; rfl
  have c0 : ∀ J : ℕ, rhoN N * (8 * (Fintype.card (Sq J) * (100 * (1 / 2) ^ J) ^ 2 * μ.real univ)) ≤ 480000 * E := by
    intro J
    calc _ = 80000 * ((Fintype.card (Sq J) : ℝ) * ((1 / 2) ^ J) ^ 2) * (rhoN N * μ.real univ) := by ring
      _ ≤ 80000 * 6 * E := by rw [card_Sq]; gcongr
      _ = _ := by ring
  have hE0 : ∑ q : Sq J₀, enQ X R q ≤ 480000 * E := by
    rw [e0]; exact (mul_le_mul_of_nonneg_left hR1 hρ).trans (c0 J₀)
  have h2 := hbad R hE0
  -- a level that is good for both
  obtain ⟨J, hJ, hg1, hg2⟩ : ∃ J ∈ 𝒥, ¬Bad R J ∧ ¬∃ k < I + 1, 2 ^ (k + 3) * (Fintype.card (IdxT nn J k) *
      IdxR nn J k ^ 2 * μ.real univ) < ∑ i, μ.real {p : Point | ‖(p : Space) - act R (IdxY nn J k i)‖ ≤ IdxR nn J k} := by
    by_contra hcon
    push Not at hcon
    have hsub : 𝒥 ⊆ (𝒥.filter fun J => Bad R J) ∪ (𝒥.filter fun J => ∃ k < I + 1, 2 ^ (k + 3) *
        (Fintype.card (IdxT nn J k) * IdxR nn J k ^ 2 * μ.real univ) <
        ∑ i, μ.real {p : Point | ‖(p : Space) - act R (IdxY nn J k i)‖ ≤ IdxR nn J k}) := by
      intro J hJ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hb : Bad R J
      · exact Or.inl ⟨hJ, hb⟩
      · exact Or.inr ⟨hJ, hcon J hJ hb⟩
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := h𝒥.card_pos
    have h5 : (𝒥.filter fun J => Bad R J).card ≤ (𝒥.filter fun J => Bad R J).card := le_rfl
    omega
  push Not at hg2
  refine ⟨R, J, hJ, hg1, ?_, fun k hk => ?_⟩
  · rw [e0]
    refine (mul_le_mul_of_nonneg_left (hg2 0 (Nat.succ_pos _)) hρ).trans ((le_of_eq ?_).trans (c0 J))
    change rhoN N * (2 ^ (0 + 3) * (Fintype.card (Sq J) * (100 * (1 / 2) ^ J) ^ 2 * μ.real univ)) = _
    norm_num
  · have h3 := mul_le_mul_of_nonneg_left (hg2 (k + 1) (by omega)) hρ
    have hn1 : (1 : ℝ) ≤ nn k := by exact_mod_cast hnn k
    have e1 : ∑ q : Sq J, coll X R (nn k) q = rhoN N * ∑ i : IdxT nn J (k + 1),
        μ.real {p : Point | ‖(p : Space) - act R (IdxY nn J (k + 1) i)‖ ≤ IdxR nn J (k + 1)} := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_prod_type' (fun (q : Sq J) (a : Fin 4 × Fin 3 × Fin (2 * nn k + 1)) =>
        enB X (act R (gnom q.1 (centre q + (((1 / 2 : ℝ) ^ J : ℝ) : ℂ) * netPt (nn k) a))) (10 * (1 / 2) ^ J / nn k))).symm
    have e2 : (Fintype.card (IdxT nn J (k + 1)) : ℝ) = Fintype.card (Sq J) * (12 * (2 * nn k + 1)) := by
      change ((Fintype.card (Sq J × (Fin 4 × Fin 3 × Fin (2 * nn k + 1))) : ℕ) : ℝ) = _
      rw [show Fintype.card (Sq J × (Fin 4 × Fin 3 × Fin (2 * nn k + 1))) =
        Fintype.card (Sq J) * (4 * (3 * (2 * nn k + 1))) by
          rw [Fintype.card_prod (Sq J)]; congr 1; simp, Nat.cast_mul]
      push_cast; ring
    rw [e1]
    refine h3.trans ?_
    rw [e2]
    change rhoN N * (2 ^ (k + 1 + 3) * (Fintype.card (Sq J) * (12 * (2 * nn k + 1)) * (10 * (1 / 2) ^ J / nn k) ^ 2 *
      μ.real univ)) ≤ _
    calc _ = 2 ^ (k + 4) * (1200 * (2 * nn k + 1) / nn k ^ 2 * ((Fintype.card (Sq J) : ℝ) * ((1 / 2) ^ J) ^ 2)) *
          (rhoN N * μ.real univ) := by rw [show k + 1 + 3 = k + 4 by ring]; field_simp; ring
      _ ≤ 2 ^ (k + 4) * (21600 / nn k) * E := by
          rw [card_Sq]
          have : 1200 * (2 * (nn k : ℝ) + 1) / nn k ^ 2 * 6 ≤ 21600 / nn k := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          gcongr

/-! ## The scale -/

open Classical in
/-- Pigeonhole over the disjoint windows. -/
theorem exists_window {ι : Type*} [Fintype ι] {I : ℕ} {w : ℕ → ι → ℝ} {l : ℕ → ℝ} {b : ι → ℝ} {ε₀ C : ℝ} (hε : 0 < ε₀)
    (hl : ∀ i < I, 0 < l i) (hb : ∀ q, 0 ≤ b q) (hw : ∀ i < I, ∀ q, w i q ≤ b q)
    (hdis : ∀ i < I, ∀ j < I, i ≠ j → ∀ q, w i q ≠ 0 → w j q = 0) (hC : ∑ q, b q ≤ C)
    (hsum : (C + 1) / ε₀ ≤ ∑ i ∈ Finset.range I, 1 / l i) : ∃ i < I, l i * ∑ q, w i q ≤ ε₀ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ q, ∑ i ∈ Finset.range I, w i q ≤ b q := by
    intro q
    by_cases h : ∃ i < I, w i q ≠ 0
    · obtain ⟨i, hi, hne⟩ := h
      rw [Finset.sum_eq_single i]
      · exact hw i hi q
      · intro j hj hji
        exact hdis i hi j (Finset.mem_range.1 hj) hji.symm q hne
      · intro h; exact absurd (Finset.mem_range.2 hi) h
    · push Not at h
      rw [Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.1 hi)]; exact hb q
  have h2 : ∑ i ∈ Finset.range I, ε₀ * (1 / l i) ≤ ∑ i ∈ Finset.range I, ∑ q, w i q := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h3 := hl i (Finset.mem_range.1 hi)
    rw [mul_one_div, div_le_iff₀ h3, mul_comm]
    exact (hcon i (Finset.mem_range.1 hi)).le
  rw [← Finset.mul_sum, Finset.sum_comm] at h2
  have h4 : ∑ q, ∑ i ∈ Finset.range I, w i q ≤ C := (Finset.sum_le_sum fun q _ => h1 q).trans hC
  rw [div_le_iff₀ hε] at hsum
  linarith

/-! ## `NodeS` -/

theorem trB_nonneg {X : Configuration N} {R : Frame} {n n' J : ℕ} {q : Sq J} {b : Bi} {e : ℝ}
    (h : TrB X R n n' q b e) : 0 ≤ e := by
  have hρ := rho_nonneg N
  rcases h with h | ⟨-, b', -, h⟩ | ⟨-, h⟩
  · exact le_trans (by positivity) h
  · have := coll_nonneg X R n q hρ; have := dev_nonneg X R q b'
    exact le_trans (by positivity) h
  · have := coll_nonneg X R n' q hρ; have := dev_nonneg X R q b
    exact le_trans (by positivity) h

/-- `(J + 1)/2^J` and `4^{−J}` are small at the levels that are used, for large `N`. -/
theorem levels_small {x : ℝ} (hx : 0 < x) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rhoN N ≤ x ∧
    ∀ J : ℕ, InR N J → ((J : ℝ) + 1) / 2 ^ J ≤ x ∧ (1 / 4 : ℝ) ^ J ≤ x := by
  have h1 : Tendsto (fun J : ℕ => ((J : ℝ) + 1) / 2 ^ J) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
    have := a.add b
    rw [add_zero] at this
    exact this.congr fun J => by rw [pow_one, pow_zero]; ring
  have h2 : Tendsto (fun J : ℕ => (1 / 4 : ℝ) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨Js, hJs⟩ := eventually_atTop.1 ((h1.eventually (ge_mem_nhds hx)).and (h2.eventually (ge_mem_nhds hx)))
  have h3 : Tendsto (fun N => rhoN N ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_rho.rpow_const (p := (2 / 5 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_rho.eventually (ge_mem_nhds hx)).and
    (h3.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2) ^ Js by positivity))))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨a1, a2⟩ := hN₁ N ((le_max_left _ _).trans hN)
  refine ⟨a1, fun J hJ => hJs J ?_⟩
  have h4 := hJ.2.trans_lt a2
  by_contra hc
  push Not at hc
  exact absurd h4 (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc.le))

set_option maxHeartbeats 4000000 in
/-- **`NodeS` from the sub-nodes.** The sub-nodes on `X` may use the statements of the other nodes. -/
theorem nodeS_of (hW : WindowStatement) (hRo : RoundStatement) (hH : RotStatement) (hGr : GridStatement)
    (hFr : FrameStatement) (hL : FieldStatement → GainStatement → LightStatement) (hV : FieldStatement → BVStatement)
    (hA : BVStatement → NodeB → AlignStatement) (hT : BVStatement → TraceStatement)
    (hB : CutStatement → BlockStatement) (hFa : FanStatement) (hWr : WriteStatement) : NodeS := by
  classical
  intro _ hGain hNB hField hCut K m₀ hK hm₀ ε hε
  have hV := hV hField
  replace hL := hL hField hGain
  replace hA := hA hV hNB
  replace hT := hT hV
  replace hB := hB hCut
  -- absolute constants
  obtain ⟨Cr, hCr, hRo⟩ := hRo
  obtain ⟨⟨Ca, hCa, hG1, hG2⟩, hGe⟩ := hGr
  have hG : GridBody Ca := ⟨hCa, hG1, hG2⟩
  obtain ⟨Cf, hCf, hFr⟩ := hFr
  obtain ⟨Ct, hCt, hT⟩ := hT
  obtain ⟨Cn, hCn, hFa⟩ := hFa
  obtain ⟨Cw, hCw, hWr⟩ := hWr
  obtain ⟨E, hE1, hE⟩ := energy_bound
  set K' : ℝ := 2 * Ca ^ 2 * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hCaR : (1 : ℝ) ≤ Ca := by exact_mod_cast hCa
  set S : ℝ := 480000 * E + 6 with hS
  have hS0 : 0 < S := by positivity
  set C₇ : ℝ := 2 + 27 * Cn ^ 2 * Ct * K' with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  set C₈ : ℝ := 124 + 3 * Cn * E + C₇ * S +
    K * (Cr * (2 * Ca * (Ct * (1036800 * E + 3 * S + 1) + Ca) + Cf)) + Cw * K + 1 with hC₈
  have hC₈1 : 1 ≤ C₈ := by
    have : 0 ≤ 124 + 3 * Cn * E + C₇ * S +
      K * (Cr * (2 * Ca * (Ct * (1036800 * E + 3 * S + 1) + Ca) + Cf)) + Cw * K := by positivity
    linarith
  obtain ⟨ε₀, hε₀, hε1, hCnε, hε₀ε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ Cn * ε₀ ≤ 1 ∧ C₈ * ε₀ ≤ ε := by
    refine ⟨min 1 (min (1 / Cn) (ε / C₈)), by positivity, min_le_left _ _, ?_, ?_⟩
    · calc Cn * _ ≤ Cn * (1 / Cn) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp
    · calc C₈ * _ ≤ C₈ * (ε / C₈) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = ε := by field_simp
  -- the scales
  obtain ⟨I, M, n, hs, hwin, hsum⟩ := hW ε₀ ((3 * Ct * S + 1) / ε₀) hε₀ hε1
  have hM0 : ∀ i < I, 0 < mOf (M i) := fun i hi => by
    have : (0 : ℝ) < M i := by exact_mod_cast (hs i hi).1
    unfold mOf; positivity
  have hl1 : ∀ i < I, 1 ≤ lg (mOf (M i)) := fun i hi => one_le_lg (hM0 i hi) ((hs i hi).2.1.trans (by norm_num))
  obtain ⟨L, hL1, hLi⟩ := exists_ge (fun i => lg (mOf (M i))) I
  obtain ⟨nM, hnM1, hnMi⟩ := exists_ge (fun i => (n i : ℝ)) I
  obtain ⟨mm, hmm0, hmmi⟩ := exists_pos_le (fun i => mOf (M i)) I hM0
  have hL0 : 0 < L := by linarith
  have hnM0 : 0 < nM := by linarith
  set ε₁ : ℝ := ε₀ / L with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁ε₀ : ε₁ ≤ ε₀ := div_le_self hε₀.le hL1
  have hlε : ∀ i < I, lg (mOf (M i)) * ε₁ ≤ ε₀ := fun i hi => by
    calc _ ≤ L * ε₁ := by gcongr; exact hLi i hi
      _ = ε₀ := by rw [hε₁]; field_simp
  set η : ℝ := ε₁ / nM with hη
  have hη0 : 0 < η := by positivity
  have hnη : ∀ i < I, (n i : ℝ) * η ≤ ε₁ := fun i hi => by
    calc _ ≤ nM * η := by gcongr; exact hnMi i hi
      _ = ε₁ := by rw [hη]; field_simp
  have hηε : η ≤ ε₁ := div_le_self hε₁0.le hnM1
  obtain ⟨t, ht, hL⟩ := hL η hη0
  obtain ⟨N₁, hL⟩ := hL η hη0
  -- `n'`
  obtain ⟨n', hn'⟩ := exists_nat_ge (8 * nM + nM / (ε₁ * t) + L / ε₀)
  have hx1 : 0 < nM / (ε₁ * t) := by positivity
  have hx2 : 0 < L / ε₀ := by positivity
  have hn'0 : (0 : ℝ) < n' := by linarith
  have hn'8 : ∀ i < I, 8 * n i ≤ n' := fun i hi => by
    have h : (8 : ℝ) * n i ≤ n' := by linarith [hnMi i hi]
    exact_mod_cast h
  have hnn' : ∀ i < I, (n i : ℝ) / n' ≤ ε₁ * t := fun i hi => by
    rw [div_le_iff₀ hn'0]
    have h1 : nM ≤ n' * (ε₁ * t) := by rw [← div_le_iff₀ (by positivity)]; linarith
    linarith [hnMi i hi]
  have hLn' : ∀ i < I, lg (mOf (M i)) / n' ≤ ε₀ := fun i hi => by
    rw [div_le_iff₀ hn'0]
    have h1 : L ≤ n' * ε₀ := by rw [← div_le_iff₀ hε₀]; linarith
    linarith [hLi i hi]
  -- the blocks
  set T₀ : ℝ := 1 / ε₁ with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set κ : ℝ := min (1 / 2) (min (ε₀ * t) (min ε₀ (min (mm / 3) m₀))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ ε₀ * t := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ ε₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ4 : κ ≤ mm / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ5 : κ ≤ m₀ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBi : ∀ i, ∃ (m₁ η₂ : ℝ) (N₀ : ℕ), 0 < m₁ ∧ 0 < η₂ ∧ (i < I → ∀ N : ℕ, N₀ ≤ N → ∀ X : Configuration N,
      IsMinimizer X → ∀ (R : Frame) (J : ℕ), InR N J → ∀ (q : Sq J) (b : Bi), Deep (n i) q b.E →
        enQ X R q ≤ T₀ * (1 / 2) ^ J → dev X R q b ≤ η₂ * ((1 / 2) ^ J) ^ 2 →
        ∃ 𝔟 : Block, 𝔟.βl = b.αl - angleIn (frameQ q) b.E.v ∧ 𝔟.βr = b.αr - angleIn (frameQ q) b.E.v ∧
          m₁ ≤ 𝔟.m ∧ 𝔟.m ≤ κ ∧
          arcLen b.E q * max 0 (𝔟.eLen + K * 𝔟.tol) ≤ (1 + κ) * enI X R q + κ * (1 / 2) ^ J) := by
    intro i
    by_cases hi : i < I
    · obtain ⟨m₁, η₂, N₀, h1, h2, h3⟩ := hB K κ T₀ (n i) hK hκ0 (by linarith) hT₀0 (hs i hi).2.2.1
      exact ⟨m₁, η₂, N₀, h1, h2, fun _ => h3⟩
    · exact ⟨1, 1, 0, one_pos, one_pos, fun h => absurd h hi⟩
  choose m₁i η₂i Ni hm₁i hη₂i hBi using hBi
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_pos_le m₁i I fun i _ => hm₁i i
  obtain ⟨η₂B, hη₂B, hη₂Ble⟩ := exists_pos_le η₂i I fun i _ => hη₂i i
  obtain ⟨N₂, hN₂⟩ := exists_natGe Ni I
  set η₂ : ℝ := min η₂B (ε₁ * t / n') with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  have hη₂n' : (n' : ℝ) * η₂ ≤ ε₁ * t := by
    calc _ ≤ (n' : ℝ) * (ε₁ * t / n') := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hη₂n : ∀ i < I, (n i : ℝ) * η₂ ≤ ε₁ * t := fun i hi => by
    refine le_trans ?_ hη₂n'
    have : (n i : ℝ) ≤ n' := by exact_mod_cast (by have := hn'8 i hi; omega : n i ≤ n')
    gcongr
  -- traces and alignment
  have hTi : ∀ i, ∃ N₀ : ℕ, i < I → ∀ N : ℕ, N₀ ≤ N →
    ∀ X : Configuration N, IsMinimizer X → ∀ (R : Frame) (J : ℕ), InR N J →
      (∀ (q q' : Sq J) (b b' : Bi) (e e' : ℝ), q ≠ q' → TrB X R (n i) n' q b e → TrB X R (n i) n' q' b' e' →
        bdP q q' (fun x => misor (turn q q' + b.ang x - b'.ang x)) ≤
          Ct * (e + e' + η * (enQ X R q + enQ X R q' + ((1 / 2) ^ J) ^ 2))) ∧
      ∀ (q : Sq J) (b : Bi), Deep (n i) q b.E → |b.αr - b.αl| ≤ π / 6 → |b.αr - b.αl| * small q b.E ≤
        Ct * (enQ X R q + n' / (1 / 2) ^ J * dev X R q b + n i / n' * (1 / 2) ^ J + η * ((1 / 2) ^ J) ^ 2) := by
    intro i
    by_cases hi : i < I
    · obtain ⟨N₀, h⟩ := hT (n i) n' η (hs i hi).2.2.1 (hn'8 i hi) hη0
      exact ⟨N₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose NT hT using hTi
  obtain ⟨N₃, hN₃⟩ := exists_natGe NT I
  obtain ⟨N₄, hA⟩ := hA η₂ T₀ (480000 * E) ε₁ hη₂0 hT₀0 (by positivity) hε₁0
  obtain ⟨N₅, hN₅3, hN₅⟩ := levels_small (show 0 < min ε₀ (min (m₁ / Cn) (m₁ / Cw)) by positivity)
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hN2, hN3, hN4, hN5⟩ := hN
  have hN33 : 3 ≤ N := hN₅3.trans hN5
  obtain ⟨X, hX⟩ := exists_minimizer N
  have hρ := rho_nonneg N
  obtain ⟨hEρ, hEN⟩ := hE N hN33 X hX
  obtain ⟨hρε, hlev⟩ := hN₅ N hN5
  -- the rotation and the level
  obtain ⟨J₀, 𝒥, hJ₀, h𝒥, h𝒥R, hA⟩ := hA N hN4
  let nn : ℕ → ℕ := fun k => if k = 0 then n' else if k - 1 < I then n (k - 1) else 1
  have hnn : ∀ k, 1 ≤ nn k := by
    intro k
    have : 1 ≤ n' := by exact_mod_cast (Nat.cast_pos (α := ℝ)).1 hn'0
    simp only [nn]; split_ifs with h1 h2
    exacts [this, by have := (hs _ h2).2.2.1; omega, le_rfl]
  obtain ⟨R, J, hJ𝒥, hgood, hen, hcoll⟩ := exists_rot_level hH hN33 hX hEN nn hnn (I + 1) J₀ 𝒥 h𝒥
    (fun R J => ¬GoodLevel X R η₂ T₀ ε₁ J) (fun R h => by convert hA X hX R h)
  rw [not_not] at hgood
  have hJ := h𝒥R J hJ𝒥
  obtain ⟨hJ1, hJ2⟩ := hlev J hJ
  obtain ⟨𝒳, h𝒳, hβ⟩ := hgood
  set h : ℝ := (1 / 2) ^ J with hh
  have h0 : 0 < h := by positivity
  have hβ' : ∀ q : Sq J, ∃ b : Bi, |b.αr - b.αl| ≤ π / 6 ∧
      (q ∉ 𝒳 → enQ X R q ≤ T₀ * h → dev X R q b ≤ η₂ * h ^ 2) := by
    intro q
    by_cases h1 : q ∉ 𝒳 ∧ enQ X R q ≤ T₀ * h
    · obtain ⟨b, hb⟩ := hβ q h1.1 h1.2
      exact ⟨b, hb.1, fun _ _ => hb.2⟩
    · exact ⟨cBi (frameQ q) 0, by simp [cBi]; positivity, fun a b => absurd ⟨a, b⟩ h1⟩
  choose β hβ using hβ'
  set en : Sq J → ℝ := fun q => enQ X R q + h ^ 2 with hend
  have hen0 : ∀ q, 0 ≤ en q := fun q => add_nonneg (enQ_nonneg X R q hρ) (by positivity)
  have hSen : ∑ q, en q ≤ S := by
    rw [hend, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Sq]
    linarith
  -- the constants
  have hPar : ∀ i < I, Par Cn Ct ε₀ ε₁ T₀ t η η η₂ κ m₀ (mOf (M i)) K K' (n i) n' := fun i hi =>
    { ε₀_pos := hε₀, ε₀_le := hε1, ε₁_pos := hε₁0, ε₁_le := hε₁ε₀.trans hε1, Cn_ge := hCn, Ct_ge := hCt, Cnε := hCnε
      t_pos := ht, δ_pos := hη0, η₂_pos := hη₂0, hT₀ := by rw [hT₀]; field_simp; exact le_rfl
      hη := hnη i hi, hδ := hnη i hi, hδ' := hηε, hη₂ := hη₂n i hi, hη₂' := hη₂n', hn' := hnn' i hi
      hn := (hs i hi).2.2.1, m_pos := hM0 i hi, m_le := (hs i hi).2.1, hnm := (hs i hi).2.2.2.2.1
      κ_pos := hκ0, hκ := hκ2, hκ₀ := hκ3
      hκm := hκ4.trans (div_le_div_of_nonneg_right (hmmi i hi) (by norm_num)), hκm₀ := hκ5, K'_nonneg := hK'0 }
  -- the scale
  obtain ⟨i, hi, hw⟩ := exists_window (I := I) (b := fun q => 3 * Ct * en q) (C := 3 * Ct * S)
    (w := fun i q => winMass X R 𝒳 T₀ t ε₀ (mOf (M i)) (n i) q (β q)) (l := fun i => lg (mOf (M i))) hε₀
    (fun i hi => by linarith [hl1 i hi]) (fun q => by have := hen0 q; positivity)
    (fun i hi q => by
      unfold winMass
      split_ifs with hc
      · obtain ⟨c1, c2, c3, c4, -⟩ := hc
        have b1 := (hβ q).1
        have b2 := (hβ q).2 c1 c3
        exact jump_le (hPar i hi) hρ c2 b2 ((hT i hi N ((hN₃ i hi).trans hN3) X hX R J hJ).2 q (β q) c4 b1)
      · have := hen0 q; positivity)
    (fun i hi j hj hij q hne => by
      have h1 : Win ε₀ (mOf (M i)) (β q).G := by
        by_contra hc
        apply hne; dsimp only [winMass]; rw [if_neg fun hh => hc hh.2.2.2.2]
      dsimp only [winMass]
      rw [if_neg]
      rintro ⟨-, -, -, -, h2⟩
      have hli := hl1 i hi
      have hlj := hl1 j hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact absurd (h1.1.trans h2.2) (not_lt.2 (hwin i j hlt hj))
      · exact absurd (h2.1.trans h1.2) (not_lt.2 (hwin j i hlt hi)))
    (by rw [← Finset.mul_sum]; gcongr) hsum
  set m := mOf (M i) with hm
  obtain ⟨hMi, hm1, hn8, hsc1, hsc2, hsc3⟩ := hs i hi
  have hl := hl1 i hi
  have hmpos := hM0 i hi
  rw [← hm] at hm1 hsc1 hsc2 hsc3 hl hmpos
  -- the squares
  have hcell := fun q : Sq J => cell (m₁ := m₁) (hPar i hi) hFa (X := X) (R := R) (q := q) (𝒳 := 𝒳) (β := β q) hρ
    (by
      have h1 : (1 / 4 : ℝ) ^ J ≤ m₁ / Cn := hJ2.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by linarith)] at h1; linarith)
    (hL N hN1 X hX R J hJ q) (hβ q).2
    (fun h1 h2 h3 => by
      obtain ⟨𝔟, b1, b2, b3, b4, b5⟩ := hBi i hi N ((hN₂ i hi).trans hN2) X hX R J hJ q (β q) h1 h2
        (h3.trans (by gcongr; exact (min_le_left _ _).trans (hη₂Ble i hi)))
      exact ⟨𝔟, b1, b2, (hm₁le i hi).trans b3, b4, b5⟩)
    (fun h1 => (hT i hi N ((hN₃ i hi).trans hN3) X hX R J hJ).2 q (β q) h1 (hβ q).1)
  choose bs bt e p c1 c2 c3 c4 c5 c6 using hcell
  have hfr := hFr J m hmpos hm1
  set g : Sq J → ℝ := fun q => winMass X R 𝒳 T₀ t ε₀ m (n i) q (β q) with hg
  obtain ⟨Φ, hΦ1, hΦ2⟩ := macro_bound (K := K) (δ := η) hG (by linarith : 0 ≤ Ct) (by linarith : 0 ≤ Cr) hK hη0.le hmpos hm1
    (hRo (M i) hMi hm1).2 hfr (bs := bs) (bt := bt) (e := e) (g := g) (en := en)
    (B := fun q => (1 + 3 * Cn * ε₀) * enI X R q + C₇ * ε₀ * en q) (p := p) hen0 (fun q => trB_nonneg (c1 q))
    (fun q q' hne => by
      refine ((hT i hi N ((hN₃ i hi).trans hN3) X hX R J hJ).1 q q' _ _ _ _ hne (c1 q) (c1 q')).trans ?_
      have h1 : (0 : ℝ) ≤ h ^ 2 := by positivity
      have h2 : enQ X R q + enQ X R q' + h ^ 2 ≤ en q + en q' := by simp only [hend]; linarith
      gcongr) c3 c4 c5 c6
  obtain ⟨P, hP1, hP2⟩ := hWr K m₀ J Φ hK hm₀ (fun q j => ⟨(hΦ1 q j).1, by
    have h1 : (1 / 4 : ℝ) ^ J ≤ m₁ / Cw := hJ2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at h1
    linarith [(hΦ1 q j).2]⟩) ε₀ hε₀
  refine ⟨P, hP1, hP2.trans ?_⟩
  -- the sums
  have s1 : ∑ q, ((1 + 3 * Cn * ε₀) * enI X R q + C₇ * ε₀ * en q) ≤
      rhoN N * (Vstar N - AN N) + ε₀ * (124 + 3 * Cn * E + C₇ * S) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := hGe N X hN33 hX R J
    have h2 : rhoN N ≤ ε₀ := hρε.trans (min_le_left _ _)
    have h3 : 3 * Cn * ε₀ * ∑ q : Sq J, enI X R q ≤ 3 * Cn * ε₀ * E := by gcongr; exact h1.trans hEN
    have h4 : C₇ * ε₀ * ∑ q, en q ≤ C₇ * ε₀ * S := by gcongr
    nlinarith
  have s2 : ∑ q : Sq J, e q ≤ ∑ q : Sq J, coll X R (n i) q + ∑ q : Sq J, coll X R n' q + 2 * ε₁ * S + ε₁ := by
    have h1 : ∑ q : Sq J, (if q ∈ 𝒳 then h else 0) ≤ ε₁ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) h𝒳
      congr 3; ext q; simp
    have h2 : 2 * ε₁ * ∑ q, en q ≤ 2 * ε₁ * S := by gcongr
    calc _ ≤ ∑ q, (coll X R (n i) q + coll X R n' q + 2 * ε₁ * en q + (if q ∈ 𝒳 then h else 0)) :=
          Finset.sum_le_sum fun q _ => c2 q
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
  have hE0 : 0 < E := by linarith
  have hl0 : 0 < lg m := by linarith
  have s3 : lg m * ∑ q : Sq J, coll X R (n i) q ≤ ε₀ * (691200 * E) := by
    have h1 := hcoll (i + 1) (by omega)
    have e1 : nn (i + 1) = n i := by simp [nn, hi]
    rw [e1] at h1
    calc _ ≤ lg m * (2 ^ (i + 1 + 4) * (21600 / n i) * E) := by gcongr
      _ = (lg m * 2 ^ i) / n i * (691200 * E) := by rw [show i + 1 + 4 = i + 5 by ring, pow_add]; field_simp; norm_num
      _ ≤ _ := by
          gcongr
          rw [div_le_iff₀ hn0]; exact hsc1
  have s4 : lg m * ∑ q : Sq J, coll X R n' q ≤ ε₀ * (345600 * E) := by
    have h1 := hcoll 0 (Nat.succ_pos _)
    have e1 : nn 0 = n' := by simp [nn]
    rw [e1] at h1
    calc _ ≤ lg m * (2 ^ (0 + 4) * (21600 / n') * E) := by gcongr
      _ = lg m / n' * (345600 * E) := by field_simp; norm_num
      _ ≤ _ := by gcongr; exact hLn' i hi
  have s5 : lg m * ε₁ ≤ ε₀ := hlε i hi
  have s6 : lg m * ∑ q, (Ct * (e q + η * en q) + Ca * g q) ≤ ε₀ * (Ct * (1036800 * E + 3 * S + 1) + Ca) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : lg m * ∑ q, e q ≤ ε₀ * (1036800 * E + 2 * S + 1) := by
      have h2 := mul_le_mul_of_nonneg_left s2 hl0.le
      have h3 := mul_le_mul_of_nonneg_right s5 hS0.le
      nlinarith
    have h4 : lg m * (η * ∑ q, en q) ≤ ε₀ * S := by
      calc _ ≤ lg m * (ε₁ * S) := by gcongr; exact Finset.sum_nonneg fun q _ => hen0 q
        _ = lg m * ε₁ * S := by ring
        _ ≤ _ := by gcongr
    calc _ = Ct * (lg m * ∑ q, e q + lg m * (η * ∑ q, en q)) + Ca * (lg m * ∑ q, g q) := by ring
      _ ≤ Ct * (ε₀ * (1036800 * E + 2 * S + 1) + ε₀ * S) + Ca * ε₀ := by gcongr
      _ = _ := by ring
  have s7 : K * (Cr * (lg m * (2 * Ca * ∑ q, (Ct * (e q + η * en q) + Ca * g q)) + Cf * (√m * lg m))) ≤
      ε₀ * (K * (Cr * (2 * Ca * (Ct * (1036800 * E + 3 * S + 1) + Ca) + Cf))) := by
    have h1 : Cf * (√m * lg m) ≤ Cf * ε₀ := by gcongr
    calc _ = K * (Cr * (2 * Ca * (lg m * ∑ q, (Ct * (e q + η * en q) + Ca * g q)) + Cf * (√m * lg m))) := by ring
      _ ≤ K * (Cr * (2 * Ca * (ε₀ * (Ct * (1036800 * E + 3 * S + 1) + Ca)) + Cf * ε₀)) := by gcongr
      _ = _ := by ring
  have s8 : Cw * K * (((J : ℝ) + 1) / 2 ^ J) ≤ ε₀ * (Cw * K) := by
    have h1 : ((J : ℝ) + 1) / 2 ^ J ≤ ε₀ := hJ1.trans (min_le_left _ _)
    calc _ ≤ Cw * K * ε₀ := by gcongr
      _ = _ := by ring
  have s9 : C₈ * ε₀ = ε₀ * (124 + 3 * Cn * E + C₇ * S) +
      ε₀ * (K * (Cr * (2 * Ca * (Ct * (1036800 * E + 3 * S + 1) + Ca) + Cf))) + ε₀ * (Cw * K) + ε₀ := by rw [hC₈]; ring
  linarith

end Paper3.SqrtLimit.S
