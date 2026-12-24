import SqrtLimit.U.Patch.Def
import SqrtUpper.A.AssemblyA

/-!
# Node G (`PatchProp`), part 10: existence of the fine atlas

`exists_wall`: the hypotheses of `NodeW` follow from `wall_hyps` (`Patch/Hol.lean`) if `C' ≥ max(5120, 40K)`, and its conclusion
is a `Wall`. `exists_setup`: for all large `N` there is a `Setup` with given crude level and arbitrarily small `t`.
Adapted from `SqrtUpper/A/AssemblyA.lean`.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)

/-- The rotation `e^{−id}` with `7/10 θ ≤ |d| ≤ 33/10 θ`: distance to `1`, and the real part of `e^{−id}i`. -/
theorem rot_bounds' {d θ : ℝ} (hθ : θ ≤ 1 / 100) (h1 : 7 / 10 * θ ≤ |d|) (h2 : |d| ≤ 33 / 10 * θ) :
    ‖Complex.exp (-(d : ℂ) * Complex.I) - 1‖ ≤ 33 / 10 * θ ∧
      6 / 10 * θ ≤ |(Complex.exp (-(d : ℂ) * Complex.I) * Complex.I).re| := by
  constructor
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -d)
    rw [show Complex.I * ((-d : ℝ) : ℂ) = -(d : ℂ) * Complex.I by push_cast; ring] at h
    rw [Real.norm_eq_abs, abs_neg] at h
    exact h.trans h2
  · have e : (Complex.exp (-(d : ℂ) * Complex.I) * Complex.I).re = sin d := by
      rw [show -(d : ℂ) * Complex.I = ((-d : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      simp
    rw [e]
    have h3 : |sin d| = sin |d| := by
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h] at *
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [pi_gt_three]))
      · rw [abs_of_nonpos h] at *
        rw [Real.sin_neg]
        refine abs_of_nonpos ?_
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [pi_gt_three])
    have h0 := abs_nonneg d
    rw [h3]
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h] at h1 ⊢; simp; linarith
    · have := Real.sin_gt_sub_cube h
      have h5 : |d| ^ 2 ≤ 1 / 100 := by nlinarith
      have h4 : |d| ^ 3 ≤ |d| * (1 / 100) := by
        rw [pow_succ' |d| 2]; exact mul_le_mul_of_nonneg_left h5 h0
      linarith

/-- The conclusion of `wall_hyps` for fixed constants. -/
def WallHypsAt' (K : ℝ) (J₀ : ℕ) : Prop :=
  ∀ C' : ℝ, 0 ≤ C' → ∀ L J : ℕ, J₀ ≤ J → ∀ e : Edge J,
    L < e.level → ∀ D : ℝ, 0 < D → D ≤ 2 * eps J ^ 2 →
    ∃ a : ℂ, ‖a‖ = 1 ∧
    (∃ O : Set ℂ, IsOpen O ∧ wallRect (100 * D) e.len ⊆ O ∧
      ContDiffOn ℝ 2 (TT a e (fr C' L J e.left)) O ∧ ContDiffOn ℝ 2 (TT a e (fr C' L J e.right)) O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ (TT a e (fr C' L J e.left)) z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ (TT a e (fr C' L J e.right)) z).toLinearMap = 1) ∧
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * tw C' L e.level| ≤ 3 / 5 * tw C' L e.level + 256 * (1 / 4) ^ e.level ∧
      ∀ z ∈ wallRect (100 * D) e.len,
        ‖fderiv ℝ (TT a e (fr C' L J e.left)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * eps J ^ 2 ∧
        ‖fderiv ℝ (TT a e (fr C' L J e.right)) z -
          Complex.exp (-(d : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ‖ ≤ K * eps J ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (TT a e (fr C' L J e.left))) z‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (TT a e (fr C' L J e.right))) z‖ ≤ K

/-- The wall of a low edge. -/
theorem exists_wall (c : Consts) {J₀ : ℕ} (hC₁ : 5120 ≤ c.C') (hW : NodeWAt c.s₀ c.θs c.C₃ c.C₄)
    (hH : WallHypsAt' c.K J₀) {J L : ℕ} (hJ : J₀ ≤ J) {A : ℝ} (hA : 0 < A) (e : Edge J) (he : L < e.level)
    (hθs' : thl c L e.level ≤ c.θs) (hDε : rhoOf A / thl c L e.level ≤ 2 * eps J ^ 2)
    (hKρ : c.K * rhoOf A ≤ thl c L e.level ^ 2) :
    Nonempty (Wall c A (thl c L e.level) e (fr c.C' L J e.left) (fr c.C' L J e.right)) := by
  have hρ := P1.rhoOf_pos hA
  set ρ := rhoOf A with hρdef
  have hθ := thl_pos c L e.level
  have htw := tw_eq c he
  have hθge : c.C' / 2 * eps J ^ 2 ≤ thl c L e.level := by
    refine le_trans ?_ (thl_ge c L e.level)
    rw [eps_sq]
    have h : ((1 : ℝ) / 4) ^ J ≤ (1 / 4) ^ e.level :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (level_le e)
    exact mul_le_mul_of_nonneg_left h (by linarith)
  have hq0 := thl_ge c L e.level
  have hq : (0 : ℝ) < (1 / 4) ^ e.level := by positivity
  have hθs : thl c L e.level ≤ 1 / 100 := hθs'.trans c.θs_le
  have hε := eps_pos J
  have hK := c.hK
  have hC'K := c.hC'K
  obtain ⟨a, ha, ⟨O, hO, hRO, hTm, hTp, hdet⟩, d, ς, hς, hd, hbd⟩ :=
    hH c.C' (by linarith) L J hJ e he _ (div_pos hρ hθ) hDε
  rw [htw] at hd
  set θ := thl c L e.level with hθdef
  -- `7/10 θ ≤ |d| ≤ 33/10 θ`
  have hςabs : |ς * (2 * θ)| = 2 * θ := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * θ)]
    rcases hς with h | h <;> rw [h] <;> norm_num
  have hd' : |d - ς * (2 * θ)| ≤ 13 / 10 * θ := by
    refine hd.trans ?_
    have := mul_le_mul_of_nonneg_right hC₁ hq.le
    linarith
  have hd1 : 7 / 10 * θ ≤ |d| := by
    have := abs_sub_abs_le_abs_sub (ς * (2 * θ)) d
    rw [abs_sub_comm, hςabs] at this; linarith
  have hd2 : |d| ≤ 33 / 10 * θ := by
    have := abs_sub_abs_le_abs_sub d (ς * (2 * θ))
    rw [hςabs] at this; linarith
  obtain ⟨hr1, hr2⟩ := rot_bounds' hθs hd1 hd2
  have hδ : c.K * eps J ^ 2 ≤ θ / 20 := by
    have := mul_le_mul_of_nonneg_right hC'K (sq_nonneg (eps J)); linarith
  have hδ' : c.K ≤ θ ^ 2 / ρ := by rwa [le_div_iff₀ hρ]
  obtain ⟨n, y, lam, V, T, w, hy0, hyn, hyend, hall⟩ :=
    hW ρ (Complex.arg (conj (conj a))) θ e.len (100 * (ρ / θ)) (c.K * eps J ^ 2) c.K
      (TT a e (fr c.C' L J e.left)) (TT a e (fr c.C' L J e.right)) hρ hθ hθs' (len_nonneg e) le_rfl
      (by positivity) hδ hδ'
      ⟨O, hO, hRO, hTm, hTp, hdet⟩ (by
        intro z hz
        obtain ⟨b1, b2, b3, b4⟩ := hbd z hz
        refine ⟨b1, b3, ?_, ?_, b4.trans hδ'⟩
        · set E := Complex.exp (-(d : ℂ) * Complex.I)
          have h1 : ‖E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ‖ ≤ 33 / 10 * θ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            have : (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ) v = (E - 1) * v := by
              simp; ring
            rw [this, norm_mul]
            exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
          have h2 := norm_add_le (fderiv ℝ (TT a e (fr c.C' L J e.right)) z - E • ContinuousLinearMap.id ℝ ℂ)
            (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ)
          rw [sub_add_sub_cancel] at h2
          linarith
        · set E := Complex.exp (-(d : ℂ) * Complex.I)
          have h1 := (fderiv ℝ (TT a e (fr c.C' L J e.right)) z -
            E • ContinuousLinearMap.id ℝ ℂ).le_opNorm Complex.I
          have h3 : (fderiv ℝ (TT a e (fr c.C' L J e.right)) z - E • ContinuousLinearMap.id ℝ ℂ) Complex.I =
              fderiv ℝ (TT a e (fr c.C' L J e.right)) z Complex.I - E * Complex.I := by simp
          rw [h3, Complex.norm_I, mul_one] at h1
          have h4 := Complex.abs_re_le_norm
            (fderiv ℝ (TT a e (fr c.C' L J e.right)) z Complex.I - E * Complex.I)
          rw [Complex.sub_re, abs_sub_comm] at h4
          have h5 := abs_sub_abs_le_abs_sub (E * Complex.I).re
            (fderiv ℝ (TT a e (fr c.C' L J e.right)) z Complex.I).re
          linarith)
  have hs : ∀ i : Fin n, 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := fun i => ⟨by omega, i.isLt⟩
  have hpt := fun i : Fin n => hall (i + 1) (hs i).1 (hs i).2
  simp only [Nat.add_sub_cancel] at hpt
  have hD : 0 < ρ / θ := div_pos hρ hθ
  exact ⟨{
    n := n
    y := y
    rot := a
    norm_rot := ha
    lam := fun i => lam (i + 1)
    lens := fun i =>
      { y₀ := y i
        y₁ := y (i + 1)
        V := V (i + 1)
        T := T (i + 1)
        w := w (i + 1)
        lt := by linarith [(hpt i).1]
        span := (hpt i).2.1
        isOpen := (hpt i).2.2.2.1
        sub := (hpt i).2.2.2.2.1
        cdT := (hpt i).2.2.2.2.2.2.1
        cdw := (hpt i).2.2.2.2.2.2.2.1
        det := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).1
        wlo := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.1
        dw := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.1
        dT := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.1
        dTs := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.2.1
        d2T := fun z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.2.2.2.2 }
    y_zero := hy0
    y_n := hyn
    y_end := hyend
    y₀_eq := fun _ => rfl
    y₁_eq := fun _ => rfl
    gap_ge := fun i hi => (hpt ⟨i, hi⟩).1
    gap_le := fun i hi => (hpt ⟨i, hi⟩).2.1
    lam_lat := fun i => isLat_of_tri (by rw [Complex.norm_conj, ha]) (hpt i).2.2.1
    glue_left := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.1
    glue_right := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.1
    w_le := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.1 }⟩


/-- For all large `N` there is a `Setup` with crude level `M`, arbitrarily small `t`, and the frames `fr`. -/
theorem exists_setup (c : Consts) {J₀ : ℕ} (hC₁ : 5120 ≤ c.C') (hW : NodeWAt c.s₀ c.θs c.C₃ c.C₄)
    (hH : WallHypsAt' c.K J₀) {M : ℕ} (hθM : ∀ l, M < l → thl c M l ≤ c.θs) (X : ℝ) (hX : 0 ≤ X) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ S : Setup c, S.N = N ∧ S.M = M ∧ X * S.t ≤ 1 ∧ M + 5 ≤ S.J ∧
      S.fr = fr c.C' S.M S.J := by
  have hK := c.hK
  set X' : ℝ := X + 2 ^ 20 * 2 ^ M + c.K * 2 ^ 9 * 4 ^ M with hX'
  have hX'1 : 1 ≤ X' := by
    have : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    have : 0 ≤ c.K * 2 ^ 9 * 4 ^ M := by positivity
    rw [hX']; linarith
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / X' by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  set m := max (max n₁ J₀) (M + 2) with hm
  set τ : ℝ := ((1 / 2 : ℝ) ^ m) ^ 15 with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * π / √3 / τ ^ 2)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hρ := P1.rhoOf_pos (cellArea_pos hN0)
  set ρ := rhoOf (cellArea N) with hρdef
  have hρM : ρ < τ := by
    have h1 := rhoOf_cellArea_sq hN0
    have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast (by omega : N₀ ≤ N)
    have h3 := (div_lt_iff₀ (by positivity : 0 < τ ^ 2)).mp (hN₀.trans_le h2)
    rw [← h1, mul_comm (N : ℝ)] at h3
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_right h3 hNr.le)
  have hex : ∃ n, ((1 / 2 : ℝ) ^ n) ^ 15 ≤ ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : ((1 / 2 : ℝ) ^ 15) < 1)
    exact ⟨n, by rw [← pow_mul, mul_comm, pow_mul]; exact hn.le⟩
  classical
  set n := Nat.find hex
  have hlo : ((1 / 2 : ℝ) ^ n) ^ 15 ≤ ρ := Nat.find_spec hex
  have hmn : m < n := by
    by_contra h
    have h1 : ((1 / 2 : ℝ) ^ m) ^ 15 ≤ ((1 / 2 : ℝ) ^ n) ^ 15 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp h)) 15
    linarith
  have hhi : ρ ≤ 2 ^ 15 * ((1 / 2 : ℝ) ^ n) ^ 15 := by
    have h := Nat.find_min hex (m := n - 1) (show n - 1 < n by omega)
    rw [not_le] at h
    have e : (1 / 2 : ℝ) ^ (n - 1) = 2 * (1 / 2) ^ n := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]; ring
    rw [e, mul_pow] at h
    exact h.le
  have hn₁n : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hmn.le
  have hJ₀n : J₀ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hmn.le
  have hMn : M + 2 ≤ n := (le_max_right _ _).trans hmn.le
  set t : ℝ := (1 / 2 : ℝ) ^ n with ht
  have ht0 : 0 < t := by positivity
  have htX : X' * t ≤ 1 := by
    have h1 : t ≤ 1 / X' := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₁n).trans hn₁.le
    rwa [le_div_iff₀ (by linarith), mul_comm] at h1
  have hp1 : 0 ≤ X * t := by positivity
  have hp2 : 0 ≤ 2 ^ 20 * 2 ^ M * t := by positivity
  have hp3 : 0 ≤ c.K * 2 ^ 9 * 4 ^ M * t := by positivity
  rw [hX', add_mul, add_mul] at htX
  have hsm : 2 ^ 20 * 2 ^ M * t ≤ 1 := by linarith
  have hsK : c.K * 2 ^ 9 * 4 ^ M * t ≤ 1 := by linarith
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεt : eps (4 * n) = t ^ 4 := by rw [eps, ← pow_mul, mul_comm]
  have hwall : ∀ e : Edge (4 * n), M < e.level →
      Nonempty (Wall c (cellArea N) (thl c M e.level) e (fr c.C' M (4 * n) e.left) (fr c.C' M (4 * n) e.right)) := by
    intro e he
    have hθ := thl_pos c M e.level
    have h6 : 8 * t ^ 6 ≤ thl c M e.level * 2 ^ M := thl_ge6' c he (level_le e)
    refine exists_wall c hC₁ hW hH (by omega) (cellArea_pos hN0) e he (hθM _ he) ?_ ?_
    · rw [div_le_iff₀ hθ, hεt]
      have hM2 : (0 : ℝ) < 2 ^ M := by positivity
      refine le_of_mul_le_mul_right ?_ hM2
      have a1 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * (t ^ 4) ^ 2)
      have a2 := mul_le_mul_of_nonneg_right hhi hM2.le
      have a3 := mul_le_mul_of_nonneg_right hsm (by positivity : 0 ≤ t ^ 14)
      have a4 : 0 < t ^ 14 := by positivity
      have e1 : 2 ^ 15 * t ^ 15 * 2 ^ M = 1 / 32 * (2 ^ 20 * 2 ^ M * t * t ^ 14) := by ring
      have e2 : 2 * (t ^ 4) ^ 2 * (8 * t ^ 6) = 16 * t ^ 14 := by ring
      linarith
    · have hM4 : (0 : ℝ) < 4 ^ M := by positivity
      refine le_of_mul_le_mul_right ?_ hM4
      have a1 := pow_le_pow_left₀ (by positivity) h6 2
      have e0 : ((2 : ℝ) ^ M) ^ 2 = 4 ^ M := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow (thl c M e.level), e0] at a1
      refine le_trans ?_ a1
      have a3 := mul_le_mul_of_nonneg_right hsK (by positivity : 0 ≤ t ^ 12)
      have a4 : t ^ 14 ≤ t ^ 12 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      calc c.K * ρ * 4 ^ M ≤ c.K * (2 ^ 15 * t ^ 15) * 4 ^ M := by gcongr
        _ = 64 * (c.K * 2 ^ 9 * 4 ^ M * t * t ^ 14) := by ring
        _ ≤ 64 * (c.K * 2 ^ 9 * 4 ^ M * t * t ^ 12) := by gcongr
        _ ≤ (8 * t ^ 6) ^ 2 := by rw [show (8 * t ^ 6) ^ 2 = 64 * (1 * t ^ 12) by ring]; linarith
  exact ⟨{
    n := n
    J := 4 * n
    M := M
    N := N
    hJn := rfl
    hN := hN0
    hJ := by omega
    hM := by omega
    lo := hlo
    hi := hhi
    sm := hsm
    hθ := hθM
    fr := fr c.C' M (4 * n)
    fr_u := fr_u _ _ _
    wall := fun e he => (hwall e he).some }, rfl, rfl, by linarith, by show M + 5 ≤ 4 * n; omega, rfl⟩

namespace Setup

variable {c : Consts} (S : Setup c)

/-- The strain of every admissible cell is at most `s₀`. -/
theorem s_le (hJ : 8 * eps S.J ^ 2 ≤ c.s₀) {κ : S.ι} {p : ℂ}
    (hp : hexAt S.A p ⊆ (S.chart κ).W) : (S.chart κ).s p ≤ c.s₀ := by
  rcases κ with q | x
  · exact hJ
  · have hP := S.params x.1
    have hz := (S.L x).Vo_sub_Vb hP ((S.L x).inv_mem_Vo hP (hp (P1.self_mem_hexAt _ p)))
    have h1 := (S.L x).dTs _ ((S.L x).sub hz)
    have hw := (S.L x).w_pos hP hz
    show (S.L x).sL hP (S.rot x.1) p ≤ c.s₀
    unfold Lens.sL
    rw [abs_of_pos hw]
    have h2 := S.D_le_eps x.1
    have h3 := S.D_pos x.1
    have h4 := eps_le S.hJ
    have h5 := eps_pos S.J
    have h6 : S.D x.1 ^ 2 ≤ (2 * eps S.J ^ 2) ^ 2 := pow_le_pow_left₀ h3.le h2 2
    have h7 : eps S.J ^ 2 ≤ 1 / 256 := by nlinarith
    have h8 : 40 * S.D x.1 ^ 2 ≤ 8 * eps S.J ^ 2 / 10 := by nlinarith [sq_nonneg (eps S.J)]
    nlinarith [c.s₀_pos]

end Setup

end Paper3.SqrtLimit.U.Patch'
