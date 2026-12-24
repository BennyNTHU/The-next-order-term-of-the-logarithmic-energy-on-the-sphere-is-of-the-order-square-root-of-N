import SqrtUpper.A.AtlasDef

/-!
# Node A: `NodeA` from `WallHyps` and the four sub-props of `A/AtlasDef.lean`

`exists_wall`: for a low edge the hypotheses of `NodeW` follow from `WallHyps`
(`C' = max(6C₁, 40K, 16)`), and its conclusion is a `Wall`. `exists_setup`: a `Setup` with
`J ≥ J₁` for all large `N`. `nodeA_of`: `Atlas.exists_packing` applied to the atlas.
-/

noncomputable section

open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtUpper.A3

open SphericalLogEnergy A

/-- The statement of `NodeW` for fixed constants. -/
def NodeWAt (s₀ θs C₃ C₄ : ℝ) : Prop :=
    ∀ (ρ α θ L a δ δ' : ℝ) (Tm Tp : ℂ → ℂ), 0 < ρ → 0 < θ → θ ≤ θs → 0 ≤ L →
    100 * (ρ / θ) ≤ a → 0 ≤ δ → δ ≤ θ / 20 → δ' ≤ θ ^ 2 / ρ →
    (∃ O : Set ℂ, IsOpen O ∧ wallRect a L ⊆ O ∧ ContDiffOn ℝ 2 Tm O ∧ ContDiffOn ℝ 2 Tp O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ Tm z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ Tp z).toLinearMap = 1) →
    (∀ z ∈ wallRect a L,
      ‖fderiv ℝ Tm z - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ ∧ ‖fderiv ℝ (fderiv ℝ Tm) z‖ ≤ δ' ∧
      ‖fderiv ℝ Tp z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 4 * θ ∧
      θ / 2 ≤ |(fderiv ℝ Tp z Complex.I).re| ∧ ‖fderiv ℝ (fderiv ℝ Tp) z‖ ≤ θ ^ 2 / ρ) →
    ∃ (n : ℕ) (y : ℕ → ℝ) (lam : ℕ → ℂ) (V : ℕ → Set ℂ) (T : ℕ → ℂ → ℂ) (w : ℕ → ℂ → ℝ),
      y 0 = 0 ∧ y n ≤ L ∧ L - 16 * (ρ / θ) ≤ y n ∧
      ∀ i, 1 ≤ i → i ≤ n →
        0.35 * (ρ / θ) ≤ y i - y (i - 1) ∧ y i - y (i - 1) ≤ 16 * (ρ / θ) ∧
        lam i ∈ triLattice ρ α ∧
        IsOpen (V i) ∧
        {z : ℂ | |z.re| < 4 * (ρ / θ) ∧ C₃ * ρ < gapDist (y (i - 1)) (y i) z.im} ⊆ V i ∧
        V i ⊆ {z : ℂ | |z.re| < 4 * (ρ / θ) ∧ 0 < gapDist (y (i - 1)) (y i) z.im} ∧
        ContDiffOn ℝ 2 (T i) (V i) ∧ ContDiffOn ℝ 1 (w i) (V i) ∧
        ∀ z ∈ V i,
          LinearMap.det (fderiv ℝ (T i) z).toLinearMap = 1 ∧
          (z.re ≤ -(w i z) / 8 → T i z = Tm z) ∧
          (w i z / 8 ≤ z.re → T i z = Tp z - lam i) ∧
          gapDist (y (i - 1)) (y i) z.im / 3 ≤ w i z ∧
          w i z ≤ 2 * gapDist (y (i - 1)) (y i) z.im ∧
          ‖fderiv ℝ (w i) z‖ ≤ 3 ∧
          ‖fderiv ℝ (T i) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C₄ * (ρ / w i z + δ) ∧
          C₄ * (ρ / w i z + δ) ≤ s₀ / 10 ∧
          ‖fderiv ℝ (fderiv ℝ (T i)) z‖ ≤ C₄ * (ρ / w i z ^ 2 + δ')

/-- `WallHyps` for fixed constants. -/
def WallHypsAt (C' C₁ K : ℝ) (J₀ : ℕ) : Prop :=
  ∀ J : ℕ, J₀ ≤ J → ∀ e : Edge J,
    ∀ θ : ℝ, θ = C' / 2 * (1 / 4) ^ e.level → θ ≤ 1 / 10 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 16 * ((1 / 2 : ℝ) ^ J) ^ 4 →
    (∃ O : Set ℂ, IsOpen O ∧ wallRect (100 * (ρ / θ)) e.len ⊆ O ∧
      ContDiffOn ℝ 2 (Tm C' e) O ∧ ContDiffOn ℝ 2 (Tp C' e) O ∧
      ∀ z ∈ O, LinearMap.det (fderiv ℝ (Tm C' e) z).toLinearMap = 1 ∧
        LinearMap.det (fderiv ℝ (Tp C' e) z).toLinearMap = 1 ∧
        |z.re| < 1 ∧
        0 < ⟪Ψe e z, (frameOf C' J e.left).u⟫_ℝ ∧ 0 < ⟪Ψe e z, (frameOf C' J e.right).u⟫_ℝ) ∧
    ∃ d ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      |d - ς * C' * (1 / 4) ^ e.level| ≤ (C' / 3 + C₁) * (1 / 4) ^ e.level ∧
      ∀ z ∈ wallRect (100 * (ρ / θ)) e.len,
        ‖fderiv ℝ (Tm C' e) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * ((1 / 2 : ℝ) ^ J) ^ 2 ∧
        ‖fderiv ℝ (Tp C' e) z -
          Complex.exp (-(d : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ‖ ≤
            K * ((1 / 2 : ℝ) ^ J) ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (Tm C' e)) z‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ (Tp C' e)) z‖ ≤ K

/-- A lattice vector of `triLattice ρ (arg (conj ω))`, turned back by `ω`. -/
theorem isLat_of_tri {A : ℝ} {ω l : ℂ} (hω : ‖ω‖ = 1)
    (h : l ∈ triLattice (rhoOf A) (Complex.arg (conj ω))) : IsLat A (ω * l) := by
  obtain ⟨k, m, rfl⟩ := h
  refine ⟨k, m, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (conj ω)
  rw [Complex.norm_conj, hω, Complex.ofReal_one, one_mul] at h1
  have h2 : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
  rw [h1, P1.latPt]
  linear_combination ((rhoOf A : ℂ) * ((k : ℂ) + (m : ℂ) * Triangular.tau)) * h2

/-- The rotation `e^{−id}` with `θ ≤ |d| ≤ 3θ`: distance to `1`, and the real part of `e^{−id}i`. -/
theorem rot_bounds {d θ : ℝ} (hθ : θ ≤ 1 / 100) (h1 : θ ≤ |d|) (h2 : |d| ≤ 3 * θ) :
    ‖Complex.exp (-(d : ℂ) * Complex.I) - 1‖ ≤ 3 * θ ∧
      9 / 10 * θ ≤ |(Complex.exp (-(d : ℂ) * Complex.I) * Complex.I).re| := by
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

/-- The wall of a low edge. -/
theorem exists_wall (c : Consts) {C₁ : ℝ} {J₀ : ℕ} (hC₁ : 6 * C₁ ≤ c.C')
    (hW : NodeWAt c.s₀ c.θs c.C₃ c.C₄) (hH : WallHypsAt c.C' C₁ c.K J₀) {J : ℕ} (hJ : J₀ ≤ J)
    {A : ℝ} (hA : 0 < A) (hi : rhoOf A < 16 * eps J ^ 4) (e : Edge J) (he : Low c e) :
    Nonempty (Wall c A e) := by
  have hρ := P1.rhoOf_pos hA
  set ρ := rhoOf A with hρdef
  have hθ := th_pos c e
  have hθge := th_ge c e
  have hθs : th c e ≤ 1 / 100 := he.trans c.θs_le
  have hε := eps_pos J
  have hK := c.hK
  have hC'K := c.hC'K
  have hC' := c.hC'
  obtain ⟨⟨O, hO, hRO, hTm, hTp, hdet⟩, d, ς, hς, hd, hbd⟩ :=
    hH J hJ e (th c e) rfl (by linarith) ρ hρ hi.le
  have hq : (0 : ℝ) < (1 / 4) ^ e.level := by positivity
  have hθq : th c e = c.C' / 2 * (1 / 4) ^ e.level := rfl
  -- `θ ≤ |d| ≤ 3θ`
  have hςabs : |ς * c.C' * (1 / 4) ^ e.level| = 2 * th c e := by
    rw [hθq, abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (by linarith : 0 < c.C')]
    rcases hς with h | h <;> rw [h] <;> norm_num <;> ring
  have hd' : |d - ς * c.C' * (1 / 4) ^ e.level| ≤ th c e := by
    refine hd.trans ?_
    rw [hθq]; exact mul_le_mul_of_nonneg_right (by linarith) hq.le
  have hd1 : th c e ≤ |d| := by
    have := abs_sub_abs_le_abs_sub (ς * c.C' * (1 / 4) ^ e.level) d
    rw [abs_sub_comm, hςabs] at this; linarith
  have hd2 : |d| ≤ 3 * th c e := by
    have := abs_sub_abs_le_abs_sub d (ς * c.C' * (1 / 4) ^ e.level)
    rw [hςabs] at this; linarith
  obtain ⟨hr1, hr2⟩ := rot_bounds hθs hd1 hd2
  have hδ : c.K * eps J ^ 2 ≤ th c e / 20 := by
    have := mul_le_mul_of_nonneg_right hC'K (sq_nonneg (eps J)); linarith
  have hδ' : c.K ≤ th c e ^ 2 / ρ := by
    rw [le_div_iff₀ hρ]
    have h1 : (c.C' / 2 * eps J ^ 2) ^ 2 ≤ th c e ^ 2 :=
      pow_le_pow_left₀ (by positivity) hθge 2
    have h2 : c.K * ρ ≤ c.K * (16 * eps J ^ 4) := mul_le_mul_of_nonneg_left hi.le (by linarith)
    have h3 : 64 * c.K ≤ c.C' ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ eps J ^ 4)
    have h5 : (c.C' / 2 * eps J ^ 2) ^ 2 = c.C' ^ 2 * eps J ^ 4 / 4 := by ring
    linarith
  obtain ⟨n, y, lam, V, T, w, hy0, hyn, hyend, hall⟩ :=
    hW ρ (Complex.arg (conj (ωe c.C' e))) (th c e) e.len (100 * (ρ / th c e)) (c.K * eps J ^ 2) c.K
      (Tm c.C' e) (Tp c.C' e) hρ hθ he (len_nonneg e) le_rfl (by positivity) hδ hδ'
      ⟨O, hO, hRO, hTm, hTp, fun z hz => ⟨(hdet z hz).1, (hdet z hz).2.1⟩⟩ (by
        intro z hz
        obtain ⟨b1, b2, b3, b4⟩ := hbd z hz
        refine ⟨b1, b3, ?_, ?_, b4.trans hδ'⟩
        · set E := Complex.exp (-(d : ℂ) * Complex.I)
          have h1 : ‖E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ‖ ≤ 3 * th c e := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            have : (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ) v = (E - 1) * v := by
              simp; ring
            rw [this, norm_mul]
            exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
          have h2 := norm_add_le (fderiv ℝ (Tp c.C' e) z - E • ContinuousLinearMap.id ℝ ℂ)
            (E • ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ)
          rw [sub_add_sub_cancel] at h2
          have b2' : ‖fderiv ℝ (Tp c.C' e) z - E • ContinuousLinearMap.id ℝ ℂ‖ ≤
            c.K * eps J ^ 2 := b2
          linarith
        · set E := Complex.exp (-(d : ℂ) * Complex.I)
          have b2' : ‖fderiv ℝ (Tp c.C' e) z - E • ContinuousLinearMap.id ℝ ℂ‖ ≤
            c.K * eps J ^ 2 := b2
          have h1 := (fderiv ℝ (Tp c.C' e) z - E • ContinuousLinearMap.id ℝ ℂ).le_opNorm Complex.I
          have h3 : (fderiv ℝ (Tp c.C' e) z - E • ContinuousLinearMap.id ℝ ℂ) Complex.I =
              fderiv ℝ (Tp c.C' e) z Complex.I - E * Complex.I := by simp
          rw [h3, Complex.norm_I, mul_one] at h1
          have h4 := Complex.abs_re_le_norm (fderiv ℝ (Tp c.C' e) z Complex.I - E * Complex.I)
          rw [Complex.sub_re, abs_sub_comm] at h4
          have h5 := abs_sub_abs_le_abs_sub (E * Complex.I).re (fderiv ℝ (Tp c.C' e) z Complex.I).re
          linarith)
  have hs : ∀ i : Fin n, 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := fun i => ⟨by omega, i.isLt⟩
  have hpt := fun i : Fin n => hall (i + 1) (hs i).1 (hs i).2
  simp only [Nat.add_sub_cancel] at hpt
  have hD : 0 < ρ / th c e := div_pos hρ hθ
  exact ⟨{
    n := n
    y := y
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
    lam_lat := fun i => isLat_of_tri (norm_ωe _ _) (hpt i).2.2.1
    glue_left := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.1
    glue_right := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.1
    w_le := fun i z hz => ((hpt i).2.2.2.2.2.2.2.2 z hz).2.2.2.2.1 }⟩

theorem rhoOf_cellArea_sq {N : ℕ} (hN : 0 < N) : rhoOf (cellArea N) ^ 2 * N = 8 * π / √3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rhoOf, Real.sq_sqrt (by have := cellArea_pos hN; positivity), cellArea]
  field_simp; ring

/-- For all large `N` there is a `Setup` with `J ≥ J₁`. -/
theorem exists_setup (c : Consts) {C₁ : ℝ} {J₀ : ℕ} (hC₁ : 6 * C₁ ≤ c.C')
    (hW : NodeWAt c.s₀ c.θs c.C₃ c.C₄) (hH : WallHypsAt c.C' C₁ c.K J₀) (J₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ S : Setup c, S.N = N ∧ J₁ ≤ S.J := by
  set M := max (max J₀ J₁) 4
  have hε := eps_pos M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * π / √3 / (eps M ^ 4) ^ 2)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hρ := P1.rhoOf_pos (cellArea_pos hN0)
  set ρ := rhoOf (cellArea N)
  have hρM : ρ < eps M ^ 4 := by
    have h1 := rhoOf_cellArea_sq hN0
    have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast (by omega : N₀ ≤ N)
    have h3 := (div_lt_iff₀ (by positivity : 0 < (eps M ^ 4) ^ 2)).mp (hN₀.trans_le h2)
    rw [← h1, mul_comm (N : ℝ)] at h3
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_right h3 hNr.le)
  -- the first `J` with `ε⁴ ≤ ρ`
  have hex : ∃ J, eps J ^ 4 ≤ ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 16 : ℝ) < 1)
    refine ⟨n, ?_⟩
    rw [eps, ← pow_mul, mul_comm, pow_mul]
    exact (by norm_num; norm_num at hn; exact hn.le)
  classical
  set J := Nat.find hex
  have hJ : eps J ^ 4 ≤ ρ := Nat.find_spec hex
  have hMJ : M < J := by
    by_contra h
    have := pow_le_pow_left₀ (eps_pos M).le (eps_anti (not_lt.mp h)) 4
    linarith
  have hJ1 : ρ < 16 * eps J ^ 4 := by
    have h := Nat.find_min hex (m := J - 1) (show J - 1 < J by omega)
    rw [not_le] at h
    have e : eps (J - 1) = 2 * eps J := by
      obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, eps, eps, pow_succ]; ring
    rw [e] at h
    calc ρ < (2 * eps J) ^ 4 := h
      _ = 16 * eps J ^ 4 := by ring
  have hJ₀ : J₀ ≤ J := ((le_max_left J₀ J₁).trans (le_max_left _ 4)).trans hMJ.le
  exact ⟨{
    J := J
    N := N
    hN := hN0
    hJ := (le_max_right _ _).trans hMJ.le
    lo := hJ
    hi := hJ1
    wall := fun e he => (exists_wall c hC₁ hW hH hJ₀ (cellArea_pos hN0) hJ1 e he).some }, rfl,
    ((le_max_right J₀ J₁).trans (le_max_left _ 4)).trans hMJ.le⟩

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

/-- **`NodeA` from `WallHyps` and the four sub-props.** -/
theorem nodeA_of (hWH : WallHyps) (ha : CompatProp) (hb : DefectProp) (hc : StrainProp)
    (hd : CoverProp) : NodeA := by
  intro hNW s₀ hs₀
  obtain ⟨C₁, K, J₀, hC₁, hK, hH⟩ := hWH
  obtain ⟨θs, C₃, C₄, hθs, hC₃, hC₄, hW⟩ := hNW (min s₀ 1) (lt_min hs₀ one_pos)
  let c : Consts :=
    { C' := max (max (6 * C₁) (40 * K)) 16
      K := K, C₃ := C₃, C₄ := C₄, s₀ := min s₀ 1, θs := min θs (1 / 100)
      hK := hK
      hC' := le_max_right _ _
      hC'K := (le_max_right _ _).trans (le_max_left _ _)
      hC₃ := hC₃, hC₄ := hC₄
      s₀_pos := lt_min hs₀ one_pos
      s₀_le := min_le_right _ _
      θs_pos := lt_min hθs (by norm_num)
      θs_le := min_le_right _ _ }
  have hC₁' : 6 * C₁ ≤ c.C' := (le_max_left _ _).trans (le_max_left _ _)
  have hWc : NodeWAt c.s₀ c.θs c.C₃ c.C₄ := fun ρ α θ L a δ δ' Tm Tp h1 h2 h3 =>
    hW ρ α θ L a δ δ' Tm Tp h1 h2 (h3.trans (min_le_left _ _))
  have hHc : WallHypsAt c.C' C₁ c.K J₀ := hH c.C' (by linarith [c.hC'])
  obtain ⟨Ja, ha⟩ := ha c
  obtain ⟨C₆, Jb, hC₆, hb⟩ := hb c
  obtain ⟨C, Jc, hC, hc⟩ := hc c
  obtain ⟨C'', c₀, Jd, hC'', hc₀, hd⟩ := hd c C₆ hC₆
  obtain ⟨Js, hJs⟩ := exists_pow_lt_of_lt_one (show 0 < c.s₀ / 8 by have := c.s₀_pos; positivity)
    (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨N₀, hN₀⟩ := exists_setup c hC₁' hWc hHc (max (max Ja Jb) (max (max Jc Jd) Js))
  refine ⟨max C C'', c₀, hC.trans (le_max_left _ _), hc₀, N₀, fun N hN => ?_⟩
  obtain ⟨S, rfl, hSJ⟩ := hN₀ N hN
  simp only [max_le_iff] at hSJ
  obtain ⟨⟨hJa, hJb⟩, ⟨hJc, hJd⟩, hJs'⟩ := hSJ
  have hρ := S.ρ_pos
  let 𝒜 : Atlas S.A := Atlas.ofCharts S.chart S.pts (ha S hJa)
    (fun κ p h1 h2 => S.mem_pts.mpr ⟨h1, h2⟩)
  have hs : 8 * eps S.J ^ 2 ≤ c.s₀ := by
    rw [eps_sq]
    have : ((1 : ℝ) / 4) ^ S.J ≤ (1 / 4) ^ Js :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hJs'
    linarith
  obtain ⟨pk, hpk1, hpk2, hpk3⟩ := 𝒜.exists_packing S.A_pos
  refine ⟨pk, fun j => ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨κ, p, -, h2, h3⟩ := hpk1 j
    rw [h3]
    exact (S.s_le hs h2).trans (min_le_left _ _)
  · refine hpk2.trans ((hc S hJc).trans ?_)
    exact div_le_div_of_nonneg_right (le_max_left _ _) hρ.le
  · have hbad : 𝒜.bad ⊆ {P : Point | ∃ Q ∈ S.Z, dist P Q ≤ C₆ * S.ρ} := by
      intro P hP
      by_contra hfar
      simp only [mem_setOf_eq, not_exists, not_and, not_le] at hfar
      obtain ⟨κ, hκ⟩ := hb S hJb P hfar
      exact hP κ hκ
    obtain ⟨k, T, h1, h2, h3⟩ := hd S hJd i hi
    refine ⟨k, T, (hpk3.trans hbad).trans h1, h2, h3.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Paper3.SqrtUpper.A3
