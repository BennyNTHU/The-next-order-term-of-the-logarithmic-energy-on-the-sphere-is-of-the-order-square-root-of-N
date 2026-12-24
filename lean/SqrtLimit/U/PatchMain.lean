import SqrtLimit.U.Patch.Packing
import SqrtLimit.U.Patch.Cover
import SqrtLimit.U.Patch.Pure
import SqrtLimit.U.Patch.Near
import SqrtLimit.U.Patch.Exist
import SqrtUpper.NodeW

/-!
# Node G: `PatchProp`, the fine grid

`good_of_setup`: a `Setup` with small `t` gives a good patch, once the edges near the centre are counted. `patchProp`: for a
pattern level `j ≥ M₀ + 5` the crude level is `M = j − 5` and only `O(4^{−j} 2^l 2^J)` edges of level `l` pass near the centre,
which gives the cost `C (j+1) 8^{−j}/ρ`; for the finitely many smaller `j` the crude level is `M₀` and the cost is a constant.
-/

noncomputable section

open Real Metric Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.U.Patch'

open SphericalLogEnergy
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A3.Defect (norm_pt dist_pt Ψe_dist)

variable {c : Consts} (S : Setup c)

/-- A point of the wall chart is close to the start vertex. -/
theorem dist_v1 {J : ℕ} (hJ : 4 ≤ J) (e : Edge J) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ e.len)
    (hx : |z.re| ≤ 3 / 10 * z.im) : ‖Ψe e z - e.v1‖ ≤ 8 * eps J := by
  have hL := len_le hJ e
  have hε := eps_le hJ
  have h2 := Ψe_dist e (z := z) (z' := 0) (by linarith) (by simp)
  rw [Ψe_zero, Complex.zero_re, Complex.zero_im, sub_zero, sub_zero, abs_of_nonneg h0] at h2
  linarith

/-- **A good patch from a `Setup`.** -/
theorem good_of_setup {j : ℕ} {H : Frame} {s₀ κ r C Q χ : ℝ}
    {E : Finset (Edge S.J)} (hs₀ : c.s₀ ≤ s₀) (hr0 : 0 ≤ r) (hQ : 0 ≤ Q) (hχ : χ = 0 ∨ χ = 1)
    (hE : ∀ l, S.M < l → ((E.filter fun e => e.level = l).card : ℝ) ≤ Q * 2 ^ l * 2 ^ S.J)
    (hEH : ∀ e : Edge S.J, ‖e.v1 - H.u‖ ≤ 4 * (1 / 2) ^ j → e ∈ E)
    (hcr : χ = 1 ∨ ∀ f vert m, S.Crude m → ∀ P ∈ S.circ f vert m, ¬ ‖(P : Space) - H.u‖ ≤ 4 * (1 / 2) ^ j)
    (hturn : ∀ q, ∀ P ∈ pureS S q, ‖(P : Space) - H.u‖ ≤ 2 * (1 / 2) ^ j →
      ‖(transport H (S.fr q).u).v - (S.fr q).v‖ ≤ C * (1 / 4) ^ j)
    (hmain : χ * (240 * (2 ^ S.M + 1)) +
      Q * ((14 * c.C' * G₁ c + 168 * c.C') * (S.M + 1) * (1 / 2) ^ S.M) ≤ C * ((j + 1) * (1 / 8) ^ j))
    (t1 : (43200 + Q * (2 ^ 13 * G₂ c * 2 ^ S.M)) * S.t ≤ κ)
    (t2 : Q * (2 ^ 18 * 2 ^ S.M + 2 ^ 22) * S.t ≤ κ) (t3 : 2 ^ 22 * S.t ≤ κ)
    (t4 : 3 * (r + 3) * S.t ≤ 1) (t5 : 8 * S.t ≤ c.s₀) (t6 : (2 * c.C₃ + 4000) * S.t ≤ (1 / 2) ^ j)
    (t7 : 8 * S.t ≤ (1 / 2) ^ j) :
    ∃ pt : Patch S.A, pt.Good j H s₀ (2 * (2 * c.C₃ + 4000 + 1)) C κ r (C * ((j + 1) * (1 / 8) ^ j) + κ) := by
  classical
  have hρ : 0 < S.ρ := S.ρ_pos
  have ht := S.t_pos
  have ht1 : S.t ≤ 1 := S.t_le.trans (by norm_num)
  have hε := eps_pos S.J
  have hC₃ := c.hC₃
  have hεt : eps S.J ≤ S.t := by
    rw [S.eps_t]; exact pow_le_of_le_one ht.le ht1 (by norm_num)
  have hε2 : eps S.J ^ 2 ≤ S.t := by nlinarith [eps_le S.hJ]
  have hρt : S.ρ ≤ S.t * eps S.J ^ 2 := by
    refine S.ρ_le14.trans ?_
    have h1 : S.t ^ 14 ≤ S.t ^ 9 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    have h2 := pow_pos ht 14
    rw [S.eps_t, show S.t * (S.t ^ 4) ^ 2 = S.t ^ 9 by ring]; linarith
  have hρt' : S.ρ ≤ S.t := hρt.trans (mul_le_of_le_one_right ht.le (hε2.trans ht1))
  have hr : 3 * ((r + 3) * S.ρ) ≤ eps S.J ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρt (by positivity : 0 ≤ 3 * (r + 3))
    have h2 := mul_le_mul_of_nonneg_right t4 (sq_nonneg (eps S.J))
    linarith
  set g : ℝ := (1 / 2) ^ j with hg
  have hg0 : 0 < g := by positivity
  obtain ⟨pk, k1, k2, k3, k4⟩ := exists_packing (atlas S) S.A_pos
  let ev := Fintype.equivFin (Sq S.J)
  refine ⟨⟨pk, Fintype.card (Sq S.J), fun k => S.fr (ev.symm k), fun k => pureS S (ev.symm k)⟩, ?_⟩
  exact {
    s_le := fun i => by
      obtain ⟨κ', p, h1, -, h3⟩ := k1 i
      show (pk.chart i).s ≤ s₀
      rw [h3]
      exact (S.s_le (by linarith) (κ := κ') h1.2.1).trans hs₀
    isOpen_pure := fun k => by
      have hF : ∀ y : Space, Continuous fun P : Point => ⟪(P : Space), y⟫_ℝ := fun y => by fun_prop
      exact (isOpen_lt (((hF _).sub (continuous_const.mul (hF _))).abs)
        ((continuous_const.mul (hF _)).sub continuous_const)).inter
        (isOpen_lt (((hF _).sub (continuous_const.mul (hF _))).abs)
          ((continuous_const.mul (hF _)).sub continuous_const))
    pure_disj := fun k k' hk => Set.disjoint_left.mpr fun P h1 h2 => hk (ev.symm.injective
      (Compat.sqo_unique (inSq_sub_sqo (by positivity) h1) (inSq_sub_sqo (by positivity) h2)))
    pure_conv := fun k F => pure_conv S (ev.symm k) F
    near := fun k P hP => (near_centre S (norm_pt P) (inSq_sub_sqo (by positivity) hP)).trans (by linarith)
    cells_mem := fun k P hP p hp hp1 hd => k2 _ _ (adm_of_pure S hr0 hr hP hp hp1 hd)
    cells_only := fun k P hP i ⟨y, hy, hd⟩ => by
      obtain ⟨κ', p, h1, h2, -⟩ := k1 i
      have hy' : y ∈ (atlas S).cell κ' p := h2 ▸ hy
      obtain ⟨h3, h4⟩ := only_of_pure S hr hP h1 hy' hd
      subst h3
      exact ⟨p, h1.1, h4, h2⟩
    card := (card_pure S).trans t3
    area := (area_pure S _ fun q P hP => mem_iUnion.mpr ⟨ev q, by
      show P ∈ pureS S (ev.symm (ev q)); rwa [Equiv.symm_apply_apply]⟩).trans (by linarith)
    turn := fun k ⟨P, hP, hd⟩ => hturn _ P hP hd
    rest := by
      have hspr := spread S hQ hχ (by positivity : 0 ≤ 2 * c.C₃ + 4000) hE
        (P := pk.rest ∩ {P | ‖(P : Space) - H.u‖ ≤ 2 * g}) (by
          rintro x ⟨hx, hxH⟩
          have hxH : ‖(x : Space) - H.u‖ ≤ 2 * g := hxH
          have hbad := k3 hx
          have hex : ∃ y ∈ S.Z, dist x y ≤ (2 * c.C₃ + 4000) * S.ρ := by
            by_contra hfar
            push Not at hfar
            obtain ⟨κ', hκ⟩ := defect S x hfar
            exact hbad κ' hκ
          obtain ⟨y, hy, hd⟩ := hex
          have hdg : dist x y ≤ g := hd.trans (le_trans (by gcongr) t6)
          have hyH : ‖(y : Space) - H.u‖ ≤ 3 * g := by
            have h1 := norm_sub_le_norm_sub_add_norm_sub (y : Space) (x : Space) H.u
            rw [norm_sub_rev (y : Space) (x : Space), ← dist_pt] at h1; linarith
          refine ⟨y, hd, ?_⟩
          have hedge : ∀ (e : S.LowE) (τ : ℝ), 0 ≤ τ → τ ≤ e.1.len →
              (y : Space) = Ψe e.1 (Complex.I * (τ : ℂ)) → e.1 ∈ E := by
            intro e τ h0 h1 he
            apply hEH
            have h2 := dist_v1 S.hJ e.1 (z := Complex.I * (τ : ℂ)) (by simpa using h0) (by simpa using h1)
              (by simpa using h0)
            rw [← he] at h2
            have h3 := norm_sub_le_norm_sub_add_norm_sub e.1.v1 (y : Space) H.u
            rw [norm_sub_rev e.1.v1 (y : Space)] at h3; linarith
          rcases hy with hy | hy | hy
          · left
            obtain ⟨f, vert, m, hm, hc, hP⟩ := hy
            rcases hcr with h | h
            · exact ⟨h, f, vert, m, hm, hc, hP⟩
            · exact absurd (hyH.trans (by linarith)) (h f vert m hc y hP)
          · right
            obtain ⟨e, he⟩ := mem_iUnion.mp hy
            obtain ⟨k, hk, hP⟩ := he
            obtain ⟨r1, r2⟩ := y_range e hk
            exact ⟨e, hedge e _ r1 r2 hP, Or.inl ⟨k, hk, hP⟩⟩
          · right
            obtain ⟨e, he⟩ := mem_iUnion.mp hy
            obtain ⟨τ, h1, h2, hP⟩ := he
            exact ⟨e, hedge e _ ((y_range e le_rfl).1.trans h1) h2 hP, Or.inr ⟨τ, h1, h2, hP⟩⟩)
      obtain ⟨n, h1, h2, h3⟩ := hspr
      refine ⟨n, h1, h2, fun I hI => (h3 I hI).trans ?_⟩
      refine div_le_div_of_nonneg_right ?_ hρ.le
      have h4 : 0 ≤ Q * (14 * c.C' * G₁ c * (S.M + 1) * (1 / 2) ^ S.M) := by
        have := G₁_nonneg c; have := c.hC'; positivity
      linarith
    strain := fun T hT => by
      set K : Finset S.ι := Finset.univ.filter fun κ' : S.ι =>
        match κ' with
        | Sum.inl _ => True
        | Sum.inr x => x.1.1 ∈ E with hK
      refine (k4 T K ?_).trans ?_
      · intro i hi κ' p hadm him
        rw [hK]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases κ' with q | x
        · trivial
        · show x.1.1 ∈ E
          obtain ⟨y, hy, hyH⟩ := hT i hi
          have hy' : y ∈ (atlas S).cell (Sum.inr x) p := him ▸ hy
          obtain ⟨ζ, hζ, hζy⟩ := hy'
          obtain ⟨z, hz, -, e₁⟩ := lens_pt x (hadm.2.1 hζ)
          obtain ⟨a1, a2, a3, a4⟩ := Vo_kite x hz
          have h2 := dist_v1 S.hJ x.1.1 a1.le a2.le a3.le
          rw [show Ψe x.1.1 z = (y : Space) from e₁.symm.trans hζy] at h2
          apply hEH
          have h3 := norm_sub_le_norm_sub_add_norm_sub x.1.1.v1 (y : Space) H.u
          rw [norm_sub_rev x.1.1.v1 (y : Space)] at h3
          have hyH' : ‖(y : Space) - H.u‖ ≤ 2 * g := hyH
          linarith
      · set f : S.ι → ℝ := fun κ' => ∑ p ∈ S.pts κ', ((S.chart κ').s p ^ 2 + (S.chart κ').o p) with hf
        have e1 : ∑ κ' ∈ K, f κ' = ∑ q, f (Sum.inl q) +
            ∑ e ∈ Finset.univ.filter (fun e : S.LowE => e.1 ∈ E), ∑ i, f (Sum.inr ⟨e, i⟩) := by
          rw [hK, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_filter]
          congr 1
          · exact Finset.sum_congr rfl fun q _ => if_pos trivial
          · refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e.1 ∈ E
            · rw [if_pos he]; exact Finset.sum_congr rfl fun i _ => if_pos he
            · rw [if_neg he]; exact Finset.sum_eq_zero fun i _ => if_neg he
        have h1 := grain_sum S
        have h2 := lenses_sum S hQ hE
        refine (e1.trans_le (add_le_add h1 h2)).trans ?_
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hρ.le
        have h4 : 0 ≤ Q * (168 * c.C' * (S.M + 1) * (1 / 2) ^ S.M) := by
          have := c.hC'; positivity
        have h5 : 0 ≤ χ * (240 * (2 ^ S.M + 1)) := by
          rcases hχ with h | h <;> rw [h] <;> positivity
        linarith }

/-- A finite number of upper bounds `b_i t ≤ d` for `t` small. -/
theorem small_of {b d X t : ℝ} (hd : 0 < d) (hX : b / d ≤ X) (ht : 0 ≤ t) (h : X * t ≤ 1) : b * t ≤ d := by
  have h1 := (mul_le_mul_of_nonneg_right hX ht).trans h
  rwa [div_mul_eq_mul_div, div_le_one hd] at h1

theorem norm_v (F : Frame) : ‖F.v‖ = 1 := by
  have := F.vv; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg F.v]

end Patch'

open Patch' in
open Paper3.SqrtUpper Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 in
/-- **(G) The fine grid.** -/
theorem patchProp : PatchProp := by
  intro s₀ hs₀
  obtain ⟨θs, C₃, C₄, hθs, hC₃, hC₄, hW⟩ := nodeW (min s₀ 1) (lt_min hs₀ one_pos)
  obtain ⟨K, J₀, hK, hH⟩ := wall_hyps
  let c : Consts :=
    { C' := max 5120 (40 * K)
      K := K, C₃ := C₃, C₄ := C₄, s₀ := min s₀ 1, θs := min θs (1 / 100)
      hK := hK
      hC' := le_trans (by norm_num) (le_max_left _ _)
      hC'K := le_max_right _ _
      hC₃ := hC₃, hC₄ := hC₄
      s₀_pos := lt_min hs₀ one_pos
      s₀_le := min_le_right _ _
      θs_pos := lt_min hθs (by norm_num)
      θs_le := min_le_right _ _ }
  have hC' : 5120 ≤ c.C' := le_max_left _ _
  have hWc : NodeWAt c.s₀ c.θs c.C₃ c.C₄ := fun ρ α θ L a δ δ' Tm Tp h1 h2 h3 =>
    hW ρ α θ L a δ δ' Tm Tp h1 h2 (h3.trans (min_le_left _ _))
  have hG₁ := G₁_nonneg c
  have hG₂ := G₂_nonneg c
  have hC₃c := c.hC₃
  -- the least crude level
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (show 0 < c.θs / c.C' by have := c.θs_pos; positivity)
    (by norm_num : (1 / 4 : ℝ) < 1)
  set M₀ := max m₀ 4 with hM₀
  have hθM : ∀ M, M₀ ≤ M → ∀ l, M < l → thl c M l ≤ c.θs := by
    intro M hM l hl
    have h1 : ((1 : ℝ) / 4) ^ M ≤ (1 / 4) ^ m₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hM)
    have h2 := h1.trans hm₀.le
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : thl c M l = c.C' / 2 * ((1 / 4) ^ M * (3 / 8) ^ (l - M)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
      rw [thl, show M + k + 1 - M = k + 1 by omega, add_assoc, pow_add, mul_assoc, mul_assoc, ← mul_pow]
      norm_num
    have h4 : ((3 : ℝ) / 8) ^ (l - M) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h5 : (0 : ℝ) < (1 / 4) ^ M := by positivity
    rw [h3]
    have h6 := mul_le_mul_of_nonneg_left h4 h5.le
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ c.C' / 2)
    linarith [mul_pos h5 (by linarith : 0 < c.C')]
  set a : ℝ := 14 * c.C' * G₁ c + 168 * c.C' with ha
  have ha0 : 0 ≤ a := by positivity
  set Cs : ℝ := 240 * (2 ^ M₀ + 1) + 12 * (a * (M₀ + 1) * (1 / 2) ^ M₀) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set C : ℝ := 2 ^ 18 * a + Cs * 8 ^ (M₀ + 5) + 2 * 4 ^ (M₀ + 5) + (5000 + 2048 * c.C') with hC
  have x1 : 0 ≤ 2 ^ 18 * a := by positivity
  have x2 : 0 ≤ Cs * 8 ^ (M₀ + 5) := by positivity
  have x3 : (0 : ℝ) ≤ 2 * 4 ^ (M₀ + 5) := by positivity
  have x4 : 0 ≤ 5000 + 2048 * c.C' := by positivity
  refine ⟨C, 2 * (2 * c.C₃ + 4000 + 1), by positivity, by linarith, fun j κ r hκ hr => ?_⟩
  -- the crude level
  set M := max M₀ (j - 5) with hM
  have hMM : M₀ ≤ M := le_max_left _ _
  have hM4 : 4 ≤ M := (le_max_right _ _).trans hMM
  set g : ℝ := (1 / 2) ^ j with hg
  have hg0 : 0 < g := by positivity
  have hs := c.s₀_pos
  set X : ℝ := (43200 + 2 ^ 13 * (2 ^ 13 * G₂ c * 2 ^ M)) / κ + 2 ^ 13 * (2 ^ 18 * 2 ^ M + 2 ^ 22) / κ + 2 ^ 22 / κ +
    3 * (r + 3) / 1 + 8 / c.s₀ + (2 * c.C₃ + 4000) / g + 8 / g with hX
  have y1 : 0 ≤ (43200 + 2 ^ 13 * (2 ^ 13 * G₂ c * 2 ^ M)) / κ := by positivity
  have y2 : 0 ≤ 2 ^ 13 * (2 ^ 18 * 2 ^ M + 2 ^ 22) / κ := by positivity
  have y3 : 0 ≤ 2 ^ 22 / κ := by positivity
  have y4 : 0 ≤ 3 * (r + 3) / 1 := by positivity
  have y5 : 0 ≤ 8 / c.s₀ := by positivity
  have y6 : 0 ≤ (2 * c.C₃ + 4000) / g := by positivity
  have y7 : 0 ≤ 8 / g := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_setup c hC' hWc hH (hθM M hMM) X (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨S, rfl, hSM, hXt, hMJ, hfr⟩ := hN₀ N hN
  rw [← hSM] at hX hMJ y1 y2
  have ht := S.t_pos
  have t1 := small_of hκ (by rw [hX]; linarith :
    (43200 + 2 ^ 13 * (2 ^ 13 * G₂ c * 2 ^ S.M)) / κ ≤ X) ht.le hXt
  have t2 := small_of hκ (by rw [hX]; linarith :
    2 ^ 13 * (2 ^ 18 * 2 ^ S.M + 2 ^ 22) / κ ≤ X) ht.le hXt
  have t3 := small_of hκ (by rw [hX]; linarith : 2 ^ 22 / κ ≤ X) ht.le hXt
  have t4 := small_of one_pos (by rw [hX]; linarith : 3 * (r + 3) / 1 ≤ X) ht.le hXt
  have t5 := small_of hs (by rw [hX]; linarith : 8 / c.s₀ ≤ X) ht.le hXt
  have t6 := small_of hg0 (by rw [hX]; linarith : (2 * c.C₃ + 4000) / g ≤ X) ht.le hXt
  have t7 := small_of hg0 (by rw [hX]; linarith : 8 / g ≤ X) ht.le hXt
  have hs₀c : c.s₀ ≤ s₀ := min_le_left _ _
  have t1' : ∀ Q : ℝ, Q ≤ 2 ^ 13 → (43200 + Q * (2 ^ 13 * G₂ c * 2 ^ S.M)) * S.t ≤ κ := fun Q hQ =>
    le_trans (by gcongr) t1
  have t2' : ∀ Q : ℝ, Q ≤ 2 ^ 13 → Q * (2 ^ 18 * 2 ^ S.M + 2 ^ 22) * S.t ≤ κ := fun Q hQ =>
    le_trans (by gcongr) t2
  rcases Nat.lt_or_ge j (M₀ + 5) with hj | hj
  · -- small `j`: all edges and the crude lines
    have hMeq : S.M = M₀ := by rw [hSM, hM]; exact max_eq_left (by omega)
    refine (good_of_setup S (j := j) (H := face 0) (C := C) (Q := 12) (χ := 1) (E := Finset.univ) hs₀c hr.le
      (by norm_num) (Or.inr rfl) (fun l _ => ?_) (fun e _ => Finset.mem_univ e) (Or.inl rfl) ?_ ?_
      (t1' _ (by norm_num)) (t2' _ (by norm_num)) t3 t4 t5 t6 t7).imp fun pt h => ⟨face 0, h⟩
    · exact card_level S.J l
    · intro q P _ _
      have h1 := norm_sub_le (transport (face 0) (S.fr q).u).v (S.fr q).v
      rw [norm_v, norm_v] at h1
      have h2 : ((1 : ℝ) / 4) ^ (M₀ + 5) ≤ (1 / 4) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le
      have h3 : (4 : ℝ) ^ (M₀ + 5) * (1 / 4) ^ (M₀ + 5) = 1 := by rw [← mul_pow]; norm_num
      have h4 : 2 * 4 ^ (M₀ + 5) ≤ C := by rw [hC]; linarith
      have h5 := mul_le_mul h4 h2 (by positivity) (by positivity)
      linarith
    · rw [hMeq, one_mul]
      have h2 : ((1 : ℝ) / 8) ^ (M₀ + 5) ≤ (1 / 8) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le
      have h3 : (8 : ℝ) ^ (M₀ + 5) * (1 / 8) ^ (M₀ + 5) = 1 := by rw [← mul_pow]; norm_num
      have h4 : Cs * 8 ^ (M₀ + 5) ≤ C := by rw [hC]; linarith
      have h5 := mul_le_mul h4 h2 (by positivity) (by positivity)
      have h6 : ((1 : ℝ) / 8) ^ j ≤ (j + 1) * (1 / 8) ^ j :=
        le_mul_of_one_le_left (by positivity) (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j])
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ C)
      have h8 : Cs * 8 ^ (M₀ + 5) * (1 / 8) ^ (M₀ + 5) = Cs := by rw [mul_assoc, h3, mul_one]
      linarith
  · -- large `j`
    have hMj : j = S.M + 5 := by rw [hSM, hM, max_eq_right (by omega)]; omega
    have hSM4 : 4 ≤ S.M := hSM ▸ hM4
    have hg' : ∀ i : ℕ, ((1 : ℝ) / 4) ^ i ≤ 1 := fun i => pow_le_one₀ (by norm_num) (by norm_num)
    refine (good_of_setup S (j := j) (H := cen S.J S.M) (C := C) (Q := 2 ^ 13 * (1 / 4) ^ j) (χ := 0)
      (E := nearE S.J S.M) hs₀c hr.le
      (by positivity) (Or.inl rfl) (fun l hl => ?_) (fun e he => ?_) (Or.inr ?_) ?_ ?_
      (t1' _ (by linarith [hg' j])) (t2' _ (by linarith [hg' j])) t3 t4 t5 t6 t7).imp
        fun pt h => ⟨cen S.J S.M, h⟩
    · rw [hMj]; exact card_near hSM4 S.hM hl
    · rw [hMj] at he
      classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    · intro f vert m hc P hP hd
      rw [hMj] at hd
      exact no_crude S hSM4 hc hP hd
    · intro q P hP hd
      rw [hMj] at hd ⊢
      have hq : (P : SphericalLogEnergy.Space) ∈ sqo q := inSq_sub_sqo (by positivity) hP
      have h1 := near_centre S (Defect.norm_pt P) hq
      rw [hfr] at h1 ⊢
      refine (turn (by linarith) hSM4 (by rw [hSM]; rw [← hSM]; exact hMJ) h1 hq hd).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hC]; linarith
    · rw [zero_mul, zero_add]
      have h1 : ((1 : ℝ) / 4) ^ j * (1 / 2) ^ S.M = 32 * (1 / 8) ^ j := by
        have h2 := pow_five S.M
        rw [← hMj] at h2
        rw [one_div_pow 2 S.M, h2, mul_left_comm, ← mul_pow]; norm_num
      have h3 : ((S.M : ℕ) : ℝ) + 1 ≤ j + 1 := by
        have : ((S.M : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : S.M ≤ j)
        linarith
      have h4 : 2 ^ 18 * a ≤ C := by rw [hC]; linarith
      calc 2 ^ 13 * (1 / 4) ^ j * (a * (S.M + 1) * (1 / 2) ^ S.M)
          = 2 ^ 13 * a * (S.M + 1) * ((1 / 4) ^ j * (1 / 2) ^ S.M) := by ring
        _ = 2 ^ 18 * a * ((S.M + 1) * (1 / 8) ^ j) := by rw [h1]; ring
        _ ≤ C * ((j + 1) * (1 / 8) ^ j) := by gcongr

end Paper3.SqrtLimit.U
