import SqrtLower.X.Levels

/-!
# Node X, part 5: interpolation by overwriting, in `ℝ³` with `s_k = sc k`

`F` is the fold of the overwriting steps `F ↦ F + ζ_{k,z}(f(z) − F)` over
`stepList` (levels `k₀, …, K`, centres `z ∈ Y_k`), started from the constant `0`; `k(x) = level`;
`P_k = Y_k ∖ Y_{k−5}` (so `Σ #P_k ≤ 5 #Y`).

At a point `x` of the shell with level `k`, the step `(k', z')` of `exists_prev` makes `F` the
constant `f(z')` near `x`; the later steps that act at `x` have level `k'` or `k` and centre in
`Y_k ∩ B(x, 8 s_k)` (at most `2·17³` of them, by packing); `foldSteps_Qj_le` gives the bounds.
-/

noncomputable section

open Metric Set Function Filter Topology

namespace SphericalLogEnergy.Strain.SqrtLower.NodeXAux

/-- **Interpolation by overwriting**, with explicit `C₃ = 5` and `C₁ = C₂ = C`. -/
theorem interp_main : ∃ C : ℝ, 0 < C ∧ ∀ k₀ : ℕ, 2 ≤ k₀ → ∀ Y : Finset E3, (∀ y ∈ Y, ‖y‖ = 1) →
    (∀ x : E3, ‖x‖ = 1 → ∃ y ∈ Y, ‖x - y‖ < sc k₀) →
    ∀ L : ℝ, 0 < L → ∀ f : E3 → ℝ, (∀ y ∈ Y, ∀ y' ∈ Y, |f y - f y'| ≤ L * ‖y - y'‖) →
      ∃ (F : E3 → ℝ) (K : ℕ) (k : E3 → ℕ) (P : ℕ → Finset E3),
        ContDiff ℝ 2 F ∧ (∀ y ∈ Y, F y = f y) ∧ (∀ j, P j ⊆ Y) ∧
        ((∑ j ∈ Finset.Icc k₀ K, (P j).card : ℕ) : ℝ) ≤ 5 * Y.card ∧
        ∀ x : E3, |‖x‖ - 1| ≤ sc k₀ →
          k₀ ≤ k x ∧ k x ≤ K ∧
          (∃ z₁ ∈ Y, ∃ z₂ ∈ Y, ‖z₁ - x‖ ≤ 4 * sc k₀ ∧ ‖z₂ - x‖ ≤ 4 * sc k₀ ∧
            f z₁ ≤ F x ∧ F x ≤ f z₂) ∧
          ‖fderiv ℝ F x‖ ≤ C * L ∧
          (∃ y ∈ Y, ‖x - y‖ ≤ 4 * sc (k x)) ∧
          ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * L / sc (k x) ∧
          (iteratedFDeriv ℝ 2 F x ≠ 0 → ∃ z ∈ P (k x), ‖x - z‖ ≤ 8 * sc (k x)) := by
  classical
  obtain ⟨B, hB1, hB⟩ := exists_bump_bound
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℕ, m = 2 * 17 ^ 3 := ⟨_, rfl⟩
  have hA : 1 ≤ 4 * B := by linarith
  refine ⟨(4 * B) ^ m₀ * (14 * m₀), by positivity, ?_⟩
  intro k₀ hk Y _hYu hdense L hL f hf
  obtain ⟨K, hK1, hKsep⟩ := exists_finest Y k₀
  have hnetK : net Y K = Y := net_eq_self Y (by omega) fun y hy y' hy' h => by
    have := hKsep y hy y' hy' h; have := sc_pos K; linarith
  set l := stepList Y k₀ K with hldef
  set zet : ℕ × E3 → E3 → ℝ := fun p => zeta (sc p.1) p.2 with hzet
  set val : ℕ × E3 → ℝ := fun p => f p.2 with hval
  have hzC : ∀ p, ContDiff ℝ 2 (zet p) := fun p => zeta_contDiff _ _
  have hlpw : l.Pairwise fun a b => a.1 ≤ b.1 := stepList_pairwise Y k₀ K
  have hlnd : l.Nodup := stepList_nodup Y k₀ K
  -- splitting the list at a step
  have hsplit : ∀ p ∈ l, ∃ l₁ l₂, l = l₁ ++ p :: l₂ ∧ (∀ b ∈ l₂, b ∈ l) ∧
      (∀ b ∈ l₂, p.1 ≤ b.1) ∧ p ∉ l₂ ∧ l₂.Nodup := by
    intro p hp
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
    have hpw := hlpw
    have hnd := hlnd
    rw [hl, List.pairwise_append, List.pairwise_cons] at hpw
    rw [hl, List.nodup_append, List.nodup_cons] at hnd
    refine ⟨l₁, l₂, hl, fun b hb => ?_, hpw.2.1.1, hnd.2.1.1, hnd.2.1.2⟩
    rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  set F := foldSteps zet val (fun _ => 0) l with hFdef
  refine ⟨F, K, level Y k₀ K, fun j => net Y j \ net Y (j - 5),
    foldSteps_contDiff zet val hzC l _ contDiff_const, ?_,
    fun j => Finset.sdiff_subset.trans (net_subset Y j), by exact_mod_cast sum_card_sdiff_le Y k₀ K,
    ?_⟩
  · -- `F = f` on `Y`
    intro y hy
    have hmem : (K, y) ∈ l := mem_stepList.mpr ⟨by omega, le_rfl, by rw [hnetK]; exact hy⟩
    obtain ⟨l₁, l₂, hl, hl₂, hlev, hnot, -⟩ := hsplit _ hmem
    rw [hFdef, hl, foldSteps_append, foldSteps_cons, foldSteps_apply_of_zero]
    · simp only [stepF, hzet, hval]
      rw [zeta_eq_one (sc_pos K) (by rw [sub_self, norm_zero]; linarith [sc_pos K])]
      ring
    · intro b hb
      have hb' := mem_stepList.mp (hl₂ b hb)
      have hbK : b.1 = K := le_antisymm hb'.2.1 (hlev b hb)
      have hb2 : b.2 ∈ Y := by rw [← hnetK, ← hbK]; exact hb'.2.2
      have hne : y ≠ b.2 := by
        rintro rfl
        exact hnot (by rw [← hbK]; exact hb)
      simp only [hzet]
      rw [hbK]
      exact zeta_eq_zero (sc_pos K) (hKsep y hy b.2 hb2 hne)
  -- the local analysis at `x`
  intro x hx
  obtain ⟨z₀, hz₀, hz₀d⟩ := shell_near hk hdense hx
  obtain ⟨hk1, hk2, hk3, hk4⟩ := level_spec (by omega : k₀ ≤ K) (x := x)
    ⟨z₀, hz₀, by linarith [sc_pos k₀]⟩
  set k := level Y k₀ K x with hkdef
  obtain ⟨k', hk'1, hk'2, hk'3, z', hz', hz'd⟩ := exists_prev (by omega) hk1 ⟨z₀, hz₀, hz₀d⟩ hk3
  set s := sc k with hsdef
  have hs : 0 < s := sc_pos k
  have hsk' : sc k' ≤ 2 * s := by
    have := sc_anti hk'3; rw [sc_succ] at this; linarith
  have hk'0 : sc k' ≤ sc k₀ := sc_anti hk'1
  have hz'Y : z' ∈ Y := net_subset Y k' hz'
  have hz'k : z' ∈ net Y k := net_mono Y hk'2 hz'
  have hmem : (k', z') ∈ l := mem_stepList.mpr ⟨hk'1, by omega, hz'⟩
  obtain ⟨l₁, l₂, hl, hl₂, hlev, -, hnd₂⟩ := hsplit _ hmem
  set G₁ := stepF (zet (k', z')) (val (k', z')) (foldSteps zet val (fun _ => 0) l₁) with hG₁
  have hFeq : F = foldSteps zet val G₁ l₂ := by
    rw [hFdef, hl, foldSteps_append, foldSteps_cons]
  have hG₁ev : G₁ =ᶠ[𝓝 x] fun _ => f z' :=
    stepF_eventuallyEq_const _ (zeta_eventually_one (sc_pos k') (by linarith [sc_pos k']))
  have hG₁C : ContDiff ℝ 2 G₁ :=
    stepF_contDiff _ (hzC _) (foldSteps_contDiff zet val hzC l₁ _ contDiff_const)
  have hQ₁ : Qj s (f z') G₁ x = 0 := by rw [Qj_congr hG₁ev, Qj_const]
  -- facts on the later steps
  have hb : ∀ b ∈ l₂, k' ≤ b.1 ∧ b.1 ≤ K ∧ b.2 ∈ net Y b.1 := fun b hb =>
    ⟨hlev b hb, (mem_stepList.mp (hl₂ b hb)).2⟩
  have hact_lvl : ∀ b ∈ l₂, ‖x - b.2‖ < 4 * sc b.1 → b.1 ≤ k := by
    intro b hbl h
    by_contra hc
    have := hk4 b.1 (not_le.mp hc) (hb b hbl).2.1 b.2 (hb b hbl).2.2
    linarith
  set act : ℕ × E3 → Bool := fun b => decide (‖x - b.2‖ < 4 * sc b.1) with hact
  have h01 : ∀ b ∈ l₂, 0 ≤ zet b x ∧ zet b x ≤ 1 := fun b _ => ⟨zeta_nonneg _ _ _, zeta_le_one _ _ _⟩
  have hna : ∀ b ∈ l₂, act b = false → zet b =ᶠ[𝓝 x] 0 := by
    intro b _ h
    simp only [hact, decide_eq_false_iff_not, not_lt] at h
    filter_upwards [zeta_eventually_zero (sc_pos b.1) h] with y hy
    simpa [hzet] using hy
  have hacts : ∀ b ∈ l₂, act b = true → ‖iteratedFDeriv ℝ 1 (zet b) x‖ ≤ B * s⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (zet b) x‖ ≤ B * s⁻¹ ^ 2 ∧ |val b - f z'| ≤ 14 * L * s := by
    intro b hbl h
    simp only [hact, decide_eq_true_eq] at h
    have hbk := hact_lvl b hbl h
    have hsb : s ≤ sc b.1 := sc_anti hbk
    have hinv : (sc b.1)⁻¹ ≤ s⁻¹ := inv_anti₀ hs hsb
    have hbk' : sc b.1 ≤ sc k' := sc_anti (hb b hbl).1
    refine ⟨?_, ?_, ?_⟩
    · refine (hB (sc b.1) (sc_pos _) b.2 x 1 (by norm_num)).trans ?_
      rw [pow_one]; exact mul_le_mul_of_nonneg_left hinv (by linarith)
    · refine (hB (sc b.1) (sc_pos _) b.2 x 2 le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr (sc_pos _)).le hinv 2) (by linarith)
    · have hb2Y : b.2 ∈ Y := net_subset Y _ (hb b hbl).2.2
      refine (hf b.2 hb2Y z' hz'Y).trans ?_
      have hd : ‖b.2 - z'‖ ≤ 14 * s := by
        calc ‖b.2 - z'‖ = ‖(x - z') - (x - b.2)‖ := by congr 1; abel
          _ ≤ ‖x - z'‖ + ‖x - b.2‖ := norm_sub_le _ _
          _ ≤ 14 * s := by linarith
      calc L * ‖b.2 - z'‖ ≤ L * (14 * s) := mul_le_mul_of_nonneg_left hd hL.le
        _ = 14 * L * s := by ring
  have hQ := foldSteps_Qj_le zet val (s := s) (c' := f z') hs hB1 (by linarith : 0 ≤ 14 * L)
    act hzC l₂ G₁ hG₁C h01 hna hacts
  rw [hQ₁, zero_add] at hQ
  set n := l₂.countP act with hn
  set mc := l₂.countP fun a => act a && decide (val a ≠ f z') with hmc
  -- the number of acting steps
  have hmcn : mc ≤ n := List.countP_mono_left fun a _ h => by
    simp only [Bool.and_eq_true] at h; exact h.1
  have hn₀ : n ≤ m₀ := by
    set T := (Finset.Icc k' k) ×ˢ ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * s) with hT
    have hsub : (l₂.filter act).toFinset ⊆ T := by
      intro b hbT
      rw [List.mem_toFinset, List.mem_filter] at hbT
      obtain ⟨hbl, h⟩ := hbT
      simp only [hact, decide_eq_true_eq] at h
      have hbk := hact_lvl b hbl h
      rw [hT, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨⟨(hb b hbl).1, hbk⟩, net_mono Y hbk (hb b hbl).2.2, ?_⟩
      rw [norm_sub_rev]
      have := sc_anti (hb b hbl).1
      linarith
    have hc1 : (Finset.Icc k' k).card ≤ 2 := by rw [Nat.card_Icc]; omega
    have hc2 : ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * s).card ≤ 17 ^ 3 := by
      have hsep : IsSep s ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * s) := fun a ha b hb' hab =>
        net_sep Y k a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb').1 hab
      have h := card_le_of_sep hs (by positivity) hsep x fun p hp => (Finset.mem_filter.mp hp).2
      have e : (2 * (8 * s) + s) / s = 17 := by field_simp; ring
      rw [e] at h
      exact_mod_cast h
    calc n = (l₂.filter act).length := List.countP_eq_length_filter
      _ = (l₂.filter act).toFinset.card := (List.toFinset_card_of_nodup (hnd₂.filter _)).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = (Finset.Icc k' k).card * ((net Y k).filter fun z => ‖z - x‖ ≤ 8 * s).card :=
        Finset.card_product _ _
      _ ≤ 2 * 17 ^ 3 := Nat.mul_le_mul hc1 hc2
      _ = m₀ := hm₀.symm
  -- the bound on `Q`
  have hQC : Qj s (f z') F x ≤ (4 * B) ^ m₀ * (14 * m₀) * L := by
    rw [hFeq]
    refine hQ.trans ?_
    have h1 : (4 * B) ^ n ≤ (4 * B) ^ m₀ := pow_le_pow_right₀ hA hn₀
    have h2 : (mc : ℝ) ≤ m₀ := by exact_mod_cast hmcn.trans hn₀
    calc (4 * B) ^ n * (14 * L * mc) ≤ (4 * B) ^ m₀ * (14 * L * m₀) := by gcongr
      _ = (4 * B) ^ m₀ * (14 * m₀) * L := by ring
  have hD1' : ‖iteratedFDeriv ℝ 1 F x‖ ≤ Qj s (f z') F x := by
    unfold Qj
    have h1 : 0 ≤ |F x - f z'| / s := by positivity
    have h2 : 0 ≤ s * ‖iteratedFDeriv ℝ 2 F x‖ := by positivity
    linarith
  have hD2 : s * ‖iteratedFDeriv ℝ 2 F x‖ ≤ Qj s (f z') F x := by
    unfold Qj
    have h1 : 0 ≤ |F x - f z'| / s := by positivity
    have h2 : 0 ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by positivity
    linarith
  refine ⟨hk1, hk2, ?_, ?_, ?_, ?_, ?_⟩
  · -- `F(x)` between two values `f(z)`, `|z − x| ≤ 4 s_{k₀}`
    set V : Set ℝ := {v | ∃ z ∈ Y, ‖z - x‖ ≤ 4 * sc k₀ ∧ f z = v} with hV
    have hstart : Betw V (G₁ x) := by
      rw [hG₁ev.self_of_nhds]
      have hz'V : f z' ∈ V := ⟨z', hz'Y, by rw [norm_sub_rev]; linarith [sc_pos k'], rfl⟩
      exact ⟨_, hz'V, _, hz'V, le_rfl, le_rfl⟩
    have hsteps : ∀ b ∈ l₂, zet b x ≠ 0 → val b ∈ V := by
      intro b hbl hne
      have hlt : ‖x - b.2‖ < 4 * sc b.1 := by
        by_contra hc
        exact hne (zeta_eq_zero (sc_pos _) (not_lt.mp hc))
      have := sc_anti ((hk'1).trans (hb b hbl).1)
      exact ⟨b.2, net_subset Y _ (hb b hbl).2.2, by rw [norm_sub_rev]; linarith, rfl⟩
    have hbet := foldSteps_betw zet val l₂ G₁ hstart h01 hsteps
    rw [← hFeq] at hbet
    obtain ⟨_, ⟨z₁, hz₁, hd₁, rfl⟩, _, ⟨z₂, hz₂, hd₂, rfl⟩, h1, h2⟩ := hbet
    exact ⟨z₁, hz₁, z₂, hz₂, hd₁, hd₂, h1, h2⟩
  · -- `|DF| ≤ C L`
    rw [← norm_iteratedFDeriv_one]; linarith
  · -- `dist(x, Y) ≤ 4 s_k`
    obtain ⟨z, hz, hzd⟩ := hk3
    exact ⟨z, net_subset Y k hz, hzd⟩
  · -- `|D²F| ≤ C L / s_k`
    rw [le_div_iff₀ hs, mul_comm]; linarith
  · -- flatness
    intro hne
    have hpos : 0 < mc := by
      by_contra h0
      have h0' : mc = 0 := by omega
      have hz : Qj s (f z') F x ≤ 0 := by
        rw [hFeq]; refine hQ.trans (le_of_eq ?_); rw [h0']; simp
      have : ‖iteratedFDeriv ℝ 2 F x‖ = 0 := by
        have := norm_nonneg (iteratedFDeriv ℝ 2 F x)
        nlinarith
      exact hne (norm_eq_zero.mp this)
    obtain ⟨b, hbl, hbt⟩ := List.countP_pos_iff.mp hpos
    simp only [Bool.and_eq_true, hact, decide_eq_true_eq, hval] at hbt
    obtain ⟨hlt, hfne⟩ := hbt
    have hbk := hact_lvl b hbl hlt
    have hbz : b.2 ≠ z' := fun h => hfne (by rw [h])
    have hb2k : b.2 ∈ net Y k := net_mono Y hbk (hb b hbl).2.2
    have hxb : ‖x - b.2‖ ≤ 8 * s := by have := sc_anti (hb b hbl).1; linarith
    have hxz : ‖x - z'‖ ≤ 8 * s := by linarith
    by_cases hb5 : b.2 ∈ net Y (k - 5)
    · by_cases hz5 : z' ∈ net Y (k - 5)
      · exfalso
        rcases Nat.lt_or_ge k 5 with hk5 | hk5
        · rw [show k - 5 = 0 by omega, net_zero] at hb5; simp at hb5
        · have hsep := net_sep Y (k - 5) b.2 hb5 z' hz5 hbz
          have e : sc k = sc (k - 5) / 2 ^ 5 := by rw [← sc_add]; congr 1; omega
          have hd : ‖b.2 - z'‖ < 14 * s := by
            calc ‖b.2 - z'‖ = ‖(x - z') - (x - b.2)‖ := by congr 1; abel
              _ ≤ ‖x - z'‖ + ‖x - b.2‖ := norm_sub_le _ _
              _ < 14 * s := by have := sc_anti (hb b hbl).1; linarith
          rw [hsdef, e] at hd
          linarith
      · exact ⟨z', Finset.mem_sdiff.mpr ⟨hz'k, hz5⟩, hxz⟩
    · exact ⟨b.2, Finset.mem_sdiff.mpr ⟨hb2k, hb5⟩, hxb⟩

end SphericalLogEnergy.Strain.SqrtLower.NodeXAux
