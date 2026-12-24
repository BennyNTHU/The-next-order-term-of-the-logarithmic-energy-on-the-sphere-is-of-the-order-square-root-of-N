import SqrtLimit.U.Glue.Data
import SqrtLimit.U.Glue.Cover

/-!
# `GlueProp`, part 8: sums

Under the budget `Budget` (patch bounds `BG/ρ`, bad parts of the arcs of length `≤ λ`, number of strips `≤ nS` with
`nS ρ log (1/ρ)` small) the mixed packing of part 7 satisfies `MixPack.Good`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.U.GlueAux

open SphericalLogEnergy
open Paper3.SqrtUpper (σ rhoOf hexAt CellChart CellPacking CoveredBy)
open Paper3.SqrtUpper.P1 (Frame)

theorem tol_nonneg (b : Block) : 0 ≤ b.tol := by
  have h1 := b.m_pos
  have h2 := b.m_le
  have h3 := b.R_ge
  have h4 := b.xl_lt
  have h5 : 0 ≤ log (1 / b.m) := log_nonneg (by rw [le_div_iff₀ h1]; linarith)
  have h6 : (0 : ℝ) ≤ b.xr - b.xl := by linarith
  unfold Block.tol hRS Block.len
  positivity

namespace GData

variable {A : ℝ} {sk : Skeleton} {D : GData A sk} {w₀ s₀ cS CS κ₁ : ℝ} {C₁ : Fin sk.nB → ℝ}

/-- The budget. -/
structure Budget (D : GData A sk) (C₁ : Fin sk.nB → ℝ) (κ₁ cG BG lam nS M κ : ℝ) : Prop where
  κ₁_nonneg : 0 ≤ κ₁
  lam_nonneg : 0 ≤ lam
  C₁_nonneg : ∀ j, 0 ≤ C₁ j
  M_ge : ∀ j, C₁ j + 4 * (2 * Rd (D := D) j + 1) ^ 2 ≤ M
  M_nonneg : 0 ≤ M
  restP : ∀ i, Spread cG (rhoOf A) ((D.pc i).rest ∩ sk.Ω i) (BG / rhoOf A)
  strainP : ∀ i, ∀ T : Finset (Fin (D.pc i).m), (∀ c ∈ T, ((D.pc i).chart c).image ⊆ sk.Ω i) →
    ∑ c ∈ T, (((D.pc i).chart c).s ^ 2 + ((D.pc i).chart c).o) ≤ BG / rhoOf A
  card_S : (Fintype.card D.S : ℝ) ≤ nS
  badV : ∀ j, volume (D.bad j) ≤ ENNReal.ofReal lam
  small₂ : 2 * sk.nB * κ₁ ≤ κ / 5
  small₃ : 2 * lam * sk.nB ≤ κ / 5
  small₄ : (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) * (rhoOf A * Lg (rhoOf A)) ≤ κ / 5

variable (H : D.Good w₀ s₀ cS CS κ₁ C₁)
include H

/-! ### Lengths -/

open Classical in
theorem sum_len_le (j : Fin sk.nB) (hab : sk.a j ≤ sk.b j) :
    ∑ s ∈ Finset.univ.filter (fun s => D.j s = j), (D.t₁ s - D.t₀ s) ≤ sk.b j - sk.a j := by
  have hd : (↑(Finset.univ.filter fun s => D.j s = j) : Set D.S).PairwiseDisjoint
      fun s => Ioo (D.t₀ s) (D.t₁ s) := by
    intro s hs s' hs' hne
    have e1 := (Finset.mem_filter.mp hs).2
    have e2 := (Finset.mem_filter.mp hs').2
    exact H.dis s s' hne (e1.trans e2.symm)
  have hU := measure_biUnion_finset (μ := volume) hd fun s _ => measurableSet_Ioo
  have hsub : (⋃ s ∈ Finset.univ.filter (fun s => D.j s = j), Ioo (D.t₀ s) (D.t₁ s)) ⊆ Icc (sk.a j) (sk.b j) := by
    refine iUnion₂_subset fun s hs t ht => ?_
    have e1 := (Finset.mem_filter.mp hs).2
    have r := H.range s
    rw [e1] at r
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := measure_mono (μ := volume) hsub
  rw [hU, Real.volume_Icc, Finset.sum_congr rfl fun s _ => Real.volume_Ioo,
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => by linarith [H.range s]] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h

omit H in
open Classical in
theorem sum_len_ge (j : Fin sk.nB) {lam : ℝ} (hlam : 0 ≤ lam) (h01 : ∀ s, D.t₀ s ≤ D.t₁ s)
    (hb : volume (D.bad j) ≤ ENNReal.ofReal lam) :
    sk.b j - sk.a j ≤ ∑ s ∈ Finset.univ.filter (fun s => D.j s = j), (D.t₁ s - D.t₀ s) + lam := by
  have hsub : Icc (sk.a j) (sk.b j) ⊆
      (⋃ s ∈ Finset.univ.filter (fun s => D.j s = j), Icc (D.t₀ s) (D.t₁ s)) ∪ D.bad j := by
    intro t ht
    by_cases h : t ∈ D.bad j
    · exact Or.inr h
    · left
      have : ∃ s, D.j s = j ∧ t ∈ Icc (D.t₀ s) (D.t₁ s) := by
        by_contra h'; push Not at h'; exact h ⟨ht, h'⟩
      obtain ⟨s, hs, hts⟩ := this
      exact mem_iUnion₂.mpr ⟨s, by simp [hs], hts⟩
  have h := (measure_mono (μ := volume) hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_biUnion_finset_le _ _) hb))
  rw [Real.volume_Icc, Finset.sum_congr rfl fun s _ => Real.volume_Icc,
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => by linarith [h01 s],
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun s _ => by linarith [h01 s]) hlam] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Finset.sum_nonneg fun s _ => by linarith [h01 s]) hlam)).mp h

/-- Sum over the strips. -/
theorem sum_strips (hab : ∀ j, sk.a j ≤ sk.b j) (f : Fin sk.nB → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ s, (D.t₁ s - D.t₀ s) * f (D.j s) ≤ ∑ j, (sk.b j - sk.a j) * f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := D.j)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun s => (D.t₁ s - D.t₀ s) * f j) fun s hs => by
    rw [(Finset.mem_filter.mp hs).2], ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_len_le H j (hab j)) (hf j)

variable {cG BG lam nS M κ : ℝ} (B : D.Budget C₁ κ₁ cG BG lam nS M κ)
include B

/-! ### The count of the copies -/

theorem mix_count (hκ : 0 < κ) (hab : ∀ j, sk.a j ≤ sk.b j) (i : Fin sk.nB) :
    |((mix H).num i : ℝ) * ((sk.blk i).len * √A) - (sk.b i - sk.a i)| ≤ κ := by
  classical
  have hρ := H.ρ_pos
  have hnum : (mix H).num i = ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), (D.st s).k := by
    have h1 : (mix H).num i = (Finset.univ.filter fun x : D.IK => D.j x.1 = i).card := by
      unfold MixPack.num
      refine Finset.card_bij (fun x _ => (Fintype.equivFin D.IK).symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x _ y _ h; exact (Fintype.equivFin D.IK).symm.injective h
      · intro y hy
        refine ⟨(Fintype.equivFin D.IK) y, ?_, Equiv.symm_apply_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        show D.j ((Fintype.equivFin D.IK).symm ((Fintype.equivFin D.IK) y)).1 = i
        rw [Equiv.symm_apply_apply]; exact hy
    have h2 : (Finset.univ.filter fun x : D.IK => D.j x.1 = i) =
        (Finset.univ.filter fun s => D.j s = i).sigma fun _ => Finset.univ := by
      ext ⟨s, x⟩; simp
    rw [h1, h2, Finset.card_sigma]; simp
  rw [hnum]; push_cast; rw [Finset.sum_mul]
  have up : ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), ((D.st s).k : ℝ) * ((sk.blk i).len * √A) ≤
      sk.b i - sk.a i := by
    refine le_trans (Finset.sum_le_sum fun s hs => ?_) (sum_len_le H i (hab i))
    have := (H.st_good s).count_le
    rwa [(Finset.mem_filter.mp hs).2] at this
  have lo : ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), (D.t₁ s - D.t₀ s) ≤
      ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), ((D.st s).k : ℝ) * ((sk.blk i).len * √A) +
        nS * (M * rhoOf A) := by
    have h1 : ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), (D.t₁ s - D.t₀ s) ≤
        ∑ s ∈ Finset.univ.filter (fun s => D.j s = i), (((D.st s).k : ℝ) * ((sk.blk i).len * √A) + M * rhoOf A) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have h2 := (H.st_good s).count_ge
      rw [(Finset.mem_filter.mp hs).2] at h2
      have h3 : C₁ i ≤ M := by nlinarith [B.M_ge i, sq_nonneg (2 * Rd (D := D) i + 1)]
      have := mul_le_mul_of_nonneg_right h3 hρ.le
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg B.M_nonneg hρ.le)))
    refine le_trans ?_ B.card_S
    exact_mod_cast Finset.card_filter_le _ _
  have ge := sum_len_ge i B.lam_nonneg (fun s => (H.range s).2.1) (B.badV i)
  have hnB : (1 : ℝ) ≤ sk.nB := by exact_mod_cast i.pos
  have hL := Lg_ge hρ (by linarith [H.ρ_le])
  have hS0 : 0 ≤ nS := le_trans (Nat.cast_nonneg _) B.card_S
  have s3 : 2 * lam ≤ κ / 5 := by have := B.small₃; nlinarith [B.lam_nonneg]
  have s4 : nS * (M * rhoOf A) ≤ κ / 5 := by
    refine le_trans ?_ B.small₄
    have e1 : nS * M ≤ (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) := by
      have := B.M_nonneg
      have : (0 : ℝ) ≤ sk.nL := Nat.cast_nonneg _
      gcongr <;> linarith
    have e2 : rhoOf A ≤ rhoOf A * Lg (rhoOf A) := by nlinarith
    calc nS * (M * rhoOf A) = (nS * M) * rhoOf A := by ring
      _ ≤ _ := mul_le_mul e1 e2 hρ.le (le_trans (mul_nonneg hS0 B.M_nonneg) e1)
  rw [abs_le]
  constructor <;> linarith [B.lam_nonneg]

/-! ### Strain -/

/-- The common bound. -/
def total (_D : GData A sk) (CS κ₁ BG lam nS M : ℝ) : ℝ :=
  sk.nR * BG + ∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁) + 2 * lam * sk.nB +
    2 * ∑ j, (sk.b' j - sk.a' j) + (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) * (rhoOf A * Lg (rhoOf A))

theorem mix_strain (hCS : 0 ≤ CS) (hab : ∀ j, sk.a j ≤ sk.b j) (hab' : ∀ j, sk.a' j ≤ sk.b' j) :
    ∑ j, (((mix H).pk.chart j).s ^ 2 + ((mix H).pk.chart j).o) ≤ total D CS κ₁ BG lam nS M / rhoOf A := by
  classical
  have hρ := H.ρ_pos
  have hL := Lg_ge hρ (by linarith [H.ρ_le])
  have hS0 : 0 ≤ nS := le_trans (Nat.cast_nonneg _) B.card_S
  have e1 : ∑ j, (((mix H).pk.chart j).s ^ 2 + ((mix H).pk.chart j).o) =
      ∑ x : D.IC, ((D.chC x).s ^ 2 + (D.chC x).o) :=
    Equiv.sum_comp (Fintype.equivFin D.IC).symm fun x => (D.chC x).s ^ 2 + (D.chC x).o
  rw [e1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have p1 : ∑ i, ∑ c : {c // D.Kept i c}, ((D.chC (Sum.inl ⟨i, c⟩)).s ^ 2 + (D.chC (Sum.inl ⟨i, c⟩)).o) ≤
      sk.nR * (BG / rhoOf A) := by
    refine (Finset.sum_le_sum (g := fun _ => BG / rhoOf A) fun i _ => ?_).trans (by simp)
    have h := B.strainP i (Finset.univ.filter fun c => D.Kept i c) fun c hc => (Finset.mem_filter.mp hc).2.1
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_subtype (Finset.univ.filter fun c => D.Kept i c) (p := fun c => D.Kept i c) (by simp)]
    rfl
  have p2 : ∑ s, ∑ c, ((D.chC (Sum.inr ⟨s, c⟩)).s ^ 2 + (D.chC (Sum.inr ⟨s, c⟩)).o) ≤
      (∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁)) / rhoOf A + nS * M := by
    calc _ ≤ ∑ s, ((D.t₁ s - D.t₀ s) * (CS * (sk.blk (D.j s)).tol + κ₁) / rhoOf A + M) := by
          refine Finset.sum_le_sum fun s _ => ?_
          refine ((H.st_good s).strain).trans (add_le_add (le_of_eq (by ring)) ?_)
          nlinarith [B.M_ge (D.j s), sq_nonneg (2 * Rd (D := D) (D.j s) + 1)]
      _ = (∑ s, (D.t₁ s - D.t₀ s) * (CS * (sk.blk (D.j s)).tol + κ₁)) / rhoOf A + Fintype.card D.S * M := by
          rw [Finset.sum_add_distrib, Finset.sum_div]; simp
      _ ≤ _ := by
          refine add_le_add (div_le_div_of_nonneg_right ?_ hρ.le) (mul_le_mul_of_nonneg_right B.card_S B.M_nonneg)
          exact sum_strips H hab (fun j => CS * (sk.blk j).tol + κ₁) fun j =>
            add_nonneg (mul_nonneg hCS (tol_nonneg _)) B.κ₁_nonneg
  refine (add_le_add p1 p2).trans ?_
  rw [le_div_iff₀ hρ, total]
  have q1 : nS * M * rhoOf A ≤ (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) * (rhoOf A * Lg (rhoOf A)) := by
    have hM := B.M_nonneg
    have h0 : (0 : ℝ) ≤ sk.nL := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ sk.nB := Nat.cast_nonneg _
    have e2 : rhoOf A ≤ rhoOf A * Lg (rhoOf A) := by nlinarith
    gcongr <;> linarith
  have q2 : 0 ≤ ∑ j, (sk.b' j - sk.a' j) := Finset.sum_nonneg fun j _ => by linarith [hab' j]
  have q3 : 0 ≤ 2 * lam * sk.nB := by have := B.lam_nonneg; positivity
  have e : (sk.nR * (BG / rhoOf A) + ((∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁)) / rhoOf A + nS * M)) *
      rhoOf A = sk.nR * BG + ∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁) + nS * M * rhoOf A := by
    field_simp; ring
  rw [e]
  linarith

/-! ### Lumps -/

theorem mix_spread (hCS : 0 ≤ CS) (hab : ∀ j, sk.a j ≤ sk.b j) (hab' : ∀ j, sk.a' j ≤ sk.b' j) {c₀ : ℝ}
    (hcG : cG ≤ c₀) (hcS : cS ≤ c₀) (h5 : 5 ≤ c₀) :
    Spread c₀ (rhoOf A) (mix H).rest (total D CS κ₁ BG lam nS M / rhoOf A) := by
  classical
  have hρ := H.ρ_pos
  have hρ1 : rhoOf A ≤ 1 := by linarith [H.ρ_le]
  have hL := Lg_ge hρ hρ1
  have hS0 : 0 ≤ nS := le_trans (Nat.cast_nonneg _) B.card_S
  set ρ := rhoOf A with hρdef
  have a1 : Spread c₀ ρ (⋃ i, (D.pc i).rest ∩ sk.Ω i) (∑ _i : Fin sk.nR, BG / ρ) :=
    spread_iUnion _ _ fun i => spread_mono (B.restP i) hρ.le hcG subset_rfl le_rfl
  have a2 : Spread c₀ ρ (⋃ s, (D.st s).rest (sk.blk (D.j s)) (D.Fr s) (D.W s) (D.t₀ s) (D.t₁ s))
      (∑ s, ((D.t₁ s - D.t₀ s) / ρ * (CS * (sk.blk (D.j s)).tol + κ₁) + C₁ (D.j s) * Lg ρ)) :=
    spread_iUnion _ _ fun s => spread_mono (H.st_good s).rest hρ.le hcS subset_rfl le_rfl
  have hRd : ∀ j, 0 ≤ Rd (D := D) j := fun j => by have := H.w_ge j; unfold Rd; linarith
  have a3 : Spread c₀ ρ (⋃ s, D.endB s) (∑ s, 4 * (2 * Rd (D := D) (D.j s) + 1) ^ 2 * Lg ρ) := by
    refine spread_iUnion _ _ fun s => ?_
    refine spread_mono (spread_union (spread_ball hρ hρ1 _ (hRd _) (norm_arc _ _))
      (spread_ball hρ hρ1 _ (hRd _) (norm_arc _ _))) hρ.le (by linarith) subset_rfl (le_of_eq (by ring))
  have a4 : Spread c₀ ρ (⋃ j, {P : Point | ∃ t ∈ D.bad j, ‖(P : Space) - arc (sk.F j) t‖ ≤ 2 * ρ})
      (∑ _j : Fin sk.nB, (2 * lam / ρ + 2 * Lg ρ * (2 + 2 * nS))) := by
    refine spread_iUnion _ _ fun j => ?_
    obtain ⟨E, hE1, hE2⟩ := ends_bad (sk.a j) (sk.b j) D.t₀ D.t₁ fun s => D.j s = j
    refine spread_mono (spread_curve hρ hρ1 (arc (sk.F j)) (arc_lip _) (T := D.bad j) hE2 (a := sk.a j)
      (b := sk.b j) (fun t ht => ht.1) B.lam_nonneg (B.badV j)) hρ.le h5 subset_rfl ?_
    have hE : (E.card : ℝ) ≤ 2 + 2 * nS := by
      have : (E.card : ℝ) ≤ 2 + 2 * Fintype.card D.S := by exact_mod_cast hE1
      linarith [B.card_S]
    gcongr
  have a5 : Spread c₀ ρ (⋃ j, {P : Point | ∃ t ∈ Icc (sk.a' j) (sk.b' j), ‖(P : Space) - arc (sk.F' j) t‖ ≤ 2 * ρ})
      (∑ j, (2 * (sk.b' j - sk.a' j) / ρ + 2 * Lg ρ * 2)) := by
    refine spread_iUnion _ _ fun j => ?_
    refine spread_mono (spread_curve hρ hρ1 (arc (sk.F' j)) (arc_lip _) (ends_Icc (sk.a' j) (sk.b' j))
      (a := sk.a' j) (b := sk.b' j) subset_rfl (sub_nonneg.mpr (hab' j)) (Real.volume_Icc).le) hρ.le h5 subset_rfl ?_
    have hE : ((({sk.a' j, sk.b' j} : Finset ℝ).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    gcongr
  refine spread_mono (spread_union (spread_union (spread_union a1 a2) a3) (spread_union a4 a5)) hρ.le le_rfl
    (mix_rest H) ?_
  -- the sum
  have hM := B.M_nonneg
  have b2 : ∑ s, ((D.t₁ s - D.t₀ s) / ρ * (CS * (sk.blk (D.j s)).tol + κ₁) + C₁ (D.j s) * Lg ρ) +
      ∑ s, 4 * (2 * Rd (D := D) (D.j s) + 1) ^ 2 * Lg ρ ≤
      (∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁)) / ρ + nS * M * Lg ρ := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ s, ((D.t₁ s - D.t₀ s) * (CS * (sk.blk (D.j s)).tol + κ₁) / ρ + M * Lg ρ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have h1 := mul_le_mul_of_nonneg_right (B.M_ge (D.j s)) (by linarith : 0 ≤ Lg ρ)
          have h2 : (D.t₁ s - D.t₀ s) / ρ * (CS * (sk.blk (D.j s)).tol + κ₁) =
            (D.t₁ s - D.t₀ s) * (CS * (sk.blk (D.j s)).tol + κ₁) / ρ := by ring
          rw [h2]; linarith
      _ = (∑ s, (D.t₁ s - D.t₀ s) * (CS * (sk.blk (D.j s)).tol + κ₁)) / ρ + Fintype.card D.S * (M * Lg ρ) := by
          rw [Finset.sum_add_distrib, Finset.sum_div]; simp
      _ ≤ _ := by
          refine add_le_add (div_le_div_of_nonneg_right ?_ hρ.le) ?_
          · exact sum_strips H hab (fun j => CS * (sk.blk j).tol + κ₁) fun j =>
              add_nonneg (mul_nonneg hCS (tol_nonneg _)) B.κ₁_nonneg
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right B.card_S (by positivity)
  have b5 : ∑ j, (2 * (sk.b' j - sk.a' j) / ρ + 2 * Lg ρ * 2) =
      2 * (∑ j, (sk.b' j - sk.a' j)) / ρ + 4 * sk.nL * Lg ρ := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [b5]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : total D CS κ₁ BG lam nS M / ρ = sk.nR * (BG / ρ) +
      (∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁)) / ρ + 2 * lam / ρ * sk.nB +
      2 * (∑ j, (sk.b' j - sk.a' j)) / ρ + (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) * Lg ρ := by
    rw [total, ← hρdef]; field_simp
  rw [e]
  have h0 : (0 : ℝ) ≤ sk.nL := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ sk.nB := Nat.cast_nonneg _
  have q : nS * M * Lg ρ + sk.nB * (2 * Lg ρ * (2 + 2 * nS)) + 4 * sk.nL * Lg ρ ≤
      (nS + 1) * (M + 4 * sk.nB + 4 * sk.nL) * Lg ρ := by
    have : 0 ≤ (M + 4 * nS * sk.nL) * Lg ρ := by positivity
    linarith
  have e' : (sk.nB : ℝ) * (2 * lam / ρ + 2 * Lg ρ * (2 + 2 * nS)) =
    2 * lam / ρ * sk.nB + sk.nB * (2 * Lg ρ * (2 + 2 * nS)) := by ring
  rw [e']
  linarith

/-- **The mixed packing is good.** -/
theorem mix_good {CG : ℝ} (hκ : 0 < κ) (hCS : 0 ≤ CS) (hCG : 0 ≤ CG) (hab : ∀ j, -1 ≤ sk.a j ∧ sk.a j ≤ sk.b j ∧ sk.b j ≤ 1)
    (hab' : ∀ j, sk.a' j ≤ sk.b' j) {J : ℕ} {κ' c₀ : ℝ} (hBG : BG = CG * ((J + 1) * (1 / 8) ^ J) + κ')
    (small₁ : sk.nR * κ' ≤ κ / 5) (hcG : cG ≤ c₀) (hcS : cS ≤ c₀) (h5 : 5 ≤ c₀) :
    (mix H).Good s₀ c₀ κ ((CG + CS + 2) * sk.side J + κ) := by
  have hρ := H.ρ_pos
  have ht : total D CS κ₁ BG lam nS M ≤ (CG + CS + 2) * sk.side J + κ := by
    set T1 := ∑ j, (sk.b j - sk.a j) * (sk.blk j).tol with hT1
    set T2 := ∑ j, (sk.b' j - sk.a' j) with hT2
    set T3 := (sk.nR : ℝ) * ((J + 1) * (1 / 8) ^ J) with hT3
    have t1 : 0 ≤ T1 := Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hab j]) (tol_nonneg _)
    have t2 : 0 ≤ T2 := Finset.sum_nonneg fun j _ => by linarith [hab' j]
    have t3 : 0 ≤ T3 := by positivity
    have hside : sk.side J = T1 + T2 + T3 := rfl
    have e1 : ∑ j, (sk.b j - sk.a j) * (CS * (sk.blk j).tol + κ₁) ≤ CS * T1 + 2 * sk.nB * κ₁ := by
      rw [hT1, Finset.mul_sum]
      have : 2 * (sk.nB : ℝ) * κ₁ = ∑ _j : Fin sk.nB, 2 * κ₁ := by simp; ring
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [hab j, B.κ₁_nonneg]
    have e2 : (sk.nR : ℝ) * BG = CG * T3 + sk.nR * κ' := by rw [hBG, hT3]; ring
    have s2 := B.small₂
    have s3 := B.small₃
    have s4 := B.small₄
    rw [total, hside, e2]
    nlinarith [mul_nonneg hCG t1, mul_nonneg hCG t2, mul_nonneg hCS t2, mul_nonneg hCS t3]
  refine ⟨?_, ?_, ?_, mix_count H B hκ fun j => (hab j).2.1, ?_, ?_⟩
  · intro x
    show (D.chC _).s ≤ s₀
    rcases (Fintype.equivFin D.IC).symm x with ⟨i, c⟩ | ⟨s, c⟩
    · exact H.s_pc i c.1
    · exact (H.st_good s).s_le c
  · intro x y hxy
    exact H.null_K _ _ fun e => hxy ((Fintype.equivFin D.IK).symm.injective e)
  · intro x y
    exact H.null_CK _ _
  · exact spread_mono (mix_spread H B hCS (fun j => (hab j).2.1) hab' hcG hcS h5) hρ.le le_rfl subset_rfl
      (div_le_div_of_nonneg_right ht hρ.le)
  · exact (mix_strain H B hCS (fun j => (hab j).2.1) hab').trans (div_le_div_of_nonneg_right ht hρ.le)

end GData
end Paper3.SqrtLimit.U.GlueAux
