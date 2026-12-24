import SqrtLower.X.Nets
import SqrtLower.X.Jet

/-!
# Node X, part 4: the list of steps, the finest level `K`, the level `k(x)`

The steps `(k, z)`, `k₀ ≤ k ≤ K`, `z ∈ Y_k`, run with `k` increasing;
`K` with `4 s_K` below every distance of `Y`; `k(x)` the largest `k` with `|x − z| ≤ 4 s_k` for
some `z ∈ Y_k`.
-/

noncomputable section

open Metric Set Function Filter Topology

namespace SphericalLogEnergy.Strain.SqrtLower.NodeXAux

/-- The steps `(k, z)`, `k = k₀, …, K`, `z ∈ Y_k`, level by level. -/
def stepList (Y : Finset E3) (k₀ K : ℕ) : List (ℕ × E3) :=
  (List.range' k₀ (K + 1 - k₀)).flatMap fun j => (net Y j).toList.map fun z => (j, z)

lemma mem_stepList {Y : Finset E3} {k₀ K : ℕ} {p : ℕ × E3} :
    p ∈ stepList Y k₀ K ↔ k₀ ≤ p.1 ∧ p.1 ≤ K ∧ p.2 ∈ net Y p.1 := by
  obtain ⟨j, z⟩ := p
  simp only [stepList, List.mem_flatMap, List.mem_range'_1, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, b, hb, rfl, rfl⟩; exact ⟨h1, by omega, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨j, ⟨h1, by omega⟩, z, h3, rfl, rfl⟩

lemma stepList_pairwise (Y : Finset E3) (k₀ K : ℕ) :
    (stepList Y k₀ K).Pairwise fun a b => a.1 ≤ b.1 := by
  rw [stepList, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall fun _ _ => trivial)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range' 1)
    intro a b hab p hp q hq
    simp only [List.mem_map] at hp hq
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, rfl⟩ := hq
    exact hab.le

lemma stepList_nodup (Y : Finset E3) (k₀ K : ℕ) : (stepList Y k₀ K).Nodup := by
  rw [stepList, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · exact (Finset.nodup_toList _).map fun a b h => (Prod.mk.inj h).2
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range' 1)
    intro a b hab p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hq
    exact hab.ne (Prod.mk.inj h).1.symm

/-- The finest level: `K > k₀` with `4 s_K ≤` every distance of `Y`. -/
lemma exists_finest (Y : Finset E3) (k₀ : ℕ) :
    ∃ K, k₀ + 1 ≤ K ∧ ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 4 * sc K ≤ ‖y - y'‖ := by
  have ht : Tendsto (fun K => 4 * sc K) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4
    simpa [sc] using this
  have hev : ∀ᶠ K in atTop, k₀ + 1 ≤ K ∧ ∀ p ∈ Y ×ˢ Y, p.1 ≠ p.2 → 4 * sc K ≤ ‖p.1 - p.2‖ := by
    refine (eventually_ge_atTop _).and ((eventually_all_finset _).2 fun p _ => ?_)
    by_cases h : p.1 = p.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hp : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      filter_upwards [ht.eventually_lt_const hp] with K hK _ using hK.le
  obtain ⟨K, h1, h2⟩ := hev.exists
  exact ⟨K, h1, fun y hy y' hy' hne => h2 (y, y') (Finset.mem_product.mpr ⟨hy, hy'⟩) hne⟩

/-- A point of the shell is within `3 s_{k₀}` of `Y_{k₀}`. -/
lemma shell_near {Y : Finset E3} {k₀ : ℕ} (hk : 2 ≤ k₀)
    (hdense : ∀ x : E3, ‖x‖ = 1 → ∃ y ∈ Y, ‖x - y‖ < sc k₀) {x : E3} (hx : |‖x‖ - 1| ≤ sc k₀) :
    ∃ z ∈ net Y k₀, ‖x - z‖ < 3 * sc k₀ := by
  have hs : sc k₀ ≤ 1 / 4 := by
    have := sc_anti hk; simp [sc] at this ⊢; norm_num at this ⊢; linarith
  have hx0 : 0 < ‖x‖ := by
    have := (abs_le.mp hx).1; linarith
  set u : E3 := ‖x‖⁻¹ • x with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxu : ‖x - u‖ = |‖x‖ - 1| := by
    have : x - u = (1 - ‖x‖⁻¹) • x := by rw [hu, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm]
    congr 1; field_simp
  obtain ⟨y, hy, hyd⟩ := hdense u hu1
  obtain ⟨z, hz, hzd⟩ := net_cover Y (by omega : 1 ≤ k₀) y hy
  refine ⟨z, hz, ?_⟩
  calc ‖x - z‖ = ‖(x - u) + (u - y) + (y - z)‖ := by congr 1; abel
    _ ≤ ‖x - u‖ + ‖u - y‖ + ‖y - z‖ := norm_add₃_le
    _ < sc k₀ + sc k₀ + sc k₀ := by rw [hxu]; linarith
    _ = 3 * sc k₀ := by ring

open Classical in
/-- The level `k(x)`: the largest `j ≤ K`, `j ≥ k₀`, with `|x − z| ≤ 4 s_j` for some `z ∈ Y_j`. -/
def level (Y : Finset E3) (k₀ K : ℕ) (x : E3) : ℕ :=
  Nat.findGreatest (fun j => k₀ ≤ j ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j) K

lemma level_spec {Y : Finset E3} {k₀ K : ℕ} (hK : k₀ ≤ K) {x : E3}
    (h₀ : ∃ z ∈ net Y k₀, ‖x - z‖ ≤ 4 * sc k₀) :
    k₀ ≤ level Y k₀ K x ∧ level Y k₀ K x ≤ K ∧
      (∃ z ∈ net Y (level Y k₀ K x), ‖x - z‖ ≤ 4 * sc (level Y k₀ K x)) ∧
      ∀ j, level Y k₀ K x < j → j ≤ K → ∀ z ∈ net Y j, 4 * sc j < ‖x - z‖ := by
  classical
  have hP : k₀ ≤ k₀ ∧ ∃ z ∈ net Y k₀, ‖x - z‖ ≤ 4 * sc k₀ := ⟨le_rfl, h₀⟩
  have hs := Nat.findGreatest_spec (P := fun j => k₀ ≤ j ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j) hK hP
  refine ⟨hs.1, Nat.findGreatest_le K, hs.2, fun j hj hjK z hz => ?_⟩
  have hn := Nat.findGreatest_is_greatest
    (P := fun j => k₀ ≤ j ∧ ∃ z ∈ net Y j, ‖x - z‖ ≤ 4 * sc j) hj hjK
  have hk0j : k₀ ≤ j := hs.1.trans hj.le
  by_contra hc
  exact hn ⟨hk0j, z, hz, not_lt.mp hc⟩

/-- The previous level `k' ∈ {k − 1, k}`, `k' ≥ k₀`, and a centre `z' ∈ Y_{k'}` with
`|x − z'| < 3 s_{k'}`. -/
lemma exists_prev {Y : Finset E3} {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) {x : E3}
    (h₀ : ∃ z ∈ net Y k₀, ‖x - z‖ < 3 * sc k₀) (hk' : ∃ z ∈ net Y k, ‖x - z‖ ≤ 4 * sc k) :
    ∃ k', k₀ ≤ k' ∧ k' ≤ k ∧ k ≤ k' + 1 ∧ ∃ z' ∈ net Y k', ‖x - z'‖ < 3 * sc k' := by
  rcases hk.eq_or_lt with rfl | hlt
  · exact ⟨k₀, le_rfl, le_rfl, by omega, h₀⟩
  obtain ⟨z, hz, hzd⟩ := hk'
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z', hz', hd'⟩ := net_cover Y (by omega : 1 ≤ j) z (net_subset Y _ hz)
  refine ⟨j, by omega, by omega, le_rfl, z', hz', ?_⟩
  rw [sc_succ] at hzd
  calc ‖x - z'‖ = ‖(x - z) + (z - z')‖ := by congr 1; abel
    _ ≤ ‖x - z‖ + ‖z - z'‖ := norm_add_le _ _
    _ < 4 * (sc j / 2) + sc j := by linarith
    _ = 3 * sc j := by ring

end SphericalLogEnergy.Strain.SqrtLower.NodeXAux
