import SqrtLimit.X.Finish
import SqrtUpper.Assembly
import SqrtUpper.P1.Hexagon

/-!
# Node X: assembly

`nodeX_of`: the sub-nodes of `SqrtLimit/X/Defs.lean` imply `NodeX`. Order of the constants: `κ, T` → `κ₁` → `m` →
`Y, R` → `a₀, η, …` (X7) → `a, ε₄, …` (X4) → `δ` → `N₀` (X1). `FieldStatement` is not used.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Paper3.SqrtLimit.X

open SphericalLogEnergy
open Paper3.SqrtUpper (rhoN rhoN_pos rhoN_eq kappa0 kappa0_pos rhoOf eHex cellArea)
open Paper3.SqrtUpper.P1 (Frame rad rad_sq rad_pos rhoOf_eq spacing_pos')
open Paper3.SqrtUpper.A (gnomF)

/-! ## Units -/

theorem tN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < tN N := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold tN; positivity

theorem rhoOf_one : rhoOf 1 = Triangular.spacing := by rw [rhoOf_eq zero_le_one, Real.sqrt_one, one_mul]

theorem rhoN_eq_tN (N : ℕ) : rhoN N = rhoOf 1 * tN N := by
  rw [rhoN, rhoOf_eq (by unfold cellArea; positivity), rhoOf_one, mul_comm]; rfl

theorem rhoOf_one_bounds : 1 ≤ rhoOf 1 ∧ rhoOf 1 ≤ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h1 : √3 ≤ 2 := by nlinarith
  have h2 : 1 ≤ √3 := by nlinarith
  constructor
  · rw [rhoOf, Real.one_le_sqrt, le_div_iff₀ h0]; linarith
  · rw [rhoOf, Real.sqrt_le_left (by norm_num), div_le_iff₀ h0]; linarith

theorem tendsto_rhoN : Tendsto rhoN atTop (𝓝 0) := by
  have h : rhoN = fun N : ℕ => √kappa0 / √(N : ℝ) := funext fun N => rhoN_eq
  rw [h]
  exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- For large `N` a box of length `l ≤ ρ^{2/5}` is flat: `l ≤ 1/2`, `4 l³ ≤ tN`. -/
theorem flat_box : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ l : ℝ, 0 ≤ l → l ≤ rhoN N ^ (2 / 5 : ℝ) →
    l ≤ 1 / 2 ∧ 4 * l ^ 3 ≤ tN N := by
  have hc : Tendsto (fun N => rhoN N ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_rhoN.rpow_const (p := (1 / 5 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN l hl0 hl => ?_⟩
  have hρ := rhoN_pos ((by norm_num : 2 ≤ 3).trans ((le_max_right _ _).trans hN))
  have ht := tN_pos ((by norm_num : 2 ≤ 3).trans ((le_max_right _ _).trans hN))
  set x := rhoN N ^ (1 / 5 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 / 8 := hN₁ N ((le_max_left _ _).trans hN)
  have e1 : rhoN N ^ (2 / 5 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have e2 : rhoN N = x ^ 5 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  rw [e1] at hl
  have h2 : rhoN N ≤ 2 * tN N := by
    rw [rhoN_eq_tN]; exact mul_le_mul_of_nonneg_right rhoOf_one_bounds.2 ht.le
  refine ⟨by nlinarith, ?_⟩
  have h3 : l ^ 3 ≤ (x ^ 2) ^ 3 := pow_le_pow_left₀ hl0 hl 3
  have h4 : (x ^ 2) ^ 3 = x * x ^ 5 := by ring
  have h5 : x * x ^ 5 ≤ 1 / 8 * x ^ 5 := mul_le_mul_of_nonneg_right hx1.le (by positivity)
  linarith

/-! ## The flat rectangle lies in the box -/

/-- Archimedes' chart in gnomonic coordinates. -/
theorem gnomF_of_Ψ (F : Frame) {u : ℂ} (hy : |u.im| < 1) (hc : 0 < cos u.re) :
    gnomF F ⟨tan u.re, u.im / (rad u.im * cos u.re)⟩ = F.Ψ u := by
  have hr := rad_pos hy
  have hr2 := rad_sq hy
  have hs := sin_sq_add_cos_sq u.re
  have hn : ‖(⟨tan u.re, u.im / (rad u.im * cos u.re)⟩ : ℂ)‖ ^ 2 =
      tan u.re ^ 2 + (u.im / (rad u.im * cos u.re)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : 1 + ‖(⟨tan u.re, u.im / (rad u.im * cos u.re)⟩ : ℂ)‖ ^ 2 = ((rad u.im * cos u.re)⁻¹) ^ 2 := by
    rw [hn, tan_eq_sin_div_cos]
    field_simp
    nlinarith
  have h2 : (√(1 + ‖(⟨tan u.re, u.im / (rad u.im * cos u.re)⟩ : ℂ)‖ ^ 2))⁻¹ = rad u.im * cos u.re := by
    rw [h1, Real.sqrt_sq (by positivity), inv_inv]
  unfold gnomF Frame.Ψ
  rw [h2]
  dsimp only
  congr 2
  · congr 1; rw [tan_eq_sin_div_cos]; field_simp
  · field_simp

theorem rect_sub_box (F : Frame) {N : ℕ} {a l L : ℝ} (ht : 0 < tN N) (hL : L = l / tN N - 1) (hl : 0 < l)
    (hl1 : l ≤ 1 / 2) (hl3 : 4 * l ^ 3 ≤ tN N) (ha : 0 < a) (ha1 : a ≤ 1 / 2) :
    {y : Point | ∃ w ∈ recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L, sph F N w = (y : Space)} ⊆
      boxS F 0 (2 * a * l) l := by
  rintro y ⟨w, ⟨h1, h2, h3, h4⟩, hw⟩
  set u : ℂ := (tN N : ℂ) * w with hu
  have hre : u.re = tN N * w.re := by simp [hu]
  have him : u.im = tN N * w.im := by simp [hu]
  have htL : tN N * L = l - tN N := by rw [hL]; field_simp
  have hx : |u.re| ≤ 3 / 2 * a * l := by
    rw [hre, abs_mul, abs_of_pos ht]
    have h5 : |w.re| ≤ 3 / 2 * a * L := abs_le.2 ⟨by linarith, h2⟩
    calc tN N * |w.re| ≤ tN N * (3 / 2 * a * L) := by gcongr
      _ = 3 / 2 * a * (tN N * L) := by ring
      _ ≤ _ := by rw [htL]; gcongr; linarith
  have hy0 : 0 ≤ u.im := by rw [him]; positivity
  have hy1 : u.im ≤ l - tN N := by rw [him, ← htL]; gcongr
  have hx1 : |u.re| ≤ 3 / 4 * l := hx.trans (by nlinarith)
  have hxs : u.re ^ 2 ≤ (3 / 4 * l) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
  have hc : 1 - l ^ 2 / 2 ≤ cos u.re := by
    have := one_sub_sq_div_two_le_cos (x := u.re)
    nlinarith
  have hl2 : l ^ 2 ≤ 1 / 4 := by nlinarith
  have hc0 : 0 < cos u.re := by linarith
  have hya : |u.im| < 1 := by rw [abs_of_nonneg hy0]; linarith
  have hr0 := rad_pos hya
  have hr : 1 - l ^ 2 ≤ rad u.im := by
    have h6 := rad_sq hya
    have h7 : u.im ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hy0 (by linarith) 2
    by_contra h8
    push Not at h8
    nlinarith
  refine ⟨⟨tan u.re, u.im / (rad u.im * cos u.re)⟩, abs_nonneg _, ?_, by positivity, ?_, ?_⟩
  · change |tan u.re| ≤ _
    rw [tan_eq_sin_div_cos, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h6 : |sin u.re| ≤ |u.re| := abs_sin_le_abs
    have h7 : 0 < a * l := by positivity
    have h8 : 3 / 4 ≤ cos u.re := by linarith
    nlinarith
  · change u.im / (rad u.im * cos u.re) ≤ l
    rw [div_le_iff₀ (by positivity)]
    have h6 : (1 - l ^ 2) * (1 - l ^ 2 / 2) ≤ rad u.im * cos u.re :=
      mul_le_mul hr hc (by linarith) hr0.le
    have h7 : l * ((1 - l ^ 2) * (1 - l ^ 2 / 2)) ≤ l * (rad u.im * cos u.re) := by gcongr
    have h8 : 0 ≤ l ^ 5 := by positivity
    nlinarith
  · rw [gnomF_of_Ψ F hya hc0, ← hw]; rfl

/-! ## The assembly -/

theorem exists_small_m {κ : ℝ} (hκ : 0 < κ) : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ κ ∧ hRS m ≤ κ := by
  have h1 : Tendsto (fun m : ℝ => m + -(log m * m)) (𝓝[>] 0) (𝓝 (0 + -0)) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).add ?_
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).neg
  rw [neg_zero, add_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds hκ)
  have h3 : ∀ᶠ m : ℝ in 𝓝[>] 0, m ∈ Ioo (0 : ℝ) (min 1 κ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨m, hm, hm'⟩ := (h2.and h3).exists
  refine ⟨m, hm'.1, hm'.2.le.trans (min_le_left _ _), hm'.2.le.trans (min_le_right _ _), ?_⟩
  unfold hRS
  rw [one_div, Real.log_inv]
  linarith

theorem exists_large_R {κ m R₀ : ℝ} (hκ : 0 < κ) (hm : 0 < m) :
    ∃ R : ℝ, R₀ ≤ R ∧ 16 ≤ R ∧ 1 / (m ^ 4 * √R) ≤ κ := by
  refine ⟨max (max R₀ 16) ((1 / (m ^ 4 * κ)) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  set R := max (max R₀ 16) ((1 / (m ^ 4 * κ)) ^ 2)
  have h1 : 1 / (m ^ 4 * κ) ≤ √R := Real.le_sqrt_of_sq_le (le_max_right _ _)
  have h2 : 0 < 1 / (m ^ 4 * κ) := by positivity
  rw [div_le_iff₀ (by positivity)] at h1 ⊢
  nlinarith

/-- The tolerance of the block (`len` its length, `L` that of the piece). -/
theorem tol_arith {κ κ₁ m L len B D h s : ℝ} (hκ : 7 * κ₁ ≤ κ) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1 / 40) (hm : 0 < m)
    (hL : 0 < L) (hlen : (1 - κ₁) * L ≤ len) (hB : B ≤ κ₁ * m * L) (hD : D ≤ 3 / 2 * κ₁ * m * L) (hh : h ≤ κ₁)
    (hs : s ≤ κ₁) : h + s + (B + D) / (m * len) ≤ κ := by
  have h1 : L / 2 ≤ len := by nlinarith
  have h2 : 0 < m * len := mul_pos hm (by linarith)
  have h3 : (B + D) / (m * len) ≤ 5 * κ₁ := by
    rw [div_le_iff₀ h2]
    have h4 : κ₁ * m * (L / 2) ≤ κ₁ * m * len := by gcongr
    linarith
  linarith

/-- The excess of the block per length. -/
theorem len_arith {κ κ₁ T C₁ L len l t ρ r μ d : ℝ} (hκ : κ₁ * (20 * (T + C₁)) = κ) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1 / 40) (hC₁ : 0 < C₁) (hL : 0 < L) (hL1 : 1 ≤ κ₁ * L)
    (hlen : (1 - κ₁) * L ≤ len) (ht : 0 < t) (hl : l = t * (L + 1)) (hρ : ρ = r * t) (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hμ : 0 ≤ μ) (hμT : ρ * μ ≤ T * l) (hd : d ≤ 2 * μ + C₁ * κ₁ * L) :
    l * (r * d / (2 * len)) ≤ ρ * μ + κ * l := by
  have hlen0 : 0 < len := by nlinarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have h1 : L + 1 ≤ (1 + 4 * κ₁) * len := by
    have h2 : (1 + 4 * κ₁) * ((1 - κ₁) * L) ≤ (1 + 4 * κ₁) * len := by gcongr
    have h3 : 0 ≤ κ₁ * L * (1 - 2 * κ₁) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  set g := μ + C₁ * κ₁ * L / 2 with hg
  have hg0 : 0 ≤ g := by positivity
  have h2 : l * (r * d / (2 * len)) ≤ ρ * ((1 + 4 * κ₁) * g) := by
    have e : l * (r * d / (2 * len)) = ρ * (L + 1) * (d / 2) / len := by rw [hl, hρ]; field_simp
    rw [e, div_le_iff₀ hlen0]
    calc ρ * (L + 1) * (d / 2) ≤ ρ * (L + 1) * g := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hg]; linarith
      _ ≤ ρ * ((1 + 4 * κ₁) * len) * g := by gcongr
      _ = _ := by ring
  have h3 : ρ * L ≤ 2 * l := by
    rw [hρ, hl]
    have : r * (t * L) ≤ 2 * (t * L) := by gcongr
    nlinarith
  have h4 : ρ * ((1 + 4 * κ₁) * g) = ρ * μ + 4 * κ₁ * (ρ * μ) + (1 + 4 * κ₁) / 2 * (C₁ * κ₁) * (ρ * L) := by
    rw [hg]; ring
  have h5 : 4 * κ₁ * (ρ * μ) ≤ 4 * κ₁ * (T * l) := by gcongr
  have h6 : (1 + 4 * κ₁) / 2 * (C₁ * κ₁) * (ρ * L) ≤ 1 * (C₁ * κ₁) * (2 * l) := by
    gcongr; linarith
  have h7 : κ * l = 20 * (κ₁ * (T * l)) + 20 * (C₁ * κ₁ * l) := by rw [← hκ]; ring
  have h8 : 0 ≤ κ₁ * (T * l) := mul_nonneg hκ₁.le ((mul_nonneg hρ0.le hμ).trans hμT)
  have h9 : 0 ≤ C₁ * κ₁ * l := by positivity
  linarith

/-- **Node X from the sub-nodes X1–X7.** -/
theorem nodeX_of (h1 : PieceStatement) (h2 : ChargeStatement) (h3 : ExcellentStatement) (h4 : NodeCuts)
    (h5 : CorrectionStatement) (h6 : IdentityStatement) (h7 : GlueStatement) : NodeX := by
  intro _ κ T hκ hκ1 hT
  obtain ⟨C₀, hC₀, h1⟩ := h1
  obtain ⟨C₁, hC₁, h7⟩ := h7 C₀ hC₀
  -- the small number
  set κ₁ : ℝ := κ / (20 * (T + C₁)) with hκ₁
  have hTC : 2 ≤ T + C₁ := by linarith
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁e : κ₁ * (20 * (T + C₁)) = κ := by rw [hκ₁]; field_simp
  have hκ₁1 : 40 * κ₁ ≤ κ := by rw [← hκ₁e]; nlinarith only [hTC, hκ₁0]
  obtain ⟨m, hm0, hm1, hmκ, hmh⟩ := exists_small_m hκ₁0
  have hκm : κ₁ * m ≤ κ₁ := mul_le_of_le_one_right hκ₁0.le hm1
  obtain ⟨Y, R₀, hY, hYR, h7⟩ := h7 κ₁ (2 * T) hκ₁0 (by linarith) (by linarith)
  obtain ⟨R, hR0, hR16, hRm⟩ := exists_large_R (R₀ := R₀) hκ₁0 hm0
  obtain ⟨a₀, η, L₁, δ₀, ha₀, hη, hδ₀, h7⟩ := h7 R m hR0 hR16 hm0 hm1
  have hmin : 0 < min (2 / 3 * a₀) (κ₁ * m / 2) := by positivity
  obtain ⟨a, ε₄, δ₁, L₂, N₁, ha, haa, hε₄, hδ₁, h4⟩ :=
    h4 h2 h3 C₀ κ₁ (2 * T) m Y R η _ hC₀ hκ₁0 (by linarith) (by linarith) hm0 hm1 hY (by linarith) hR16 hη hmin
  have haa1 := haa.trans (min_le_left _ _)
  have haa2 := haa.trans (min_le_right _ _)
  have haκ : a ≤ κ₁ / 2 := haa2.trans (by linarith only [hκm])
  obtain ⟨N₂, h1⟩ := h1 (min δ₀ δ₁) (by positivity)
  obtain ⟨N₃, hN₃, hflat⟩ := flat_box
  -- the length: `L = l/tN − 1 ≥ L₀`
  set L₀ : ℝ := max (max L₁ L₂) (1 / κ₁)
  refine ⟨a, ε₄, L₀ + 1, max N₁ (max N₂ N₃), ha, by linarith, hε₄,
    fun N hN X hX F l βl βr hl1 hl2 hT1 hT2 hr hl => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN2' : 2 ≤ N := by omega
  have ht := tN_pos hN2'
  have hρ := rhoN_pos hN2'
  obtain ⟨ha1, ha2⟩ := rhoOf_one_bounds
  have hρt := rhoN_eq_tN N
  have htρ : tN N ≤ rhoN N := by rw [hρt]; exact le_mul_of_one_le_left ht.le ha1
  set L : ℝ := l / tN N - 1 with hL
  have hL₀0 : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl1
  have hltL : l = tN N * (L + 1) := by rw [hL]; field_simp; ring
  have hLL₀ : L₀ ≤ L := by
    have : (L₀ + 1) * tN N ≤ l := le_trans (by gcongr) hl1
    rw [hL, le_sub_iff_add_le, le_div_iff₀ ht]; exact this
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLL₀)
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLL₀)
  have hLκ : 1 ≤ κ₁ * L := by
    have : 1 / κ₁ ≤ L := (le_max_right _ _).trans hLL₀
    rwa [div_le_iff₀ hκ₁0, mul_comm] at this
  have hLpos : 0 < L := hL₀0.trans_le hLL₀
  have hL40 : 40 ≤ L := by
    have h9 : κ₁ * L ≤ 1 / 40 * L := by gcongr; linarith only [hκ₁1, hκ1]
    linarith only [h9, hLκ]
  obtain ⟨hl12, hl3⟩ := hflat N hN3 l hl0.le hl2
  -- the piece, the cuts, the glued block, the block
  have hadm : Admissible N (3 / 2 * a * L) L := by
    refine ⟨by positivity, ?_, by linarith only [hL40], le_trans ?_ hl2⟩
    · exact mul_le_of_le_one_left hLpos.le (by linarith only [haκ, hκ₁1, hκ1])
    · rw [hltL]; exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  obtain ⟨D, hD⟩ := h1 N hN2 X hX F (3 / 2 * a * L) L hadm
  obtain ⟨c⟩ := h4 N hN1 X hX F l L _ βl βr rfl hL2 hl2
    (hT1.trans (by nlinarith only [hT, hl0])) hT2 hr hl (min_le_right _ _) D hD
  set μ := (Excess.excessMeasure X).real (boxS F 0 (2 * a * l) l) with hμ
  haveI := Excess.excessMeasure_isFinite (by omega : 0 < N) (KeptMargin.separated_of_minimizer (hN₃.trans hN3) hX)
  have heμ : D.e.real (recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L) ≤ μ := by
    rw [hD.excess_eq _ subset_rfl (measurableSet_recC _ _ _ _)]
    exact measureReal_mono (rect_sub_box F ht hL hl0 hl12 hl3 ha (by linarith only [haκ, hκ₁1, hκ1]))
  have hμT : rhoN N * μ ≤ T * l := hT1
  have hμL : μ ≤ T * (L + 1) := by
    rw [hltL] at hμT
    have h9 : tN N * μ ≤ rhoN N * μ := mul_le_mul_of_nonneg_right htρ measureReal_nonneg
    have h10 : tN N * μ ≤ tN N * (T * (L + 1)) := by linarith
    exact le_of_mul_le_mul_left h10 ht
  have heT : D.e.real (recC (-(3 / 2 * a * L)) (3 / 2 * a * L) 0 L) ≤ 2 * T * L :=
    heμ.trans (hμL.trans (by nlinarith only [hT, hL40]))
  obtain ⟨G, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h7 _ _ L βl βr (by positivity) (min_le_left _ _) hadm.1
    (by nlinarith only [haa1, hLpos]) hL1 D heT c
  obtain ⟨b, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := block_of_pre h5 h6 G
  have hlen : b.len = c.win * R := by rw [Block.len, b2, b3, g1, g2]
  have hlow : (1 - κ₁) * L ≤ b.len := hlen ▸ c.long
  have hR : 0 < R := by linarith only [hR16]
  refine ⟨b, b5.trans g4, b6.trans g5, by rw [b4, g3]; linarith only [hmκ, hκ₁1, hκ₁0], ?_, ?_⟩
  · have hbad : (b.bad.card : ℝ) * b.R ≤ κ₁ * m * L := by
      have h9 : (b.bad.card : ℝ) ≤ c.bad.card + 2 := by rw [b7]; exact_mod_cast g6
      rw [b3, g2]
      exact (mul_le_mul_of_nonneg_right h9 hR.le).trans c.bad_small
    have hD' : b.xr - b.xl ≤ 3 / 2 * κ₁ * m * L := by
      rw [b8, b9]
      refine g7.trans ?_
      have : a * L ≤ κ₁ * m / 2 * L := by gcongr
      linarith only [this]
    unfold Block.tol
    rw [b4, g3] at *
    refine tol_arith (by linarith only [hκ₁1, hκ₁0]) hκ₁0 (by linarith only [hκ₁1, hκ1]) hm0 hLpos hlow hbad hD' hmh ?_
    rw [b3, g2]; exact hRm
  · unfold Block.eLen
    refine len_arith hκ₁e hκ₁0 (by linarith only [hκ₁1, hκ1]) (by linarith only [hC₁]) hLpos hLκ hlow ht hltL hρt
      ha1 ha2 measureReal_nonneg hμT ?_
    have : (b.pts.card : ℝ) = G.pts.card := by rw [b1]
    rw [this]
    linarith only [b10, g8, heμ]

end Paper3.SqrtLimit.X
