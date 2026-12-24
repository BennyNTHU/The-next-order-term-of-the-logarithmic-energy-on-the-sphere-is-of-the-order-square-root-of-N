import SqrtLimit.StatementsPlane

/-!
# Node B, step 1: the exact structure

A function `f` with `|f| = 1` on a dense subset `D` of an open connected planar set, all of whose increments
`f y - f x` lie on the ray of `L (y - x)`, `L` a fixed real-linear map, takes two values separated by a line.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ComplexConjugate

namespace Paper3.SqrtLimit.B

/-- The real-linear map `h ↦ h₁ p + h₂ q`. -/
def lin (p q h : ℂ) : ℂ := (h.re : ℂ) * p + (h.im : ℂ) * q

/-- `w` lies on the ray of `l` (no information if `l = 0`). -/
def OnRay (l w : ℂ) : Prop := (‖l‖ : ℂ) * w = (‖w‖ : ℂ) * l

lemma lin_sub (p q x y : ℂ) : lin p q (x - y) = lin p q x - lin p q y := by
  simp [lin]; ring

lemma lin_neg (p q x : ℂ) : lin p q (-x) = -lin p q x := by
  simp [lin]; ring

lemma lin_smul (p q x : ℂ) (t : ℝ) : lin p q (t * x) = t * lin p q x := by
  simp [lin]; ring

lemma lin_continuous (p q : ℂ) : Continuous (lin p q) := by
  unfold lin; fun_prop

lemma OnRay.exists {l w : ℂ} (h : OnRay l w) (hl : l ≠ 0) : ∃ k : ℝ, 0 ≤ k ∧ w = k * l := by
  refine ⟨‖w‖ / ‖l‖, by positivity, ?_⟩
  have h' : (‖l‖ : ℂ) ≠ 0 := by simpa using hl
  unfold OnRay at h
  push_cast
  field_simp
  linear_combination h

/-- A line meets the unit circle in at most two points. -/
lemma circle_line {w p : ℂ} (hp : p ≠ 0) (hw : ‖w‖ = 1) {a b : ℝ} (ha : ‖w + a * p‖ = 1)
    (hb : ‖w + b * p‖ = 1) : a = 0 ∨ b = 0 ∨ a = b := by
  have e : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := by
    intro z hz
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this; linarith
  have h0 := e _ hw
  have h1 := e _ ha
  have h2 := e _ hb
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 h2
  have hp' : p.re ^ 2 + p.im ^ 2 ≠ 0 := by
    intro h
    exact hp (Complex.ext (by simpa using (by nlinarith [sq_nonneg p.re, sq_nonneg p.im] : p.re = 0))
      (by simpa using (by nlinarith [sq_nonneg p.re, sq_nonneg p.im] : p.im = 0)))
  by_contra hne
  push Not at hne
  obtain ⟨h3, h4, h5⟩ := hne
  have i1 : a * (p.re ^ 2 + p.im ^ 2) + 2 * (w.re * p.re + w.im * p.im) = 0 :=
    mul_left_cancel₀ h3 (by linear_combination h1 - h0)
  have i2 : b * (p.re ^ 2 + p.im ^ 2) + 2 * (w.re * p.re + w.im * p.im) = 0 :=
    mul_left_cancel₀ h4 (by linear_combination h2 - h0)
  exact h5 (mul_right_cancel₀ hp' (by linear_combination i1 - i2))

section
variable {O D : Set ℂ} {p q : ℂ} {f : ℂ → ℂ}

/-- A relation that is closed and holds on `D` holds on `O`. -/
lemma closed_of_dense (hd : O ⊆ closure D) {P : ℂ → Prop} (hP : IsClosed {z | P z})
    (h : ∀ z ∈ D, P z) : ∀ z ∈ O, P z := fun _ hz =>
  closure_minimal (s := D) (t := {z | P z}) h hP (hd hz)

/-- If `f = w` on `D`, the value `w` extends to every point of `O`. -/
lemma const_case (hO : IsOpen O) (hd : O ⊆ closure D) (hpq : p ≠ 0 ∨ q ≠ 0) {w : ℂ}
    (hf : ∀ d ∈ D, f d = w) {x v : ℂ} (hx : x ∈ O)
    (hv : ∀ d ∈ D, OnRay (lin p q (x - d)) (v - f d)) : v = w := by
  by_contra hne
  have hr : ∀ z ∈ O, OnRay (lin p q (x - z)) (v - w) := by
    refine closed_of_dense hd ?_ fun d hdD => by simpa [hf d hdD] using hv d hdD
    unfold OnRay
    refine isClosed_eq ?_ ?_ <;> have := lin_continuous p q <;> fun_prop
  have hv' : (‖v - w‖ : ℂ) ≠ 0 := by simpa [sub_eq_zero] using hne
  obtain ⟨r, hr0, hrO⟩ := Metric.isOpen_iff.1 hO x hx
  have key : ∀ h : ℂ, ‖h‖ < r → lin p q h = 0 := by
    intro h hh
    have h1 := hr (x - h) (hrO (by simpa using hh))
    have h2 := hr (x + h) (hrO (by simpa using hh))
    simp only [sub_sub_cancel, sub_add_cancel_left, OnRay, lin_neg, norm_neg] at h1 h2
    have : (‖v - w‖ : ℂ) * lin p q h = 0 := by linear_combination (h2 - h1) / 2
    exact (mul_eq_zero.1 this).resolve_left hv'
  have h1 := key ((r / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, norm_eq_abs, abs_of_pos] <;> linarith)
  have h2 := key ((r / 2 : ℝ) * Complex.I) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_pos] <;> linarith)
  have hr' : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr0).ne'
  simp only [lin, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add, mul_eq_zero, hr', false_or] at h1 h2
  tauto

/-- Rank two: `f` is constant. -/
lemma rank_two (hO : IsOpen O) (hD : D ⊆ O) (hd : O ⊆ closure D) (hJ : p.re * q.im - p.im * q.re ≠ 0)
    (h1 : ∀ d ∈ D, ‖f d‖ = 1) (hf : ∀ x ∈ D, ∀ y ∈ D, OnRay (lin p q (y - x)) (f y - f x)) :
    ∀ x ∈ D, ∀ y ∈ D, f x = f y := by
  have inj : ∀ h, lin p q h = 0 → h = 0 := by
    intro h hh
    have e1 := congrArg Complex.re hh
    have e2 := congrArg Complex.im hh
    simp [lin] at e1 e2
    apply Complex.ext
    · exact mul_right_cancel₀ hJ (by simp only [Complex.zero_re]; linear_combination q.im * e1 - q.re * e2)
    · exact mul_right_cancel₀ hJ (by simp only [Complex.zero_im]; linear_combination p.re * e2 - p.im * e1)
  intro x hx y hy
  by_contra hne
  have hxy : y - x ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  obtain ⟨c, hc0, hc⟩ := (hf x hx y hy).exists fun h => hxy (inj _ h)
  have hc' : c ≠ 0 := by
    rintro rfl; simp [sub_eq_zero] at hc; exact hne hc.symm
  set G := lin p q
  -- the determinant of `z - x` and `y - x`
  let dt : ℂ → ℝ := fun z => (z - x).re * (y - x).im - (z - x).im * (y - x).re
  have hdt : Continuous dt := by fun_prop
  have hz : ∀ z ∈ D, dt z ≠ 0 → ‖f x + c * G (z - x)‖ = 1 := by
    intro z hz hdz
    have a1 : z - x ≠ 0 := by rintro h; exact hdz (by simp only [dt, h]; simp)
    have a2 : z - y ≠ 0 := by
      rintro h
      exact hdz (by simp only [dt, sub_eq_zero.1 h]; ring)
    obtain ⟨k, -, hk⟩ := (hf x hx z hz).exists fun h => a1 (inj _ h)
    obtain ⟨k', -, hk'⟩ := (hf y hy z hz).exists fun h => a2 (inj _ h)
    have e : lin p q (k * (z - x) - k' * (z - y) - c * (y - x)) = 0 := by
      rw [lin_sub, lin_sub, lin_smul, lin_smul, lin_smul]
      change _ * G _ - _ * G _ - _ * G _ = 0
      rw [← hk, ← hk', ← hc]; ring
    have e' := inj _ e
    have r1 := congrArg Complex.re e'
    have r2 := congrArg Complex.im e'
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at r1 r2
    have hkk : k = k' := by
      apply mul_right_cancel₀ hdz
      simp only [dt, Complex.sub_re, Complex.sub_im]
      linear_combination (y.im - x.im) * r1 - (y.re - x.re) * r2
    subst hkk
    have hkc : k = c := by
      have b1 : (k - c) * (y - x).re = 0 := by simp only [Complex.sub_re]; linear_combination r1
      have b2 : (k - c) * (y - x).im = 0 := by simp only [Complex.sub_im]; linear_combination r2
      by_contra hkc
      have := sub_ne_zero.2 hkc
      exact hxy (Complex.ext (by simpa [this] using b1) (by simpa [this] using b2))
    subst hkc
    rw [← hk, add_sub_cancel, h1 z hz]
  have hz' : ∀ z ∈ O, dt z = 0 ∨ ‖f x + c * G (z - x)‖ = 1 := by
    have hcl : ∀ z ∈ O, dt z * (‖f x + c * G (z - x)‖ - 1) = 0 := by
      refine closed_of_dense hd (isClosed_eq ?_ continuous_const) fun z hzD => ?_
      · have : Continuous G := lin_continuous p q
        fun_prop
      · by_cases h : dt z = 0
        · simp [h]
        · simp [hz z hzD h]
    intro z hzO
    simpa [sub_eq_zero] using hcl z hzO
  obtain ⟨r, hr0, hrO⟩ := Metric.isOpen_iff.1 hO x (hD hx)
  -- a small vector orthogonal to `y - x`
  let t : ℝ := r / (2 * ‖y - x‖)
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 hxy
  have ht : 0 < t := by positivity
  let h : ℂ := t * (Complex.I * (y - x))
  have hh : ‖h‖ < r := by
    simp only [h, norm_mul, Complex.norm_real, Complex.norm_I, one_mul, norm_eq_abs, abs_of_pos ht, t]
    field_simp; linarith
  have hs : 0 < (y - x).re ^ 2 + (y - x).im ^ 2 := by
    have := Complex.sq_norm (y - x)
    rw [Complex.normSq_apply] at this
    nlinarith [pow_pos hn 2]
  have p1 := (hz' (x + h) (hrO (by simpa using hh))).resolve_left (by
    have : dt (x + h) = -t * ((y - x).re ^ 2 + (y - x).im ^ 2) := by
      simp only [dt, h, add_sub_cancel_left]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [this]
    exact mul_ne_zero (by linarith) hs.ne')
  have p2 := (hz' (x - h) (hrO (by simpa using hh))).resolve_left (by
    have : dt (x - h) = t * ((y - x).re ^ 2 + (y - x).im ^ 2) := by
      simp only [dt, h, sub_sub_cancel_left]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [this]
    exact mul_ne_zero ht.ne' hs.ne')
  rw [add_sub_cancel_left] at p1
  rw [sub_sub_cancel_left] at p2
  have hh0 : G h ≠ 0 := by
    intro h0
    have := inj _ h0
    simp [h, ht.ne', hxy] at this
  have := circle_line (w := f x) (a := c) (b := -c) hh0 (h1 x hx) p1 (by
    rw [show G (-h) = -G h from lin_neg _ _ _] at p2
    rw [← p2]; push_cast; ring_nf)
  rcases this with h | h | h
  · exact hc' h
  · exact hc' (by linarith)
  · exact hc' (by linarith)

/-- **Exact structure.** `f` extends to `O` off a line as a function with two values separated by the line. -/
theorem structure_exact (hO : IsOpen O) (hB : Bornology.IsBounded O) (hD : D ⊆ O) (hd : O ⊆ closure D)
    (hne : D.Nonempty) (hpq : p ≠ 0 ∨ q ≠ 0)
    (h1 : ∀ d ∈ D, ‖f d‖ = 1) (hf : ∀ x ∈ D, ∀ y ∈ D, OnRay (lin p q (y - x)) (f y - f x)) :
    ∃ (ν w₁ w₂ : ℂ) (s : ℝ), ‖ν‖ = 1 ∧ ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧ ∀ x ∈ O, (x * conj ν).re ≠ s →
      ∀ v, ‖v‖ = 1 → (∀ d ∈ D, OnRay (lin p q (x - d)) (v - f d)) → v = bicrystal ν s w₁ w₂ x := by
  obtain ⟨d₀, hd₀⟩ := hne
  by_cases hcst : ∀ x ∈ D, ∀ y ∈ D, f x = f y
  · refine ⟨1, f d₀, f d₀, 0, by simp, h1 _ hd₀, h1 _ hd₀, fun x hx _ v _ hv => ?_⟩
    rw [const_case hO hd hpq (fun d hdD => hcst d hdD d₀ hd₀) hx hv]
    simp [bicrystal]
  have hJ : p.re * q.im - p.im * q.re = 0 := by
    by_contra hJ
    exact hcst (rank_two hO hD hd hJ h1 hf)
  -- rank one: `lin p q h = ⟨h, ν⟩ P`
  obtain ⟨ν, P, hν, hP, hL⟩ : ∃ ν P : ℂ, ‖ν‖ = 1 ∧ P ≠ 0 ∧ ∀ h, lin p q h = ((h * conj ν).re : ℝ) * P := by
    have hn : 0 < ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      rcases hpq with h | h
      · have := norm_pos_iff.2 h; positivity
      · have := norm_pos_iff.2 h; positivity
    -- `(p, q) = R (a, b)` with real `a, b`
    obtain ⟨a, b, R, hR, hp, hq, hab⟩ : ∃ (a b : ℝ) (R : ℂ), R ≠ 0 ∧ p = a * R ∧ q = b * R ∧ (a ≠ 0 ∨ b ≠ 0) := by
      by_cases hp0 : p = 0
      · have hq0 : q ≠ 0 := by tauto
        exact ⟨0, 1, q, hq0, by simp [hp0], by simp, by simp⟩
      · have hs : p.re ^ 2 + p.im ^ 2 ≠ 0 := by
          have := Complex.sq_norm p
          rw [Complex.normSq_apply] at this
          have h2 := pow_pos (norm_pos_iff.2 hp0) 2
          nlinarith
        refine ⟨1, (q.re * p.re + q.im * p.im) / (p.re ^ 2 + p.im ^ 2), p, hp0, by simp, ?_, by simp⟩
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> field_simp
        · linear_combination -p.im * hJ
        · linear_combination p.re * hJ
    have hr : (⟨a, b⟩ : ℂ) ≠ 0 := by
      intro h
      have e1 := congrArg Complex.re h
      have e2 := congrArg Complex.im h
      simp at e1 e2; tauto
    have hr' : (‖(⟨a, b⟩ : ℂ)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hr
    refine ⟨((‖(⟨a, b⟩ : ℂ)‖⁻¹ : ℝ) : ℂ) * ⟨a, b⟩, ‖(⟨a, b⟩ : ℂ)‖ * R, ?_, ?_, fun h => ?_⟩
    · rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hr']
    · exact mul_ne_zero (by exact_mod_cast hr') hR
    · have : (h * conj (((‖(⟨a, b⟩ : ℂ)‖⁻¹ : ℝ) : ℂ) * ⟨a, b⟩)).re = ‖(⟨a, b⟩ : ℂ)‖⁻¹ * (h.re * a + h.im * b) := by
        simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [this, lin, hp, hq]
      have : ((‖(⟨a, b⟩ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr'
      push_cast
      field_simp
  set H : ℂ → ℝ := fun x => (x * conj ν).re with hH
  have hHc : Continuous H := by fun_prop
  -- the order along `ν`
  have ord : ∀ {x y a b : ℂ}, H x < H y → OnRay (lin p q (y - x)) (b - a) → ∃ k : ℝ, 0 ≤ k ∧ b = a + k * P := by
    intro x y a b hxy h
    have e : lin p q (y - x) = ((H y - H x : ℝ) : ℂ) * P := by
      rw [hL]; congr 2; simp only [hH, sub_mul, Complex.sub_re]
    have hpos : 0 < H y - H x := by linarith
    obtain ⟨k, hk, hk'⟩ := h.exists (by
      rw [e]; exact mul_ne_zero (by exact_mod_cast hpos.ne') hP)
    refine ⟨k * (H y - H x), by positivity, ?_⟩
    rw [e] at hk'
    push_cast at hk' ⊢
    linear_combination hk'
  have exlt : ∀ x ∈ O, ∀ t < H x, ∃ d ∈ D, t < H d ∧ H d < H x := by
    intro x hx t ht
    have hop : IsOpen (O ∩ {z | t < H z ∧ H z < H x}) :=
      hO.inter ((isOpen_lt continuous_const hHc).inter (isOpen_lt hHc continuous_const))
    have hne : (O ∩ {z | t < H z ∧ H z < H x}).Nonempty := by
      have hc : ContinuousAt (fun u : ℝ => x - u * ν) 0 := by fun_prop
      have hν2 : ν * conj ν = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]; simp
      have hHu : ∀ u : ℝ, H (x - u * ν) = H x - u := by
        intro u
        simp only [hH, sub_mul, mul_assoc, hν2, Complex.sub_re, mul_one, Complex.ofReal_re]
      have ev : ∀ᶠ u : ℝ in 𝓝 0, x - u * ν ∈ O := hc (hO.mem_nhds (by simpa using hx))
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 ev
      have hm : 0 < min (r / 2) ((H x - t) / 2) := lt_min (by linarith) (by linarith)
      refine ⟨x - (min (r / 2) ((H x - t) / 2) : ℝ) * ν, hr' ?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_of_pos hm]
        exact (min_le_left _ _).trans_lt (by linarith)
      · have := min_le_right (r / 2) ((H x - t) / 2)
        constructor
        · rw [hHu]; linarith
        · rw [hHu]; linarith
    obtain ⟨z, hz⟩ := hne
    obtain ⟨d, hd1, hd2⟩ := mem_closure_iff.1 (hd hz.1) _ hop hz
    exact ⟨d, hd2, hd1.2⟩
  -- two points of different height with different values
  obtain ⟨d₁, hd₁, d₂, hd₂, hlt, hne12⟩ : ∃ d₁ ∈ D, ∃ d₂ ∈ D, H d₁ < H d₂ ∧ f d₁ ≠ f d₂ := by
    by_contra hcon
    push Not at hcon
    apply hcst
    intro x hx y hy
    rcases lt_trichotomy (H x) (H y) with h | h | h
    · exact hcon x hx y hy h
    · obtain ⟨d, hdD, -, hdx⟩ := exlt x (hD hx) (H x - 1) (by linarith)
      rw [← hcon d hdD x hx hdx, ← hcon d hdD y hy (h ▸ hdx)]
    · exact (hcon y hy x hx h).symm
  obtain ⟨c, hc0, hc⟩ := ord hlt (hf d₁ hd₁ d₂ hd₂)
  have hc' : c ≠ 0 := by rintro rfl; simp at hc; exact hne12 hc.symm
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc')
  set S : Set ℝ := H '' {d ∈ D | f d = f d₁}
  have hbdd : BddAbove S := by
    obtain ⟨r, hr⟩ := hB.subset_closedBall 0
    refine ⟨r, ?_⟩
    rintro _ ⟨d, hdS, rfl⟩
    have : ‖d‖ ≤ r := by simpa using hr (hD hdS.1)
    calc H d ≤ ‖d * conj ν‖ := Complex.re_le_norm _
      _ = ‖d‖ := by rw [norm_mul, RCLike.norm_conj, hν, mul_one]
      _ ≤ r := this
  have hS1 : H d₁ ≤ sSup S := le_csSup hbdd ⟨d₁, ⟨hd₁, rfl⟩, rfl⟩
  refine ⟨ν, f d₁, f d₂, sSup S, hν, h1 _ hd₁, h1 _ hd₂, fun x hx hxs v hv hvd => ?_⟩
  change H x ≠ _ at hxs
  unfold bicrystal
  change v = if H x < _ then _ else _
  split_ifs with hlt'
  · have hSne : S.Nonempty := ⟨H d₁, d₁, ⟨hd₁, rfl⟩, rfl⟩
    obtain ⟨_, ⟨d, hdS, rfl⟩, hxd⟩ := exists_lt_of_lt_csSup hSne hlt'
    have h2 : OnRay (lin p q (d - x)) (f d - v) := by
      have := hvd d hdS.1
      rw [← neg_sub x d, ← neg_sub v (f d), lin_neg]
      unfold OnRay at this ⊢
      rw [norm_neg, norm_neg]; linear_combination -this
    obtain ⟨k, hk, hk'⟩ := ord hxd h2
    rw [hdS.2] at hk'
    have := circle_line (w := f d₁) (a := c) (b := -k) hP (h1 _ hd₁) (by rw [← hc]; exact h1 _ hd₂) (by
      rw [show f d₁ + ((-k : ℝ) : ℂ) * P = v by push_cast; linear_combination hk']; exact hv)
    have hk0 : k = 0 := by rcases this with h | h | h <;> linarith
    rw [hk0] at hk'; simpa using hk'.symm
  · have hgt : sSup S < H x := lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm hxs)
    obtain ⟨d, hdD, hsd, hdx⟩ := exlt x hx _ hgt
    have hd1 : f d ≠ f d₁ := fun h => absurd (le_csSup hbdd ⟨d, ⟨hdD, h⟩, rfl⟩) (not_le.2 hsd)
    obtain ⟨a, ha, ha'⟩ := ord (hS1.trans_lt hsd) (hf d₁ hd₁ d hdD)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha'; exact hd1 ha'
    have hac := (circle_line (w := f d₁) (a := a) (b := c) hP (h1 _ hd₁) (by rw [← ha']; exact h1 _ hdD)
      (by rw [← hc]; exact h1 _ hd₂)).resolve_left ha0 |>.resolve_left hc'
    rw [hac, ← hc] at ha'
    obtain ⟨k, hk, hk'⟩ := ord hdx (hvd d hdD)
    rw [ha'] at hk'
    have := circle_line (w := f d₂) (a := -c) (b := k) hP (h1 _ hd₂) (by
      rw [show f d₂ + ((-c : ℝ) : ℂ) * P = f d₁ by push_cast; linear_combination hc]; exact h1 _ hd₁)
      (by rw [← hk']; exact hv)
    have hk0 : k = 0 := by rcases this with h | h | h <;> linarith
    rw [hk0] at hk'; simpa using hk'

end

end Paper3.SqrtLimit.B
