import SqrtLower.AssemblyBasic

/-!
# Paper 3, lower bound, Node R: the geometric core of the rhombus lemma

For unit vectors `a, b, p, q` whose five chords `ab, pa, pb, qa, qb` all have
`|‖·‖² − ρ²| ≤ 3Eρ²` (`E ≤ 1/20`, `ρ ≤ 1/100`), and with `p`, `q` strictly on opposite sides of a
plane through `0, a, b` (normal `n`):

* `rhombus_core` : `‖p + q − a − b‖ ≤ 32ρE + 2ρ²`.

Proof (the frame `ê, y, n̂` of the paper, without normalising). `s = a + b`, `d = b − a`, `n` are
pairwise orthogonal and nonzero, so they span `ℝ³` (`decomp3`) and Parseval holds for unit vectors.
The components of `v = p + q − a − b`:
* along `s`: `⟪v,s⟫ = |a−b|² − ½Σ|chords|²`, `≤ 2ρ²` after dividing by `‖s‖ ≥ 1`;
* along `d`: `⟪v,d⟫ = ½(|p−a|² − |p−b|² + |q−a|² − |q−b|²)`, `≤ 7ρE` after dividing by `‖d‖ ≥ 0.9ρ`;
* along `n`: `P = ⟪p,n̂⟫ < 0 < Q = ⟪q,n̂⟫`, `P², Q² ≥ ρ²/4` and `|Q² − P²| ≤ 25Eρ²` by Parseval, so
  `|P + Q| = |Q² − P²|/(Q − P) ≤ 25ρE`. Here opposite sides is used.

Uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace SphericalLogEnergy.Strain.SqrtLower

/-- Three pairwise orthogonal nonzero vectors of `ℝ³` span it. -/
theorem decomp3 {s d n : Space} (hs : s ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hsd : ⟪s, d⟫ = 0)
    (hsn : ⟪s, n⟫ = 0) (hdn : ⟪d, n⟫ = 0) (z : Space) :
    z = (⟪z, s⟫ / ‖s‖ ^ 2) • s + (⟪z, d⟫ / ‖d‖ ^ 2) • d + (⟪z, n⟫ / ‖n‖ ^ 2) • n := by
  set w := z - ((⟪z, s⟫ / ‖s‖ ^ 2) • s + (⟪z, d⟫ / ‖d‖ ^ 2) • d + (⟪z, n⟫ / ‖n‖ ^ 2) • n)
    with hw
  have hs2 : ‖s‖ ^ 2 ≠ 0 := by positivity
  have hd2 : ‖d‖ ^ 2 ≠ 0 := by positivity
  have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
  have hds : ⟪d, s⟫ = 0 := by rw [real_inner_comm]; exact hsd
  have hns : ⟪n, s⟫ = 0 := by rw [real_inner_comm]; exact hsn
  have hnd : ⟪n, d⟫ = 0 := by rw [real_inner_comm]; exact hdn
  have hws : ⟪w, s⟫ = 0 := by
    simp only [hw, inner_sub_left, inner_add_left, real_inner_smul_left, hds, hns,
      real_inner_self_eq_norm_sq]
    field_simp; ring
  have hwd : ⟪w, d⟫ = 0 := by
    simp only [hw, inner_sub_left, inner_add_left, real_inner_smul_left, hsd, hnd,
      real_inner_self_eq_norm_sq]
    field_simp; ring
  have hwn : ⟪w, n⟫ = 0 := by
    simp only [hw, inner_sub_left, inner_add_left, real_inner_smul_left, hsn, hdn,
      real_inner_self_eq_norm_sq]
    field_simp; ring
  by_contra hz
  have hw0 : w ≠ 0 := by
    intro h; apply hz; rw [hw, sub_eq_zero] at h; exact h
  have hsw : ⟪s, w⟫ = 0 := by rw [real_inner_comm]; exact hws
  have hdw : ⟪d, w⟫ = 0 := by rw [real_inner_comm]; exact hwd
  have hnw : ⟪n, w⟫ = 0 := by rw [real_inner_comm]; exact hwn
  have hli : LinearIndependent ℝ ![s, d, n, w] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin] at this
  simp at this

/-- `⟪x, y⟫ = 1 − ‖x − y‖²/2` for unit vectors. -/
theorem inner_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x, y⟫ = 1 - ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hx, hy]; ring


/-- The norm by components in an orthogonal frame of `ℝ³`. -/
theorem norm_le_components {s d n : Space} (hs : s ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (hsd : ⟪s, d⟫ = 0) (hsn : ⟪s, n⟫ = 0) (hdn : ⟪d, n⟫ = 0) (v : Space) :
    ‖v‖ ≤ |⟪v, s⟫| / ‖s‖ + |⟪v, d⟫| / ‖d‖ + |⟪v, n⟫| / ‖n‖ := by
  have k : ∀ (c : ℝ) (x : Space), x ≠ 0 → ‖(c / ‖x‖ ^ 2) • x‖ = |c| / ‖x‖ := by
    intro c x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2)]
    field_simp
  have h := norm_add₃_le (a := (⟪v, s⟫ / ‖s‖ ^ 2) • s) (b := (⟪v, d⟫ / ‖d‖ ^ 2) • d)
    (c := (⟪v, n⟫ / ‖n‖ ^ 2) • n)
  rw [← decomp3 hs hd hn hsd hsn hdn v, k ⟪v, s⟫ s hs, k ⟪v, d⟫ d hd, k ⟪v, n⟫ n hn] at h
  exact h

/-- Parseval in an orthogonal frame of `ℝ³`, for a unit vector. -/
theorem parseval3 {s d n : Space} (hs : s ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (hsd : ⟪s, d⟫ = 0) (hsn : ⟪s, n⟫ = 0) (hdn : ⟪d, n⟫ = 0) {z : Space} (hz : ‖z‖ = 1) :
    ⟪z, s⟫ ^ 2 / ‖s‖ ^ 2 + ⟪z, d⟫ ^ 2 / ‖d‖ ^ 2 + (⟪z, n⟫ / ‖n‖) ^ 2 = 1 := by
  have h := congrArg (fun w => ⟪z, w⟫) (decomp3 hs hd hn hsd hsn hdn z)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz] at h
  rw [div_pow, show (1 : ℝ) = 1 ^ 2 by norm_num, h]
  ring

/-- Lower bound for a normal component: `X² ≥ r/4`. -/
theorem low_sq {r E A Y W X : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 10000) (hE : 0 ≤ E)
    (hE3 : 3 * E * r ≤ 3 / 20 * r)
    (hab : |A - r| ≤ 3 * E * r) (hY : |Y - r| ≤ 3 * E * r) (hW : |W - r| ≤ 3 * E * r)
    (hX : (2 - (Y + W) / 2) ^ 2 / (4 - A) + ((Y - W) / 2) ^ 2 / A + X ^ 2 = 1) :
    r / 4 ≤ X ^ 2 := by
  obtain ⟨hA1, hA2⟩ := abs_le.mp hab
  obtain ⟨hY1, hY2⟩ := abs_le.mp hY
  obtain ⟨hW1, hW2⟩ := abs_le.mp hW
  have hS0 : 0 < 4 - A := by linarith
  have hA0 : 0 < A := by linarith
  have i1 : (2 - (Y + W) / 2) ^ 2 / (4 - A) ≤ 1 - r / 2 := by
    rw [div_le_iff₀ hS0]
    set h := (Y + W) / 2 with hh
    have h0 : 0 ≤ h := by linarith
    have hhi : h ≤ 23 / 20 * r := by linarith
    have hsq : h ^ 2 ≤ (23 / 20 * r) ^ 2 := pow_le_pow_left₀ h0 hhi 2
    have hr2 : r * r ≤ r * (1 / 10000) := mul_le_mul_of_nonneg_left hr1 hr0.le
    have e3 : (23 / 20 * r) ^ 2 = 529 / 400 * (r * r) := by ring
    have hrA : 0 ≤ r * A := mul_nonneg hr0.le hA0.le
    have e : (2 - h) ^ 2 = 4 - 4 * h + h ^ 2 := by ring
    have e2 : (1 - r / 2) * (4 - A) = 4 - A - 2 * r + r * A / 2 := by ring
    rw [e, e2]; linarith
  have i2 : ((Y - W) / 2) ^ 2 / A ≤ r / 4 := by
    rw [div_le_iff₀ hA0]
    have h1 : ((Y - W) / 2) ^ 2 ≤ (3 * E * r) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have h3 : (3 * E * r) ^ 2 ≤ (3 / 20 * r) ^ 2 := pow_le_pow_left₀ (by positivity) hE3 2
    have h4 : 17 / 20 * r * r ≤ r * A := by
      have := mul_le_mul_of_nonneg_left (show 17 / 20 * r ≤ A by linarith) hr0.le; linarith
    have e : r / 4 * A = (r * A) / 4 := by ring
    have e3 : (3 / 20 * r) ^ 2 = 9 / 400 * (r * r) := by ring
    have hrr : 0 ≤ r * r := by positivity
    rw [e]; linarith
  linarith

/-- `|Q² − P²| ≤ 25 E r` for the normal components. -/
theorem diff_sq {r E A Pa Pb Qa Qb P Q : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 10000) (hE : 0 ≤ E)
    (hE3 : 3 * E * r ≤ 3 / 20 * r)
    (hab : |A - r| ≤ 3 * E * r) (hpa : |Pa - r| ≤ 3 * E * r) (hpb : |Pb - r| ≤ 3 * E * r)
    (hqa : |Qa - r| ≤ 3 * E * r) (hqb : |Qb - r| ≤ 3 * E * r)
    (parp : (2 - (Pa + Pb) / 2) ^ 2 / (4 - A) + ((Pa - Pb) / 2) ^ 2 / A + P ^ 2 = 1)
    (parq : (2 - (Qa + Qb) / 2) ^ 2 / (4 - A) + ((Qa - Qb) / 2) ^ 2 / A + Q ^ 2 = 1) :
    |Q ^ 2 - P ^ 2| ≤ 25 * E * r := by
  obtain ⟨hA1, hA2⟩ := abs_le.mp hab
  obtain ⟨hPa1, hPa2⟩ := abs_le.mp hpa
  obtain ⟨hPb1, hPb2⟩ := abs_le.mp hpb
  obtain ⟨hQa1, hQa2⟩ := abs_le.mp hqa
  obtain ⟨hQb1, hQb2⟩ := abs_le.mp hqb
  have hS0 : 0 < 4 - A := by linarith
  have hA0 : 0 < A := by linarith
  have hEr : 0 ≤ E * r := mul_nonneg hE hr0.le
  have e : Q ^ 2 - P ^ 2 = ((2 - (Pa + Pb) / 2) ^ 2 - (2 - (Qa + Qb) / 2) ^ 2) / (4 - A) +
      (((Pa - Pb) / 2) ^ 2 - ((Qa - Qb) / 2) ^ 2) / A := by
    have hP' : P ^ 2 = 1 - (2 - (Pa + Pb) / 2) ^ 2 / (4 - A) - ((Pa - Pb) / 2) ^ 2 / A := by
      linarith
    have hQ' : Q ^ 2 = 1 - (2 - (Qa + Qb) / 2) ^ 2 / (4 - A) - ((Qa - Qb) / 2) ^ 2 / A := by
      linarith
    rw [hP', hQ', sub_div, sub_div]; ring
  rw [e]
  have j1 : |((2 - (Pa + Pb) / 2) ^ 2 - (2 - (Qa + Qb) / 2) ^ 2) / (4 - A)| ≤ 24 * E * r := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    have f : (2 - (Pa + Pb) / 2) ^ 2 - (2 - (Qa + Qb) / 2) ^ 2 =
        ((Qa + Qb - Pa - Pb) / 2) * (4 - (Pa + Pb + Qa + Qb) / 2) := by ring
    rw [f, abs_mul]
    have g1 : |(Qa + Qb - Pa - Pb) / 2| ≤ 6 * E * r := by
      rw [abs_le]; constructor <;> linarith
    have g2 : |4 - (Pa + Pb + Qa + Qb) / 2| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    have g3 : |(Qa + Qb - Pa - Pb) / 2| * |4 - (Pa + Pb + Qa + Qb) / 2| ≤ 6 * E * r * 4 :=
      mul_le_mul g1 g2 (abs_nonneg _) (by positivity)
    have g4 : 6 * E * r * 4 ≤ 24 * E * r * (4 - A) := by
      have : (1 : ℝ) ≤ 4 - A := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 24 * E * r)
      linarith
    linarith
  have j2 : |(((Pa - Pb) / 2) ^ 2 - ((Qa - Qb) / 2) ^ 2) / A| ≤ E * r := by
    rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have u1 : ((Pa - Pb) / 2) ^ 2 ≤ (3 * E * r) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have u2 : ((Qa - Qb) / 2) ^ 2 ≤ (3 * E * r) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have u3 : |((Pa - Pb) / 2) ^ 2 - ((Qa - Qb) / 2) ^ 2| ≤ (3 * E * r) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ((Pa - Pb) / 2), sq_nonneg ((Qa - Qb) / 2)]
    have u4 : (3 * E * r) ^ 2 ≤ E * r * A := by
      have h5 : (3 * E * r) ^ 2 = (E * r) * (9 * E * r) := by ring
      rw [h5]
      have h6 : 9 * E * r ≤ A := by linarith
      exact mul_le_mul_of_nonneg_left h6 hEr
    linarith
  calc _ ≤ |((2 - (Pa + Pb) / 2) ^ 2 - (2 - (Qa + Qb) / 2) ^ 2) / (4 - A)| +
        |(((Pa - Pb) / 2) ^ 2 - ((Qa - Qb) / 2) ^ 2) / A| := abs_add_le _ _
    _ ≤ 24 * E * r + E * r := add_le_add j1 j2
    _ = 25 * E * r := by ring

/-- The real-number part of the core estimate. `ns = ‖s‖`, `nd = ‖d‖`, `P, Q` the normal components. -/
theorem core_real {ρ E A Pa Pb Qa Qb P Q ns nd vs vd : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100)
    (hE : 0 ≤ E) (hE1 : E ≤ 1 / 20)
    (hab : |A - ρ ^ 2| ≤ 3 * E * ρ ^ 2) (hpa : |Pa - ρ ^ 2| ≤ 3 * E * ρ ^ 2)
    (hpb : |Pb - ρ ^ 2| ≤ 3 * E * ρ ^ 2) (hqa : |Qa - ρ ^ 2| ≤ 3 * E * ρ ^ 2)
    (hqb : |Qb - ρ ^ 2| ≤ 3 * E * ρ ^ 2)
    (hns : ns ^ 2 = 4 - A) (hns0 : 0 ≤ ns) (hnd : nd ^ 2 = A) (hnd0 : 0 ≤ nd)
    (hvs : vs = A - (Pa + Pb + Qa + Qb) / 2) (hvd : vd = (Pa - Pb + Qa - Qb) / 2)
    (hP0 : P < 0) (hQ0 : 0 < Q)
    (parp : (2 - (Pa + Pb) / 2) ^ 2 / (4 - A) + ((Pa - Pb) / 2) ^ 2 / A + P ^ 2 = 1)
    (parq : (2 - (Qa + Qb) / 2) ^ 2 / (4 - A) + ((Qa - Qb) / 2) ^ 2 / A + Q ^ 2 = 1) :
    |vs| / ns + |vd| / nd + |P + Q| ≤ 32 * ρ * E + 2 * ρ ^ 2 := by
  set r := ρ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 10000 := by
    rw [hr]; have := pow_le_pow_left₀ hρ.le hρ1 2; norm_num at this; linarith
  have hE3 : 3 * E * r ≤ 3 / 20 * r := by
    have := mul_le_mul_of_nonneg_right hE1 hr0.le; linarith
  have hP2 := low_sq hr0 hr1 hE hE3 hab hpa hpb parp
  have hQ2 := low_sq hr0 hr1 hE hE3 hab hqa hqb parq
  have hdiff := diff_sq hr0 hr1 hE hE3 hab hpa hpb hqa hqb parp parq
  obtain ⟨hA1, hA2⟩ := abs_le.mp hab
  obtain ⟨hPa1, hPa2⟩ := abs_le.mp hpa
  obtain ⟨hPb1, hPb2⟩ := abs_le.mp hpb
  obtain ⟨hQa1, hQa2⟩ := abs_le.mp hqa
  obtain ⟨hQb1, hQb2⟩ := abs_le.mp hqb
  -- term 1
  have hsn1 : 1 ≤ ns :=
    le_of_pow_le_pow_left₀ two_ne_zero hns0 (by rw [one_pow, hns]; linarith)
  have t1 : |vs| / ns ≤ 2 * r := by
    rw [div_le_iff₀ (by linarith)]
    have : |vs| ≤ 2 * r := by rw [hvs, abs_le]; constructor <;> linarith
    exact this.trans (le_mul_of_one_le_right (by positivity) hsn1)
  -- term 2
  have hdlo : 9 / 10 * ρ ≤ nd := by
    have e : (9 / 10 * ρ) ^ 2 = 81 / 100 * r := by rw [hr]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hnd0 (by rw [hnd, e]; linarith)
  have t2 : |vd| / nd ≤ 7 * ρ * E := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : |vd| ≤ 6 * E * r := by
      rw [hvd, abs_le]; constructor <;> linarith
    have h2 : 6 * E * r ≤ 7 * ρ * E * (9 / 10 * ρ) := by
      have e : 7 * ρ * E * (9 / 10 * ρ) = 63 / 10 * (E * r) := by rw [hr]; ring
      have : 0 ≤ E * r := mul_nonneg hE hr0.le
      rw [e]; linarith
    have h3 : 7 * ρ * E * (9 / 10 * ρ) ≤ 7 * ρ * E * nd :=
      mul_le_mul_of_nonneg_left hdlo (by positivity)
    linarith
  -- term 3
  have e4 : (ρ / 2) ^ 2 = r / 4 := by rw [hr]; ring
  have hPle : P ≤ -(ρ / 2) := by
    by_contra h; push Not at h
    have : P ^ 2 < (ρ / 2) ^ 2 := sq_lt_sq' h (by linarith)
    linarith
  have hQge : ρ / 2 ≤ Q := by
    by_contra h; push Not at h
    have : Q ^ 2 < (ρ / 2) ^ 2 := sq_lt_sq' (by linarith) h
    linarith
  have t3 : |P + Q| ≤ 25 * ρ * E := by
    have hQP : ρ ≤ Q - P := by linarith
    have hm : |P + Q| * (Q - P) = |Q ^ 2 - P ^ 2| := by
      rw [show Q ^ 2 - P ^ 2 = (P + Q) * (Q - P) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < Q - P)]
    have h1 : |P + Q| * ρ ≤ |P + Q| * (Q - P) := mul_le_mul_of_nonneg_left hQP (abs_nonneg _)
    have h2 : |P + Q| * ρ ≤ 25 * ρ * E * ρ := by
      have : 25 * E * r = 25 * ρ * E * ρ := by rw [hr]; ring
      linarith
    exact le_of_mul_le_mul_right h2 hρ
  have e : 2 * r = 2 * ρ ^ 2 := by rw [hr]
  linarith

/-- **The geometric core of the rhombus lemma.** -/
theorem rhombus_core {a b p q n : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hna : ⟪n, a⟫ = 0) (hnb : ⟪n, b⟫ = 0) (hnp : ⟪n, p⟫ < 0) (hnq : 0 < ⟪n, q⟫)
    {ρ E : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (hE : 0 ≤ E) (hE1 : E ≤ 1 / 20)
    (hab : |‖a - b‖ ^ 2 - ρ ^ 2| ≤ 3 * E * ρ ^ 2) (hpa : |‖p - a‖ ^ 2 - ρ ^ 2| ≤ 3 * E * ρ ^ 2)
    (hpb : |‖p - b‖ ^ 2 - ρ ^ 2| ≤ 3 * E * ρ ^ 2) (hqa : |‖q - a‖ ^ 2 - ρ ^ 2| ≤ 3 * E * ρ ^ 2)
    (hqb : |‖q - b‖ ^ 2 - ρ ^ 2| ≤ 3 * E * ρ ^ 2) :
    ‖p + q - a - b‖ ≤ 32 * ρ * E + 2 * ρ ^ 2 := by
  set A := ‖a - b‖ ^ 2 with hA
  have hE3 : 3 * E * ρ ^ 2 ≤ 3 / 20 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  have hρ2 : ρ ^ 2 ≤ 1 / 10000 := by nlinarith
  obtain ⟨hA1, hA2⟩ := abs_le.mp hab
  -- the frame
  set s := a + b with hs
  set d := b - a with hd
  have hd2 : ‖d‖ ^ 2 = A := by rw [hd, norm_sub_rev]
  have hab' : ⟪a, b⟫ = 1 - A / 2 := inner_unit ha hb
  have hs2 : ‖s‖ ^ 2 = 4 - A := by
    rw [hs, norm_add_sq_real, ha, hb, hab']; ring
  have hsd : ⟪s, d⟫ = 0 := by
    rw [hs, hd, inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]
    ring
  have hsn : ⟪s, n⟫ = 0 := by
    rw [hs, inner_add_left, real_inner_comm, hna, real_inner_comm, hnb]; ring
  have hdn : ⟪d, n⟫ = 0 := by
    rw [hd, inner_sub_left, real_inner_comm, hnb, real_inner_comm, hna]; ring
  have hn0 : n ≠ 0 := by rintro rfl; simp at hnp
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hs2; linarith
  have hd0 : d ≠ 0 := by
    intro h; rw [h, norm_zero] at hd2; nlinarith
  -- inner products with the frame
  have ips : ∀ z : Space, ‖z‖ = 1 →
      ⟪z, s⟫ = 2 - (‖z - a‖ ^ 2 + ‖z - b‖ ^ 2) / 2 ∧ ⟪z, d⟫ = (‖z - a‖ ^ 2 - ‖z - b‖ ^ 2) / 2 := by
    intro z hz
    constructor
    · rw [hs, inner_add_right, inner_unit hz ha, inner_unit hz hb]; ring
    · rw [hd, inner_sub_right, inner_unit hz ha, inner_unit hz hb]; ring
  obtain ⟨hps, hpd⟩ := ips p hp
  obtain ⟨hqs, hqd⟩ := ips q hq
  have e : p + q - a - b = p + q - s := by rw [hs]; abel
  have hvs : ⟪p + q - a - b, s⟫ = A - (‖p - a‖ ^ 2 + ‖p - b‖ ^ 2 + ‖q - a‖ ^ 2 + ‖q - b‖ ^ 2) / 2 := by
    rw [e, inner_sub_left, inner_add_left, hps, hqs, real_inner_self_eq_norm_sq, hs2]; ring
  have hvd : ⟪p + q - a - b, d⟫ = (‖p - a‖ ^ 2 - ‖p - b‖ ^ 2 + ‖q - a‖ ^ 2 - ‖q - b‖ ^ 2) / 2 := by
    rw [e, inner_sub_left, inner_add_left, hpd, hqd, hsd]; ring
  have hvn : |⟪p + q - a - b, n⟫| / ‖n‖ = |⟪p, n⟫ / ‖n‖ + ⟪q, n⟫ / ‖n‖| := by
    have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
    rw [e, inner_sub_left, inner_add_left, hsn, sub_zero, ← add_div, abs_div, abs_of_pos hnpos]
  have hnv := norm_le_components hs0 hd0 hn0 hsd hsn hdn (p + q - a - b)
  rw [hvn] at hnv
  have parp := parseval3 hs0 hd0 hn0 hsd hsn hdn hp
  have parq := parseval3 hs0 hd0 hn0 hsd hsn hdn hq
  rw [hps, hpd, hd2, hs2] at parp
  rw [hqs, hqd, hd2, hs2] at parq
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hP0 : ⟪p, n⟫ / ‖n‖ < 0 := div_neg_of_neg_of_pos (by rw [real_inner_comm]; exact hnp) hnpos
  have hQ0 : 0 < ⟪q, n⟫ / ‖n‖ := div_pos (by rw [real_inner_comm]; exact hnq) hnpos
  have := core_real hρ hρ1 hE hE1 hab hpa hpb hqa hqb hs2 (norm_nonneg s) hd2 (norm_nonneg d)
    hvs hvd hP0 hQ0 parp parq
  linarith

end SphericalLogEnergy.Strain.SqrtLower
