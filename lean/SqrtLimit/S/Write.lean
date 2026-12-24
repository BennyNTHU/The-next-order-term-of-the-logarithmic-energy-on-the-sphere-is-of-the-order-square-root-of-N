import SqrtLimit.S.WriteGeom
import SqrtLimit.S.Sum

/-!
# Node S, sub-node (Wr), part 2: writing the pattern

A square `q` of the deep level `J'` inherits the number `θ` of its ancestor. It gets the circle `i` of the fan of its ancestor as
its chord iff the circle meets `q` and `q` has a point strictly on the left side (`Hit`). Then `Pattern.angleAt q` is
the angle of the fan at **every** point of the closed square `q` (`angle_eq`).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped InnerProductSpace

namespace Paper3.SqrtLimit.S

open SphericalLogEnergy
open Paper3.SqrtUpper.P1 (Frame)
open Paper3.SqrtUpper.A Paper3.SqrtUpper.A3 Paper3.SqrtUpper.A3.Compat
open Paper3.SqrtLimit.U.Skel (nb nb_spec norm_sPt sPt_open Closed mem_cellS_iff OpenSide)
open Paper3.SqrtLimit.U.CubeMis

variable {J J' : ℕ}

theorem cell_nonempty (q : Sq J) : gnom q.1 (centre q) ∈ cellS q := ⟨centre q, by constructor <;> simp, rfl⟩

theorem cell_conn (q : Sq J) : IsPreconnected (cellS q) := by
  have e : cellS q = gnom q.1 '' sqBox q := by ext x; simp [cellS]
  have hc : IsPreconnected (sqBox q) := by
    have h : Convex ℝ (sqBox q) := by
      intro z hz w hw a b ha hb hab
      have key : ∀ (c r x y : ℝ), |x - c| ≤ r → |y - c| ≤ r → |a * x + b * y - c| ≤ r := by
        intro c r x y h1 h2
        have e : a * x + b * y - c = a * (x - c) + b * (y - c) := by
          have : c = (a + b) * c := by rw [hab, one_mul]
          linear_combination (-1 : ℝ) * this
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        calc a * |x - c| + b * |y - c| ≤ a * r + b * r := by gcongr
          _ = r := by rw [← add_mul, hab, one_mul]
      constructor
      · simpa using key _ _ _ _ hz.1 hw.1
      · simpa using key _ _ _ _ hz.2 hw.2
    exact h.isPreconnected
  rw [e]; exact hc.image _ (continuous_gnom _).continuousOn

section
variable {Q : Sq J} (Φ : Fan Q)

/-- The circle `i` is the chord of `q`. -/
def Hit (q : Sq J') (i : ℕ) : Prop :=
  i < Φ.k ∧ (∃ x ∈ cellS q, ⟪x, (Φ.E i).v⟫_ℝ = 0) ∧ ∃ x ∈ cellS q, ⟪x, (Φ.E i).v⟫_ℝ < 0

/-- The small squares are small against the gaps of the fan. -/
def Small (J' : ℕ) : Prop := ∀ i < Φ.k, Φ.c i * (3 * (1 / 2 : ℝ) ^ J') < Φ.gap

variable {Φ}

theorem cont_diff {q : Sq J'} {x z : Space} (hx : x ∈ cellS q) (hz : z ∈ cellS q) (E : Frame) :
    |⟪x, E.v⟫_ℝ - ⟪z, E.v⟫_ℝ| ≤ 3 * (1 / 2) ^ J' := by
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_v, mul_one]; exact dist_cell hx hz

/-- On a square that is hit by the circle `i`, the later circles are not yet reached, the earlier ones are passed. -/
theorem hit_sides (hS : Small Φ J') {q : Sq J'} (hq : cellS q ⊆ cellS Q) {i : ℕ} (h : Hit Φ q i) {x : Space}
    (hx : x ∈ cellS q) : (∀ j, i < j → j < Φ.k → ⟪x, (Φ.E j).v⟫_ℝ < 0) ∧ ∀ j < i, 0 < ⟪x, (Φ.E j).v⟫_ℝ := by
  obtain ⟨hi, ⟨z, hz, hz0⟩, -⟩ := h
  have hgap := Φ.gap_pos
  constructor
  · intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hk
      have h1 := Φ.order i hk z (hq hz)
      rw [hz0, mul_zero] at h1
      have h2 := hS (i + 1) hk
      have h3 := (abs_le.1 (cont_diff hx hz (Φ.E (i + 1)))).2
      have hc := Φ.c_pos (i + 1)
      have h4 : Φ.c (i + 1) * ⟪x, (Φ.E (i + 1)).v⟫_ℝ < 0 := by
        have := mul_le_mul_of_nonneg_left h3 hc.le
        rw [mul_sub] at this; linarith
      exact (pos_iff_neg_of_mul_neg h4).1 hc
    | succ j hj ih =>
      intro hk
      have h1 := Φ.order j hk x (hq hx)
      have h2 := mul_neg_of_pos_of_neg (Φ.c_pos j) (ih (by omega))
      have h4 : Φ.c (j + 1) * ⟪x, (Φ.E (j + 1)).v⟫_ℝ < 0 := by linarith
      exact (pos_iff_neg_of_mul_neg h4).1 (Φ.c_pos (j + 1))
  · -- descending
    have key : ∀ n j, j + n + 1 = i → 0 < ⟪x, (Φ.E j).v⟫_ℝ := by
      intro n
      induction n with
      | zero =>
        rintro j hj
        have e : j + 1 = i := by omega
        subst e
        have h1 := Φ.order j hi z (hq hz)
        rw [hz0, mul_zero, zero_add] at h1
        have h2 := hS j (by omega)
        have h3 := (abs_le.1 (cont_diff hx hz (Φ.E j))).1
        have hc := Φ.c_pos j
        have h4 : 0 < Φ.c j * ⟪x, (Φ.E j).v⟫_ℝ := by
          have := mul_le_mul_of_nonneg_left h3 hc.le
          rw [mul_sub] at this; linarith
        exact (mul_pos_iff_of_pos_left hc).1 h4
      | succ n ih =>
        intro j hj
        have h1 := Φ.order j (by omega) x (hq hx)
        have h2 := mul_pos (Φ.c_pos (j + 1)) (ih (j + 1) (by omega))
        have h4 : 0 < Φ.c j * ⟪x, (Φ.E j).v⟫_ℝ := by linarith
        exact (mul_pos_iff_of_pos_left (Φ.c_pos j)).1 h4
    intro j hj
    exact key (i - j - 1) j (by omega)

/-- The angle of the fan on a square that is hit. -/
theorem idx_hit (hS : Small Φ J') {q : Sq J'} (hq : cellS q ⊆ cellS Q) {i : ℕ} (h : Hit Φ q i) {x : Space}
    (hx : x ∈ cellS q) : Φ.idx x = if ⟪x, (Φ.E i).v⟫_ℝ < 0 then i else i + 1 := by
  classical
  obtain ⟨h1, h2⟩ := hit_sides hS hq h hx
  unfold Fan.idx
  split_ifs with hc
  · have : ((Finset.range Φ.k).filter fun j => 0 ≤ ⟪x, (Φ.E j).v⟫_ℝ) = Finset.range i := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨a, b⟩
        by_contra hj
        rcases (not_lt.1 hj).eq_or_lt with rfl | hj
        · linarith
        · linarith [h1 j hj a]
      · intro hj; exact ⟨hj.trans h.1, (h2 j hj).le⟩
    rw [this, Finset.card_range]
  · have : ((Finset.range Φ.k).filter fun j => 0 ≤ ⟪x, (Φ.E j).v⟫_ℝ) = Finset.range (i + 1) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨a, b⟩
        by_contra hj
        linarith [h1 j (by omega) a]
      · intro hj
        have := h.1
        refine ⟨by omega, ?_⟩
        rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
        · exact not_lt.1 hc
        · exact (h2 j hj).le
    rw [this, Finset.card_range]

/-- Without a hit the index is constant. -/
theorem idx_const {q : Sq J'} (h : ∀ i, ¬Hit Φ q i) {x y : Space} (hx : x ∈ cellS q) (hy : y ∈ cellS q) :
    Φ.idx x = Φ.idx y := by
  classical
  have key : ∀ i < Φ.k, ∀ x ∈ cellS q, ∀ y ∈ cellS q, 0 ≤ ⟪x, (Φ.E i).v⟫_ℝ → 0 ≤ ⟪y, (Φ.E i).v⟫_ℝ := by
    intro i hi x hx y hy h1
    by_contra h2
    push Not at h2
    have hc : ContinuousOn (fun x : Space => ⟪x, (Φ.E i).v⟫_ℝ) (cellS q) := by fun_prop
    obtain ⟨w, hw, e⟩ := (cell_conn q).intermediate_value hy hx hc ⟨h2.le, h1⟩
    exact h i ⟨hi, ⟨w, hw, e⟩, y, hy, h2⟩
  unfold Fan.idx
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  exact ⟨key i hi x hx y hy, key i hi y hy x hx⟩

end

/-! ## The pattern -/

section
variable (h : J ≤ J') (Φ : (Q : Sq J) → Fan Q)

theorem hit_v0 (E : Frame) : E.v ≠ 0 := by rw [← norm_pos_iff, norm_v]; norm_num

/-- The chord. -/
def mkChord (q : Sq J') (i : ℕ) (hi : Hit (Φ (up J h q)) q i) : Chord q where
  n := ((Φ (up J h q)).E i).v
  len := arcLen ((Φ (up J h q)).E i) q
  block := (Φ (up J h q)).b ⟨i, hi.1⟩
  norm_n := norm_v _
  len_nonneg := measureReal_nonneg
  arc := arc_chord _ q hi.2.1

open Classical in
/-- **The pattern.** -/
def mkPattern (hfit : ∀ Q i, 430 * (1 / 4 : ℝ) ^ J ≤ ((Φ Q).b i).m) : Pattern where
  J := J'
  chord q := if hi : ∃ i, Hit (Φ (up J h q)) q i then some (mkChord h Φ q hi.choose hi.choose_spec) else none
  θl q := if hi : ∃ i, Hit (Φ (up J h q)) q i then (Φ (up J h q)).θ hi.choose
    else (Φ (up J h q)).ang (gnom q.1 (centre q))
  θr q := if hi : ∃ i, Hit (Φ (up J h q)) q i then (Φ (up J h q)).θ (hi.choose + 1)
    else (Φ (up J h q)).ang (gnom q.1 (centre q))
  same q hq := by
    by_cases hi : ∃ i, Hit (Φ (up J h q)) q i
    · rw [dif_pos hi] at hq; cases hq
    · rw [dif_neg hi, dif_neg hi]
  fit q c hc := by
    by_cases hi : ∃ i, Hit (Φ (up J h q)) q i
    · rw [dif_pos hi] at hc
      obtain rfl : c = mkChord h Φ q hi.choose hi.choose_spec := by
        rw [Option.mem_def, Option.some.injEq] at hc; exact hc.symm
      rw [dif_pos hi, dif_pos hi]
      have hs := hi.choose_spec
      set i := hi.choose
      obtain ⟨x, hx, hxv⟩ := hs.2.1
      obtain ⟨k, hk⟩ := angle_up h hx (hit_v0 ((Φ (up J h q)).E i)) (by rw [real_inner_comm]; exact hxv)
      obtain ⟨f1, f2⟩ := (Φ (up J h q)).fit ⟨i, hs.1⟩
      have hm := hfit (up J h q) ⟨i, hs.1⟩
      have key : ∀ (θ β : ℝ), misor (θ - angleIn (frameQ (up J h q)) ((Φ (up J h q)).E i).v - β -
          3 * ((Φ (up J h q)).b ⟨i, hs.1⟩).m) ≤ ((Φ (up J h q)).b ⟨i, hs.1⟩).m / 2 →
          misor (θ - angleIn (frameQ q) ((Φ (up J h q)).E i).v - β - 3 * ((Φ (up J h q)).b ⟨i, hs.1⟩).m) ≤
            ((Φ (up J h q)).b ⟨i, hs.1⟩).m := by
        intro θ β h1
        rw [← misor_add_two_pi _ (-k)]
        refine (misor_le_add _ (θ - angleIn (frameQ (up J h q)) ((Φ (up J h q)).E i).v - β -
          3 * ((Φ (up J h q)).b ⟨i, hs.1⟩).m)).trans ?_
        have e : θ - angleIn (frameQ q) ((Φ (up J h q)).E i).v - β - 3 * ((Φ (up J h q)).b ⟨i, hs.1⟩).m +
            2 * π * ((-k : ℤ) : ℝ) - (θ - angleIn (frameQ (up J h q)) ((Φ (up J h q)).E i).v - β -
            3 * ((Φ (up J h q)).b ⟨i, hs.1⟩).m) = -(angleIn (frameQ q) ((Φ (up J h q)).E i).v -
            angleIn (frameQ (up J h q)) ((Φ (up J h q)).E i).v + 2 * π * k) := by push_cast; ring
        rw [e, abs_neg]
        linarith
      exact ⟨key _ _ f1, key _ _ f2⟩
    · rw [dif_neg hi] at hc; cases hc

variable {h Φ} {hfit : ∀ Q i, 430 * (1 / 4 : ℝ) ^ J ≤ ((Φ Q).b i).m}

/-- **The angle of the pattern is the angle of the fan**, at every point of the closed square. -/
theorem angle_eq (hS : ∀ Q, Small (Φ Q) J') (q : Sq J') {x : Space} (hx : x ∈ cellS q) :
    (mkPattern h Φ hfit).angleAt q x = (Φ (up J h q)).ang x := by
  classical
  by_cases hi : ∃ i, Hit (Φ (up J h q)) q i
  · have hc : (mkPattern h Φ hfit).chord q = some (mkChord h Φ q hi.choose hi.choose_spec) := dif_pos hi
    have h1 : (mkPattern h Φ hfit).angleAt q x = if ⟪x, ((Φ (up J h q)).E hi.choose).v⟫_ℝ < 0 then
        (mkPattern h Φ hfit).θl q else (mkPattern h Φ hfit).θr q := by
      unfold Pattern.angleAt; rw [hc]; simp only [mkChord]; congr
    rw [h1, Fan.ang, idx_hit (hS _) (cell_up h q) hi.choose_spec hx]
    split_ifs
    · exact dif_pos hi
    · exact dif_pos hi
  · have hc : (mkPattern h Φ hfit).chord q = none := dif_neg hi
    have h1 : (mkPattern h Φ hfit).angleAt q x = (mkPattern h Φ hfit).θr q := by
      unfold Pattern.angleAt; rw [hc]
    rw [h1, show (mkPattern h Φ hfit).θr q = (Φ (up J h q)).ang (gnom q.1 (centre q)) from dif_neg hi, Fan.ang, Fan.ang,
      idx_const (fun i hh => hi ⟨i, hh⟩) (cell_nonempty q) hx]

/-! ## The chords -/

theorem arcLen_add (E : Frame) (Q : Sq J) (A : Finset (Sq J')) (hA : ∀ q ∈ A, up J h q = Q)
    (hE : ∀ q ∈ A, ∃ x ∈ cellS q, ⟪x, E.v⟫_ℝ < 0) : ∑ q ∈ A, arcLen E q ≤ arcLen E Q := by
  have hm : ∀ {L : ℕ} (q : Sq L), MeasurableSet {φ : ℝ | φ ∈ Ioc (-π) π ∧ cp E φ ∈ cellS q} := fun q =>
    measurableSet_Ioc.inter ((isClosed_cellS q).measurableSet.preimage (continuous_cp E).measurable)
  have hfin : ∀ S : Set ℝ, S ⊆ Ioc (-π) π → volume S ≠ ⊤ := fun S hS =>
    ((measure_mono hS).trans_lt measure_Ioc_lt_top).ne
  have h1 : ∑ q ∈ A, arcLen E q = volume.real (⋃ q ∈ A, {φ : ℝ | φ ∈ Ioc (-π) π ∧ cp E φ ∈ cellS q}) := by
    rw [measureReal_biUnion_finset₀ ?_ (fun q _ => (hm q).nullMeasurableSet) (fun q _ => hfin _ fun φ hφ => hφ.1)]
    · rfl
    · intro q hq q' hq' hne
      refine measure_mono_null ?_ (arc_null E hne (hE q hq) (hE q' hq'))
      rintro φ ⟨a, b⟩; exact ⟨a.2, b.2⟩
  rw [h1]
  refine measureReal_mono ?_ (hfin _ fun φ hφ => hφ.1)
  intro φ hφ
  simp only [mem_iUnion] at hφ
  obtain ⟨q, hq, a, b⟩ := hφ
  refine ⟨a, ?_⟩
  have := cell_up h q b
  rw [hA q hq] at this; exact this

theorem chords_le (K : ℝ) :
    ∑ q, (mkPattern h Φ hfit).chordCost K q ≤ ∑ Q, (Φ Q).cost K := by
  classical
  let w : (Q : Sq J) → ℕ → ℝ := fun Q i => if hi : i < (Φ Q).k then
    max 0 (((Φ Q).b ⟨i, hi⟩).eLen + K * ((Φ Q).b ⟨i, hi⟩).tol) else 0
  have hw : ∀ Q i, 0 ≤ w Q i := fun Q i => by simp only [w]; split_ifs; exacts [le_max_left _ _, le_rfl]
  have h1 : ∀ q : Sq J', (mkPattern h Φ hfit).chordCost K q ≤ ∑ i ∈ Finset.range (Φ (up J h q)).k,
      if Hit (Φ (up J h q)) q i then arcLen ((Φ (up J h q)).E i) q * w (up J h q) i else 0 := by
    intro q
    have hnn : ∀ i ∈ Finset.range (Φ (up J h q)).k,
        0 ≤ if Hit (Φ (up J h q)) q i then arcLen ((Φ (up J h q)).E i) q * w (up J h q) i else 0 := fun i _ => by
      split_ifs; exacts [mul_nonneg measureReal_nonneg (hw _ _), le_rfl]
    by_cases hi : ∃ i, Hit (Φ (up J h q)) q i
    · have hc : (mkPattern h Φ hfit).chord q = some (mkChord h Φ q hi.choose hi.choose_spec) := dif_pos hi
      have e : (mkPattern h Φ hfit).chordCost K q = arcLen ((Φ (up J h q)).E hi.choose) q * w (up J h q) hi.choose := by
        unfold Pattern.chordCost; rw [hc]; simp only [mkChord, w]; rw [dif_pos hi.choose_spec.1]
      rw [e]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_range.2 hi.choose_spec.1))
      rw [if_pos hi.choose_spec]
    · have hc : (mkPattern h Φ hfit).chord q = none := dif_neg hi
      have e : (mkPattern h Φ hfit).chordCost K q = 0 := by unfold Pattern.chordCost; rw [hc]
      rw [e]; exact Finset.sum_nonneg hnn
  have hfib : ∀ F : Sq J' → ℝ, ∑ q, F q = ∑ Q : Sq J, ∑ q ∈ Finset.univ.filter fun q => up J h q = Q, F q := fun F =>
    (Finset.sum_fiberwise Finset.univ (fun q => up J h q) F).symm
  calc ∑ q, (mkPattern h Φ hfit).chordCost K q ≤ ∑ q : Sq J', ∑ i ∈ Finset.range (Φ (up J h q)).k,
        (if Hit (Φ (up J h q)) q i then arcLen ((Φ (up J h q)).E i) q * w (up J h q) i else 0) :=
        Finset.sum_le_sum fun q _ => h1 q
    _ = ∑ Q : Sq J, ∑ q ∈ Finset.univ.filter fun q => up J h q = Q, ∑ i ∈ Finset.range (Φ Q).k,
        (if Hit (Φ Q) q i then arcLen ((Φ Q).E i) q * w Q i else 0) := by
        rw [hfib]
        refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.1 hq).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun Q _ => ?_
        rw [Finset.sum_comm]
        have e : (Φ Q).cost K = ∑ i ∈ Finset.range (Φ Q).k, arcLen ((Φ Q).E i) Q * w Q i := by
          unfold Fan.cost
          rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w]; rw [dif_pos i.2]
        rw [e]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw Q i)
        refine arcLen_add (h := h) _ Q _ (fun q hq => ?_) fun q hq => (Finset.mem_filter.1 hq).2.2.2
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2

/-! ## The sides -/

theorem crude_eq (P : Pattern) : P.crude = ∑ p : Sq P.J × Fin 4, (1 / 2) ^ P.J * ∫ t in (-1 : ℝ)..1,
    hRS (P.mis p.1 (nb p).1 (sPt p.1 p.2 t)) := by
  rw [← sum_bdP fun q q' x => hRS (P.mis q q' x)]
  unfold Pattern.crude bdP
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]; rfl

theorem hRS_min_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : hRS (min s 1) ≤ hRS (min t 1) :=
  hRS_mono (le_min hs zero_le_one) (min_le_min_right _ h) (min_le_right _ _)

theorem hRS_pow {D : ℝ} (hD : 1 ≤ D) (J : ℕ) : hRS (min (D * (1 / 4) ^ J) 1) ≤ 2 * D * ((J + 1) * (1 / 4) ^ J) := by
  have hp : (0 : ℝ) < (1 / 4) ^ J := by positivity
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hq : 0 < D * (1 / 4) ^ J := by positivity
  rcases le_or_gt (D * (1 / 4) ^ J) 1 with h1 | h1
  · rw [min_eq_left h1]
    have h2 : log (1 / (D * (1 / 4) ^ J)) ≤ 2 * J := by
      calc log (1 / (D * (1 / 4) ^ J)) ≤ log (4 ^ J) := by
            refine Real.log_le_log (by positivity) ?_
            rw [div_le_iff₀ (by positivity), show (4 : ℝ) ^ J * (D * (1 / 4) ^ J) = D * (4 * (1 / 4)) ^ J by
              rw [mul_pow]; ring]
            norm_num; exact hD
        _ = J * log 4 := Real.log_pow _ _
        _ ≤ J * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hJ
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
        _ = 2 * J := by ring
    calc hRS (D * (1 / 4) ^ J) = D * (1 / 4) ^ J * (1 + log (1 / (D * (1 / 4) ^ J))) := rfl
      _ ≤ D * (1 / 4) ^ J * (2 * (J + 1)) := mul_le_mul_of_nonneg_left (by linarith) hq.le
      _ = _ := by ring
  · rw [min_eq_right h1.le]
    have : hRS 1 = 1 := by simp [hRS]
    rw [this]; nlinarith

theorem sum_geo (J n : ℕ) : ∑ a ∈ Finset.range n, ((J + a : ℕ) + 1 : ℝ) * (1 / 2) ^ (J + a) ≤ 4 * ((J + 1) * (1 / 2) ^ J) := by
  have h : ∑ a ∈ Finset.range n, ((J + a : ℕ) + 1 : ℝ) * (1 / 2) ^ (J + a) =
      (2 * J + 4) * (1 / 2) ^ J - (2 * (J + n : ℕ) + 4) * (1 / 2) ^ (J + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, show J + (n + 1) = J + n + 1 by ring, pow_succ]; push_cast; ring
  rw [h]
  have h1 : (0 : ℝ) ≤ (2 * (J + n : ℕ) + 4) * (1 / 2) ^ (J + n) := by positivity
  have h2 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have h3 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  nlinarith

open Classical in
/-- The sides inside the squares of level `J`. -/
theorem inner_sides (h : J ≤ J') : ∑ p : Sq J' × Fin 4, (if SameAnc J p.1 (nb p).1 then
    (1 / 2) ^ J' * hRS (misor (turn p.1 (nb p).1)) else 0) ≤ 240000 * ((J + 1) * (1 / 2) ^ J) := by
  let A : ℕ → Finset (Sq J' × Fin 4) := fun a => Finset.univ.filter fun p => ¬SameAnc a p.1 (nb p).1
  let g : ℕ → ℝ := fun a => 2 * 620 * ((a + 1) * (1 / 4) ^ a)
  have hg0 : ∀ a, 0 ≤ g a := fun a => by positivity
  obtain ⟨n, rfl⟩ : ∃ n, J' = J + n := ⟨J' - J, by omega⟩
  have hpt : ∀ p : Sq (J + n) × Fin 4, (if SameAnc J p.1 (nb p).1 then hRS (misor (turn p.1 (nb p).1)) else 0) ≤
      ∑ a ∈ Finset.range n, (if p ∈ A (J + a + 1) then g (J + a) else 0) := by
    intro p
    have hs0 : ∀ a ∈ Finset.range n, 0 ≤ if p ∈ A (J + a + 1) then g (J + a) else 0 := fun a _ => by
      split_ifs; exacts [hg0 _, le_rfl]
    split_ifs with hA
    swap
    · exact Finset.sum_nonneg hs0
    have hex : ∃ a, a < n ∧ SameAnc (J + a) p.1 (nb p).1 ∧ ¬SameAnc (J + a + 1) p.1 (nb p).1 := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ a ≤ n, SameAnc (J + a) p.1 (nb p).1 := by
        intro a
        induction a with
        | zero => intro _; exact hA
        | succ a ih => intro h; exact hcon a (by omega) (ih (by omega))
      exact nb_ne p (sameAnc_J (hall n le_rfl)).symm
    obtain ⟨a, ha, h1, h2⟩ := hex
    have hmem : p ∈ A (J + a + 1) := by simpa [A] using h2
    obtain ⟨c1, c2⟩ := cell_of_nb p.1 p.2
    have h3 := misor_turn c1 c2 (by omega : J + a ≤ J + n) h1
    have h4 := hRS_min_mono (misor_nonneg _) h3
    rw [min_eq_left (misor_lt_one _).le] at h4
    refine (h4.trans (hRS_pow (by norm_num) (J + a))).trans ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hs0 (Finset.mem_range.2 ha))
    rw [if_pos hmem]
  have hc : ∀ a ≤ J + n, (1 / 2 : ℝ) ^ (J + n) * (A a).card ≤ 24 * 2 ^ a := by
    intro a ha
    have h1 : ((A a).card : ℝ) ≤ 24 * (2 ^ a * 2 ^ (J + n)) := by exact_mod_cast card_diff (J + n) a ha
    have h2 : (2 : ℝ) ^ (J + n) * (1 / 2) ^ (J + n) = 1 := by rw [← mul_pow]; norm_num
    calc _ ≤ (1 / 2 : ℝ) ^ (J + n) * (24 * (2 ^ a * 2 ^ (J + n))) := by gcongr
      _ = 24 * 2 ^ a * (2 ^ (J + n) * (1 / 2) ^ (J + n)) := by ring
      _ = _ := by rw [h2, mul_one]
  have hsum : ∀ (a : ℕ) (c : ℝ), ∑ p : Sq (J + n) × Fin 4, (if p ∈ A a then c else 0) = (A a).card * c := fun a c => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc _ = ∑ p : Sq (J + n) × Fin 4, (1 / 2 : ℝ) ^ (J + n) *
        (if SameAnc J p.1 (nb p).1 then hRS (misor (turn p.1 (nb p).1)) else 0) :=
        Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    _ ≤ ∑ p : Sq (J + n) × Fin 4, (1 / 2 : ℝ) ^ (J + n) *
        ∑ a ∈ Finset.range n, (if p ∈ A (J + a + 1) then g (J + a) else 0) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) (by positivity)
    _ = ∑ a ∈ Finset.range n, (1 / 2 : ℝ) ^ (J + n) * (A (J + a + 1)).card * g (J + a) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hsum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ a ∈ Finset.range n, 24 * 2 ^ (J + a + 1) * g (J + a) :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (hc _ (by have := Finset.mem_range.1 ha; omega)) (hg0 _)
    _ = 59520 * ∑ a ∈ Finset.range n, ((J + a : ℕ) + 1 : ℝ) * (1 / 2) ^ (J + a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have e : (2 : ℝ) ^ (J + a) * (1 / 4) ^ (J + a) = (1 / 2) ^ (J + a) := by rw [← mul_pow]; norm_num
        simp only [g]
        rw [pow_succ, ← e]; push_cast; ring
    _ ≤ 59520 * (4 * ((J + 1) * (1 / 2) ^ J)) := by gcongr; exact sum_geo J n
    _ ≤ _ := by
        have : (0 : ℝ) ≤ (J + 1) * (1 / 2) ^ J := by positivity
        linarith

/-- **The sides.** -/
theorem crude_le (hS : ∀ Q, Small (Φ Q) J') : (mkPattern h Φ hfit).crude ≤
    ∑ Q : Sq J, ∑ Q' ∈ Finset.univ.erase Q, bdP Q Q' (fun x => hRS (misor (turn Q Q' + (Φ Q).ang x - (Φ Q').ang x))) +
      600000 * ((J + 1) / 2 ^ J) := by
  classical
  rw [crude_eq]
  change ∑ p : Sq J' × Fin 4, (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1,
    hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t)) ≤ _
  rw [sum_bdP fun Q Q' x => hRS (misor (turn Q Q' + (Φ Q).ang x - (Φ Q').ang x))]
  set G : Sq J × Fin 4 → Space → ℝ := fun P x => hRS (misor (turn P.1 (nb P).1 + (Φ P.1).ang x - (Φ (nb P).1).ang x))
    with hG
  have hGn : ∀ P, Nice (G P) := fun P =>
    nice_hRS (((measurable_fan (Φ P.1)).const_add _).sub (measurable_fan (Φ (nb P).1)))
  set δ : ℝ := 2 * 750 * ((J + 1) * (1 / 4) ^ J) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the integrand
  have hmis : ∀ (p : Sq J' × Fin 4) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      (mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t) =
        misor (turn p.1 (nb p).1 + (Φ (up J h p.1)).ang (sPt p.1 p.2 t) - (Φ (up J h (nb p).1)).ang (sPt p.1 p.2 t)) := by
    intro p t ht
    have h1 := sPt_mem p.1 p.2 ht
    have h2 : sPt p.1 p.2 t ∈ cellS (nb p).1 := by
      obtain ⟨t', ht', e⟩ := U.Skel.nb_sPt p ht
      rw [sPt_eq_U, e, ← sPt_eq_U]; exact sPt_mem _ _ ht'
    have e1 := angle_eq (h := h) (hfit := hfit) hS p.1 h1
    have e2 := angle_eq (h := h) (hfit := hfit) hS (nb p).1 h2
    unfold Pattern.mis
    rw [e1, e2]; rfl
  -- a side inside a square of level `J`
  have hA : ∀ p : Sq J' × Fin 4, SameAnc J p.1 (nb p).1 → ∫ t in (-1 : ℝ)..1,
      hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t)) = 2 * hRS (misor (turn p.1 (nb p).1)) := by
    intro p hp
    rw [intervalIntegral.integral_congr (g := fun _ => hRS (misor (turn p.1 (nb p).1))) fun t ht => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [uIcc_of_le (by norm_num)] at ht
      dsimp only
      rw [hmis p t ht, ← (up_eq_iff h p.1 (nb p).1).2 hp]
      congr 2; ring
  -- a side on a line of level `≤ J`
  have hB : ∀ p : Sq J' × Fin 4, ¬SameAnc J p.1 (nb p).1 → 2 ^ (J' - J) ∣ lineIx p.1 p.2 ∧
      ∫ t in (-1 : ℝ)..1, hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t)) ≤
        (∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t)) + 2 * δ := by
    intro p hp
    have hdv : 2 ^ (J' - J) ∣ lineIx p.1 p.2 := by
      by_contra hc; exact hp (same_of_not_dvd hc)
    refine ⟨hdv, ?_⟩
    have hneq : up J h p.1 ≠ up J h (nb p).1 := fun e => hp ((up_eq_iff h _ _).1 e)
    -- the ancestor of the neighbour is the neighbour of the ancestor
    have hnb : up J h (nb p).1 = (nb (up J h p.1, p.2)).1 := by
      obtain ⟨c1, c2⟩ := cell_of_nb p.1 p.2
      have e := sPt_up h hdv 0
      have hP : (0 : ℝ) < 2 ^ (J' - J) := by positivity
      obtain ⟨b1, b2⟩ := mod_bounds (J' - J) (runIx p.1 p.2)
      refine mem_side (k := p.2) (norm_sPt p.1 p.2 0) ?_ (cell_up h _ c2) hneq
      rw [← sPt_eq_U, e]
      refine sPt_open _ _ ⟨?_, ?_⟩
      · have : 0 < (2 * ((runIx p.1 p.2 % 2 ^ (J' - J) : ℕ) : ℝ) + 1 + 0) / 2 ^ (J' - J) := by positivity
        linarith
      · have : (2 * ((runIx p.1 p.2 % 2 ^ (J' - J) : ℕ) : ℝ) + 1 + 0) / 2 ^ (J' - J) < 2 := by
          rw [div_lt_iff₀ hP]; linarith
        linarith
    have hpt : ∀ t ∈ Icc (-1 : ℝ) 1, hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t)) ≤
        G (up J h p.1, p.2) (sPt p.1 p.2 t) + δ := by
      intro t ht
      rw [hmis p t ht, hnb]
      obtain ⟨c1, c2⟩ := cell_of_nb p.1 p.2
      have h1 := turn_up h c1 c2
      rw [hnb] at h1
      set x := sPt p.1 p.2 t
      set α := (Φ (up J h p.1)).ang x
      set α' := (Φ (nb (up J h p.1, p.2)).1).ang x
      have h2 := hRS_misor_add (turn (up J h p.1) (nb (up J h p.1, p.2)).1 + α - α')
        (turn p.1 (nb p).1 - turn (up J h p.1) (nb (up J h p.1, p.2)).1)
      have h3 := hRS_min_mono (misor_nonneg _) h1
      rw [min_eq_left (misor_lt_one _).le] at h3
      have h4 := h3.trans (hRS_pow (by norm_num) J)
      refine le_trans (le_of_eq ?_) (h2.trans (add_le_add le_rfl h4))
      congr 2; ring
    have i1 : IntervalIntegrable (fun t => G (up J h p.1, p.2) (sPt p.1 p.2 t)) volume (-1) 1 := (hGn _).ii p.1 p.2
    have i2 : IntervalIntegrable (fun t => hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t))) volume (-1) 1 := by
      have : IntervalIntegrable (fun t => hRS (misor (turn p.1 (nb p).1 + (Φ (up J h p.1)).ang (sPt p.1 p.2 t) -
          (Φ (up J h (nb p).1)).ang (sPt p.1 p.2 t)))) volume (-1) 1 :=
        (nice_hRS (((measurable_fan (Φ (up J h p.1))).const_add (turn p.1 (nb p).1)).sub
          (measurable_fan (Φ (up J h (nb p).1))))).ii p.1 p.2
      refine this.congr fun t ht => ?_
      rw [uIoc_of_le (by norm_num)] at ht
      rw [hmis p t (Ioc_subset_Icc_self ht)]
    calc _ ≤ ∫ t in (-1 : ℝ)..1, (G (up J h p.1, p.2) (sPt p.1 p.2 t) + δ) :=
          intervalIntegral.integral_mono_on (by norm_num) i2 (i1.add (by simp)) hpt
      _ = _ := by
          rw [intervalIntegral.integral_add i1 (by simp), intervalIntegral.integral_const, smul_eq_mul]; norm_num
  -- the sum
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ J' := by positivity
  have hsplit : ∀ p : Sq J' × Fin 4, (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1,
      hRS ((mkPattern h Φ hfit).mis p.1 (nb p).1 (sPt p.1 p.2 t)) ≤
      2 * (if SameAnc J p.1 (nb p).1 then (1 / 2) ^ J' * hRS (misor (turn p.1 (nb p).1)) else 0) +
      ((if ¬SameAnc J p.1 (nb p).1 then (1 / 2 : ℝ) ^ J' * (2 * δ) else 0) +
      (if 2 ^ (J' - J) ∣ lineIx p.1 p.2 then
        (1 / 2) ^ J' * ∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t) else 0)) := by
    intro p
    have hG0 : 0 ≤ (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t) :=
      mul_nonneg hp0 (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (hGn _).2.1 _)
    by_cases hs : SameAnc J p.1 (nb p).1
    · rw [if_pos hs, if_neg (not_not.2 hs), hA p hs]
      have : 0 ≤ if 2 ^ (J' - J) ∣ lineIx p.1 p.2 then
        (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t) else 0 := by
        split_ifs; exacts [hG0, le_rfl]
      linarith
    · obtain ⟨hd, hi⟩ := hB p hs
      rw [if_neg hs, if_pos hs, if_pos hd]
      have := mul_le_mul_of_nonneg_left hi hp0
      linarith
  refine (Finset.sum_le_sum fun p _ => hsplit p).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 := inner_sides h
  have t2 : ∑ p : Sq J' × Fin 4, (if ¬SameAnc J p.1 (nb p).1 then (1 / 2 : ℝ) ^ J' * (2 * δ) else 0) ≤
      72000 * ((J + 1) * (1 / 2) ^ J) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : (((Finset.univ.filter fun p : Sq J' × Fin 4 => ¬SameAnc J p.1 (nb p).1).card : ℕ) : ℝ) ≤
        24 * (2 ^ J * 2 ^ J') := by exact_mod_cast card_diff J' J h
    have h2 : (2 : ℝ) ^ J' * (1 / 2) ^ J' = 1 := by rw [← mul_pow]; norm_num
    have e : (2 : ℝ) ^ J * (1 / 4) ^ J = (1 / 2) ^ J := by rw [← mul_pow]; norm_num
    calc _ ≤ 24 * (2 ^ J * 2 ^ J') * ((1 / 2 : ℝ) ^ J' * (2 * δ)) := by gcongr
      _ = 24 * 2 * 2 ^ J * δ * (2 ^ J' * (1 / 2) ^ J') := by ring
      _ = 72000 * ((J + 1) * (2 ^ J * (1 / 4) ^ J)) := by rw [h2, hδ]; ring
      _ = _ := by rw [e]
  have t3 : ∑ p : Sq J' × Fin 4, (if 2 ^ (J' - J) ∣ lineIx p.1 p.2 then
        (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t) else 0) ≤
      ∑ P : Sq J × Fin 4, (1 / 2) ^ J * ∫ t in (-1 : ℝ)..1, G P (sPt P.1 P.2 t) := by
    have e1 := Fintype.sum_prod_type_right fun p : Sq J' × Fin 4 => (if 2 ^ (J' - J) ∣ lineIx p.1 p.2 then
        (1 / 2 : ℝ) ^ J' * ∫ t in (-1 : ℝ)..1, G (up J h p.1, p.2) (sPt p.1 p.2 t) else 0)
    have e2 := Fintype.sum_prod_type_right fun P : Sq J × Fin 4 => (1 / 2 : ℝ) ^ J * ∫ t in (-1 : ℝ)..1, G P (sPt P.1 P.2 t)
    rw [e1, e2]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only
    rw [← Finset.sum_fiberwise Finset.univ (fun q : Sq J' => up J h q)]
    refine Finset.sum_le_sum fun Q _ => ?_
    refine le_trans (le_of_eq ?_) (sum_side h Q k (hGn (Q, k)))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : up J h q = Q
    · subst hq; simp
    · simp [hq]
  have e : ((J : ℝ) + 1) / 2 ^ J = (J + 1) * (1 / 2) ^ J := by rw [one_div_pow, mul_one_div]
  rw [e]
  have : (0 : ℝ) ≤ (J + 1) * (1 / 2) ^ J := by positivity
  linarith

end

/-- **Sub-node (Wr).** -/
theorem writeStatement : WriteStatement := by
  classical
  refine ⟨600000, by norm_num, fun K m₀ J Φ hK _ hb ε hε => ?_⟩
  -- the deep level
  have h1 : Tendsto (fun J' : ℕ => K * (((J' : ℝ) + 1) / 2 ^ J')) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
    have := (a.add b).const_mul K
    rw [add_zero, mul_zero] at this
    exact this.congr fun J => by rw [pow_one, pow_zero]; ring
  have h2 : ∀ᶠ J' : ℕ in atTop, ∀ Q : Sq J, Small (Φ Q) J' := by
    rw [eventually_all]
    intro Q
    have : ∀ᶠ J' : ℕ in atTop, ∀ i ∈ Finset.range (Φ Q).k, (Φ Q).c i * (3 * (1 / 2 : ℝ) ^ J') < (Φ Q).gap := by
      rw [Finset.eventually_all]
      intro i _
      have h3 : Tendsto (fun J' : ℕ => (Φ Q).c i * (3 * (1 / 2 : ℝ) ^ J')) atTop (𝓝 ((Φ Q).c i * (3 * 0))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3).const_mul _
      rw [mul_zero, mul_zero] at h3
      exact h3.eventually_lt_const (Φ Q).gap_pos
    filter_upwards [this] with J' h i hi using h i (Finset.mem_range.2 hi)
  obtain ⟨J', h3, h4, h5⟩ := ((h1.eventually_lt_const hε).and (h2.and (eventually_ge_atTop (2 * J)))).exists
  have h : J ≤ J' := by omega
  have hp : (0 : ℝ) < (1 / 4) ^ J := by positivity
  have hfit : ∀ Q i, 430 * (1 / 4 : ℝ) ^ J ≤ ((Φ Q).b i).m := fun Q i => by have := (hb Q i).2; linarith
  refine ⟨mkPattern h Φ hfit, ?_, ?_⟩
  · intro q c hc
    change Sq J' at q
    by_cases hi : ∃ i, Hit (Φ (up J h q)) q i
    · have hc' : (mkPattern h Φ hfit).chord q = some (mkChord h Φ q hi.choose hi.choose_spec) := dif_pos hi
      rw [hc'] at hc
      obtain rfl : mkChord h Φ q hi.choose hi.choose_spec = c := Option.some.inj hc
      obtain ⟨a1, a2⟩ := hb (up J h q) ⟨hi.choose, hi.choose_spec.1⟩
      refine ⟨a1, ?_⟩
      change (1 / 4 : ℝ) ^ J' ≤ ((Φ (up J h q)).b ⟨hi.choose, hi.choose_spec.1⟩).m ^ 2
      have a3 : (1 / 4 : ℝ) ^ J ≤ ((Φ (up J h q)).b ⟨hi.choose, hi.choose_spec.1⟩).m := by linarith
      calc (1 / 4 : ℝ) ^ J' ≤ (1 / 4) ^ (2 * J) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h5
        _ = ((1 / 4) ^ J) ^ 2 := by rw [mul_comm, pow_mul]
        _ ≤ _ := by gcongr
    · have hc' : (mkPattern h Φ hfit).chord q = none := dif_neg hi
      rw [hc'] at hc; cases hc
  · have c1 := chords_le (h := h) (hfit := hfit) K
    have c2 := mul_le_mul_of_nonneg_left (crude_le (h := h) (hfit := hfit) h4) hK
    have e : (mkPattern h Φ hfit).cost K = ∑ q, (mkPattern h Φ hfit).chordCost K q +
        K * (mkPattern h Φ hfit).crude + K * (((J' : ℝ) + 1) / 2 ^ J') := rfl
    rw [e]
    linarith

end Paper3.SqrtLimit.S
