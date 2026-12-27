import PhaseRows
import ArcSequence
import PairLimit
import VariationalPair
import EquivalentTests

/-! One pair of finite arc partitions works on a whole finite family of packets. -/
noncomputable section
namespace ArcFamily
open CircleRead SlopeForms TargetForms CommonForms NearForms LayerForms RayForms
open JointGrid CongruentForms PeakForms ExteriorPowers QCert Filter Topology

set_option maxHeartbeats 1900000
variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

def phaseData (j : JointIndex c) : JointData j where
  I := PhaseLabel (Pairs L)
  p := freq
  N := readOp
  M := partner
  law := (phase_valid (Pairs L) j.w j.law.1 j.law.2.1).1
  bound := (phase_valid (Pairs L) j.w j.law.1 j.law.2.1).2

theorem all_phase_peak (h : Ordinary c g) :
    CommonPeak c g (outputs (phaseData (c := c))) := by
  have d := dual_of_vectors h (family_reading h phaseData)
  apply peak_from_layers h (restores h)
  exact strict_iff_read.mp (strict_of_dual h d)

/-- The distribution is joint, with its two marginals constrained only in sum. -/
structure Partition (c : L → ℝ) where
  index : JointIndex c
  label : PhaseLabel (Pairs L)
  finite : Steps label
  distribution : freq label = index.w

def operator (s : Partition c) := outputMap (phaseData s.index) s.label

theorem operator_compatible (s : Partition c) : Compatible (operator s) :=
  output_compatible (phaseData s.index) s.label s.distribution

theorem operator_trace (s : Partition c) (q : ℝ) (X : Packet L) :
    traceValue (operator s) q X =
      traceValue (TargetForms.overlap (readOp s.label) (partner s.label))
        (q / (2 * s.index.θ)) X :=
  overlap_trace_power (phaseData s.index).law s.label X

theorem finite_phases (h : Ordinary c g) : FiniteTest c g (operator (c := c)) := by
  intro J f W nw ε he
  obtain ⟨⟨j, i, fi⟩, close⟩ := simultaneous h (family_compatible (phaseData (c := c)))
    (all_phase_peak h) W nw he
  change PhaseLabel (Pairs L) at i
  change freq i = j.w at fi
  obtain ⟨k, sk, fk, tk⟩ := step_sequence i
  let s : ℕ → Partition c := fun n => ⟨j, k n, sk n, (fk n).trans fi⟩
  let q := (∑ l, c l) / (2 * j.θ)
  have hq : 0 < q := div_pos h.degree (mul_pos two_pos j.ht)
  have each (x : J) : ∀ᶠ n in atTop,
      |Real.log (g (W x)) - Real.log (traceValue (operator (s n)) (∑ l, c l) (W x))| < ε := by
    have : Nonempty (W x).D := nw x
    have pos := pair_trace_pos (W x) i q hq
    have t := ((pair_trace_limit (W x) tk q hq).log pos.ne').const_sub (Real.log (g (W x)))
    have b := close x
    change |Real.log (g (W x)) - Real.log
      (traceValue (outputMap (phaseData j) i) (∑ l, c l) (W x))| < ε at b
    have b' : |Real.log (g (W x)) - Real.log
        (traceValue (TargetForms.overlap (readOp i) (partner i)) q (W x))| < ε := by
      have eq : traceValue (outputMap (phaseData j) i) (∑ l, c l) (W x) =
          traceValue (TargetForms.overlap (readOp i) (partner i)) q (W x) :=
        overlap_trace_power (phaseData j).law i (W x)
      rwa [← eq]
    filter_upwards [t.abs.eventually_lt_const b'] with n hn
    rw [operator_trace]
    exact hn
  obtain ⟨n, hn⟩ := (eventually_all.mpr each).exists
  exact ⟨s n, hn⟩

theorem finite_phase_peak (h : Ordinary c g) : CommonPeak c g (operator (c := c)) :=
  (peak_iff_finite h (operator_compatible (c := c))).mpr (finite_phases h)

theorem marginal_data (s : Partition c) (total : ∑ l, c l = 1) :
    (∀ l, freq (leftLabel s.label) (some l) + freq (rightLabel s.label) (some l) =
      2 * s.index.θ * c l) ∧
    freq (leftLabel s.label) none + freq (rightLabel s.label) none = 2 * (1 - s.index.θ) := by
  have m (l : Option L) :
      freq (leftLabel s.label) l + freq (rightLabel s.label) l =
        2 * enlarged s.index.θ c l := by
    rw [← freq_first (leftLabel s.label) (rightLabel s.label) l,
      ← freq_second (leftLabel s.label) (rightLabel s.label) l, join_marginals, s.distribution]
    exact s.index.law.2.2 l
  refine ⟨fun l => ?_, m none⟩
  rw [m, enlarged, degreePart, total, div_one, mul_assoc]

theorem simultaneous_steps (h : Ordinary c g) (total : ∑ l, c l = 1)
    {J : Type} [Fintype J] (W : J → Packet L) (nw : ∀ j, Nonempty (W j).D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (t : ℝ) (a b : PhaseLabel (Option L)), 0 < t ∧ t ≤ 1 ∧ Steps a ∧ Steps b ∧
      (∀ l, freq a (some l) + freq b (some l) = 2 * t * c l) ∧
      freq a none + freq b none = 2 * (1 - t) ∧
      ∀ j, |Real.log (g (W j)) -
        Real.log (traceValue (directPair a b) (1 / (2 * t)) (W j))| < ε := by
  obtain ⟨s, close⟩ := finite_phases h J W nw ε he
  obtain ⟨m, z⟩ := marginal_data s total
  refine ⟨s.index.θ, leftLabel s.label, rightLabel s.label, s.index.ht, s.index.hu,
    left_steps s.finite, right_steps s.finite, m, z, fun j => ?_⟩
  rw [direct_trace]
  simpa only [operator_trace, total] using close j

end ArcFamily
