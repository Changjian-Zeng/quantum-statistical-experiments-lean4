import BothConclusion

noncomputable section
namespace SlopeForms
open QCert JointGrid CongruentForms PeakForms ExteriorPowers
set_option maxHeartbeats 900000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem peak_log_closure (h : Ordinary c g) (m : ∀ i, Compatible (M i))
    (pk : CommonPeak c g M) {J : Type*} [Fintype J] (W : J → Packet L)
    (nw : ∀ j, Nonempty (W j).D) :
    (fun j => Real.log (g (W j))) ∈
      closure (Set.range (fun i j => Real.log (traceValue (M i) (∑ l, c l) (W j)))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨i, hi⟩ := simultaneous h m pk W nw he
  refine ⟨_, ⟨i, rfl⟩, (dist_pi_lt_iff he).mpr ?_⟩
  intro j
  rw [Real.dist_eq]
  exact hi j

theorem peak_log_closed (h : Ordinary c g) (m : ∀ i, Compatible (M i))
    (pk : CommonPeak c g M) {J : Type*} [Fintype J] (W : J → Packet L)
    (nw : ∀ j, Nonempty (W j).D) {S : Set (J → ℝ)} (hs : IsClosed S)
    (q : ∀ i, (fun j => Real.log (traceValue (M i) (∑ l, c l) (W j))) ∈ S) :
    (fun j => Real.log (g (W j))) ∈ S := by
  refine closure_minimal ?_ hs (peak_log_closure h m pk W nw)
  rintro _ ⟨i, rfl⟩
  exact q i

variable {X Y : Packet L} [Nonempty X.D] [Nonempty Y.D] {R : ℝ}

theorem slope_from_peak (h : Ordinary c g) (m : ∀ i, Compatible (M i))
    (pk : CommonPeak c g M)
    (q : ∀ i, R * (-Real.log (traceValue (M i) (∑ l, c l) Y)) ≤
      -Real.log (traceValue (M i) (∑ l, c l) X)) :
    R * (-Real.log (g Y)) ≤ -Real.log (g X) := by
  let W : Bool → Packet L := fun b => if b then X else Y
  have nw : ∀ j, Nonempty (W j).D := by
    intro j
    cases j
    · exact inferInstanceAs (Nonempty Y.D)
    · exact inferInstanceAs (Nonempty X.D)
  let S : Set (Bool → ℝ) := {v | R * (-v false) ≤ -v true}
  have hs : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_apply false).neg) (continuous_apply true).neg
  exact peak_log_closed h m pk W nw hs q

theorem slope_violation (h : Ordinary c g) (m : ∀ i, Compatible (M i))
    (pk : CommonPeak c g M) (b : -Real.log (g X) < R * (-Real.log (g Y))) :
    ∃ i, -Real.log (traceValue (M i) (∑ l, c l) X) <
      R * (-Real.log (traceValue (M i) (∑ l, c l) Y)) := by
  by_contra! q
  exact b.not_ge (slope_from_peak h m pk q)

end SlopeForms

#print axioms SlopeForms.peak_log_closure
#print axioms SlopeForms.peak_log_closed
#print axioms SlopeForms.slope_from_peak
#print axioms SlopeForms.slope_violation
