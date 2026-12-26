import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QCert JointGrid CongruentForms PeakForms TargetForms
open RayForms LayerForms NearForms CommonForms
set_option maxHeartbeats 1500000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}

theorem joint_peak_witness {R : ℝ} (h : Ordinary c g)
    (q : ∀ j : JointIndex c, ∃ d : JointData j, ∀ i, d.p i = j.w →
      R * (-Real.log (traceValue (outputMap d i) (∑ l, c l) Y)) ≤
        -Real.log (traceValue (outputMap d i) (∑ l, c l) X)) :
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧ CommonPeak c g M ∧
        ∀ i, R * (-Real.log (traceValue (M i) (∑ l, c l) Y)) ≤
          -Real.log (traceValue (M i) (∑ l, c l) X) := by
  choose A e using q
  have r := dual_of_vectors h (family_reading h A)
  have t := strict_iff_read.mp (strict_of_dual h r)
  exact ⟨jointDomain A, outputs A, family_compatible A, peak_from_layers h (restores h) t,
    fun i => e i.1 i.2.val i.2.property⟩

end SlopeForms
#print axioms SlopeForms.joint_peak_witness