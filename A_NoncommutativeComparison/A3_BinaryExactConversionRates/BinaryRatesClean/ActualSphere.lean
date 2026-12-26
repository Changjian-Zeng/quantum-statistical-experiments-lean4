import AngularMeasure
import LayerConclusion

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms PeakForms RayForms LayerForms CircleLimits SphereMoments
set_option maxHeartbeats 1500000

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L} {a b : ℕ}
    {I : Type*} {p : I → L → ℝ} {N : I → ∀ W : Packet L, Sq W.D}

def ActualInput (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ (W : Packet L), Nonempty W.D →
    ∀ (y : L → ℝ) (x : W.D → ℂ), star x ⬝ᵥ x = 1 →
      ∀ m, 0 < m → Variation (directions W.D) (CircleLimits.envelope p N W y) x m

theorem sphere_input_of_actual (h : ActualInput p N) : SphereInput p N := by
  intro W ne
  exact ⟨directions W.D, directions_prob W.D, angular_measure W.D, h W ne⟩

def ActualTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j, c j) X ^ a ≤ traceValue (slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
      CircleLaw c p N M ∧ ActualInput p N ∧
      ∀ i, p i = degreePart c →
        traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b)

theorem sphere_tests_of_actual (p : ActualTests c X Y a b) : SphereTests c X Y a b := by
  refine ⟨p.1, fun nc => ?_⟩
  obtain ⟨J, w, A, B, d, s, q⟩ := p.2 nc
  exact ⟨J, w, A, B, d, sphere_input_of_actual s, q⟩

end NearForms
#print axioms NearForms.ActualInput
#print axioms NearForms.sphere_input_of_actual
#print axioms NearForms.ActualTests
#print axioms NearForms.sphere_tests_of_actual
