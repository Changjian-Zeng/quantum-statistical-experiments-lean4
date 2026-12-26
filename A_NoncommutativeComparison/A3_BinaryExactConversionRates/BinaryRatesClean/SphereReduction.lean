import StaticTransport
import VariationGram
import StaticLine

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real QuantumCommon BlockDiagMemory SingleSign TraceStates PeakForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {L : Type} [Fintype L] {J : Type*} {p : J → L → ℝ}
variable {c : L → ℝ} {g : Packet L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

def StaticChecks (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ W : Packet L, 2 ≤ Fintype.card W.D → ∀ (y : L → ℝ) (x : W.D → ℂ),
    star x ⬝ᵥ x = 1 → ∀ m, 0 < m → ∀ t : ℝ, 0 < t →
      StaticBound (pulled (envelope p N W y) x t) x m

theorem sphere_of_static (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : StaticChecks p N) : SphereInput p N := by
  intro W nw
  refine ⟨directions W.D, directions_prob _, angular_measure _, ?_⟩
  intro y x u m hm
  have b := envelope_continuous (d.data hd) W y
  have l := envelope_positive d.left (d.data hd).has.nonempty d.nn d.total d.upper W y
  apply variation_of_projection b l u hm
  rw [projection_iff_static b l (envelope_scale p N W y) u hm]
  intro t ht
  by_cases h : 2 ≤ Fintype.card W.D
  · exact a W h y x u m hm t ht
  · have q : 0 < Fintype.card W.D := Fintype.card_pos
    exact static_line (by omega) u _ _

theorem finite_of_static (r : Ordinary c g) (e : Expanding g) (d : CircleLaw c p N M)
    (a : StaticChecks p N) :
    FiniteTest c g (fun i : {i // p i = degreePart c} => M i.val) :=
  finite_of_expanding r e d (sphere_of_static r.degree d a)

end SphereMoments
#print axioms SphereMoments.StaticChecks
#print axioms SphereMoments.sphere_of_static
#print axioms SphereMoments.finite_of_static
