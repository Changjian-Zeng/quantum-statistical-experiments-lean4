import LineSphere
import MenuMean
import TermLog

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real QuantumCommon BlockDiagMemory SingleSign TraceStates PeakForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {L : Type} [Fintype L] {J : Type*} {p : J → L → ℝ}
variable {c : L → ℝ} {g : Packet L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

def MenuChecks (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ W : Packet L, 2 ≤ Fintype.card W.D → ∀ (y : L → ℝ) (z v : W.D → ℂ),
    star z ⬝ᵥ z = 1 → (∀ r : ℂ, z + r • v ≠ 0) →
    ∀ s : Finset J, ∀ h : s.Nonempty,
      log (envelope p N W y z) ≤
        ∫ w : Unit → ℂ, s.inf' h (fun i => termLog p N W y i (z + w () • v)) ∂directions Unit

theorem terms_cont (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (W : Packet L) (y : L → ℝ) {z v : W.D → ℂ} (e : ∀ r : ℂ, z + r • v ≠ 0) (i : J) :
    Continuous (fun w : Unit → ℂ => termLog p N W y i (z + w () • v)) := by
  rw [continuous_iff_continuousAt]
  intro w
  exact (term_cont hd d W y i (e (w ()))).comp (f := fun w : Unit → ℂ => z + w () • v)
    (show Continuous (fun w : Unit → ℂ => z + w () • v) by fun_prop).continuousAt

theorem line_menu (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M) :
    LineChecks p N ↔ MenuChecks p N := by
  have eq (W : Packet L) (dim : 2 ≤ Fintype.card W.D) (y : L → ℝ) (z v : W.D → ℂ)
      (e : ∀ r : ℂ, z + r • v ≠ 0) := by
    have : Nonempty W.D := Fintype.card_pos_iff.mp (by omega)
    have b : Continuous (fun w : Unit → ℂ => log (envelope p N W y (z + w () • v))) :=
      ((envelope_continuous (d.data hd) W y).comp
        (show Continuous (fun w : Unit → ℂ => z + w () • v) by fun_prop)).log
          fun w => (envelope_pos_at hd d W y (e (w ()))).ne'
    exact menu_iff b (terms_cont hd d W y e) (fun i w => term_lower hd d W y i (e (w ())))
      (fun ε ep w _ => term_approx hd d W y (e (w ())) ε ep) (log (envelope p N W y z))
  exact ⟨fun a W dim y z v u e => (eq W dim y z v e).mp (a W dim y z v u e),
    fun a W dim y z v u e => (eq W dim y z v e).mpr (a W dim y z v u e)⟩

end SphereCalculus
#print axioms SphereCalculus.MenuChecks
#print axioms SphereCalculus.terms_cont
#print axioms SphereCalculus.line_menu
