import PhaseCorrect
import GateShift
import CirclePower

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open scoped Classical
variable (i j : PhaseLabel L) {s : Set (Unit → ℂ)}

def toggle (i j : PhaseLabel L) {s : Set (Unit → ℂ)} (h : MeasurableSet s)
    (n : ℕ) : PhaseLabel L where
  pick w := if w ∈ s then i.pick (w ^ n) else j.pick (w ^ n)
  meas l := by
    have a : Measurable (fun w : Unit → ℂ => w ^ n) := (continuous_id.pow n).measurable
    exact (show {w : Unit → ℂ | (if w ∈ s then i.pick (w ^ n) else j.pick (w ^ n)) = l} =
      s ∩ {w | i.pick (w ^ n) = l} ∪ sᶜ ∩ {w | j.pick (w ^ n) = l} by
        ext w
        by_cases b : w ∈ s <;> simp [b]) ▸
      ((h.inter (a (i.meas l))).union (h.compl.inter (a (j.meas l))))

def spinMean (s : Set (Unit → ℂ)) (f : (Unit → ℂ) → ℝ) (n : ℕ) :=
  ∫ w : Unit → ℂ, (gate s w).re * f (w ^ n) ∂directions Unit

theorem spin_int (h : MeasurableSet s) {f : (Unit → ℂ) → ℝ} (b : Integrable f (directions Unit))
    {n : ℕ} (p : 0 < n) :
    Integrable (fun w : Unit → ℂ => (gate s w).re * f (w ^ n)) (directions Unit) := by
  have eq : (fun w : Unit → ℂ => (gate s w).re * f (w ^ n)) =
      s.indicator (fun w => f (w ^ n)) := by
    ext w
    by_cases u : w ∈ s <;> simp [gate,u]
  rw [eq]
  exact ((circle_power p).integrable_comp_of_integrable b).indicator h

theorem spin_piece (h : MeasurableSet s) {f g : (Unit → ℂ) → ℝ}
    (b : Integrable f (directions Unit)) (c : Integrable g (directions Unit))
    {n : ℕ} (p : 0 < n) :
    (∫ w : Unit → ℂ, if w ∈ s then f (w ^ n) else g (w ^ n) ∂directions Unit) =
      spinMean s f n + spinMean sᶜ g n := by
  rw [spinMean,spinMean,← integral_add (spin_int h b p) (spin_int h.compl c p)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases u : w ∈ s <;> simp [gate,u]

end CircleRead
#print axioms CircleRead.toggle
#print axioms CircleRead.spinMean
#print axioms CircleRead.spin_int
#print axioms CircleRead.spin_piece
