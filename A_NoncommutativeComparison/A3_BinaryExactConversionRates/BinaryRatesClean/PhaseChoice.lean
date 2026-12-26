import PhaseRows
import SampleUnitary
import TraceUnitary
import InputUnitary
noncomputable section
namespace SlopeForms
open DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {T : System}
    {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
open CircleRead

theorem phase_pair_choice (u u' : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) (i : PhaseLabel (Pairs L)) (q : ℝ) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) q (plusInput (sample u hz a s)) =
      traceValue (TargetForms.overlap (readOp i) (partner i)) q (plusInput (sample u' hz a s)) := by
  obtain ⟨U,p,b,e⟩ := sample_pair u u' hz a s
  have n := compatible_read i
  have m := compatible_read (reflect i)
  exact trace_transport (F := TargetForms.overlap (readOp i) (partner i)) (overlap_pos n m)
    (coupled_unitary n m) q _ _ (U := U) p b
    (plus_transport (X := sample u hz a s) (Y := sample u' hz a s) e)

theorem phase_single_choice (u u' : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) (l : L) (i : PhaseLabel L) (q : ℝ) :
    traceValue (partner i) q (minusInput l (sample u hz a s)) =
      traceValue (partner i) q (minusInput l (sample u' hz a s)) := by
  obtain ⟨U,p,b,e⟩ := sample_pair u u' hz a s
  have m := compatible_read (reflect i)
  exact trace_transport (F := partner i) m.pos m.unitary q _ _ (U := U) p b
    (minus_transport (X := sample u hz a s) (Y := sample u' hz a s) e l)

theorem phase_choice {u' : Charts Z} {v' : Charts B} (p : PhaseTests u v hz hy R) :
    PhaseTests u' v' hz hy R := by
  intro K f d n a s h
  obtain ⟨j,k⟩ := p K a s h
  constructor
  · intro hp i hi
    change PhaseLabel (Pairs K) at i
    change AtSlope R (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample u' hz a s)) (plusInput (sample v' hy a s))
    rw [AtSlope,phase_pair_choice u' u,phase_pair_choice v' v]
    exact j hp i hi
  · intro l hl hp i hi
    change PhaseLabel K at i
    change AtSlope R (partner i) (singleOrder l s (freq i))
      (minusInput l (sample u' hz a s)) (minusInput l (sample v' hy a s))
    rw [AtSlope,phase_single_choice u' u,phase_single_choice v' v]
    exact k l hl hp i hi

theorem phase_iff (u' : Charts Z) (v' : Charts B) :
    PhaseTests u v hz hy R ↔ PhaseTests u' v' hz hy R :=
  ⟨phase_choice,phase_choice⟩

end SlopeForms
#print axioms SlopeForms.phase_pair_choice
#print axioms SlopeForms.phase_single_choice
#print axioms SlopeForms.phase_choice
#print axioms SlopeForms.phase_iff
