import QuantumCommon.PulseStrip
import QuantumCommon.PulseWordSplit
import QuantumCommon.PulseReturnVelocity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


theorem pulse_central (h : PulseStrip H L Ω F X Y) :
    ∃ C : PulseSpace ι κ, IsSelfAdjoint C ∧ H-C ∈ pulseJoint X Y ∧
      L-C ∈ pulseJoint X Y ∧ ∀ V ∈ pulseJoint X Y, Commute C V := by
  have he : star (-L) = -L := by rw [star_neg,h.right]
  have h₀ : (fun t : ℝ => F (t*Complex.I)) 0 = 1 := by simpa using h.origin
  have hi := pulse_invariant (pulse_rotation_add H) (pulse_rotation_add (-L))
    (pulse_rotation_star h.left) (pulse_rotation_star he) h₀ h.samples (pulse_separate h)
  have hl := pulse_difference (pulseJoint X Y) H L (fun s => by
    simpa [h.origin] using pulse_separate h s 0)
  have had := pulse_commutator (pulseJoint X Y) H h.left hi
  obtain ⟨C,hc,hh,hcom⟩ := pulse_split (pulseJoint X Y) H h.left had
  exact ⟨C,hc,hh,by simpa using add_mem hl hh,hcom⟩

end QuantumCommon
