import TraceCharacter
import PathMoment

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv
variable [Fintype L] {α : Type} [Fintype α] [DecidableEq α]

theorem read_state (r : Ordinary v g) (X : Packet L) [Nonempty X.D] (α : Type)
    [Fintype α] [DecidableEq α] : CycleState (fun π : Perm α => readPerm r X π) := by
  let Y := words X α
  have pos : 0 < g Y := by
    rw [show g Y = (g X) ^ Fintype.card α from words_value r X α]
    exact pow_pos (r.pos X ‹_›) _
  let H := (g Y)⁻¹ • matrixOf r Y
  have ph : H.PosSemidef := (represents r Y).pos.smul (inv_nonneg.mpr pos.le)
  have tr : H.trace = 1 := by
    unfold H
    rw [trace_smul,(represents r Y).tr,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')]
  have eq : (fun π : Perm α => readPerm r X π) = (fun π => (H * slotRep X α π).trace) := by
    funext π
    unfold H
    rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.ofReal_inv,inv_mul_eq_div]
    rfl
  rw [eq]
  exact CycleState.of_unitary (slotRep X α) (slot_iso X) ph tr

theorem read_cycles (r : Ordinary v g) (X : Packet L) [Nonempty X.D] :
    CycleValues (moment (characterOf r X)) := by
  intro d N
  exact ⟨_,read_state r X _,fun l h => path_moment (characterOf r X) l h⟩

end TraceStates
#print axioms TraceStates.read_state
#print axioms TraceStates.read_cycles
