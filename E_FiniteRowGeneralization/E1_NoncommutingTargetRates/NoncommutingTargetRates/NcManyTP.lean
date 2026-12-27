import NcManyTrace
import NcManyRestrictIdentity

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]


theorem many_tp (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O))
    (ht : ∀ A, (T A).trace = A.trace) :
    ∀ A, (ActionMap (ExtendSlots (LiftSlot Q h) (SuperMat m U I O T)) A).trace = A.trace := by
  have hi := (trace_characterization (LinearMap.id : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U I))).mp
    (fun _ => rfl)
  have he := (trace_characterization
    (ActionMap (ExtendSlots (LiftSlot Q h) (SuperMat m U I I LinearMap.id)))).mp
    (by rw [many_identity]; exact fun _ => rfl)
  apply (trace_characterization _).mpr
  intro x
  rw [← he x,action_grid,action_grid,tr_extend,tr_extend]
  refine sum_congr rfl fun y _ => ?_
  rw [(trace_characterization _).mp ht,hi]

end NoncommutingTargetRates
