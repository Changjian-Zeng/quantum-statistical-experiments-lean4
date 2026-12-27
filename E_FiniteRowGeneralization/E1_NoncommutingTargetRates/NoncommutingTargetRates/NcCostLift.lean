import NcCostNoise
import NcLiftBound

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable {m : ℕ} {D I O U : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

theorem nu_lift (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) (h : 1 ≤ M)
    (A : Super m U I O) :
    Nu M (ExtendSlots (LiftSlot Q u) A) ≤
      Nu (DimCd (Fintype.card (U ⊕ Q)) * M) A :=
  nu_extend h (LiftSlot Q u) (lift_slot_one Q u) (lift_slot_bound Q u) A

end NoncommutingTargetRates
