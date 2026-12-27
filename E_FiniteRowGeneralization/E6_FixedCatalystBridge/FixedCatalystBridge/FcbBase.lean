import CriticalBlockStructure

namespace FixedCatalystBridge
open QuantumCommon QCert BlockDiagMemory

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def preparedBlocks (X : T → Sq I) (Y : T → Sq D) (n m : ℕ) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ Prepared X K ∧ fixedBlocks X Y K n m

end FixedCatalystBridge
