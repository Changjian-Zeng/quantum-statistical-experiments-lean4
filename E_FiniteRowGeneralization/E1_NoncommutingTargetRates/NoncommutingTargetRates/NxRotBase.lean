import NxHighBase
import NxUpGood

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

def PlainAt (V : T → Sq D) (m l g : ℕ) : Prop :=
  ∃ F : CPTPMap (Fin m → D) (Fin m → D),
    (∀ k, F.kraus k ∈ degreeSpace D m g) ∧
    ∀ i k, Tens m (V i) * F.kraus k * RareProj (V i) m l =
      F.kraus k * RareProj (V i) m l

def RotAt (u : U) (W : T → Sq (U ⊕ Q)) (m l g : ℕ) : Prop :=
  ∃ F : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)),
    KrausDegree g F.toCPMap ∧
    (∀ i k, (Tens m (W i) ⊗ₖ (1:Sq (Register m l Q))) * F.kraus k *
      (RareProj (W i) m l ⊗ₖ (1:Sq Unit)) =
      F.kraus k * (RareProj (W i) m l ⊗ₖ (1:Sq Unit))) ∧ keepsCode u F

end NoncommutingTargetRates
