import SupportCompletion
import NonorthogonalBalancing

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u : ℕ}

def SlotSymm (A : Sq (Fin u → D)) : Prop :=
  ∀ x y (e : Equiv.Perm (Fin u)), A (x ∘ e) (y ∘ e) = A x y

def localSort (s : Finset (Fin u)) : Fin s.card ≃ s :=
  (s.orderIsoOfFin rfl).toEquiv

def localTerm (B : ∀ n : ℕ, Sq (Fin n → D)) (s : Finset (Fin u)) :
    Sq (Fin u → D) :=
  slotEmbed s ((B s.card).submatrix (fun x => x ∘ localSort s) (fun x => x ∘ localSort s))

def localSum (B : ∀ n : ℕ, Sq (Fin n → D)) (u : ℕ) : Sq (Fin u → D) :=
  ∑ s : Finset (Fin u), localTerm B s

end LocalPolynomialInterpolation
