import RootRecovery

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {L : Type}

def Simple (X : Packet L) : Prop :=
  ∀ H : Sq X.D, H.IsHermitian → (∀ i, H * X.val i = X.val i * H) →
    ∃ c : ℂ, H = c • (1 : Sq X.D)

def Links (X Y : Packet L) (T : Matrix X.D Y.D ℂ) : Prop :=
  ∀ i, T * Y.val i = X.val i * T

end TraceStates
#print axioms TraceStates.Simple
#print axioms TraceStates.Links
