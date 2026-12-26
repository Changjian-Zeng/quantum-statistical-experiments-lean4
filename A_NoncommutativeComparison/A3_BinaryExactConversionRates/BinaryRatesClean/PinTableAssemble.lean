import PinTableData
import PinOrdLimitPower
import PinRevSpanDefs

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd PinRev

def Assemble : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {B : Sq D}
    {H β s c δ ρ ε : ℝ} {n : ℕ} {Q E G σ : Sq (Fin n → D)}
    {V : Sq ((Fin n → D) × (Fin n → D))},
    let P := tensorPowerMat B n
    let F := gain n B H s
    B.PosDef → IsQuantumState B →
    0 < β → 0 < s → s < 1/4 → 0 < c → 0 < ρ → ρ < 1 → ε ≤ β →
    6*β ≤ δ → (8+6*s)*β ≤ s*c →
    exp ((-c+6*β)*n) ≤ ρ → exp ((-c*s/(1+2*s))*n) ≤ ρ →
    Projector Q → PinOrd.Window P E (exp ((-H-β/2)*n)) (exp ((-H+β/2)*n)) →
    Compression n H β Q → Q.trace.re ≤ exp ((H+2*β)*n) →
    PowerWindow P Q E F G H β s n →
    PinRev.Window n (δ/3*n) V → SmallLoss n B H s c Q V →
    IsQuantumState σ → σ ≤ exp (ε*n) • P →
    1-ρ ≤ (P*(Q*E)).trace.re → 1-ρ ≤ (σ*(Q*E)).trace.re →
    ∃ W R : Sq ((Fin n → D) × (Fin n → D)), V*W = W ∧ StepData W R F P σ ρ (δ*n)

end StateWindow
#print axioms StateWindow.Assemble
