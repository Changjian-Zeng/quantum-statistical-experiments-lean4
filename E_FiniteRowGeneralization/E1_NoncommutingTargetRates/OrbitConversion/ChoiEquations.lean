import QuantumCommon.ChoiSDP
import PairTypes

noncomputable section
namespace QuantumCommon
open Matrix QCert StateMixtures
open scoped MatrixOrder ComplexOrder

variable {ι I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ChoiRows (X : ι → Sq I) (Y : ι → Sq J) (C : Sq (I × J)) : Prop :=
  (∀ a b : I, (∑ j : J, C (a,j) (b,j)) = if a = b then 1 else 0) ∧
  ∀ (t : ι) (i j : J), (∑ a : I, ∑ b : I, X t a b * C (a,i) (b,j)) = Y t i j

theorem exact_choi_rows (X : ι → Sq I) (Y : ι → Sq J) :
    Exact X Y ↔ ∃ C : Sq (I × J), C.PosSemidef ∧ ChoiRows X Y C :=
  exact_iff_choi_sdp X Y

end QuantumCommon
