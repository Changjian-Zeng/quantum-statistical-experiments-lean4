import ChoiImage

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory

def leftSum {I O : Type} [Fintype O] (C : Sq (I × O)) : Sq I :=
  Matrix.of fun a b => ∑ j, C (a,j) (b,j)

end ArcOrder
#print axioms ArcOrder.leftSum
