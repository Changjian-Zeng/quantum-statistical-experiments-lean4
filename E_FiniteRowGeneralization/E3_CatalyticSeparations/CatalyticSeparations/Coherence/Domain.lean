import Coherence.Stationary
namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

def KernelProj {I : Type} [Fintype I] (A P : Sq I) : Prop :=
  P.IsHermitian ∧ A * P = 0 ∧ ∀ v : I → ℂ, A *ᵥ v = 0 → P *ᵥ v = v

end CatSepAnchor
