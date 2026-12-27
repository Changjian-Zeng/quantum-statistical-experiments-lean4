import Coherence.Domain

namespace CatSepAnchor
open Matrix
open scoped Kronecker

theorem kernelLift {I G N : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {A P : Sq I} {B : Matrix (I × G) N ℂ}
    (hp : KernelProj A P) (h : (A ⊗ₖ (1 : Sq G)) * B = 0) :
    (P ⊗ₖ (1 : Sq G)) * B = B := by
  have slice (M : Sq I) (j : I) (g : G) (n : N) :
      ((M ⊗ₖ (1 : Sq G)) * B) (j,g) n = (M *ᵥ fun i => B (i,g) n) j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mulVec, dotProduct]
  ext ⟨j,g⟩ n
  rw [slice]
  apply congrFun (hp.2.2 _ ?_) j
  funext i
  rw [← slice,h]
  rfl

end CatSepAnchor
