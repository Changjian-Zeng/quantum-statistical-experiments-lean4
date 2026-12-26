import LeftSum

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I O : Type}

theorem left_hermitian [Fintype O] {C : Sq (I × O)} (h : C.PosSemidef) :
    (leftSum C).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (∑ a, C (j,a) (i,a)) = ∑ a, C (i,a) (j,a)
  rw [star_sum]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (fun M : Sq (I × O) => M (i,a) (j,a)) h.isHermitian.eq

theorem output_hermitian [Fintype I] {C : Sq (I × O)} {A : Sq I} (h : C.PosSemidef)
    (ha : A.PosSemidef) : (linearOfChoi C A).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (∑ a, ∑ b, A a b * C (a,j) (b,i)) = ∑ a, ∑ b, A a b * C (a,i) (b,j)
  rw [Finset.sum_comm,star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro b _
  have ea : star (A b a) = A a b :=
    congrArg (fun M : Sq I => M a b) ha.isHermitian.eq
  have ec : star (C (b,j) (a,i)) = C (a,i) (b,j) :=
    congrArg (fun M : Sq (I × O) => M (a,i) (b,j)) h.isHermitian.eq
  rw [star_mul,ea,ec,mul_comm]

end ArcOrder
#print axioms ArcOrder.left_hermitian
#print axioms ArcOrder.output_hermitian
