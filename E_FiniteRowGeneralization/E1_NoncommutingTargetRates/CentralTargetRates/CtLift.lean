import CtInstrument

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

variable {G U : Type} [Fintype G] [DecidableEq G] [Fintype U]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem left_sum (A : Sq G) (F : U → Sq I) :
    ∑ u, A ⊗ₖ F u = A ⊗ₖ ∑ u, F u := by
  ext x y
  simp only [Matrix.sum_apply,kroneckerMap_apply,mul_sum]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem right_sum (F : U → Sq G) (A : Sq I) :
    ∑ u, F u ⊗ₖ A = (∑ u, F u) ⊗ₖ A := by
  ext x y
  simp only [Matrix.sum_apply,kroneckerMap_apply,sum_mul]

theorem instrument_tensor (P : U → CPMap I J) (hp : ∑ u, (P u).krausSum = 1)
    (K : Type) [Fintype K] [DecidableEq K] :
    ∃ Q : U → CPMap (K × I) (K × J), (∑ u, (Q u).krausSum) = 1 ∧
    ∀ u A B, (Q u).apply (A ⊗ₖ B) = A ⊗ₖ (P u).apply B := by
  let Q : U → CPMap (K × I) (K × J) := fun u =>
    ⟨(P u).krausLen,fun r => (1 : Sq K) ⊗ₖ (P u).kraus r⟩
  refine ⟨Q,?_,?_⟩
  · simp only [Q,CPMap.krausSum,conjTranspose_kronecker,conjTranspose_one,
      ← mul_kronecker_mul,Matrix.one_mul,left_sum]
    change (1 : Sq K) ⊗ₖ (∑ u, (P u).krausSum) = _
    rw [hp,one_kronecker_one]
  intro u A B
  simp only [Q,CPMap.apply,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,left_sum]

end CentralTargetRates
