import NobBalReorder

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {E X Y : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype Y] [DecidableEq Y]

theorem effect_trace_iff (M : CPMap (E × X) Y) (H : Sq E)
    (h : M.krausSum = H ⊗ₖ (1:Sq X)) :
    M.krausSum = 1 ↔ H = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  constructor
  · intro ht
    have he : H ⊗ₖ (1:Sq X) = (1:Sq E) ⊗ₖ (1:Sq X) := by
      rw [← h,ht,one_kronecker_one]
    ext i j
    simpa only [kroneckerMap_apply,Matrix.one_apply_eq,mul_one] using
      congrArg (fun A : Sq (E × X) => A (i,x) (j,x)) he
  · intro he
    rw [h,he,one_kronecker_one]

end NonorthogonalBalancing
