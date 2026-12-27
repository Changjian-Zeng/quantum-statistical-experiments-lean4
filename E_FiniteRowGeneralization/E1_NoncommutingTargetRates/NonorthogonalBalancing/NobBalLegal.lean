import NobBalExpansion
import NobDegMul

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T E F X Y S D B : Type} [Fintype E] [Fintype X]
    [Fintype Y] [Fintype S] [DecidableEq S] [DecidableEq D] {m : ℕ}

theorem bal_wire_cut (U : Matrix F E ℂ) (f : F) (A : Matrix Y X ℂ)
    (P : Sq Y) (L : Sq E) (Q : Sq X) :
    P * balWire U f A * (L ⊗ₖ Q) = balWire (U*L) f (P*A*Q) := by
  ext y ⟨e,x⟩
  simp only [balWire,Matrix.mul_apply,Matrix.of_apply,kroneckerMap_apply,Fintype.sum_prod_type,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  ring

theorem bal_wire_apply (U : Matrix F E ℂ) (f : F) (A : Matrix Y X ℂ)
    (L : Sq E) (Q : Sq X) :
    balWire U f A * (L ⊗ₖ Q) = balWire (U*L) f (A*Q) := by
  classical
  simpa only [Matrix.one_mul] using bal_wire_cut U f A 1 L Q

theorem bal_row_support (U : Matrix F E ℂ) (f : F) (W : Matrix Y X ℂ)
    (R : Matrix Y (Y × S) ℂ) (P : Sq Y) (L : Sq E) (Q : Sq X) (A : Sq S)
    (h : U * L = 0 ∨ P * W * Q = W * Q)
    (hr : P * R * (P ⊗ₖ A) = R * (P ⊗ₖ A)) :
    P * balWire U f (R * (W ⊗ₖ (1:Sq S))) * (L ⊗ₖ (Q ⊗ₖ A)) =
      balWire U f (R * (W ⊗ₖ (1:Sq S))) * (L ⊗ₖ (Q ⊗ₖ A)) := by
  rw [bal_wire_cut,bal_wire_apply]
  rcases h with h|h
  · ext y x
    simp [h,balWire]
  congr 1
  have e : (P ⊗ₖ A) * ((W*Q) ⊗ₖ (1:Sq S)) = (W*Q) ⊗ₖ A := by
    rw [← mul_kronecker_mul,← Matrix.mul_assoc,h,Matrix.mul_one]
  rw [← Matrix.mul_assoc P R, Matrix.mul_assoc, Matrix.mul_assoc R,
    ← mul_kronecker_mul,Matrix.one_mul,← e,← Matrix.mul_assoc,hr,Matrix.mul_assoc]

end NonorthogonalBalancing
