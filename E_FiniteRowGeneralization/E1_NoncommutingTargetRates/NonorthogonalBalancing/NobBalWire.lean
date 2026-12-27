import NobBalCone

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {E F X Y L : Type}

def balWire (U : Matrix F E ℂ) (f : F) (A : Matrix Y X ℂ) : Matrix Y (E × X) ℂ :=
  Matrix.of fun y x => U f x.1 * A y x.2

theorem bal_kron_sum {W : Type} [Fintype W] (A : W → Sq E) (B : Sq X) :
    (∑ w, A w) ⊗ₖ B = ∑ w, A w ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply,Finset.sum_mul]

theorem bal_sum_kron {W : Type} [Fintype W] (A : Sq E) (B : W → Sq X) :
    A ⊗ₖ (∑ w, B w) = ∑ w, A ⊗ₖ B w := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply,Finset.mul_sum]

variable [Fintype F] [Fintype Y] [Fintype L]

theorem bal_wire_pair (U V : Matrix F E ℂ) (R S : L → Matrix Y X ℂ)
    (H : Sq F) (B : Sq L) :
    balPair (fun i : F × L => balWire U i.1 (R i.2))
      (fun i : F × L => balWire V i.1 (S i.2)) (H ⊗ₖ B) =
      (Uᴴ * H * V) ⊗ₖ balPair R S B := by
  ext ⟨x,y⟩ ⟨w,z⟩
  simp only [balPair,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,balWire,Matrix.of_apply,
    conjTranspose_apply,star_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  ring

theorem bal_wire_diag [DecidableEq F] [DecidableEq L] (U : Matrix F E ℂ) (R : L → Matrix Y X ℂ) :
    (∑ i : F × L, (balWire U i.1 (R i.2))ᴴ * balWire U i.1 (R i.2)) =
      (Uᴴ * U) ⊗ₖ (∑ l, (R l)ᴴ * R l) := by
  have h := bal_wire_pair U U R R 1 1
  rw [one_kronecker_one,bal_pair_one,bal_pair_one,Matrix.mul_one] at h
  exact h

end NonorthogonalBalancing
