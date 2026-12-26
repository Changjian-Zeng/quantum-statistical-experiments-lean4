import QuantumCommon.AtAngleWord
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type}

def atAngleFlip (I : Type) (n m : ℕ) : (Fin n → Fin m → I) ≃ (Fin m → Fin n → I) where
  toFun f i j := f j i
  invFun f i j := f j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem atAngle_flip (A : Sq I) (n m : ℕ) :
    tensorPowerMat (tensorPowerMat A n) m =
      Matrix.reindex (atAngleFlip I n m) (atAngleFlip I n m) (tensorPowerMat (tensorPowerMat A m) n) := by
  ext x y : 1
  change (∏ i : Fin m, ∏ j : Fin n, A (x i j) (y i j)) =
    ∏ j : Fin n, ∏ i : Fin m, A (x i j) (y i j)
  exact Finset.prod_comm

theorem atAngle_swap [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}
    (hZ : ∀ i, IsQuantumState (Z i)) (n m : ℕ) (x y : ℝ) :
    ∃ e : (Fin n → Fin m → I) ≃ (Fin m → Fin n → I),
      tensorPowerMat (atAnglePower (fcBlock Z n 0) x * atAnglePower (fcBlock Z n 1) y) m =
        Matrix.reindex e e (tensorPowerMat
          (atAnglePower (fcBlock Z m 0) x * atAnglePower (fcBlock Z m 1) y) n) := by
  refine ⟨atAngleFlip I n m, ?_⟩
  simp only [fcBlock, atAngle_power_tensor (hZ _).1, tensorPowerMat_mul]
  exact atAngle_flip _ n m

end QuantumCommon
