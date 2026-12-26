import QuantumCommon.BinSlopeMass
import QuantumCommon.BinMatrix

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

def binEffects (J : Matrix U I ℂ) (i : U) : Matrix I I ℂ :=
  vecMulVec (star (J i)) (J i)

omit [Fintype U] [DecidableEq U] in
theorem binEffects_psd (J : Matrix U I ℂ) (i : U) :
    (binEffects J i).PosSemidef := posSemidef_vecMulVec_star_self _

omit [DecidableEq U] in
theorem binEffects_sum (J : Matrix U I ℂ) : ∑ i, binEffects J i = Jᴴ * J := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, binEffects, vecMulVec]

theorem binEffects_eval (J : Matrix U I ℂ) (x : U → ℝ) :
    binEval (binEffects J) x = Jᴴ * realDiag x * J := by
  ext i j
  simp [binEval, binEffects, realDiag, Matrix.sum_apply, Matrix.mul_apply, vecMulVec,
    Complex.real_smul, Matrix.diagonal_apply]
  exact sum_congr rfl fun _ _ => by ring

def binLift (N : ℕ) (J : Matrix U I ℂ) : Matrix (U × Fin (N+1)) I ℂ :=
  Matrix.of fun p j => J p.1 j * binAnchor N p.2

omit [DecidableEq U] in
theorem binLift_gram (N : ℕ) (J : Matrix U I ℂ) :
    (binLift N J)ᴴ * binLift N J = Jᴴ * J := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, binLift, of_apply,
    Fintype.sum_prod_type, star_mul]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ b : Fin (N+1), (star (J a i) * J a j) * (star (binAnchor N b) * binAnchor N b) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← mul_sum]
      have h := binAnchor_unit N
      simp only [dotProduct, Pi.star_apply] at h
      rw [h, mul_one]

end QuantumCommon
