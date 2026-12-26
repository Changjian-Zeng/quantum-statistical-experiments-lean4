import BinarySplit
import SymPure

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert BlockDiagMemory CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 950000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [DecidableEq D] in
theorem effect_pull (U : Matrix D E ℂ) (x : D → ℂ) :
    Uᴴ * effect x * U = effect (Uᴴ *ᵥ x) := by
  rw [effect,effect,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,
    conjTranspose_conjTranspose]

omit [Fintype D] [DecidableEq D] in
theorem word_effect (x : D → ℂ) (n : ℕ) :
    tensorPowerMat (effect x) n = effect (fun w : Fin n → D => ∏ j, x (w j)) := by
  ext u v : 1
  simp only [tensorPowerMat_apply,effect,vecMulVec_apply,Pi.star_apply,
    Finset.prod_mul_distrib,star_prod]

theorem sym_pure (x : D → ℂ) (n : ℕ) :
    symAct (effect x) n = effect (pureCoord n x) := by
  rw [symAct_tensor,word_effect,effect_pull,← pure_expand x n,Matrix.mulVec_mulVec,
    sym_iso,Matrix.one_mulVec]

theorem binary_pure (x : D → ℂ) (m n : ℕ) :
    (binarySplit D m n)ᴴ * (effect (pureCoord m x) ⊗ₖ effect (pureCoord n x)) *
      binarySplit D m n = effect (pureCoord (m+n) x) := by
  rw [← sym_pure,← sym_pure,binary_action,sym_pure]

end RayForms
#print axioms RayForms.effect_pull
#print axioms RayForms.word_effect
#print axioms RayForms.sym_pure
#print axioms RayForms.binary_pure