import QuantumCommon.SpinAction
import QuantumCommon.SpinCGData

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

def spinActs (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : ∀ h : ℕ, Matrix (Fin (h+1)) (Fin (h+1)) ℂ) : Prop :=
  Aᴴ = A ∧ M 0 = 1 ∧ M 1 = A ∧ (∀ h, (M h)ᴴ = M h) ∧
  ∀ h, tensorPowerMat A h * spinLift h = spinLift h * M h

theorem spin_acts_diag (p : ℝ) : spinActs (spinDiag p 1) (spinDiag p) := by
  have hh (h : ℕ) : (spinDiag p h)ᴴ = spinDiag p h := by
    ext i j
    by_cases he : i = j
    · subst j; simp [spinDiag]
    · simp [spinDiag, he, Ne.symm he]
  refine ⟨hh 1,?_,rfl,hh,spin_diag_action p⟩
  ext i j
  fin_cases i; fin_cases j; simp [spinDiag]

theorem spin_acts_bits (c s : ℝ) : spinActs (spinBits c s) (spinMatrix c s) := by
  refine ⟨?_,?_,?_,spin_matrix_self c s,spin_tensor_action c s⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spinBits,spinBit]
  · ext i j; fin_cases i; fin_cases j
    simp [spinMatrix, spinEntry, spinCoeff, spinPoly]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [spinBits,spinBit,spinMatrix,spinEntry,spinCoeff,spinPoly]

structure SpinBranch (h : ℕ) where
  I : Type
  inst : Fintype I
  d : I → ℕ
  z : I → ℕ
  size : ∀ i, d i + 2*z i = h+1
  U : ∀ i, Matrix (Fin 2 × Fin (h+1)) (Fin (d i+1)) ℂ
  unit : ∀ i, (U i)ᴴ * U i = 1
  full : ∑ i, U i * (U i)ᴴ = 1
  count : ∀ a b : ℕ, (∑ i, if a+z i=b then 1 else 0 : ℕ) =
    (if a=b then 1 else 0) + (if 0<h ∧ a+1=b then 1 else 0)
  act : ∀ A M, spinActs A M → ∀ i,
    (A ⊗ₖ M h) * U i = U i * (A.det ^ z i • M (d i))

attribute [instance] SpinBranch.inst

end QuantumCommon
