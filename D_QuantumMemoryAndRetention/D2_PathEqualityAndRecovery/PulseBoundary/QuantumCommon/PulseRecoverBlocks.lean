import QuantumCommon.Choi
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def pulseBlock (P : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) : Matrix κ κ ℂ :=
  P.submatrix (Prod.mk i) (Prod.mk j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem pulse_block_mul (P Q : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    pulseBlock (P * Q) i j = ∑ k, pulseBlock P i k * pulseBlock Q k j := by
  ext a b
  simp [pulseBlock,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem pulse_block_star (P : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    pulseBlock Pᴴ i j = (pulseBlock P j i)ᴴ := by rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem pulse_block_weight (σ : Matrix κ κ ℂ) (i j : ι) :
    pulseBlock ((1 : Matrix ι ι ℂ) ⊗ₖ σ) i j = if i = j then σ else 0 := by
  ext a b
  by_cases h : i = j <;> simp [pulseBlock,h]

omit [DecidableEq κ] in
theorem pulse_block_right (P : Matrix (ι × κ) (ι × κ) ℂ) (σ : Matrix κ κ ℂ) (i j : ι) :
    pulseBlock (P * ((1 : Matrix ι ι ℂ) ⊗ₖ σ)) i j = pulseBlock P i j * σ := by
  simp [pulse_block_mul,pulse_block_weight,mul_ite]

omit [DecidableEq κ] in
theorem pulse_block_left (P : Matrix (ι × κ) (ι × κ) ℂ) (σ : Matrix κ κ ℂ) (i j : ι) :
    pulseBlock (((1 : Matrix ι ι ℂ) ⊗ₖ σ) * P) i j = σ * pulseBlock P i j := by
  simp [pulse_block_mul,pulse_block_weight,ite_mul]

omit [DecidableEq κ] [DecidableEq ι] in
theorem pulse_block_trace (P : Matrix (ι × κ) (ι × κ) ℂ) :
    trace P = ∑ i, trace (pulseBlock P i i) := by
  simp [trace,Fintype.sum_prod_type,pulseBlock]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem pulse_block_ext {P Q : Matrix (ι × κ) (ι × κ) ℂ}
    (h : ∀ i j, pulseBlock P i j = pulseBlock Q i j) : P = Q := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrArg (fun T => T a b) (h i j)

end QuantumCommon
