import OrbitAssembly

/-! Tracing out the first of two registers. -/
noncomputable section
namespace LieMemory
open QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

variable {E β : Type} [Fintype E]

def auxMarginal (X : Matrix (E × β) (E × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun i j => ∑ t, X (t,i) (t,j)

theorem aux_marginal_psd {X : Matrix (E × β) (E × β) ℂ} (hX : X.PosSemidef) :
    (auxMarginal X).PosSemidef := by
  have h : auxMarginal X = ∑ t : E, X.submatrix (Prod.mk t) (Prod.mk t) := by
    ext i j
    simp [auxMarginal]
  rw [h]
  exact Matrix.posSemidef_sum _ fun t _ => hX.submatrix (Prod.mk t)

variable [Fintype β]

theorem aux_marginal_trace (X : Matrix (E × β) (E × β) ℂ) :
    (auxMarginal X).trace = X.trace := by
  simp only [trace, diag_apply, auxMarginal, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem aux_marginal_state {X : Matrix (E × β) (E × β) ℂ} (hX : IsQuantumState X) :
    IsQuantumState (auxMarginal X) :=
  ⟨aux_marginal_psd hX.1, (aux_marginal_trace X).trans hX.2⟩

theorem aux_trace_mul [DecidableEq E] (A : Matrix β β ℂ) (X : Matrix (E × β) (E × β) ℂ) :
    (A * auxMarginal X).trace = (((1 : Matrix E E ℂ) ⊗ₖ A) * X).trace := by
  simp only [trace, diag_apply, auxMarginal, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
  simp

end LieMemory
