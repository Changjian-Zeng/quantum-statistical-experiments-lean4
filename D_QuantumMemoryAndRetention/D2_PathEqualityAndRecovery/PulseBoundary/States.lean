import Renyi

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

/-- Faithful density operators are a subclass of the original domain. -/
def State {I : Type} [Fintype I] (M : Sq I) : Prop := M.PosDef ∧ M.trace = 1

def basisB : Sq I3 := !![2,0,0;1,3,0;Complex.I,2-Complex.I,1]
def weightB : I3 → ℂ := ![1/2,1/6,2/3]

theorem factorB : B = basisB * diagonal weightB * basisBᴴ := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ,B,basisB,weightB,
      Matrix.cons_val, Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

theorem B_pos : B.PosDef := by
  have det : basisB.det = 6 := by
    norm_num [basisB,Matrix.det_fin_three,Matrix.cons_val]
  have u : IsUnit basisB := by
    rw [Matrix.isUnit_iff_isUnit_det,det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have h : (diagonal weightB).PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [weightB,Matrix.cons_val]
  rw [factorB,← Matrix.star_eq_conjTranspose]
  exact u.posDef_star_right_conjugate_iff.mpr h

theorem D_pos : D.PosDef := by
  have e : D = diagonal (![1,2,3] : Fin 3 → ℂ) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [D,diagonal_apply,Matrix.cons_val]
  rw [e]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Matrix.cons_val]

theorem R_valid : State R := by
  refine ⟨D_pos.smul (by norm_num : (0:ℂ) < (6:ℂ)⁻¹),?_⟩
  norm_num [R,Matrix.trace_smul,Matrix.trace,Fin.sum_univ_succ,D,Matrix.cons_val]

theorem S_valid : State S := by
  refine ⟨B_pos.smul (by norm_num : (0:ℂ) < (6:ℂ)⁻¹),?_⟩
  norm_num [S,Matrix.trace_smul,Matrix.trace,Fin.sum_univ_succ,B,Matrix.cons_val]

theorem State.transpose {I : Type} [Fintype I] {A : Sq I} (ha : State A) : State Aᵀ :=
  ⟨ha.1.transpose,(trace_transpose A).trans ha.2⟩

theorem State.tensor {I J : Type} [Fintype I] [Fintype J] {A : Sq I} {F : Sq J}
    (ha : State A) (hf : State F) : State (A ⊗ₖ F) :=
  ⟨ha.1.kronecker hf.1,by rw [trace_kronecker,ha.2,hf.2,one_mul]⟩

theorem labels_valid : State XR ∧ State XS ∧ State YR ∧ State YS :=
  ⟨R_valid.tensor R_valid.transpose,S_valid.tensor S_valid.transpose,
    R_valid.transpose.tensor R_valid.transpose,S_valid.transpose.tensor S_valid.transpose⟩

end QCert

#print axioms QCert.State
#print axioms QCert.basisB
#print axioms QCert.weightB
#print axioms QCert.factorB
#print axioms QCert.B_pos
#print axioms QCert.D_pos
#print axioms QCert.R_valid
#print axioms QCert.S_valid
#print axioms QCert.State.transpose
#print axioms QCert.State.tensor
#print axioms QCert.labels_valid
