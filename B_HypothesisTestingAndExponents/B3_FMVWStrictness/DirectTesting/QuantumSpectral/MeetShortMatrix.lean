import QuantumSpectral.MeetShortStates
import QuantumSpectral.MeetShortCompress

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


theorem shortJ_idem : shortJ*shortJ=shortJ := by
  unfold shortJ
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem shortJ_rank : shortJ.rank = 2 := by
  classical
  rw [shortJ,rank_diagonal,Fintype.card_subtype,Finset.card_filter]
  norm_num [Fin.sum_univ_succ]

theorem shortA_J : shortA * shortJ = shortJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shortA,shortJ,diagonal_apply]

theorem shortA_P : shortA * shortP = shortCommon := by
  ext i j
  simp only [Matrix.mul_apply,shortCommon,Matrix.smul_apply,Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [shortA,shortP,shortJ,diagonal_apply,Fin.sum_univ_succ]

theorem shortA_Q : shortA * shortQ = shortCommon := by
  ext i j
  simp only [Matrix.mul_apply,shortCommon,Matrix.smul_apply,Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [shortA,shortQ,shortJ,diagonal_apply,Fin.sum_univ_succ]

theorem shortJ_fix {X : Space 4} (p : carried shortP X) (q : carried shortQ X) :
    shortJ * X = X := by
  let U : Space 4 := diagonal ![0,0,0,1]
  let V : Space 4 := diagonal ![0,0,1,0]
  have a : U*shortP = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,shortP]
  have b : V*shortQ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V,shortQ]
  have k : U+V = 1-shortJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,V,shortJ,diagonal_apply,Matrix.one_apply]
  have z : (1-shortJ)*X = 0 := by
    rw [← k,Matrix.add_mul,p U a,q V b,add_zero]
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
  exact z.symm

theorem shortA_compress {P : Space 4} (p : P.PosSemidef) (a : shortA * P = shortCommon) :
    shortA * P * shortAᴴ = shortCommon ∧ supportProj P * shortJ = shortJ := by
  have b := congrArg conjTranspose a
  rw [conjTranspose_mul,p.isHermitian.eq,shortCommon_psd.isHermitian.eq] at b
  constructor
  · rw [Matrix.mul_assoc,b,shortCommon,Matrix.mul_smul,shortA_J]
  · have c : supportProj P * shortCommon = shortCommon := by
      rw [← b,← Matrix.mul_assoc,supportProj_mul_self_psd (moment_isPSD p)]
    rw [shortCommon,Matrix.mul_smul] at c
    exact smul_right_injective _ (show (8/33:ℝ) ≠ 0 by norm_num) c

theorem short_support_P : supportProj shortP * shortJ = shortJ :=
  (shortA_compress shortP_flat.1 shortA_P).2

theorem short_support_Q : supportProj shortQ * shortJ = shortJ :=
  (shortA_compress shortQ_flat.1 shortA_Q).2

end QuantumSpectral

#print axioms QuantumSpectral.shortJ_idem
#print axioms QuantumSpectral.shortJ_rank
#print axioms QuantumSpectral.shortA_J
#print axioms QuantumSpectral.shortA_P
#print axioms QuantumSpectral.shortA_Q
#print axioms QuantumSpectral.shortJ_fix
#print axioms QuantumSpectral.shortA_compress
#print axioms QuantumSpectral.short_support_P
#print axioms QuantumSpectral.short_support_Q
