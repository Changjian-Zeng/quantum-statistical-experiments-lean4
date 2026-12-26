import QuantumSpectral.MeetShortData

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


theorem shortJ_psd : shortJ.PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simp

theorem shortCommon_psd : shortCommon.PosSemidef :=
  shortJ_psd.smul (show (0:ℝ) ≤ 8/33 by norm_num)

theorem shortRho_flat : shortRho ∈ flatStates 4 := by
  refine ⟨shortJ_psd.smul (show (0:ℝ) ≤ 1/2 by norm_num),?_⟩
  norm_num [shortJ,shortRho,trace_smul,Matrix.trace,Fin.sum_univ_succ,Complex.real_smul]

theorem shortCommon_leP : shortCommon ≤ shortP := by
  let v : Fin 4 → ℂ := ![3,0,5,0]
  have e : shortP-shortCommon = (1/66 : ℝ) • vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,Complex.real_smul]
    fin_cases i <;> fin_cases j <;>
      norm_num [shortP,shortCommon,shortJ,diagonal_apply,v,Complex.real_smul]
  exact Matrix.le_iff.mpr (e.symm ▸
    (posSemidef_vecMulVec_self_star v).smul (show (0:ℝ) ≤ 1/66 by norm_num))

theorem shortCommon_leQ : shortCommon ≤ shortQ := by
  let v : Fin 4 → ℂ := ![0,3,0,5]
  have e : shortQ-shortCommon = (1/66 : ℝ) • vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,Complex.real_smul]
    fin_cases i <;> fin_cases j <;>
      norm_num [shortQ,shortCommon,shortJ,diagonal_apply,v,Complex.real_smul]
  exact Matrix.le_iff.mpr (e.symm ▸
    (posSemidef_vecMulVec_self_star v).smul (show (0:ℝ) ≤ 1/66 by norm_num))

theorem shortP_flat : shortP ∈ flatStates 4 := by
  exact ⟨(shortCommon_psd.nonneg.trans shortCommon_leP).posSemidef,
    by norm_num [shortP,Matrix.trace,Fin.sum_univ_succ]⟩

theorem shortQ_flat : shortQ ∈ flatStates 4 := by
  exact ⟨(shortCommon_psd.nonneg.trans shortCommon_leQ).posSemidef,
    by norm_num [shortQ,Matrix.trace,Fin.sum_univ_succ]⟩

theorem short_noncommute : shortP * shortQ ≠ shortQ * shortP := by
  intro e
  have a := congrArg (fun Z : Space 4 => Z 0 2) e
  norm_num [Matrix.mul_apply,shortP,shortQ,Fin.sum_univ_succ] at a

end QuantumSpectral

#print axioms QuantumSpectral.shortJ_psd
#print axioms QuantumSpectral.shortCommon_psd
#print axioms QuantumSpectral.shortRho_flat
#print axioms QuantumSpectral.shortCommon_leP
#print axioms QuantumSpectral.shortCommon_leQ
#print axioms QuantumSpectral.shortP_flat
#print axioms QuantumSpectral.shortQ_flat
#print axioms QuantumSpectral.short_noncommute
