import SepBase
namespace CatSep
open QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker

private def altVec (x : Fin 2 × Fin 2) : ℂ :=
  if x.1 = x.2 then 0 else if x.1 = 0 then -1 else 1

/-- Projection onto the normalized difference of 10 and 01. -/
def altPair : Sq (Fin 2 × Fin 2) := ((1/2 : ℚ) : ℂ) • vecProj altVec

theorem altPair_state : IsQuantumState altPair := by
  refine ⟨(vecProj_posSemidef _).smul (by norm_num [Complex.nonneg_iff]), ?_⟩
  norm_num [altPair, trace, Fintype.sum_prod_type, Fin.sum_univ_two, vecProj_apply, altVec,
    Complex.real_smul]

private def symVec (s : Bool) (x : Fin 2 × Fin 2) : ℂ :=
  if x.1 = x.2 then (if x.1 = 0 then 2 else 0) else if s then -1 else 1

private theorem cross_terms (s : Bool) :
    (side s ⊗ₖ center) + (center ⊗ₖ side s) =
      (1/2 : ℝ) • altPair + (1/4 : ℝ) • vecProj (symVec s) := by
  ext ⟨i, j⟩ ⟨a, b⟩ : 1
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> cases s <;>
    norm_num [side, center, altPair, vecProj_apply, altVec, symVec, Complex.real_smul]

private theorem expand_pair {I : Type} (P S : Sq I) (u : ℝ) :
    ((1-u) • P + u • S) ⊗ₖ ((1-u) • P + u • S) =
      ((1-u)^2 • (P ⊗ₖ P) + (u*(1-u)) • ((S ⊗ₖ P) + (P ⊗ₖ S))) +
        u^2 • (S ⊗ₖ S) := by
  simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul,
    smul_add, smul_smul, sq, mul_comm (1-u) u]
  abel

theorem pair_lower (s : Bool) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : (side s).PosSemidef) :
    (1-u)^2 • (center ⊗ₖ center) + (u*(1-u)/2) • altPair ≤
      mix s u ⊗ₖ mix s u := by
  rw [mix_eq, expand_pair, cross_terms, smul_add, smul_smul, ← mul_div_assoc, mul_one]
  have h := mul_nonneg hu (sub_nonneg.mpr hu')
  refine le_trans ?_ (le_add_of_nonneg_right ((hs.kronecker hs).smul (sq_nonneg u)).nonneg)
  exact add_le_add le_rfl (le_add_of_nonneg_right
    (((vecProj_posSemidef _).smul (by norm_num : (0:ℝ) ≤ 1/4)).smul h).nonneg)

end CatSep
