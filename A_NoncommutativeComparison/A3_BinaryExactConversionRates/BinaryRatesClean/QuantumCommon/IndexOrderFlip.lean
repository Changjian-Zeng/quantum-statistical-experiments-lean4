import QuantumCommon.IndexOrderStates

/-! A controlled bit flip acts on the diagonal entries by a single permutation. -/

noncomputable section
namespace QuantumCommon

open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 260000

def indexStarFlip : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0,1) (1,1)

private theorem indexStar_transport {I J : Type} [DecidableEq I] [DecidableEq J]
    (x y : I → ℝ) (d : J → ℝ) (e : Equiv.Perm (I × J))
    (h : ∀ p, x (e p).1 * d (e p).2 = y p.1 * d p.2) :
    (diagonal (fun i => (x i : ℂ)) ⊗ₖ diagonal (fun j => (d j : ℂ))).submatrix e e =
      diagonal (fun i => (y i : ℂ)) ⊗ₖ diagonal (fun j => (d j : ℂ)) := by
  rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext p
  simp only [Function.comp_apply,← Complex.ofReal_mul,h]

private theorem indexStar_flip_bias (i : Fin 3) (p : Fin 2 × Fin 2) :
    bernLaw (indexStarBiasX i) (indexStarFlip p).1 * bernLaw (indexStarBiasD i) (indexStarFlip p).2 =
      bernLaw (indexStarBiasY i) p.1 * bernLaw (indexStarBiasD i) p.2 := by
  rcases p with ⟨a,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [indexStarBiasX,indexStarBiasY,indexStarBiasD,indexStarFlip,Equiv.swap_apply_def,bernLaw]

theorem indexStar_flip (i : Fin 3) :
    (indexStarX i ⊗ₖ indexStarD i).submatrix indexStarFlip indexStarFlip =
      indexStarY i ⊗ₖ indexStarD i :=
  indexStar_transport (bernLaw (indexStarBiasX i)) (bernLaw (indexStarBiasY i))
    (bernLaw (indexStarBiasD i)) indexStarFlip (indexStar_flip_bias i)

theorem indexStar_involution : Function.Involutive indexStarFlip := by
  intro p
  simp [indexStarFlip]

end QuantumCommon
