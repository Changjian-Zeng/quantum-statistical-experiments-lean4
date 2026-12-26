import QuantumCommon.IndexDegreeCircle

/-! Finite circle averaging with an untouched auxiliary factor. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {I J : Type}

def indexDegree_polyAux (F : I → I → Polynomial ℂ) (H : Type) [DecidableEq H]
    (x y : I × H) : Polynomial ℂ :=
  F x.1 y.1 * Polynomial.C ((1 : Matrix H H ℂ) x.2 y.2)

theorem indexDegree_eval_aux (F : I → I → Polynomial ℂ) (H : Type) [DecidableEq H] (z : ℂ) :
    indexDegree_evalMat (indexDegree_polyAux F H) z =
      indexDegree_evalMat F z ⊗ₖ (1 : Matrix H H ℂ) := by
  ext i j : 1
  simp [indexDegree_evalMat,indexDegree_polyAux,Matrix.kroneckerMap_apply]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem indexDegree_circle_aux (F : I → I → Polynomial ℂ) (G : J → J → Polynomial ℂ)
    (hf : indexDegree_evalMat F 0 = 1) (hg : indexDegree_evalMat G 0 = 1)
    (n m : ℕ) (H : Type) [Fintype H] [DecidableEq H] :
    ∃ (Z : Type) (_f : Fintype Z) (_a : Nonempty Z) (z : Z → ℂ),
      (∀ t, ‖z t‖ = 1) ∧ ∀ K : Matrix ((Fin n → I) × H) ((Fin m → J) × H) ℂ,
        (∑ t, (tensorPowerMat (indexDegree_evalMat F (z t)) n ⊗ₖ (1 : Matrix H H ℂ)) * K *
          (tensorPowerMat (indexDegree_evalMat G (z t)) m ⊗ₖ (1 : Matrix H H ℂ))) =
          Fintype.card Z • K := by
  obtain ⟨Z,f,a,z,hz,h⟩ := indexDegree_sandwich
    (indexDegree_polyAux (indexDegree_polyPower F n) H)
    (indexDegree_polyAux (indexDegree_polyPower G m) H)
  refine ⟨Z,f,a,z,hz,fun K => ?_⟩
  simpa only [indexDegree_eval_aux,indexDegree_eval_power,hf,hg,tensorPowerMat_one,
    Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one,Nat.cast_smul_eq_nsmul] using h K

end QuantumCommon
