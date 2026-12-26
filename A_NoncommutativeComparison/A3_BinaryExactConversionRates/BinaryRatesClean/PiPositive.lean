import PiForms

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {J : Type} [Fintype J] [DecidableEq J] {E : J → Type}
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)] {A B : ∀ j, Sq (E j)}

theorem piMat_pos (ha : ∀ j, (A j).PosSemidef) : (piMat A).PosSemidef := by
  let R (j : J) := CFC.sqrt (A j)
  have e : piMat R * (piMat R)ᴴ = piMat A := by
    rw [piMat_star,piMat_mul]
    congr 1
    funext j
    unfold R
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (ha j).nonneg]
  rw [← e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem piMat_posDef (ha : ∀ j, (A j).PosDef) : (piMat A).PosDef := by
  apply (piMat_pos (fun j => (ha j).posSemidef)).posDef_iff_isUnit.mpr
  let R (j : J) : Sq (E j) := ↑((ha j).isUnit.unit⁻¹)
  refine ⟨⟨piMat A,piMat R,?_,?_⟩,rfl⟩
  · rw [piMat_mul,← piMat_one E]
    exact congrArg piMat (funext fun j => (ha j).isUnit.unit.mul_inv)
  · rw [piMat_mul,← piMat_one E]
    exact congrArg piMat (funext fun j => (ha j).isUnit.unit.inv_mul)

theorem piMat_mono (ha : ∀ j, (A j).PosSemidef) (le : ∀ j, A j ≤ B j) :
    piMat A ≤ piMat B := by
  let M (u : Finset J) (j : J) := if j ∈ u then B j else A j
  have mp (u : Finset J) (j : J) : (M u j).PosSemidef := by
    unfold M
    split
    · exact ((ha j).nonneg.trans (le j)).posSemidef
    exact ha j
  have step (u : Finset J) : piMat A ≤ piMat (M u) := by
    induction u using Finset.induction_on with
    | empty => simp [M]
    | @insert j u hj ih =>
      refine ih.trans (Matrix.le_iff.mpr ?_)
      let N (i : J) := if i = j then B i - A i else M u i
      have np (i : J) : (N i).PosSemidef := by
        unfold N
        split
        · exact Matrix.le_iff.mp (le i)
        exact mp u i
      have e : piMat (M (insert j u)) - piMat (M u) = piMat N := by
        ext x y : 1
        have prod (Q : ∀ j, Sq (E j)) : piMat Q x y = Q j (x j) (y j) *
            ∏ i ∈ Finset.univ.erase j, Q i (x i) (y i) :=
          (Finset.mul_prod_erase _ (fun i => Q i (x i) (y i)) (Finset.mem_univ j)).symm
        have same (Q : ∀ j, Sq (E j)) (eq : ∀ i, i ≠ j → Q i = M u i) :
            piMat Q x y = Q j (x j) (y j) * ∏ i ∈ Finset.univ.erase j, M u i (x i) (y i) := by
          rw [prod]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [eq i (Finset.ne_of_mem_erase hi)]
        rw [Matrix.sub_apply,same _ (fun i hi => by simp [M,hi]),prod (M u),
          same N (fun i hi => by simp [N,hi]),← sub_mul]
        simp [M,N,hj]
      rw [e]
      exact piMat_pos np
  simpa [M] using step Finset.univ

end CongruentForms
#print axioms CongruentForms.piMat_pos
#print axioms CongruentForms.piMat_posDef
#print axioms CongruentForms.piMat_mono
