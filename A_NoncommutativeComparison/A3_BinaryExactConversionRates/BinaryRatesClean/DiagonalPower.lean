import FlattenSlot
import WordPower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L : Type}

theorem diagonal_word {D : Type} [DecidableEq D] (p : D → ℂ)
    (β : Type) [Fintype β] [DecidableEq β] :
    wpow β (diagonal p) = diagonal (fun x : β → D => ∏ b, p (x b)) := by
  ext x y : 1
  by_cases h : x = y
  · subst y
    simp [wpow]
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h, wpow, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (diagonal_apply_ne p hb)

theorem flatten_diag (X : Packet L) (p : X.D → ℂ) (α β : Type)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    flatten X α β (wpow β (diagPower X p α)) = diagPower X p (β × α) := by
  let e := Equiv.curry β α X.D
  change (wpow β (diagonal (fun x : α → X.D => ∏ i, p (x i)))).submatrix e e =
    diagonal (fun x : β × α → X.D => ∏ i, p (x i))
  rw [diagonal_word, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext x
  exact (Fintype.prod_prod_type (fun i => p (x i))).symm

end ExteriorPowers

#print axioms ExteriorPowers.diagonal_word
#print axioms ExteriorPowers.flatten_diag
