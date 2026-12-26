import QuantumSpectral.UniformCofinal
import Mathlib.Tactic.FinCases

namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

private theorem projector_is_effect {m : ℕ} {P : Space m}
    (herm : Pᴴ = P) (sq : P*P = P) : Eff P := by
  constructor
  · have h := posSemidef_conjTranspose_mul_self P
    rwa [herm,sq] at h
  · have h := posSemidef_conjTranspose_mul_self (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,herm,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,sq,sub_self,sub_zero] at h

theorem auxiliary_projectors :
    ∃ P Q : Space 2, Eff P ∧ Eff Q ∧ P*Q ≠ Q*P ∧ P.trace = 1 ∧ Q.trace = 1 ∧
      P*P = P ∧ Q*Q = Q ∧ (P*Q).trace = 1/2 := by
  let P : Space 2 := !![1,0;0,0]
  let Q : Space 2 := !![1/2,1/2;1/2,1/2]
  have p : P*P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,Fin.sum_univ_two]
  have q : Q*Q = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨P,Q,projector_is_effect ?_ p,projector_is_effect ?_ q,?_,?_,?_,p,q,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,conjTranspose_apply]
  · intro h
    have h' := congrArg (fun A : Space 2 => A 0 1) h
    norm_num [P,Q,Matrix.mul_apply,Fin.sum_univ_two] at h'

  all_goals norm_num [trace,diag_apply,Matrix.mul_apply,P,Q,Fin.sum_univ_two]

theorem effects_not_commuting :
    ∃ P Q : Space 2, Eff P ∧ Eff Q ∧ P*Q ≠ Q*P := by
  obtain ⟨P,Q,p,q,h,_⟩ := auxiliary_projectors
  exact ⟨P,Q,p,q,h⟩

/-- The full effect interval reduces to its greatest element even at
finite lengths. The opposite side is an arbitrary positive family. -/
theorem full_effect_loss {m : ℕ} {R : Set (Space m)} (hr : ∀ Y ∈ R, Y.PosSemidef)
    (d r : ℝ) (n : ℕ) :
    blockLoss {X : Space m | Eff X} R d r n = blockLoss {1} R d r n := by
  refine blockLoss_cofinal (S := {X : Space m | Eff X}) (U := {1}) (fun _ h => h.1) hr (singleton_subset_iff.mpr ?_)
    (Subset.refl _) (fun X h => ⟨1,rfl,Matrix.le_iff.mpr h.2⟩)
    (fun Y h => ⟨Y,h,le_rfl⟩) d r n
  exact ⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩

end QuantumSpectral

#print axioms QuantumSpectral.auxiliary_projectors
#print axioms QuantumSpectral.effects_not_commuting
#print axioms QuantumSpectral.full_effect_loss
