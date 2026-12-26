import PairedTest

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1450000

variable {D E : Type}

def sectionSwap (D E : Type) : ((D × D) × (E × E)) ≃ ((D × E) × (D × E)) where
  toFun z := ((z.1.2,z.2.2),(z.1.1,z.2.1))
  invFun z := ((z.2.1,z.1.1),(z.2.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem section_swap_vec (u v : D → ℂ) (E : Type) [Fintype E] [DecidableEq E] :
    doubleVector u v E ∘ sectionSwap D E = paired (paired (star u) v) (omega E) := by
  funext z
  change ((vecMulVec (star u) v ⊗ₖ (1 : Sq E)) (z.1.1,z.2.1) (z.1.2,z.2.2)) /
      (Real.sqrt (Fintype.card E) : ℂ) = _
  by_cases h : z.2.1 = z.2.2 <;>
    simp [kroneckerMap_apply,vecMulVec_apply,h,paired,omega,div_eq_mul_inv]

theorem section_swap_mat (A B : Sq D) (C F : Sq E) :
    ((B ⊗ₖ F) ⊗ₖ (A ⊗ₖ C)).submatrix (sectionSwap D E) (sectionSwap D E) =
      (A ⊗ₖ B) ⊗ₖ (C ⊗ₖ F) := by
  ext x y : 1
  change (B x.1.2 y.1.2 * F x.2.2 y.2.2) * (A x.1.1 y.1.1 * C x.2.1 y.2.1) =
    (A x.1.1 y.1.1 * B x.1.2 y.1.2) * (C x.2.1 y.2.1 * F x.2.2 y.2.2)
  ring

theorem section_swap_form [Fintype D] [Fintype E] (e : E ≃ D) (A : Sq D) (x : D → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = star (x ∘ e) ⬝ᵥ (A.submatrix e e *ᵥ (x ∘ e)) := by
  have eq : A.submatrix e e *ᵥ (x ∘ e) = (A *ᵥ x) ∘ e := by
    funext w
    exact e.sum_comp (fun a => A (e w) a * x a)
  rw [eq]
  exact (e.sum_comp (fun w => star (x w) * (A *ᵥ x) w)).symm

theorem section_omega [Fintype E] [DecidableEq E] [Nonempty E] (C F : Sq E) :
    star (omega E) ⬝ᵥ ((C ⊗ₖ Fᵀ) *ᵥ omega E) = (C * F).trace / (Fintype.card E : ℂ) := by
  have e : (C ⊗ₖ Fᵀ) *ᵥ omega E = ((C * F) ⊗ₖ (1 : Sq E)) *ᵥ omega E := by
    funext x
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
      Matrix.one_apply,omega,mul_ite,ite_mul,Matrix.mul_apply,Finset.sum_mul]
  rw [e,omega_trace]

end TargetForms
#print axioms TargetForms.sectionSwap
#print axioms TargetForms.section_swap_vec
#print axioms TargetForms.section_swap_mat
#print axioms TargetForms.section_swap_form
#print axioms TargetForms.section_omega