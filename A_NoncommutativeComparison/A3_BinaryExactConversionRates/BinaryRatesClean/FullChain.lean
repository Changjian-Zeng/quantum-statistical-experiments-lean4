import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid ExteriorPowers CircleLimits
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

theorem full_chain {D : Type} [Fintype D] [DecidableEq D] (m n : ℕ)
    (q : (Fin m → D) → ℂ) (r : (Fin n → D) → ℂ) :
    ∃ y : (Fin (m+n) → D) → ℂ,
      (∀ x : D → ℂ, amplitude x (m+n) y = amplitude x m q * amplitude x n r) ∧
      ∀ A : Sq D, A.PosDef → component A (m+n) y = component A m q * component A n r := by
  let e := splitWord D m n
  have dot (u v : ((Fin m → D) × (Fin n → D)) → ℂ) :
      star (u ∘ e) ⬝ᵥ (v ∘ e) = star u ⬝ᵥ v :=
    e.sum_comp (fun w => star (u w) * v w)
  have act (A : Sq ((Fin m → D) × (Fin n → D))) (v : ((Fin m → D) × (Fin n → D)) → ℂ) :
      A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
    funext w
    exact e.sum_comp (fun a => A (e w) a * v a)
  refine ⟨paired q r ∘ e,?_,?_⟩
  · intro x
    have w : wordVector x (m+n) = paired (wordVector x m) (wordVector x n) ∘ e := by
      funext a
      rw [wordVector,Fin.prod_univ_add]
      rfl
    rw [amplitude,w,dot,paired_inner,norm_mul,mul_pow]
    rfl
  · intro A h
    have im := (Complex.nonneg_iff.mp
      ((tensorPowerMat_posDef h m).posSemidef.dotProduct_mulVec_nonneg q)).2
    rw [component,tensor_split,act,dot,paired_trace,Complex.mul_re,← im,zero_mul,sub_zero]
    rfl

end TargetForms
#print axioms TargetForms.full_chain