import RepeatMap

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {m n : ℕ}

omit [DecidableEq D] [DecidableEq E] in
theorem repeat_pair {A B : Type} (U : Matrix A D ℂ) (V : Matrix B E ℂ) (x : D → ℂ) (y : E → ℂ) :
    (U ⊗ₖ V) *ᵥ paired x y = paired (U *ᵥ x) (V *ᵥ y) := by
  funext p
  simp only [paired,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem repeat_pure (x : D → ℂ) (m n : ℕ) :
    binarySplit D m n *ᵥ pureCoord (m+n) x = paired (pureCoord m x) (pureCoord n x) := by
  have eq : sumCols D m n *ᵥ pureCoord (m+n) x =
      paired (symColumn D m *ᵥ pureCoord m x) (symColumn D n *ᵥ pureCoord n x) := by
    rw [pure_expand,pure_expand]
    funext w
    change (symColumn D (m+n) *ᵥ pureCoord (m+n) x) ((splitWord D m n).symm w) =
      (∏ j, x (w.1 j)) * (∏ j, x (w.2 j))
    rw [pure_expand]
    change (∏ i : Fin (m+n), x ((splitWord D m n).symm w i)) = _
    rw [Fin.prod_univ_add]
    let y := splitWord D m n ((splitWord D m n).symm w)
    change (∏ j, x (y.1 j)) * (∏ j, x (y.2 j)) = _
    rw [show y = w from Equiv.apply_symm_apply _ w]
  rw [binarySplit,← Matrix.mulVec_mulVec,eq,binaryCols,conjTranspose_kronecker,
    repeat_pair,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,sym_iso,sym_iso,
    Matrix.one_mulVec,Matrix.one_mulVec]

theorem repeat_length (U : Matrix (Fin m → E) ↥(typeSet D m) ℂ)
    (V : Matrix (Fin n → E) ↥(typeSet D n) ℂ) (x : D → ℂ) :
    (∑ k, ‖(repeatMap U V *ᵥ pureCoord (m+n) x) k‖^2) =
      (∑ k, ‖(U *ᵥ pureCoord m x) k‖^2) * (∑ k, ‖(V *ᵥ pureCoord n x) k‖^2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← branch_dot,← branch_dot,← branch_dot,repeat_gram]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,repeat_pure,paired_trace]

end NearForms
#print axioms NearForms.repeat_pair
#print axioms NearForms.repeat_pure
#print axioms NearForms.repeat_length