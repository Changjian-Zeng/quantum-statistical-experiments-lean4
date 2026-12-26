import QuantumCommon.CornerFinal
import QuantumCommon.WeightGeneral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

/-- The specified projector contains every vector fixed by the positive
contraction. Neither the vector nor the subspace has to be separable. -/
def capturesTop (A P : Matrix ι ι ℂ) : Prop :=
  A.PosSemidef ∧ (1 - A).PosSemidef ∧ ∀ x, A *ᵥ x = x → P *ᵥ x = x

omit [DecidableEq ι] in
theorem top_add_kill {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {x : ι → ℂ} (hz : (A + B) *ᵥ x = 0) : A *ᵥ x = 0 := by
  apply ha.dotProduct_mulVec_zero_iff.mp
  have he : star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hz, dotProduct_zero]
  exact le_antisymm ((le_add_of_nonneg_right (hb.dotProduct_mulVec_nonneg x)).trans_eq he)
    (ha.dotProduct_mulVec_nonneg x)

omit [DecidableEq ι] in
theorem top_left_slice (A : Matrix ι ι ℂ) (v : ι × τ → ℂ) (i : ι) (j : τ) :
    ((A ⊗ₖ (1 : Matrix τ τ ℂ)) *ᵥ v) (i,j) = (A *ᵥ (fun x => v (x,j))) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq τ] in
theorem top_right_slice (B : Matrix τ τ ℂ) (v : ι × τ → ℂ) (i : ι) (j : τ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ v) (i,j) = (B *ᵥ (fun x => v (i,x))) j := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

theorem top_product {A P : Matrix ι ι ℂ} {B Q : Matrix τ τ ℂ}
    (ha : capturesTop A P) (hb : capturesTop B Q) :
    capturesTop (A ⊗ₖ B) (P ⊗ₖ Q) := by
  have he : 1 - (A ⊗ₖ B) = (1-A) ⊗ₖ (1 : Matrix τ τ ℂ) + A ⊗ₖ (1-B) := by
    rw [← show (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix τ τ ℂ) = 1 from one_kronecker_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
    ring
  have h1 := ha.2.1.kronecker (Matrix.PosSemidef.one (n := τ))
  have h2 := ha.1.kronecker hb.2.1
  refine ⟨ha.1.kronecker hb.1,he.symm ▸ h1.add h2,?_⟩
  intro v hv
  have hz : (1 - A ⊗ₖ B) *ᵥ v = 0 := by rw [sub_mulVec,one_mulVec,hv,sub_self]
  rw [he] at hz
  have hl := top_add_kill h1 h2 hz
  have hi : (A ⊗ₖ (1 : Matrix τ τ ℂ)) *ᵥ v = v := by
    have he' : (1-A) ⊗ₖ (1 : Matrix τ τ ℂ) = 1 - A ⊗ₖ (1 : Matrix τ τ ℂ) := by
      rw [← show (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix τ τ ℂ) = 1 from one_kronecker_one]
      ext x y
      simp only [Matrix.sub_apply, kroneckerMap_apply,sub_mul]
    rw [he', sub_mulVec, one_mulVec, sub_eq_zero] at hl
    exact hl.symm
  have hj : ((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ v = v := by
    calc
      _ = ((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ ((A ⊗ₖ (1 : Matrix τ τ ℂ)) *ᵥ v) := by rw [hi]
      _ = v := by rw [mulVec_mulVec, ← mul_kronecker_mul, one_mul, mul_one,hv]
  have hp : (P ⊗ₖ (1 : Matrix τ τ ℂ)) *ᵥ v = v := by
    funext ⟨i,j⟩
    rw [top_left_slice]
    exact congrFun (ha.2.2 (fun x => v (x,j)) (funext fun x =>
      (top_left_slice A v x j).symm.trans (congrFun hi (x,j)))) i
  have hq : ((1 : Matrix ι ι ℂ) ⊗ₖ Q) *ᵥ v = v := by
    funext ⟨i,j⟩
    rw [top_right_slice]
    exact congrFun (hb.2.2 (fun x => v (i,x)) (funext fun x =>
      (top_right_slice B v i x).symm.trans (congrFun hj (i,x)))) j
  calc
    _ = ((1 : Matrix ι ι ℂ) ⊗ₖ Q) *ᵥ ((P ⊗ₖ (1 : Matrix τ τ ℂ)) *ᵥ v) := by
      rw [mulVec_mulVec, ← mul_kronecker_mul, one_mul, mul_one]
    _ = v := by rw [hp,hq]

end QuantumCommon
