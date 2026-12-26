import ReadingConclusion

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 450000

variable {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]

theorem frame_complement (V : Matrix O D ℂ) (h : Vᴴ*V = 1) :
    ∃ (n : ℕ) (W : Matrix O (Fin n) ℂ), Wᴴ*W = 1 ∧ W*Wᴴ = 1 - V*Vᴴ ∧ Vᴴ*W = 0 := by
  have herm : (1 - V*Vᴴ).IsHermitian := by simp [Matrix.IsHermitian]
  have idem : (1 - V*Vᴴ)*(1 - V*Vᴴ) = 1 - V*Vᴴ := by
    have e : V*Vᴴ*(V*Vᴴ) = V*Vᴴ := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ,h,Matrix.mul_one]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,e,sub_self,sub_zero]
  obtain ⟨J,fj,dj,A,ha,hb⟩ := WordFixed.projection_iso herm idem
  let e := (Fintype.equivFin J).symm
  let W := A.submatrix (Equiv.refl O) e
  have co : W*Wᴴ = 1 - V*Vᴴ := by
    unfold W
    rw [conjTranspose_submatrix,submatrix_mul_equiv,hb]
    rfl
  have iso : Wᴴ*W = 1 := by
    unfold W
    rw [conjTranspose_submatrix,submatrix_mul_equiv,ha,submatrix_one_equiv]
  refine ⟨Fintype.card J,W,iso,co,?_⟩
  have orth : Vᴴ*(W*Wᴴ) = 0 := by
    rw [co,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,Matrix.one_mul,sub_self]
  simpa only [Matrix.mul_assoc,iso,Matrix.mul_one,Matrix.zero_mul] using
    congrArg (fun B => B * W) orth

theorem complete_frame (V : Matrix O D ℂ) (h : Vᴴ*V = 1) :
    ∃ (n : ℕ) (W : Matrix O (Fin n) ℂ), (fromCols V W)ᴴ * (fromCols V W) = 1 ∧
      (fromCols V W) * (fromCols V W)ᴴ = 1 := by
  obtain ⟨n,W,iso,co,orth⟩ := frame_complement V h
  have rev : Wᴴ*V = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose orth
  refine ⟨n,W,?_,?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,h,iso,orth,rev]
    exact fromBlocks_one
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,co]
    exact add_sub_cancel _ _

end CongruentForms
#print axioms CongruentForms.frame_complement
#print axioms CongruentForms.complete_frame
