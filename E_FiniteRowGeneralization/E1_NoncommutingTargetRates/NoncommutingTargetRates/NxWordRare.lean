import NxWord

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q J I : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype I]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq I]


theorem frame_rare {A : Sq U} {B : Sq D} {V : Matrix D U ℂ} (h : V*A = B*V)
    {X : Sq (Fin m → U)} (hx : LinearMap.range X.mulVecLin ≤ rareSpace A m l) :
    LinearMap.range (FrameWord m V * X * (FrameWord m V)ᴴ).mulVecLin ≤ rareSpace B m l := by
  have hh : rareSpace A m l ≤ (rareSpace B m l).comap (FrameWord m V).mulVecLin := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    let S := fun j => if j ∈ s then 1 else A
    let T := fun j => if j ∈ s then 1 else B
    have he : ∀ j, V * S j = T j * V := by
      intro j
      dsimp only [S,T]
      split
      · rw [Matrix.mul_one,Matrix.one_mul]
      · exact h
    rintro _ ⟨y,rfl⟩
    have hi : LinearMap.range (SlotTensor T).mulVecLin ≤ rareSpace B m l :=
      le_iSup_of_le s (le_iSup_of_le hs le_rfl)
    apply hi
    refine ⟨FrameWord m V *ᵥ y,?_⟩
    change (SlotTensor T) *ᵥ FrameWord m V *ᵥ y = FrameWord m V *ᵥ (SlotTensor S) *ᵥ y
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,frame_pass_slot V S T he]
  rintro _ ⟨x,rfl⟩
  rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,Matrix.mulVecLin_mul,LinearMap.comp_apply]
  exact hh (hx ⟨_,rfl⟩)

omit [Fintype U] [DecidableEq D] in
theorem word_gram (m : ℕ) {V : Matrix D U ℂ} (hv : Vᴴ * V = 1) :
    (FrameWord m V)ᴴ * FrameWord m V = 1 := by
  rw [word_frame_star,word_frame_mul,hv]
  exact tensorPowerMat_one m

end NoncommutingTargetRates
