import QuantumCommon.WinFace

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}

omit [DecidableEq I] in
theorem winFace_factor {A Z : Sq I}
    (hs : LinearMap.range Z.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ R : Sq I, Z = A * R := by
  classical
  have hv (i : I) : ∃ v, A *ᵥ v = Z *ᵥ Pi.single i 1 :=
    hs (show Z *ᵥ Pi.single i 1 ∈ LinearMap.range Z.mulVecLin from ⟨_,rfl⟩)
  choose v h using hv
  refine ⟨Matrix.of (fun i j => v j i),?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  have hv' : (Matrix.of (fun i j => v j i)) *ᵥ Pi.single i 1 = v i := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hv']
  exact (h i).symm

omit [DecidableEq I] in
theorem winFace_tensor {A Z : Sq I}
    (hs : LinearMap.range Z.mulVecLin ≤ LinearMap.range A.mulVecLin) (n : ℕ) :
    LinearMap.range (tensorPowerMat Z n).mulVecLin ≤
      LinearMap.range (tensorPowerMat A n).mulVecLin := by
  obtain ⟨R,rfl⟩ := winFace_factor hs
  rw [← tensorPowerMat_mul]
  rintro _ ⟨v,rfl⟩
  exact ⟨tensorPowerMat R n *ᵥ v, Matrix.mulVec_mulVec _ _ _⟩

theorem winFace_blocks (hx : ∀ i, IsQuantumState (X i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) (n : ℕ) :
    Nonempty (WinFace (fun i => tensorPowerMat (X i) n)) :=
  winFace_exists (fun i => tensorPowerMat_isQuantumState (hx i) n) (winFace_tensor hs n)

end QuantumCommon
