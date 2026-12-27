import NxFrame

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O R : Type} [Fintype D] [Fintype I] [Fintype O] [Fintype R]
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq R]


omit [DecidableEq U] in
theorem frame_tensor (V : Matrix D U ℂ) (F : Fin m → Sq (D × D))
    (R : Matrix (O × O) (I × I) ℂ) (A : Fin m → Sq U) (P : Sq I) :
    ActionMap (ExtendSlots (RebaseSlot V) (SuperTensor F R)) (FloorTensor A P) =
      (FrameMat m O V)ᴴ * ActionMap (SuperTensor F R)
        (FrameMat m I V * FloorTensor A P * (FrameMat m I V)ᴴ) * FrameMat m O V := by
  rw [extend_tensor,frame_conj,action_tensor,action_tensor,frame_star]
  conv_rhs =>
    arg 2
    rw [← conjTranspose_conjTranspose V,← frame_star]
  rw [frame_conj]
  simp only [rebase_apply,conjTranspose_conjTranspose]

theorem frame_simple (V : Matrix D U ℂ) (F : Fin m → Sq (D × D))
    (R : Matrix (O × O) (I × I) ℂ) (Z : Sq (Space m U I)) :
    ActionMap (ExtendSlots (RebaseSlot V) (SuperTensor F R)) Z =
      (FrameMat m O V)ᴴ * ActionMap (SuperTensor F R)
        (FrameMat m I V * Z * (FrameMat m I V)ᴴ) * FrameMat m O V := by
  rw [← unit_expansion Z]
  simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [space_unit_tensor,frame_tensor]

theorem frame_rebase (V : Matrix D U ℂ) (A : Super m D I O) (Z : Sq (Space m U I)) :
    ActionMap (ExtendSlots (RebaseSlot V) A) Z =
      (FrameMat m O V)ᴴ * ActionMap A
        (FrameMat m I V * Z * (FrameMat m I V)ᴴ) * FrameMat m O V := by
  let L := ExtendMap m I O (RebaseSlot V)
  have he (a : Atom m D I O) :
      ActionMap (L (AtomMat a)) Z = (FrameMat m O V)ᴴ *
        ActionMap (AtomMat a) (FrameMat m I V * Z * (FrameMat m I V)ᴴ) * FrameMat m O V :=
    frame_simple V (fun i => LetterMat (a.1 i)) (single a.2.1 a.2.2 1) Z
  change ActionMap (L A) Z = _
  rw [← basis_atom_sum A,map_sum,action_sum_super,action_sum_super]
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,action_smul_super,action_smul_super,Matrix.mul_smul,Matrix.smul_mul,he]

end NoncommutingTargetRates
