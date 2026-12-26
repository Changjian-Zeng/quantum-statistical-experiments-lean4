import QuantumCommon.FcOneJoin
import QuantumCommon.BinChannelPost
import QuantumCommon.Reuse

/-! Coherent side information is available to either continuation. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 1800000

variable {I J K U V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Orthogonal sectors may have unrelated dimensions. -/
theorem jdAct_split (A : Sq J) (B : Sq K) :
    fromBlocks A 0 0 B =
      fcLeft J K * A * (fcLeft J K)ᴴ + fcRight J K * B * (fcRight J K)ᴴ := by
  unfold fcLeft fcRight
  rw [fromRows_mul, fromRows_mul (0 : Matrix J K ℂ),
    conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp

theorem jdAct_left (A : Sq J) (B : Sq K) :
    (fcLeft J K)ᴴ * fromBlocks A 0 0 B * fcLeft J K = A := by
  rw [jdAct_split, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fcLeft_iso,
    ← Matrix.mul_assoc _ (fcRight _ _ * _), ← Matrix.mul_assoc _ (fcRight _ _),
    fcLeft_right, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.one_mul,
    Matrix.mul_assoc, fcLeft_iso, Matrix.mul_one]

theorem jdAct_right (A : Sq J) (B : Sq K) :
    (fcRight J K)ᴴ * fromBlocks A 0 0 B * fcRight J K = B := by
  rw [jdAct_split, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fcRight_left,
    Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    fcRight_iso, Matrix.one_mul, Matrix.mul_assoc, fcRight_iso, Matrix.mul_one]

/-- The continuation works for all diagonal blocks and all side matrices at once. -/
theorem jdAct_join (S : CPTPMap (J × U) V) (F : CPTPMap (K × U) V) :
    ∃ L : CPTPMap ((J ⊕ K) × U) V, ∀ (A : Sq J) (B : Sq K) (D : Sq U),
      L.apply (fromBlocks A 0 0 B ⊗ₖ D) = S.apply (A ⊗ₖ D) + F.apply (B ⊗ₖ D) := by
  let P := (fcLeft J K)ᴴ ⊗ₖ (1 : Sq U)
  let Q := (fcRight J K)ᴴ ⊗ₖ (1 : Sq U)
  have ht : (binChannel_branch S P).krausSum + (binChannel_branch F Q).krausSum = 1 := by
    rw [binChannel_branch_sum, binChannel_branch_sum]
    simp only [P, Q, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
    rw [← add_kronecker, fcLeft_add_right, one_kronecker_one]
  obtain ⟨L,hL⟩ := merge_cp_branches _ _ ht
  refine ⟨L, fun A B D => ?_⟩
  rw [hL, binChannel_branch_apply, binChannel_branch_apply]
  simp only [P, Q, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, jdAct_left, jdAct_right]

variable {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {R : Fin 2 → Sq K}
  {p : Fin 2 → ℝ} {W : Fin 2 → Sq U} {T : Fin 2 → Sq V}

/-- The same labelled input, the same side experiment, and the same target in both
    branches. Neither probability needs to be inverted. -/
theorem jdAct
    (h : Exact Z (fun i => fromBlocks ((p i : ℂ) • Y i) 0 0 (((1-p i : ℝ) : ℂ) • R i)))
    (hs : Exact (fun i => Y i ⊗ₖ W i) T)
    (hf : Exact (fun i => R i ⊗ₖ W i) T) :
    Exact (fun i => Z i ⊗ₖ W i) T := by
  obtain ⟨S,hS⟩ := hs
  obtain ⟨F,hF⟩ := hf
  obtain ⟨L,hL⟩ := jdAct_join S F
  refine exact_trans (exact_kron h (exact_id W)) ⟨L, fun i => ?_⟩
  rw [hL, smul_kronecker, smul_kronecker, S.apply_smul, F.apply_smul, hS, hF, ← add_smul,
    ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

end QuantumCommon
