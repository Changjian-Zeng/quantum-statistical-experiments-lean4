import OrbitDelivery
import QuantumCommon.GapFlags

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1300000

def commonFrame : Matrix (Fin 4) (Fin 2) ℂ := !![1,0; 0,1; 0,0; 0,0]

def flagLine (i : Fin 2) : Space 4 := diagonal (fun j => if j.val = i.val + 2 then 1 else 0)

theorem frame_gram : commonFrameᴴ * commonFrame = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [commonFrame,Fin.sum_univ_succ,Matrix.one_apply]

theorem flag_perpendicular (i : Fin 2) : flagLine i * commonFrame = 0 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [flagLine,diagonal_mul,commonFrame]

theorem disjoint_lines : flagLine 0 * flagLine 1 = 0 := by
  rw [flagLine,flagLine,diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> simp [diagonal_apply]

variable (X : Fin 2 → Space 2)

theorem flag_form (i : Fin 2) :
    gapFlags X i = commonFrame * gapHalf X i * commonFrameᴴ + (1/2 : ℂ) • flagLine i := rfl

theorem frame_intertwines (i : Fin 2) :
    gapFlags X i * commonFrame = commonFrame * gapHalf X i := by
  rw [flag_form,Matrix.add_mul,Matrix.mul_assoc,frame_gram,Matrix.mul_one,
    Matrix.smul_mul,flag_perpendicular,smul_zero,add_zero]

theorem frame_captures : commonFrame * commonFrameᴴ * (gapFlags X 0 * gapFlags X 1) =
    gapFlags X 0 * gapFlags X 1 := by
  have h : commonFrameᴴ * flagLine 0 = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_zero,
      show (flagLine 0)ᴴ = flagLine 0 from by simp [flagLine]]
      using congrArg Matrix.conjTranspose (flag_perpendicular 0)
  have e : flagLine 0 * gapFlags X 1 = 0 := by
    rw [flag_form,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,flag_perpendicular,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_smul,disjoint_lines,smul_zero,zero_add]
  rw [← Matrix.mul_assoc,flag_form X 0,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc commonFrame commonFrameᴴ commonFrame,frame_gram,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_assoc _ commonFrameᴴ (flagLine 0),h,Matrix.mul_zero,smul_zero,
    add_zero,Matrix.add_mul,Matrix.smul_mul,e,smul_zero,add_zero]

theorem flags_upper {n m : ℕ} (hx : ∀ i, IsFaithfulState (X i)) (le : m ≤ n) :
    RankExact (m+1) (LieMemory.copies (gapFlags X) n) (LieMemory.copies (gapFlags X) m) :=
  deliver (X := gapFlags X) (Q := gapHalf X) (gap_flags_state (fun i => (hx i).1) (fun i => (hx i).2))
    (fun i => ((gap_flags_short (fun i => (hx i).1)).1 i).isHermitian)
    commonFrame frame_gram (frame_intertwines X) (frame_captures X) le

end OrbitFlags

#print axioms OrbitFlags.commonFrame
#print axioms OrbitFlags.flagLine
#print axioms OrbitFlags.frame_gram
#print axioms OrbitFlags.flag_perpendicular
#print axioms OrbitFlags.disjoint_lines
#print axioms OrbitFlags.flag_form
#print axioms OrbitFlags.frame_intertwines
#print axioms OrbitFlags.frame_captures
#print axioms OrbitFlags.flags_upper
