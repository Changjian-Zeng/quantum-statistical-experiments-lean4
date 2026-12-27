import PinDiffResult
import PinTableJoint
import PinOrdLimitAdjust
import PinRevSpanWord
import RayTraceBound

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {L I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {b : L} {X Y : L → Sq I} {t : ℝ}

theorem transfer_row {M H : Sq I} (hm : M * H = 1)
    {S V : E → Sq I} (e : ∀ j, V j * H = H * S j)
    (v : diffApply V 1 ≤ exp t • (1:Sq I)) :
    diffApply S (M*Mᴴ) ≤ exp t • (M*Mᴴ) := by
  have a : ∀ j, S j * M = M * V j := by
    intro j
    have h := congrArg (fun Z => M * Z * M) (e j)
    rw [Matrix.mul_assoc M (V j * H),Matrix.mul_assoc _ H,mul_eq_one_comm.mp hm,Matrix.mul_one,
      ← Matrix.mul_assoc M H,hm,Matrix.one_mul] at h
    exact h.symm
  have f := (Matrix.le_iff.mp v).mul_mul_conjTranspose_same M
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one] at f
  refine le_trans (le_of_eq ?_) f
  simp only [diffApply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (S j * M),← conjTranspose_mul,a,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem transfer_tensor {B : Sq I} (hb : B.PosDef) (n : ℕ) {S V : E → Sq (Fin n → I)}
    (e : ∀ j, V j * tensorPowerMat (CFC.sqrt B)⁻¹ n =
      tensorPowerMat (CFC.sqrt B)⁻¹ n * S j)
    (v : diffApply V 1 ≤ exp t • (1:Sq (Fin n → I))) :
    diffApply S (tensorPowerMat B n) ≤ exp t • tensorPowerMat B n := by
  have m : tensorPowerMat (CFC.sqrt B) n * tensorPowerMat (CFC.sqrt B)⁻¹ n = 1 := by
    rw [tensorPowerMat_mul,form_root_mul_inv hb,diff_one]
  have d := transfer_row m e v
  rwa [tensorPowerMat_conjTranspose,form_root_self,tensorPowerMat_mul,
    CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg] at d

def inverseRows (b : L) (Y : Packet L) : Packet (Option L) :=
  ⟨Y.D,fun i => i.elim (Y.val b) (fun j => (CFC.sqrt (Y.val j))⁻¹),by
    intro i
    cases i with
    | none => exact Y.hp b
    | some j => exact (form_sqrt_pos (Y.hp j)).inv⟩

theorem inverse_core [Finite L] (Y : Packet L) (b : L)
    (h : (Y.val b).trace = 1) : DiffCore (inverseRows b Y) := by
  let P := inverseRows b Y
  have hP : (P.val none).trace.re = 1 := congrArg Complex.re h
  exact ((StateWindow.diff_word StateWindow.assemble PinOrd.adjust (P.hp none)
    (diff_state P hP)).scaled hP).core

end OrderFamily
