import QuantumDivergenceIdentification.Readings

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000
open SlopeForms SingleSign TargetForms DiskForms ArcForms
variable {L : Type}

def extendedOps (f : L → Operator) : Option L → Operator
  | none => identity
  | some l => f l

variable [Fintype L] (f : L → Operator) (j k : PhaseLabel (Option L))

def pairOp := sandwich (read (extendedOps f) k) (read (extendedOps f) (reflect j))

theorem pair_weight :
    (pairOp f j k).weight = ∑ l, (f l).weight * marginal j k l := by
  simp [pairOp,sandwich,read,Fintype.sum_option,extendedOps,identity,freq_reflect,
    marginal,mul_add,Finset.sum_add_distrib,add_comm]

theorem extended_read (x : Frame) :
    (read (extendedOps f) j).val x = directRead j (withIdentity (inputs f x)) := by
  change directRead j (inputs (extendedOps f) x) = _
  rw [direct_eq,direct_eq]
  exact read_reindex (reflect j) (inputs (extendedOps f) x) (withIdentity (inputs f x)) (Equiv.refl x.D) (fun l => by cases l <;> rfl)

theorem pair_eval (q : ℝ) (x : Frame) :
    evaluate (pairOp f j k) q x = traceValue (directPair j k) q (inputs f x) := by
  unfold evaluate pairOp sandwich
  dsimp only
  rw [extended_read,extended_read]
  rfl

theorem paired_reading (s : L → ℝ) (w : ∀ i, (f i).weight = s i)
    (g : Rows → Packet L) (e : ∀ x, inputs f (framed x) = g x)
    (p : 0 < tableOrder s j k) :
    OrdinaryReading (fun x => -log (traceValue (directPair j k) (tableOrder s j k) (g x))) := by
  apply ordinary_eval (pairOp f j k) (tableOrder s j k)
  · rw [pair_weight]
    simp only [w,tableOrder] at *
    exact mul_inv_cancel₀ (inv_pos.mp p).ne'
  · intro x
    rw [pair_eval,e]

end QuantumDivergenceIdentification
