import QuantumDivergenceIdentification.PairOperator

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

variable (a : L → Fin 2) (s : L → ℝ)

def positiveOps (l : L) := invert (atom (a l) (s l))

def anchoredOps : Option L → Operator
  | none => atom 0 (-1)
  | some i => sandwich (atom 0 (-1)) (atom 1 (s i))

theorem positive_inputs (x : Rows) :
    inputs (positiveOps a s) (framed x) = plusInput (sample (chart x) x.state a s) := by
  unfold inputs packetOf plusInput sample
  congr 1
  exact funext fun i => (sample_plus (chart x) x.state a s i).symm

theorem anchored_inputs (x : Rows) :
    inputs (anchoredOps s) (framed x) = anchorInput (chart x) x.state s := by
  unfold inputs packetOf anchorInput
  congr 1
  funext i
  cases i <;> rfl

variable [DecidableEq L] (b : L)
def negativeOps (i : L) :=
  if i = b then atom (a b) (s b) else sandwich (atom (a b) (s b)) (positiveOps a s i)

theorem negative_inputs (x : Rows) :
    inputs (negativeOps a s b) (framed x) = minusInput b (sample (chart x) x.state a s) := by
  unfold inputs minusInput packetOf sample
  congr 1
  funext i
  by_cases h : i = b
  · subst i
    rw [negativeOps,ite_eq_left rfl]
    exact (sample_minus_base (chart x) x.state a s b).symm
  · rw [negativeOps,ite_eq_right h]
    exact (sample_minus_other (chart x) x.state a s b h).symm

variable [Fintype L]
theorem negative_weight (j : PhaseLabel L) :
    (read (negativeOps a s b) j).weight = -s b + ∑ l ∈ Finset.univ.erase b, s l * freq j l := by
  change (∑ l, (negativeOps a s b l).weight * freq j l) = _
  have h (l) : (negativeOps a s b l).weight * freq j l =
      -s b * freq j l + (if l = b then 0 else s l * freq j l) := by
    by_cases e : l = b <;> simp [negativeOps,e,atom,positiveOps,sandwich,invert,add_mul]
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,freq_total,mul_one]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  simp only [ite_true,zero_add]
  exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)

end QuantumDivergenceIdentification
