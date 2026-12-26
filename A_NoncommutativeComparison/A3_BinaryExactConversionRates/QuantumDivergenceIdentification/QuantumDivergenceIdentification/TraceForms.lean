import QuantumDivergenceIdentification.Samples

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

variable [Fintype L] (a : L → Fin 2) (s : L → ℝ)

def positiveRead (j k : PhaseLabel (Option L)) (x : Rows) : ℝ :=
  -log (traceValue (directPair j k) (tableOrder s j k)
    (plusInput (sample (chart x) x.state a s)))

theorem positive_read (j k : PhaseLabel (Option L)) (h : 0 < tableOrder s j k) :
    OrdinaryReading (positiveRead a s j k) :=
  paired_reading (positiveOps a s) j k s (fun _ => neg_neg _) _ (positive_inputs a s) h

def upperRead (j k : PhaseLabel (Option (Option L))) (x : Rows) : ℝ :=
  log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
    (anchorInput (chart x) x.state s))

theorem upper_read (j k : PhaseLabel (Option (Option L))) (h : 0 < tableOrder (anchorWeight s) j k) :
    OrdinaryReading (-(upperRead s j k)) := by
  exact paired_reading (anchoredOps s) j k (anchorWeight s)
    (fun i => by cases i <;> simp [anchoredOps,atom,sandwich,anchorWeight,sub_eq_add_neg])
    _ (anchored_inputs s) h

variable [DecidableEq L] (b : L) (i : PhaseLabel L)
def negativeRead (x : Rows) : ℝ :=
  -log (traceValue (directRead i) (singleOrder b s (freq i))
    (minusInput b (sample (chart x) x.state a s)))

theorem negative_read (hb : s b < 0) (h : ∀ l, l ≠ b → 0 < s l) :
    OrdinaryReading (negativeRead a s b i) := by
  apply ordinary_eval (read (negativeOps a s b) i) (singleOrder b s (freq i))
  · have p := single_order_pos hb h (freq_nn i)
    rw [negative_weight,singleOrder]
    exact mul_inv_cancel₀ (inv_pos.mp p).ne'
  · intro x
    change _ = -log (traceValue (directRead i) (singleOrder b s (freq i))
      (inputs (negativeOps a s b) (framed x)))
    rw [negative_inputs]
    rfl

theorem neg_law {u : Rows} (m : HasMeet u.val) {f : Rows → ℝ} (h : OrdinaryReading (-f)) :
    LogReading u f := by
  obtain ⟨Q,b,n,e,t,r⟩ := h
  refine ⟨1,Q,one_ne_zero,b,fun x hx => ⟨n _ (hx.2.2.2.1 m),?_⟩,
    fun x y _ _ => t x y,fun x y _ _ => r x y⟩
  simpa using e x

end QuantumDivergenceIdentification
