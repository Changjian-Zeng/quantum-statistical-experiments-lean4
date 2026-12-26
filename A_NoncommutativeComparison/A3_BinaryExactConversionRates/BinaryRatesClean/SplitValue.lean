import SplitData

noncomputable section
namespace TraceStates
open JointGrid CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

theorem Parts.orthogonal (p : Parts X Y Z) : p.uᴴ * p.w = 0 := by
  have e := congrArg (fun H : Sq X.D => p.uᴴ * H * p.w) p.total
  rw [Matrix.mul_add, ← Matrix.mul_assoc p.uᴴ p.u, p.iso, Matrix.one_mul,
    Matrix.add_mul, Matrix.mul_assoc p.uᴴ (p.w * p.wᴴ), Matrix.mul_assoc p.w p.wᴴ,
    p.iso', Matrix.mul_one, Matrix.mul_one] at e
  exact add_eq_left.mp e

theorem Parts.value [Fintype L] (p : Parts X Y Z) (r : Ordinary v g) :
    g X = g Y + g Z := by
  have reverse : p.wᴴ * p.u = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose p.orthogonal
  rw [← r.add]
  symm
  refine r.unitary (Y.sum Z) X (fromCols p.u p.w) ?_ ?_ ?_
  · change (fromCols p.u p.w)ᴴ * fromCols p.u p.w = 1
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      p.iso, p.iso', p.orthogonal, reverse, fromBlocks_one]
  · change fromCols p.u p.w * (fromCols p.u p.w)ᴴ = 1
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, p.total]
  · intro i
    change fromCols p.u p.w * fromBlocks (Y.val i) 0 0 (Z.val i) = X.val i * fromCols p.u p.w
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
      p.first i, p.second i, Matrix.mul_fromCols]

end TraceStates
#print axioms TraceStates.Parts.orthogonal
#print axioms TraceStates.Parts.value
