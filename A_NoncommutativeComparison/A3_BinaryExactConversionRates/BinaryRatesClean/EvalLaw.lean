import ActualMoments
import FormConclusion
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

structure EvalLaw (D : ℝ) (g : Packet L → ℝ) : Prop where
  pos : ∀ X : Packet L, Nonempty X.D → 0 < g X
  empty : ∀ (X : Packet L) [IsEmpty X.D], g X = 0
  add : ∀ X Y, g (X.sum Y) = g X + g Y
  unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 → U*Uᴴ = 1 →
    (∀ i, U * X.val i = Y.val i * U) → g X = g Y
  scale : ∀ (X : Packet L) {t : ℝ} (ht : 0 < t),
    g (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) = t ^ D * g X
  tensor : ∀ (X : Packet L) (n : ℕ), g (X.tensor n) = (g X)^n

theorem eval_parts (p : Parts X Y Z) (r : EvalLaw D g) : g X = g Y + g Z := by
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

theorem eval_ordinary [Fintype L] {c : L → ℝ} (h : Ordinary c g) :
    EvalLaw (∑ i, c i) g where
  pos := h.pos
  empty := fun X _ => ordinary_empty h X
  add := h.add
  unitary := h.unitary
  scale := fun X {_} ht => scale_uniform h X ht
  tensor := ordinary_power h

theorem eval_nonneg (h : EvalLaw D g) (X : Packet L) : 0 ≤ g X := by
  rcases isEmpty_or_nonempty X.D with e|e
  · exact (h.empty X).symm.le
  exact (h.pos X e).le

end PeakForms
#print axioms PeakForms.EvalLaw
#print axioms PeakForms.eval_parts
#print axioms PeakForms.eval_ordinary
#print axioms PeakForms.eval_nonneg
