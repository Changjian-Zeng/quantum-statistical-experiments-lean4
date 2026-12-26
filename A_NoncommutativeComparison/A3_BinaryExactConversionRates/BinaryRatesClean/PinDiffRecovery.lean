import PinDiffRemainder
import PinTablePower

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

def DiffRecovery (w : L → ℝ) (Y : Packet (Option L)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (z : ℝ≥0) (hz : 0 < z) (_ : (z:ℝ) ≤ η)
          (P Q : Sq (Fin n → Y.D)) (_ : P.PosDef) (_ : Q.PosDef)
          (_ : P + Q = tensorPowerMat (Y.val none) n)
          (Φ : CPTPMap (Fin n → Y.D) ((Fin n → Y.D) ⊕ Unit)),
          Φ.apply σ = fromBlocks P 0 0 ((z:ℝ) • (1:Sq Unit)) ∧
          ∀ i, Full Φ (tensorPowerMat (Y.val (some i)) n)
            (fromBlocks (tensorPowerMat (Y.val (some i)) n) 0 0
              ((diffFlag w hz (C*n)).val (some i))) (w i) (η*n)

theorem diff_trace {I : Type} [Fintype I] [DecidableEq I]
    {σ P Q B : Sq I} {z : ℝ}
    (h : IsQuantumState σ) (t : B.trace = 1) (e : P + Q = B)
    (Φ : CPTPMap I (I ⊕ Unit)) (p : Φ.apply σ = fromBlocks P 0 0 (z • (1:Sq Unit))) :
    Q.trace = (z:ℂ) := by
  have q := Φ.apply_trace σ
  have k : (fromBlocks P 0 0 (z • (1:Sq Unit))).trace = P.trace + (z:ℂ) := by
    simp [Matrix.trace,Fintype.sum_sum_type,Complex.real_smul]
  rw [p,k,h.2] at q
  rw [← e,Matrix.trace_add] at t
  exact add_left_cancel (t.trans q.symm)

namespace PinDifferential
variable {hw : OpenPowers w} (d : PinDifferential hw)

theorem read_flag {z : ℝ≥0} (hz : 0 < z) (t : ℝ) :
    d.read (diffFlag w hz t) = (z:ℝ) * t := by
  rw [diffFlag,d.read_scale,d.read_shift]

theorem read_residual (hy : (Y.val none).trace = 1)
    {P Q : Sq Y.D} (a : P.PosDef) (b : Q.PosDef) (e : P + Q = Y.val none)
    {z : ℝ≥0} (hz : 0 < z) (p : Pins w (diffFlag w hz (-t)) (diffAnchor Y b)) :
    d.read (diffAnchor Y a) ≤ d.read Y + log 2 + z * t := by
  have c := d.compare (diff_weights hw Y a b e)
  have m := d.compare p
  rw [d.read_sum,d.read_shifted,hy,Complex.one_re,mul_one] at c
  rw [d.read_flag] at m
  linarith only [m,c]

theorem read_output (hx : (X.val none).trace = 1)
    {P : Sq Y.D} (a : P.PosDef) {z : ℝ≥0} (hz : 0 < z) (C : ℝ)
    (Φ : CPTPMap X.D (Y.D ⊕ Unit))
    (e : Φ.apply (X.val none) = fromBlocks P 0 0 ((z:ℝ) • (1:Sq Unit)))
    (f : ∀ i, Full Φ (X.val (some i))
      (fromBlocks (Y.val (some i)) 0 0 ((diffFlag w hz C).val (some i))) (w i) t) :
    d.read X ≤ d.read (diffAnchor Y a) + z * C + t := by
  let U := (diffAnchor Y a).sum (diffFlag w hz C)
  have eq : Φ.apply (X.val none) = U.val none := e
  have h := d.channel (X:=X) (Y:=U) Φ eq f
  have v : (U.val none).trace = 1 := by
    rw [← eq]
    exact (Φ.apply_trace _).trans hx
  rw [v,Complex.one_re,mul_one] at h
  unfold U at h
  rwa [d.read_sum,d.read_flag] at h

end PinDifferential

end PinnedRates
#print axioms PinnedRates.DiffRecovery
#print axioms PinnedRates.diff_trace
#print axioms PinnedRates.PinDifferential.read_flag
#print axioms PinnedRates.PinDifferential.read_residual
#print axioms PinnedRates.PinDifferential.read_output