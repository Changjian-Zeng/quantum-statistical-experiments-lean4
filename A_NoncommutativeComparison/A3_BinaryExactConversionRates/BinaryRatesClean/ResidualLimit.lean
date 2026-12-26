import ReadingConclusion
import OneNegative
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

def packetOf (X : L → Sq D) (h : ∀ i, (X i).PosDef) : Packet L :=
  ⟨D, X, h⟩

variable [Fintype L] [DecidableEq L] {b : L}

theorem remove_residual (hw : OpenPowers w) (r : Reading w f)
    (hb : 0 < coeff w f b) {X Y Z : Packet L}
    (h : ∀ t : ℝ, Across w X.val (Y.sum (shiftBy w (Pi.single b t) Z)).val) :
    f X ≤ f Y := by
  have lim := (exp_vanish 0 hb).mul_const (f Z)
  have a := (tendsto_const_nhds (x := f Y)).add lim
  rw [zero_mul,add_zero] at a
  apply ge_of_tendsto a
  apply Eventually.of_forall
  intro t
  have e := r.mono (X:=X) (Y:=Y.sum (shiftBy w (Pi.single b t) Z)) (h t)
  rw [r.add,shift_read hw r, line_formula hw r, ← log_expansion hw r,
    single_log] at e
  simpa only [zero_add] using e

def onOthers (b : L) (u : ℝ) (i : L) := if i = b then 0 else u

theorem shrink_shift (hw : OpenPowers w) (r : Reading w f) (b : L) {X Y : Packet L}
    (h : ∀ u : ℝ, 0 < u → f X ≤ f (shiftBy w (onOthers b u) Y)) :
    f X ≤ f Y := by
  let S := ∑ i, onOthers b 1 i * coeff w f i
  have e (u : ℝ) : f (shiftBy w (onOthers b u) Y) = exp (u*S) * f Y := by
    rw [shift_read hw r,line_formula hw r]
    suffices q : ∑ i, onOthers b u i * coeff w f i = u*S by rw [q]
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases a : i = b <;> simp [onOthers,a]
  have a : Tendsto (fun u : ℝ => exp (u*S) * f Y) (𝓝[>] 0) (𝓝 (exp (0*S) * f Y)) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      continuous_const).continuousWithinAt
  rw [zero_mul,exp_zero,one_mul] at a
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← e]
  exact h u hu

end CongruentForms
#print axioms CongruentForms.packetOf
#print axioms CongruentForms.remove_residual
#print axioms CongruentForms.onOthers
#print axioms CongruentForms.shrink_shift
