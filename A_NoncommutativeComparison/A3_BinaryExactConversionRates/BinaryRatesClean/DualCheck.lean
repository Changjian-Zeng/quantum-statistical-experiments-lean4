import ChoiPair
import LeftHermitian
import TraceImage

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

open scoped Kronecker Matrix.Norms.L2Operator

def Reject (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ) : Prop :=
  ∃ (T : Fin 2 → Sq O) (H : Sq I), (∀ i, (T i).PosSemidef) ∧ H.IsHermitian ∧
    (testSum Z p T - H ⊗ₖ (1 : Sq O)).PosSemidef ∧ score T B < H.trace.re

theorem reject_sound {p : Fin 2 → ℝ} (r : Reject Z B p) : ¬ FcFits Z B p := by
  rintro f
  obtain ⟨T,H,ht,_,d,g⟩ := r
  obtain ⟨_,⟨C,hc,rfl⟩,e,v⟩ := (joint_iff Z B p).mp f
  have w : leftSum C = 1 := sub_eq_zero.mp e
  have h := mul_trace_nn d hc.1
  rw [sub_mul, trace_sub, Complex.sub_re, sum_trace, left_trace, w, mul_one] at h
  apply g.not_ge
  refine (sub_nonneg.mp h).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact mul_trace_mono (ht i) (sub_nonpos.mp (v i))

end ArcOrder
#print axioms ArcOrder.Reject
#print axioms ArcOrder.reject_sound
