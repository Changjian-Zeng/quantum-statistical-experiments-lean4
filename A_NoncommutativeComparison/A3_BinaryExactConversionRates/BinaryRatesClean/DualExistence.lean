import DualCheck
import JointSeparate
import TraceFloor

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

theorem reject_complete (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {p : Fin 2 → ℝ} (e : ¬ FcFits Z B p) : Reject Z B p := by
  have : Nonempty I := by
    by_contra! w
    have a := (hz 0).2
    simp [Matrix.trace] at a
  rw [joint_iff] at e
  obtain ⟨g,f,u,v⟩ := (joint_separate (joint_compact Z B p) (joint_convex Z B p)).mp e
  obtain ⟨A,ha,ea⟩ := hermitian_functional g
  obtain ⟨T,ht,et⟩ := trace_functional f u
  let M := A ⊗ₖ (1 : Sq O) + testSum Z p T
  have hm : M.IsHermitian := (kronecker_hermitian ha isHermitian_one).add
    (sum_hermitian (fun i => (hz i).1) p ht)
  have w : ∀ C ∈ traceDomain I O, A.trace.re + score T B < (M * C).trace.re := by
    intro C hc
    have a : 0 < g (leftSum C - 1) +
        f (fun i => ((p i:ℂ) • linearOfChoi C (Z i)) - B i) := v _ ⟨C,hc,rfl⟩
    have b (i) : (((p i:ℂ) • linearOfChoi C (Z i)) - B i).IsHermitian :=
      ((output_hermitian hc.1 (hz i).1).smul (by simp [IsSelfAdjoint])).sub (hy i).1.1
    rw [ea _ ((left_hermitian hc.1).sub isHermitian_one), et _ b] at a
    apply sub_pos.mp
    unfold M
    rw [← joint_score]
    exact a
  obtain ⟨x,hx,px⟩ := trace_floor hm Fintype.card_pos w
  refine ⟨T,(x:ℂ) • (1 : Sq I) - A,ht,
    (isHermitian_one.smul (by simp [IsSelfAdjoint])).sub ha,?_,?_⟩
  · have q : ((x:ℂ) • (1 : Sq I) - A) ⊗ₖ (1 : Sq O) =
        (x:ℂ) • (1 : Sq (I × O)) - A ⊗ₖ (1 : Sq O) := by
      rw [← one_kronecker_one, ← smul_kronecker]
      ext ⟨a,i⟩ ⟨b,j⟩
      simp only [kronecker_apply, Matrix.sub_apply, sub_mul]
    rw [q, sub_sub_eq_add_sub, add_comm]
    exact px
  · rw [trace_sub, trace_smul, trace_one, smul_eq_mul, Complex.sub_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,zero_mul,
      sub_zero]
    linarith

theorem reject_iff (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (p : Fin 2 → ℝ) : Reject Z B p ↔ ¬ FcFits Z B p :=
  ⟨reject_sound, reject_complete hz hy⟩

end ArcOrder
#print axioms ArcOrder.reject_complete
#print axioms ArcOrder.reject_iff
