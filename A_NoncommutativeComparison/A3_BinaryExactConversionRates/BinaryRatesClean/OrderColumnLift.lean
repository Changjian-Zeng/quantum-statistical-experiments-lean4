import OrderFrameTrace
import TensorSample
import WeightedLinks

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

open Real
variable {L : Type} [Fintype L] {n : ℕ}

theorem frame_preserve (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (v : Charts (WordFixed.compressed Z n))
    {M : Sq (Fin n → u.F)} {N : Sq v.F}
    (f : ∀ (R : Matrix (Fin n → I) (PairClass I n) ℂ) (m : ℝ), 0 < m →
      (∀ i, fcBlock Z n i * R = (m:ℂ) • (R * WordFixed.compressed Z n i)) →
      M * meetColumn u v R = m • (meetColumn u v R * N)) :
    M.trace = N.trace := by
  obtain ⟨D,g,m,R,p,l,r,e⟩ := word_frame Z n
  have h (j : D) : rect u.H n * (rect u.H n)ᴴ * R j = R j * (v.H * v.Hᴴ) := by
    rw [rect_star,rect_mul]
    exact scaled_meet hz ((word_exact Z n).2.2 hz) u v (p j) (e j)
  exact matrix_trace p (column_normalize l v.hi h) (column_reverse u v r h)
    (fun j => f (R j) (m j) (p j) (e j))

theorem inv_weighted {M : Sq I} {N : Sq O} {R : Matrix I O ℂ}
    (a : M.PosDef) (b : N.PosDef) {z : ℝ} (e : M * R = exp (-z) • (R * N)) :
    M⁻¹ * R = exp z • (R * N⁻¹) := by
  have t := congrArg (fun A => exp z • (M⁻¹ * A * N⁻¹)) e
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp a.isUnit),Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul,
    Matrix.mul_assoc _ _ N⁻¹, Matrix.mul_assoc _ N, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp b.isUnit),
    Matrix.mul_one] at t
  exact t.symm

theorem tensor_form (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) (s : ℝ) (n : ℕ) :
    (blockChart u n).form i s = tensorPowerMat (u.form i s) n := by
  have e : CFC.sqrt ((blockChart u n).form i s) = tensorPowerMat (CFC.sqrt (u.form i s)) n := by
    rw [(blockChart u n).form_restore (fcBlock_state hz n)]
    exact u.root_tensor hz n i s
  have t := congrArg (fun A : Sq (Fin n → u.F) => A * A) e
  change CFC.sqrt ((blockChart u n).form i s) * CFC.sqrt ((blockChart u n).form i s) = _ at t
  rw [CFC.sqrt_mul_sqrt_self _ (chart_definite (blockChart u n) (fcBlock_state hz n) i s).posSemidef.nonneg,
    tensorPowerMat_mul, CFC.sqrt_mul_sqrt_self _ (chart_definite u hz i s).posSemidef.nonneg] at t
  exact t

end ArcOrder
#print axioms ArcOrder.frame_preserve
#print axioms ArcOrder.inv_weighted
#print axioms ArcOrder.tensor_form
