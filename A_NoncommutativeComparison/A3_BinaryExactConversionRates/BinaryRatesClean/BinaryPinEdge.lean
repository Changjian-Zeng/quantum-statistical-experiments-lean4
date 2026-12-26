import BinaryPinSupply
import EdgeLimit
import BothMeshes
import LimitTransport
import PairPinSupply

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

theorem bound_limits {X Y : Packet (Fin 2)} (hx : N (tag X)) (hy : N (tag Y))
    (a : fcLimit X.val Y.val {0} = 0) (b : fcLimit X.val Y.val {1} = 0)
    (i j : Fin 2) (c : ℝ) (v : Bound i j c (tag X)) : Bound i j c (tag Y) := by
  have p := (normal_tag X).mp hx
  have q := (normal_tag Y).mp hy
  rw [bound_tag] at v ⊢
  have r := (Complex.nonneg_iff.mp (Matrix.le_iff.mp v).trace_nonneg).1
  rw [trace_sub,trace_smul,(p i).2,(p j).2,Complex.real_smul,mul_one,
    Complex.sub_re,Complex.ofReal_re,Complex.one_re] at r
  have le := sub_nonneg.mp r
  have cp := one_pos.trans_le le
  by_cases eq : i = j
  · subst j
    simpa only [one_smul] using smul_le_smul_of_nonneg_right le (Y.hp i).posSemidef.nonneg
  rw [← exp_log cp] at v
  rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have z := edge_limit (reverse_state p) (reverse_state q)
      (full_range (Y.hp 0) (Y.hp 1)).le v
    rw [reverse_limit,a,add_zero,exp_log cp] at z
    exact z
  · have z := edge_limit p q (full_range (Y.hp 1) (Y.hp 0)).le v
    rwa [b,add_zero,exp_log cp] at z

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.bound_limits
