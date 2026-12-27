import TangentOutput
import TangentControl

noncomputable section
namespace PacketSystems
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates OrderFamily
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2100000

variable {L : Type} {b : L} {Z Y : States L} {η : ℝ}

variable {D : Packet L → ℝ}

theorem tangent_equal (r : Tangent b D) (e : mass Z = mass Y) :
    D Z.val.val = D Y.val.val := by
  obtain ⟨h,k⟩ := (state_eq (X := Z.val) (Y := Y.val)).mp e
  exact le_antisymm (r.mono _ _ h) (r.mono _ _ k)

theorem tangent_many (r : Tangent b D) (Y : States L) (n : ℕ) :
    D (many Y n).val.val = n * D Y.val.val := by
  induction n with
  | zero =>
    have h : mass (many Y 0) = mass (pureUnit L) := by
      rw [mass_many,pow_zero]
      rfl
    rw [tangent_equal r h]
    have e : scalarInput (fun _ : L => 0) = (pureUnit L).val.val := by
      change scalarInput _ = Packet.one L
      unfold Packet.one scalarInput packetOf
      congr 1
      simp
    rw [← e,r.common]
    simp
  | succ n ih =>
    have h : mass (many Y (n+1)) = mass (pair (many Y n) Y) := by
      change _ = mass (many Y n) * mass Y
      rw [mass_many,mass_many,pow_succ]
    rw [tangent_equal r h]
    change D ((many Y n).val.val.prod Y.val.val) = _
    have e : rowTrace b (many Y n).val.val = 1 := congrArg Complex.re ((many Y n).property b)
    have v : rowTrace b Y.val.val = 1 := congrArg Complex.re (Y.property b)
    rw [r.mul,ih,e,v,Nat.cast_succ]
    ring

theorem tangent_bound [Finite L] (Y : States L) (b : L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ i, (many Y n).val.val.val b ≤
      exp (M*n) • (many Y n).val.val.val i := by
  obtain ⟨v,hv⟩ := Finite.bddAbove_range
    (fun i => ((Y.val.val.val i)⁻¹ * Y.val.val.val b).trace.re)
  let M := max 0 v
  have hm : 0 ≤ M := le_max_left _ _
  refine ⟨M,hm,fun n i => ?_⟩
  have le := (RayForms.trace_dominate (Y.val.val.hp b).posSemidef (Y.val.val.hp i)).2
  have e : ((Y.val.val.val i)⁻¹ * Y.val.val.val b).trace.re ≤ exp M :=
    (hv ⟨i,rfl⟩).trans ((le_max_right _ _).trans (by linarith [add_one_le_exp M]))
  have z := diff_tensor_le (Y.val.val.hp b).posSemidef
    (le.trans (smul_le_smul_of_nonneg_right e (Y.val.val.hp i).posSemidef.nonneg)) n
  rw [diff_tensor_scale,← exp_nat_mul,mul_comm] at z
  exact z

end PacketSystems
