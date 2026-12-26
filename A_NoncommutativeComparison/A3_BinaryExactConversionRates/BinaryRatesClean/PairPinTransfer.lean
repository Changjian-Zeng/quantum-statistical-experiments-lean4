import PairPinReturn
import PairPinResidual
import FaithfulPair
import BothMeshes
import QuantumCommon.FcOperational

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

open AnchorLift Real
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem anchor_needed (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (a : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (b : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (h : FcAtLeastOne Z Y) : fcLimit Z Y {1} = 0 := by
  have finite := fcAt_one_of_range hz hy b
  obtain ⟨t,u⟩ := fcAt_one_of_range fcSample_unit hz a
  have tp : 0 < t+1 := by linarith [u.1]
  have up := fcAt_mono fcSample_unit u (show t ≤ t+1 by linarith)
  by_contra ne
  have hp := lt_of_le_of_ne (fcLimit_spec hz hy finite).2.1 (Ne.symm ne)
  have hi := fcRate_upper hz hy finite tp (by
    intro m k g
    have w := fcSample_converse hz up g
    exact (div_le_iff₀ tp).mpr ((fcLeast ⟨_,w⟩).2 w)) hp
  have lt : (t+1) / (t+1 + fcLimit Z Y {1}) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨r,hr,ht⟩ := exists_between lt
  exact hr.not_ge (eventual_le_block_bound hi (h r (le_trans (by positivity) hr.le) ht))

theorem both_needed (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (h : FcAtLeastOne Z Y) : fcLimit Z Y {0} = 0 ∧ fcLimit Z Y {1} = 0 := by
  refine ⟨?_,anchor_needed hz hy e.ge f.ge h⟩
  rw [← reverse_limit]
  apply anchor_needed (reverse_state hz) (reverse_state hy) e.le f.le
  rwa [FcAtLeastOne,reverse_blocks]

theorem constant_rate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : Y 0 = Y 1) : FcAtLeastOne Z Y := by
  intro r _ _
  refine ⟨0,fun n _ => ?_⟩
  let m := ⌊r * n⌋₊
  obtain ⟨Φ,t⟩ := constant_state_channel (Fin n → I) _ (fcBlock_state hy m 0)
  refine ⟨Φ,fun i => ?_⟩
  have w := t (fcBlock Z n i)
  rw [(fcBlock_state hz n i).2,one_smul] at w
  exact w.trans (congrArg (fun A => tensorPowerMat A m)
    (show Y 0 = Y i by fin_cases i; rfl; exact e))

theorem trivial_output {X W : Packet (Fin 2)} (hx : ∀ i, IsQuantumState (X.val i))
    (hy : ∀ i, IsQuantumState (W.val i)) (e : tag X = 1)
    (b : fcLimit X.val W.val {1} = 0) : FcAtLeastOne X.val W.val := by
  have u : Exact (Packet.one (Fin 2)).val X.val := (tag_eq.mp e).2
  obtain ⟨Φ,h⟩ := u
  have eq : X.val 1 = X.val 0 := (h 1).symm.trans (h 0)
  have le := edge_limit hx hy (full_range (W.hp 1) (W.hp 0)).le
    (c:=0) (by rw [eq,exp_zero,one_smul])
  rw [b,add_zero,exp_zero,one_smul] at le
  exact constant_rate hx hy (binFlag_equal (hy 1) (hy 0) ((loewnerLE_iff_le _ _).mpr le)).symm

def JointOutput : Prop :=
  ∀ {X Y : Packet (Fin 2)}, N (tag X) → N (tag Y) → tag X ≠ 1 →
    fcLimit X.val Y.val {0} = 0 → fcLimit X.val Y.val {1} = 0 →
    ∀ m : ℕ, ∃ z : Space, z ≠ 0 ∧ Rel (tag X ^ (m+1) * z) (tag Y ^ m * z)

theorem same_support_of_joint (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (joint : JointOutput) :
    FcAtLeastOne Z Y ↔ fcLimit Z Y {0} = 0 ∧ fcLimit Z Y {1} = 0 := by
  refine ⟨both_needed hz hy e f,?_⟩
  obtain ⟨X,hx,pre,back⟩ := faithful_pair hz e
  obtain ⟨W,hw,post,restore⟩ := faithful_pair hy f
  rw [transport_limit pre back post restore,transport_limit pre back post restore]
  rintro ⟨a,b⟩
  have good : FcAtLeastOne X.val W.val := by
    rcases eq_or_ne (tag X) 1 with u|ne
    · exact trivial_output hx hw u b
    have x := (normal_tag X).mpr hx
    have w := (normal_tag W).mpr hw
    exact returned_rate x w ne (fun m _ => joint x w ne a b m)
  intro r hr lt
  obtain ⟨n,t⟩ := good r hr lt
  exact ⟨n,fun m hm => exact_trans (exact_power pre m)
    (exact_trans (t m hm) (exact_power restore _))⟩

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.anchor_needed
#print axioms PinnedRates.Faithful.both_needed
#print axioms PinnedRates.Faithful.constant_rate
#print axioms PinnedRates.Faithful.trivial_output
#print axioms PinnedRates.Faithful.JointOutput
#print axioms PinnedRates.Faithful.same_support_of_joint