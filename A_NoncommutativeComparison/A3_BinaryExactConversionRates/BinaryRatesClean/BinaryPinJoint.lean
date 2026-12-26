import PairPinClosure
import SinglePinJoint

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon BlockDiagMemory QCert WordFixed AnchorLift
open JointGrid (Packet Full OpenPowers)
open CatalystCenterPetz (asymptoticRateOf)
open scoped MatrixOrder ComplexOrder Kronecker ENNReal
set_option maxHeartbeats 1800000

theorem physical_anchor {L : Type} [Finite L] {w : L → ℝ}
    (hw : OpenPowers w) (wp : ∃ i, 0 < w i)
    {X Y : Packet (Option L)} (hx : (X.val none).trace.re = 1)
    (hy : (Y.val none).trace.re = 1) {r t : ℝ}
    (test : r ∈ upperBounds (pinSlopes hw X Y)) (lt : r < t) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (H : Sq J) (M : L → Sq J) (Φ : CPTPMap (X.D × J) (Y.D × J)),
      H.PosDef ∧ IsQuantumState H ∧ (∀ i, (M i).PosDef) ∧
      Φ.apply (X.val none ⊗ₖ H) = Y.val none ⊗ₖ H ∧
      ∀ i, Full Φ (X.val (some i) ⊗ₖ M i) (Y.val (some i) ⊗ₖ M i) (w i) t := by
  obtain ⟨J,f,d,n,H,M,Φ,h,p,q,s⟩ := pin_auxiliary hw wp hx hy test lt
  obtain ⟨A,ha,st,e⟩ := normalize_aux h q
  exact ⟨J,f,d,n,A,M,Φ,ha,st,p,e,s⟩

theorem physical_pair {X Y : Packet (Fin 2)}
    (hx : ∀ i, IsQuantumState (X.val i)) (hy : ∀ i, IsQuantumState (Y.val i))
    (ne : X.val 0 ≠ X.val 1) (a : fcLimit X.val Y.val {0} = 0)
    (b : fcLimit X.val Y.val {1} = 0) (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (H : Fin 2 → Sq J) (k : ℕ)
      (Φ : CPTPMap ((Fin (m+1) → X.D) × J) ((Fin m → Y.D) × J)),
      (∀ i, (H i).PosDef ∧ IsQuantumState (H i)) ∧ Exact (fcBlock X.val k) H ∧
      ∀ i, Φ.apply (tensorPowerMat (X.val i) (m+1) ⊗ₖ H i) =
        tensorPowerMat (Y.val i) m ⊗ₖ H i := by
  have p := (Faithful.normal_tag X).mpr hx
  have q := (Faithful.normal_tag Y).mpr hy
  have u : Faithful.tag X ≠ 1 := by
    intro e
    have h : Exact (Packet.one (Fin 2)).val X.val := (Faithful.tag_eq.mp e).2
    obtain ⟨Ψ,t⟩ := h
    exact ne ((t 0).symm.trans (t 1))
  obtain ⟨z,n,h⟩ := TwinPin.pair_joint p q u a b m
  obtain ⟨C,k,hc,f,Φ,g⟩ := Faithful.returned_block p u n h
  have nc : Nonempty C.D := Faithful.tag_nonempty (by
    intro eq
    have v := (Faithful.normal_tag C).mpr hc 0
    rw [eq,map_zero] at v
    exact zero_ne_one v)
  exact ⟨C.D,C.fd,C.dd,nc,C.val,k,Φ,fun i => ⟨C.hp i,hc i⟩,f,g⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y) (u' : Charts (reverseRows Z)) (v' : Charts (reverseRows Y))
include hz hy e f

theorem joint_criterion : PinCriterion Z Y :=
  fun a b _ _ => Faithful.same_support (fcBlock_state hz a) (fcBlock_state hy b)
    (pin_range_block e a) (pin_range_block f b)

theorem joint_rate (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) =
      min (gridValue hz hy u v k₀)
        (gridValue (reverse_state hz) (reverse_state hy) u' v' k₀) :=
  single_pin_joint_rate hz hy e f u v u' v' k₀ (joint_criterion hz hy e f)

theorem joint_strict (k₀ : ℕ) (R : ℝ) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z Y) r) ↔
      GridBound hz hy u v k₀ R ∧
      GridBound (reverse_state hz) (reverse_state hy) u' v' k₀ R :=
  single_pin_joint_iff hz hy e f u v u' v' k₀ (joint_criterion hz hy e f)

end PinnedRates
#print axioms PinnedRates.Faithful.Register
#print axioms PinnedRates.physical_anchor
#print axioms PinnedRates.physical_pair
#print axioms PinnedRates.joint_criterion
#print axioms PinnedRates.joint_rate
#print axioms PinnedRates.joint_strict
