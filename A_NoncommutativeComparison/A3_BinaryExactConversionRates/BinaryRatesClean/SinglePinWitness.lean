import PinnedTests
import AnchorRatio

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

variable {L : Type} {w : L → ℝ}

theorem pin_auxiliary_iff (hw : OpenPowers w) (X Y : Packet (Option L)) (t : ℝ) :
    let _ := packetRing hw
    t ∈ sourceAux (Below w) (shift w) (tag w X) (tag w Y) ↔
      PinnedAux (X.val none) (Y.val none) (fun i => X.val (some i))
        (fun i => Y.val (some i)) w t := by
  intro inst
  constructor
  · rintro ⟨z, nz, h⟩
    obtain ⟨A,rfl⟩ := tag_surj w z
    have g : Below w (tag w (X.prod A)) (tag w (shifted w t (Y.prod A))) := by
      change Below w (tag w X * tag w A) (tag w (shifted w t (Y.prod A)))
      rw [← tag_eq.mpr (shift_act hw (Y.prod A) t)]
      change Below w _ (shift w t * (tag w Y * tag w A))
      rwa [← mul_assoc]
    obtain ⟨Φ,e,acts⟩ := below_tag.mp g
    exact ⟨A.D, A.fd, A.dd, tag_nonempty hw nz, A.val none, fun i => A.val (some i),
      Φ, A.hp none, fun i => A.hp (some i), e, fun i =>
        (JointGrid.full_scale (hw i).2.1).mp (acts i)⟩
  · rintro ⟨J,fj,dj,nj,H,M,Φ,p,q,e,g⟩
    let A : Packet (Option L) :=
      { D := J
        val := fun i => match i with
          | none => H
          | some j => M j
        hp := by rintro (_ | j); exact p; exact q j }
    have ne : Nonempty A.D := nj
    refine ⟨tag w A,tag_nonzero hw,?_⟩
    rw [mul_assoc]
    change Below w (tag w (X.prod A)) (tag w ((shiftPacket w t).prod (Y.prod A)))
    rw [tag_eq.mpr (shift_act hw (Y.prod A) t)]
    exact below_tag.mpr ⟨Φ,e,fun i => (JointGrid.full_scale (hw i).2.1).mpr (g i)⟩

theorem pin_auxiliary [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i)
    {X Y : Packet (Option L)} (hx : (X.val none).trace.re = 1)
    (hy : (Y.val none).trace.re = 1) (test : r ∈ upperBounds (pinSlopes hw X Y))
    {t : ℝ} (lt : r < t) :
    PinnedAux (X.val none) (Y.val none) (fun i => X.val (some i))
      (fun i => Y.val (some i)) w t := by
  let _ := packetRing hw
  let _ := packetAlgebra hw
  obtain ⟨c, h, low⟩ := pin_max hw wp hx hy
  have g := (test h.1).trans_lt lt
  have ex : ∃ a ∈ sourceAux (Below w) (shift w) (tag w X) (tag w Y), a < t := by
    by_contra! bad
    exact g.not_ge (low.2 bad)
  obtain ⟨a,⟨z,nz,act⟩,at'⟩ := ex
  have ord := (pin_system hw wp).ord
  apply (pin_auxiliary_iff hw X Y t).mp
  exact ⟨z,nz,ord.trans act (ord.mul (ord.mul (ord.mono at'.le) _) _)⟩

theorem single_pin_plan (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
    (test : ∀ k, k₀ ≤ k → ∀ hk : 2 ≤ k,
      r ∈ upperBounds (pinSlopes (nodes_open hk) (chartPacket u hz hk) (chartPacket v hy hk))) :
    PinnedPlan u v k₀ r := by
  intro k ge hk t lt
  let _ := nodes_finite hk
  exact pin_auxiliary (nodes_open hk) (nodes_positive hk)
    (X := chartPacket u hz hk) (Y := chartPacket v hy hk)
    (chart_mass u hz hZ hk) (chart_mass v hy hY hk) (test k ge hk) lt


end PinnedRates
#print axioms PinnedRates.pin_auxiliary_iff
#print axioms PinnedRates.pin_auxiliary
#print axioms PinnedRates.single_pin_plan