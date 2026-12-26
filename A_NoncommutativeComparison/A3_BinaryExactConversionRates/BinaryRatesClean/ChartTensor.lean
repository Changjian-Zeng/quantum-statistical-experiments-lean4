import ReadTensor

noncomputable section
namespace JointGrid
open WordFixed Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2600000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I} {k : ℕ}

def blockChart (u : WordFixed.Charts Z) (n : ℕ) : WordFixed.Charts (fcBlock Z n) where
  D := fun i => Fin n → u.D i
  F := Fin n → u.F
  A := fun i => rect (u.A i) n
  H := rect u.H n
  iso := fun i => rect_isometry (u.iso i) n
  range_eq := by
    intro i
    unfold fcBlock
    rw [rect_star,rect_mul,u.range_eq,binFlagProj_power]
    rfl
  hi := rect_isometry u.hi n
  common := by
    rw [rect_star,rect_mul]
    exact u.tensor_meet n

theorem block_factor (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (n : ℕ) (l : Slots k) :
    factorAt (blockChart u n) k l = tensorPowerMat (factorAt u k l) n := by
  rw [factorAt,(blockChart u n).form_restore (fcBlock_state hz n)]
  exact u.root_tensor hz n l.1 (powerAt k l)

theorem block_read (hk : 2 ≤ k) {f : Packet (Slots k) → ℝ} (rd : Reading (powerAt k) f)
    (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (n : ℕ) :
    f (chartPacket (blockChart u n) (fcBlock_state hz n) hk) = f (chartPacket u hz hk) ^ n := by
  rw [← read_tensor (slots_open hk) rd]
  apply rd.equal
  apply equiv_move (slots_open hk) (Equiv.refl (Fin n → u.F))
  exact fun l => (block_factor u hz n l).symm

end JointGrid
#print axioms JointGrid.blockChart
#print axioms JointGrid.block_factor
#print axioms JointGrid.block_read