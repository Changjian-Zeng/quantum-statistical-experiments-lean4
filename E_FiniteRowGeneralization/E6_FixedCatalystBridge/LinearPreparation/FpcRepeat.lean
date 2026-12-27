import CbsBound

namespace LinearPreparation
open Matrix QuantumCommon BlockDiagMemory QCert

theorem consume_once {T I D G : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
    {X : T → Sq I} {Y : T → Sq D} {K : T → Sq G} {n m c : ℕ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i)) (hp : Exact (fun i => tensorPowerMat (X i) c) K)
    (h : fixedBlocks X Y K n m) (k : ℕ) : plainBlocks X Y (k*n+c) (k*m) := by
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  have hr := repeat_block st h k
  rw [Nat.mul_comm n k,Nat.mul_comm m k] at hr
  have hi := exact_id (fun i => tensorPowerMat (X i) (k*n))
  exact exact_trans (CentralTargetRates.trim_parallel hi hp)
    (exact_trans hr (exact_drop _ K (fun i => (hk i).2)))

end LinearPreparation
