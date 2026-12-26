import QuantumCommon.JdOrder
import QuantumCommon.FcOneCompare
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

abbrev JdGoal (Z : Fin 2 → Sq I) (R : Fin 2 → Sq U) (Y : Fin 2 → Sq G)
    (n i u : ℕ) : Prop :=
  Exact (fun j => fcBlock Z n j ⊗ₖ fcBlock R i j) (fcBlock Y u)

theorem jdGoal_zero (hz : ∀ j, IsQuantumState (Z j)) (hr : ∀ j, IsQuantumState (R j)) :
    JdGoal Z R Y n i 0 :=
  exact_trans (exact_drop _ _ (fun j => (fcBlock_state hr i j).2))
    (exact_empty Z Y (fun j => (hz j).2) n)

theorem jdLeft (Z : Fin 2 → Sq I) (R : Fin 2 → Sq U) (n i : ℕ) :
    Exact (fun j => fcBlock Z (n+1) j ⊗ₖ fcBlock R i j)
      (fun j => Z j ⊗ₖ (fcBlock Z n j ⊗ₖ fcBlock R i j)) := by
  rw [Nat.add_comm n 1]
  exact exact_trans (exact_kron (exact_trans (jdSplit Z 1 n)
    (exact_kron (jdOne Z).1 (exact_id _))) (exact_id _)) jdAssoc

theorem jdCollect (Z : Fin 2 → Sq I) (R : Fin 2 → Sq U) (n i : ℕ) :
    Exact (fun j => R j ⊗ₖ (fcBlock Z n j ⊗ₖ fcBlock R i j))
      (fun j => fcBlock Z n j ⊗ₖ fcBlock R (i+1) j) := by
  apply exact_trans jdSwap
  apply exact_trans jdAssoc
  exact exact_kron (exact_id _) (exact_trans
    (exact_kron (exact_id _) (jdOne R).2) (jdJoin R i 1))

theorem jdKeep (h : JdGoal Z R Y n i u) :
    Exact (fun j => Y j ⊗ₖ (fcBlock Z n j ⊗ₖ fcBlock R i j))
      (fcBlock Y (u+1)) :=
  exact_trans jdSwap (exact_trans (exact_kron h (jdOne Y).2) (jdJoin Y u 1))

theorem jdPay (hp : JdGoal Z R Y P M P) (h : JdGoal Z R Y n 0 u) :
    JdGoal Z R Y (n+P) M (u+P) := by
  have hh := exact_trans (jdZero (fcBlock Z n) R) h
  exact exact_trans (exact_kron (jdSplit Z n P) (exact_id _))
    (exact_trans jdAssoc (exact_trans (exact_kron hh hp) (jdJoin Y u P)))

theorem jdFull (hy : ∀ j, IsQuantumState (Y j)) (hp : JdGoal Z R Y P M P)
    (ha : P ≤ n) (h : JdGoal Z R Y (n-P) 0 (u-P)) :
    JdGoal Z R Y n M u := by
  have he := jdPay hp h
  rw [Nat.sub_add_cancel ha] at he
  exact exact_trans he (discard_power Y (fun j => (hy j).2) (by omega : u ≤ u-P+P))

theorem jdFlatten {a b : ℕ} (h : JdGoal (fcBlock Z a) R (fcBlock Y b) n 0 u) :
    plainBlocks Z Y (n*a) (u*b) := by
  have he := exact_trans (jdZero (fcBlock (fcBlock Z a) n) R) h
  unfold plainBlocks
  simp only [tensor_flatten _ n a,tensor_flatten _ u b]
  exact (common_relabel_iff (flatWord I n a) (flatWord G u b) _ _).mp he

end QuantumCommon
