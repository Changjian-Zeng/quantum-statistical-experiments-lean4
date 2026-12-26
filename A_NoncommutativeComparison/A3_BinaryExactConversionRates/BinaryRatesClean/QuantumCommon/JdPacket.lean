import QuantumCommon.JdDiag
import QuantumCommon.JdDelivery
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

theorem jdNest (Z : Fin 2 → Sq I) (P a : ℕ) :
    Exact (fcBlock (fcBlock Z a) P) (fcBlock Z (P*a)) ∧
    Exact (fcBlock Z (P*a)) (fcBlock (fcBlock Z a) P) := by
  constructor
  · apply jdRelabel (flatWord I P a).symm
    intro j
    unfold fcBlock
    rw [tensor_flatten]
    ext x y
    simp
  · exact jdRelabel (flatWord I P a) (fun j => tensor_flatten (Z j) P a)

theorem jdPacket_iff {a b : ℕ} :
    JdGoal (fcBlock Z a) R (fcBlock Y b) P M P ↔
    Exact (fun j => fcBlock R M j ⊗ₖ fcBlock Z (P*a) j) (fcBlock Y (P*b)) := by
  constructor
  · intro e
    exact exact_trans jdSwap (exact_trans (exact_kron (jdNest Z P a).2
      (exact_id (fcBlock R M))) (exact_trans e (jdNest Y P b).1))
  · intro e
    exact exact_trans jdSwap (exact_trans (exact_kron (exact_id (fcBlock R M))
      (jdNest Z P a).1) (exact_trans e (jdNest Y P b).2))

theorem jdPacket_diag [Nonempty G] {a b : ℕ} {δ : Fin 2 → Type}
    [∀ j, Fintype (δ j)] [DecidableEq (Σ j, δ j)]
    (hz : ∀ j, IsQuantumState (Z j)) (hr : ∀ j, IsQuantumState (R j))
    (hy : ∀ j, IsQuantumState (Y j))
    (A : Matrix ((Fin M → U) × (Fin (P*a) → I)) (Σ j, δ j) ℂ)
    (T : (j : Fin 2) → Sq (δ j))
    (he : ∀ j, columns A j * T j * (columns A j)ᴴ =
      fcBlock R M j ⊗ₖ fcBlock Z (P*a) j) :
    JdGoal (fcBlock Z a) R (fcBlock Y b) P M P ↔ JdDiag A T (fcBlock Y (P*b)) := by
  rw [jdPacket_iff,← funext he]
  apply jdDiag_iff _ _ _ _ (fcBlock_state hy _)
  intro j
  rw [he,trace_kronecker,(fcBlock_state hr M j).2,(fcBlock_state hz _ j).2,one_mul]

end QuantumCommon
