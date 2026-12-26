import SlopeConclusion

noncomputable section
namespace ArcForms
open JointGrid Matrix QuantumCommon QCert BlockDiagMemory SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem square_closed (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) :
    IsClosed {r : ℝ | SquareRate Z B r} := by
  simp only [SquareRate,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.mul continuous_const) continuous_const

theorem square_eventual (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) {x : ℝ}
    (h : EventuallyFloor (plainBlocks Z B) x) : SquareRate Z B x := by
  intro u v hu hv
  rcases ((atG_read hy hny).nonneg hy hu hv).eq_or_lt with z | pos
  · rw [← z,mul_zero]
    exact (atG_read hz hnz).nonneg hz hu hv
  apply (le_div_iff₀ pos).mp
  exact eventual_le_block_bound
    (fun _ t => (le_div_iff₀ pos).mpr (square_necessary hz hy hnz hny t u v hu hv)) h

theorem square_limit (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) {x : ℝ}
    (h : x ∈ closure (blockSlopes (plainBlocks Z B))) : SquareRate Z B x := by
  have a : blockSlopes (plainBlocks Z B) ⊆ {r : ℝ | SquareRate Z B r} :=
    fun _ t => square_necessary hz hy hnz hny t
  exact closure_minimal a (square_closed Z B) h

end ArcForms
#print axioms ArcForms.square_closed
#print axioms ArcForms.square_eventual
#print axioms ArcForms.square_limit