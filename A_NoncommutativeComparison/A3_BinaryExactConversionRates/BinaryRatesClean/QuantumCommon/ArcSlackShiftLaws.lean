import QuantumCommon.ArcSlackShiftAt
import QuantumCommon.ArcRootWordAnalytic

/-! Positivity at the origin fixes the root of a complex word trace locally.
Analytic continuation removes a common positive tensor exponent. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem arcSlackShift_root (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {n : ℕ} (hn : 0 < n) (h : plainBlocks X Y n n) (g : plainBlocks Y X n n) :
    Exact X Y ∧ Exact Y X := by
  apply arcRootShifted_recovery (u := u) hx hy
  intro l
  have e := index_analytic_root (arcRootShiftedAt_analytic hx u l)
    (arcRootShiftedAt_analytic hy u l) (arcRootShiftedAt_zero hx u l)
    (arcRootShiftedAt_zero hy u l) hn (fun t => by
      rw [← arcRootShiftedAt_power u hx,← arcRootShiftedAt_power u hy]
      exact arcRootShiftedAt_necessary u (arcSlackShift_state hx n) (arcSlackShift_state hy n)
        h g l t)
  simpa only [arcRootShiftedAt_one hx u l,arcRootShiftedAt_one hy u l] using congrFun e 1

theorem arcSlackShift_plain (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p n : ℕ} (hn : 0 < n) (h : plainBlocks X Y (q*n) (p*n)) (g : plainBlocks Y X (p*n) (q*n)) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  have e := (arcSlackShift_iff u hx hy).mpr ⟨h,g⟩
  have v := (arcSlackShift_iff u (arcSlackShift_state hx q) (arcSlackShift_state hy p)
    (q := n) (p := n)).mp (fun l => by
      rw [arcSlackShift_power u (hx u).1,arcSlackShift_power u (hy u).1,← pow_mul,← pow_mul]
      exact e l)
  exact arcSlackShift_root u (arcSlackShift_state hx q) (arcSlackShift_state hy p) hn v.1 v.2

end QuantumCommon
