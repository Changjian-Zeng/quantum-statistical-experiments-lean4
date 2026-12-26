import PhaseRateSquare
import SupportRateMeet
import QuantumCommon.BinRepeat
import QuantumCommon.MeanFrameWitness

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I G H : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    {D : Fin 2 → Sq H} {n m : ℕ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

include hz hy

theorem fixed_cancel (hd : ∀ i, IsQuantumState (D i)) (test : PairTests Z D)
    (h : fixedBlocks Z B D n m) (hn : 0 < n) (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) :
    EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨_,_,p⟩ := prepare_of_tests hz hd ((pair_tests_iff hz hd).mpr test)
  exact binRepeat_eventual (fun i => (hz i).2) (fun i => (hy i).2) (fun i => (hd i).2)
    p h hn nn lt

theorem void_cancel_ratio (no : ¬ HasMeet Z) (h : overlapBlocks Z B n m)
    (hn : 0 < n) (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) :
    EventuallyFloor (plainBlocks Z B) r := by
  by_cases e : Z 0 * Z 1 = 0
  · exact ⟨1,fun n hn => orthogonal_blocks hz hy e n _ hn⟩
  obtain ⟨a,b⟩ := void_ranges no e
  rw [← frame_witness_overlap 0] at h
  rcases h with h|⟨K,f,d,D,hd,ne,h⟩
  · exact eventual_of_better_block
      (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) hn h nn lt
  refine fixed_cancel hz hy hd ⟨?_,?_,fun _ => ne 1,fun q => (no q).elim⟩ h hn r nn lt
  · intro z
    exact (a (by rw [z])).elim
  · intro i j p
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact (a p).elim
    · exact (b p).elim
    · exact le_rfl

theorem void_cancel (no : ¬ HasMeet Z) (h : overlapBlocks Z B 1 1) (r : ℝ)
    (nn : 0 ≤ r) (lt : r < 1) : EventuallyFloor (plainBlocks Z B) r :=
  void_cancel_ratio hz hy no h one_pos r nn (by simpa using lt)

end ArcRates
#print axioms ArcRates.fixed_cancel
#print axioms ArcRates.void_cancel_ratio
#print axioms ArcRates.void_cancel