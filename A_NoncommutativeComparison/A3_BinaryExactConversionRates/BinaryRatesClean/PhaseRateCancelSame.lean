import PhaseRateCancelStrict
import QuantumCommon.IndexEntireFrameReduce
import QuantumCommon.IndexOrderCommon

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

theorem same_cancel_ratio (ne : Z 0 ≠ Z 1)
    (eq : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (h : overlapBlocks Z B n m) (hn : 0 < n)
    (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) :
    EventuallyFloor (plainBlocks Z B) r := by
  have same (i j : Fin 2) : LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z j).mulVecLin := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact eq.le
    · exact eq.ge
    · exact le_rfl
  rcases anchored_aux hz hy 0 (fun i => same i 0) h with h|⟨L,f,d,D,p,hd,q⟩
  · exact eventual_of_better_block
      (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) hn h nn lt
  have full : LinearMap.range (D 0).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr p.isUnit)
  have tag := meet_of_sub hd (by rw [full]; exact le_top)
  obtain ⟨x,rng,xn⟩ := (crosses_self _ _).mp ((meet_crosses D).mp tag)
  have cover := indexCommon_of_range hd xn (fun i => rng i (Set.mem_univ _))
  obtain ⟨M,fm,dm,em,A,ha,_,v⟩ := index_common_reduce 0 hd cover
  have states : ∀ i, IsQuantumState (A i) := fun i => ⟨(ha i).1.posSemidef,(ha i).2⟩
  have ran (i j : Fin 2) : LinearMap.range (A i).mulVecLin ≤ LinearMap.range (A j).mulVecLin := by
    have e : LinearMap.range (A j).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (ha j).1.isUnit)
    rw [e]
    exact le_top
  have meet := meet_of_sub states (ran 1 0)
  have cert : PairTests Z A := ⟨fun e => (ne e).elim,fun i j _ => ran i j,
    fun _ => meet_overlap states meet,fun _ => meet⟩
  exact fixed_cancel hz hy states cert
    (v hz (fun i j => domain_of_range (hz i).1 (hz j).1 (same i j)) hy q) hn r nn lt

theorem same_cancel (ne : Z 0 ≠ Z 1)
    (eq : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (h : overlapBlocks Z B 1 1) (r : ℝ) (nn : 0 ≤ r) (lt : r < 1) :
    EventuallyFloor (plainBlocks Z B) r :=
  same_cancel_ratio hz hy ne eq h one_pos r nn (by simpa using lt)

end ArcRates
#print axioms ArcRates.same_cancel_ratio
#print axioms ArcRates.same_cancel