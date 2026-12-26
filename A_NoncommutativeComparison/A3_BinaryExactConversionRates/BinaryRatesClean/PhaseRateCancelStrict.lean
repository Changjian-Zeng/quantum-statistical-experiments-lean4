import PhaseRateCancel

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

theorem anchored_aux (j : Fin 2)
    (sub : ∀ i, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z j).mulVecLin)
    (h : overlapBlocks Z B n m) : anchorBlocks j Z B n m := by
  obtain ⟨L,f,d,A,hp,ha,u,v⟩ := frame_rebase_cut j hz
    (fun i => domain_of_range (hz i).1 (hz j).1 (sub i))
  rw [← frame_witness_overlap j] at h
  exact mean_anchor_transport u
    (mean_witness_anchor j hp ha hy (mean_witness_transport v h (exact_id _))) (exact_id _)

theorem strict_cancel_ratio (i j : Fin 2)
    (hs : LinearMap.range (Z i).mulVecLin < LinearMap.range (Z j).mulVecLin)
    (h : overlapBlocks Z B n m) (hn : 0 < n)
    (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) :
    EventuallyFloor (plainBlocks Z B) r := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hs
  have both (k : Fin 2) : k=i ∨ k=j := by omega
  have sub (k : Fin 2) : LinearMap.range (Z k).mulVecLin ≤ LinearMap.range (Z j).mulVecLin := by
    rcases both k with rfl|rfl
    · exact hs.le
    · exact le_rfl
  rcases anchored_aux hz hy j sub h with h|⟨L,f,d,D,p,hd,q⟩
  · exact eventual_of_better_block
      (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) hn h nn lt
  have full : LinearMap.range (D j).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr p.isUnit)
  have tag : HasMeet D := by
    apply meet_of_row hd i
    intro k
    rcases both k with rfl|rfl
    · exact le_rfl
    · rw [full]
      exact le_top
  refine fixed_cancel hz hy hd ⟨?_,?_,fun _ => meet_overlap hd tag,fun _ => tag⟩ q hn r nn lt
  · intro e
    have same (k : Fin 2) : Z k = Z 0 := by fin_cases k; rfl; exact e.symm
    exact (hs.ne (by rw [same i,same j])).elim
  · intro k l kl
    rcases both k with rfl|rfl <;> rcases both l with rfl|rfl
    · exact le_rfl
    · rw [full]
      exact le_top
    · exact (hs.not_ge kl).elim
    · exact le_rfl

theorem strict_cancel (i j : Fin 2)
    (hs : LinearMap.range (Z i).mulVecLin < LinearMap.range (Z j).mulVecLin)
    (h : overlapBlocks Z B 1 1) (r : ℝ) (nn : 0 ≤ r) (lt : r < 1) :
    EventuallyFloor (plainBlocks Z B) r :=
  strict_cancel_ratio hz hy i j hs h one_pos r nn (by simpa using lt)

end ArcRates
#print axioms ArcRates.anchored_aux
#print axioms ArcRates.strict_cancel_ratio
#print axioms ArcRates.strict_cancel