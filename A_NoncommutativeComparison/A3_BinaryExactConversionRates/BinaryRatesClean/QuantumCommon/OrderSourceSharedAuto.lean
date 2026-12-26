import QuantumCommon.OrderSourceShared
import QuantumCommon.CrossCodec

/-! The required target overlap follows from a feasible multiple.
The grouping argument also allows zero inner word lengths. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {k n m : ℕ}

theorem shared_target_of_block (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hn : 0 < n) (hm : 0 < m) (h : plainBlocks X Y n m) : SharedRange (Y 0) (Y 1) := by
  have h' : plainBlocks (binaryRows (X 0) (X 1)) (binaryRows (Y 0) (Y 1)) n m := by
    rwa [show binaryRows (X 0) (X 1) = X by funext i; fin_cases i <;> rfl,
      show binaryRows (Y 0) (Y 1) = Y by funext i; fin_cases i <;> rfl]
  have hp := (psd_root_positive (hx 0).1 (hx 1).1).mpr hs
  have hl := singular_root_order (hx 0) (hx 1) (hy 0) (hy 1) hn hm (ordinary_shared h')
  apply (psd_root_positive (hy 0).1 (hy 1).1).mp
  refine (psd_root_nn (hy 0).1 (hy 1).1).lt_of_ne fun e => ?_
  rw [← e,zero_pow hm.ne'] at hl
  exact (pow_pos hp n).not_ge hl

theorem shared_group_cycle_auto (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hk : 0 < k) (h : plainBlocks X Y (k*n) (k*m)) : sharedBlocks X Y n m := by
  have hx' := grouped_state hx n
  have hy' := grouped_state hy m
  have hs' := shared_grouping (hx 0).1 (hx 1).1 hs n
  have h' := (grouped_blocks X Y k n m).mp h
  have ht := shared_target_of_block hx' hy' hs' hk hk h'
  obtain ⟨κ,f,d,K,L,hK,hL,hKL,hF⟩ := shared_cycle_factor hx' hy' hs'
    (shared_product_ne (hy' 0).1 ht) hk h'
  exact ⟨κ,f,d,K,L,hK,hL,hKL,hF⟩

theorem cross_shared_cycle {x y : ℝ} {A B : Sq I}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hk : 0 < k) (h : plainBlocks (crossPair x y) (binaryRows A B) (k*n) (k*m)) :
    sharedBlocks (crossPair x y) (binaryRows A B) n m := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have ha' := crossLeft_state hx'
  have hb' := crossRight_state hy'
  have hs : SharedRange (crossLeft x) (crossRight y) :=
    (psd_root_positive ha'.1 hb'.1).mp (by rw [cross_root hx' hy']; exact lt_min hx.1 hy.1)
  refine shared_group_cycle_auto ?_ ?_ hs hk h
  · intro i
    fin_cases i
    · exact ha'
    · exact hb'
  · intro i
    fin_cases i
    · exact ha
    · exact hb

end QuantumCommon
