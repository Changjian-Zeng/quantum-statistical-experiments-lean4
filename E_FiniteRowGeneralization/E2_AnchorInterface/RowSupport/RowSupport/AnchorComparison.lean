import RowSupport.AnchorKernel
import RowSupport.AnchorDistance
import RowSupport.AnchorApproximation
import RowSupport.PreparedPair
import RowSupport.CommonTransfer

/-! A strict separation with an exact trace-distance threshold. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker

theorem anchor_all_lengths (n : ℕ) (hn : 2 ≤ n) :
    plainBlocks anchorInput anchorGoal n n := by
  have s := plain_stable anchorInput anchorGoal (fun i => (anchor_input_state i).2)
    (fun i => (anchor_goal_state i).2)
  have t := s.add (repeat_block s anchor_kernel_block (n/2)) (s.empty (n%2))
  rw [Nat.div_add_mod, Nat.add_zero] at t
  exact s.down t (by omega)

theorem anchor_near_return_iff (ε : ℝ) :
    NearCommonReturn anchorInput anchorGoal anchor_goal_state 0 ε ↔ 1/50 < ε := by
  constructor
  · rintro ⟨H,f,d,K,hk,hs,Z,hz,e,hd,h⟩
    obtain ⟨i,hi⟩ := anchor_distance_bound hz hk hs h e
    exact hi.trans_lt (hd i)
  · intro lt
    obtain ⟨Z,hz,e,hd,h⟩ := anchor_approximation
    let K : Fin 3 → Sq (Fin 3) := fun _ => anchorGoal 0
    exact ⟨Fin 3,inferInstance,inferInstance,K,fun _ => anchor_goal_state 0,fun _ _ => rfl,
      Z,hz,e,fun i => (hd i).trans_lt lt,exact_kron h (exact_id K)⟩

/-- The auxiliary in the second conjunct can be prepared from two
source copies. The third conjunct quantifies over all finite common
supports and all output states at the given precision. -/
theorem anchor_sample_comparison :
    (∀ n ≥ 2, plainBlocks anchorInput anchorGoal n n) ∧
    (∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (K : Fin 3 → Sq H),
      (∀ i, IsQuantumState (K i)) ∧
      Exact (fun i => tensorPowerMat (anchorInput i) 2) K ∧
      Exact (fun i => anchorInput i ⊗ₖ K i) (fun i => anchorGoal i ⊗ₖ K i)) ∧
    (∀ ε, NearCommonReturn anchorInput anchorGoal anchor_goal_state 0 ε ↔ 1/50 < ε) ∧
    (3/2 : ℝ) ∈ blockSlopes (plainBlocks anchorInput anchorGoal) :=
  ⟨anchor_all_lengths,
    row_prepared_pair anchor_input_state anchor_goal_state (anchor_all_lengths 2 le_rfl),
    anchor_near_return_iff, 2,3,by decide,anchor_kernel_block,by norm_num⟩

end QuantumCommon
