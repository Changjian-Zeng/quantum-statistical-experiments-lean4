import QuantumCommon.FcPowFiniteCritical

/-! The flagged experiment has limiting rate one but no positive exact
unit-rate block, even with commuting full-support target rows. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

def fcCoinOutput : Fin 2 → Sq (Fin 2) := ![criticalA,criticalB]

theorem fcCoinOutput_state (i : Fin 2) : IsQuantumState (fcCoinOutput i) := by
  fin_cases i
  · exact criticalA_state
  · exact criticalB_state

theorem fcCoinOutput_shared : SharedRange (fcCoinOutput 0) (fcCoinOutput 1) := by
  apply (psd_root_positive criticalA_state.1 criticalB_state.1).mp
  rw [critical_root]
  norm_num

theorem fcCoin_limit : fcLimit fcSameInput fcCoinOutput ∅ = -log (4/5) := by
  rw [fcLimit_equal_input fcSameInput_state fcCoinOutput_state rfl fcCoinOutput_shared]
  exact congrArg (fun c : ℝ => -log c) critical_root

theorem fcCoin_limit_pos : 0 < fcLimit fcSameInput fcCoinOutput ∅ := by
  rw [fcCoin_limit]
  exact neg_pos.mpr (log_neg (by norm_num) (by norm_num))

def fcCoinInput : Fin 2 → Sq (Unit ⊕ Fin 2) := fcRows fcSameInput (fun _ => 4/5)

theorem fcCoinInput_eq : fcCoinInput =
    fcRows fcSameInput (fcMass ∅ (fcLimit fcSameInput fcCoinOutput ∅)) := by
  have he : fcMass ∅ (fcLimit fcSameInput fcCoinOutput ∅) = fun _ => 4/5 := by
    funext i
    rw [fcCoin_limit,fcMass,ite_eq_right (Finset.notMem_empty i),neg_neg,exp_log (by norm_num)]
  rw [he]
  rfl

theorem fcCoinInput_zero : fcLimit fcCoinInput fcCoinOutput ∅ = 0 := by
  rw [fcCoinInput_eq,fcFlag_limit fcSameInput_state fcCoinOutput_state
    (fcAt_empty_of_shared fcSameInput_state fcCoinOutput_state fcCoinOutput_shared)
    fcCoin_limit_pos.le,sub_self,max_self]

theorem fcCoinInput_rate :
    IsLUB (blockSlopes (plainBlocks fcCoinInput fcCoinOutput)) 1 ∧
    IsLUB (eventualRates (plainBlocks fcCoinInput fcCoinOutput)) 1 := by
  rw [fcCoinInput_eq]
  exact fcCritical_rate fcSameInput_state fcCoinOutput_state
    (fcAt_empty_of_shared fcSameInput_state fcCoinOutput_state fcCoinOutput_shared)
    fcCoin_limit_pos

theorem fcCoinInput_state (i : Fin 2) : IsQuantumState (fcCoinInput i) :=
  fcRows_state (p := fun _ => 4/5) fcSameInput_state (by intro; norm_num)
    (by intro; norm_num) i

theorem fcCoinInput_finite : ∃ t, FcAt fcCoinInput fcCoinOutput ∅ t :=
  fcAt_empty_of_shared fcCoinInput_state fcCoinOutput_state fcCoinOutput_shared

theorem fcCoinInput_no_equal {n : ℕ} (hn : 0 < n) :
    ¬ plainBlocks fcCoinInput fcCoinOutput n n := by
  rw [fcCoinInput_eq,fcLimit_equal_input_critical fcSameInput_state fcCoinOutput_state
    rfl fcCoinOutput_shared hn]
  exact critical_root_missing

theorem fcCoinInput_eventual :
    eventualRates (plainBlocks fcCoinInput fcCoinOutput) = Set.Ico 0 1 := by
  ext r
  constructor
  · rintro ⟨hr,h⟩
    have hu := eventual_le_block_bound fcCoinInput_rate.1.1 h
    refine ⟨hr,lt_of_le_of_ne hu ?_⟩
    rintro rfl
    obtain ⟨N,hN⟩ := h
    apply fcCoinInput_no_equal (Nat.succ_pos N)
    simpa only [one_mul,Nat.floor_natCast] using hN (N+1) (Nat.le_succ _)
  · rintro ⟨hr,hl⟩
    have hs := plain_stable _ _ (fun i => (fcCoinInput_state i).2)
      (fun i => (fcCoinOutput_state i).2)
    exact ⟨hr,((block_limit_iff hs).mp fcCoinInput_rate.1).2.1 r hr hl⟩

end QuantumCommon
