import QuantumCommon.AltDen

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real
variable {N : ℕ} {T : Finset ℚ}

theorem altDen_insert (hn : 2 ≤ N) (hT : ∀ q ∈ T, WinLabel q ∧ q.den ≤ N) :
    altCut altEdgeSource altEdgeTarget (insert (altLeftPoint N) T) =
      altCut altEdgeSource altEdgeTarget (winNetNat N) := by
  have hd : (2:ℝ) ≤ N := by exact_mod_cast hn
  have ha : 0 < 1 - 1/(N:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < (N:ℝ))).mpr (by linarith))
  have hh (q) (hq : q ∈ insert (altLeftPoint N) T) : WinLabel q ∧ q.den ≤ N := by
    rcases Finset.mem_insert.mp hq with rfl|ht
    · exact ⟨winNetNat_good hn _ (altLeft_mem hn),(altLeft_den hn).le⟩
    exact hT q ht
  have h := fun q hq => (hh q hq).1
  apply log_injOn_pos (zero_lt_one.trans_le (altCut_lower altEdgePair_state
    altEdgeTarget_state _ _ h).1) (zero_lt_one.trans_le (altCut_lower altEdgePair_state
    altEdgeTarget_state _ _ (winNetNat_good hn)).1)
  change log (altCut altEdgeSource altEdgeTarget (insert (altLeftPoint N) T)) =
    log (altCut altEdgeSource altEdgeTarget (winNetNat N))
  rw [altEdge_formula hn]
  exact altEdge_cut h ha (fun q hq => altDen_bound (h q hq).1 (hh q hq).2)
    ⟨_,Finset.mem_insert_self _ _,altLeft_value hn⟩

theorem altDen_single (hn : 2 ≤ N) :
    altCut altEdgeSource altEdgeTarget {altLeftPoint N} =
      altCut altEdgeSource altEdgeTarget (winNetNat N) :=
  altDen_insert (T := ∅) hn (by simp)

theorem altDen_extremal (hn : 2 ≤ N) (hT : ∀ q ∈ T, WinLabel q ∧ q.den ≤ N) :
    altCut altEdgeSource altEdgeTarget T ≤
      altCut altEdgeSource altEdgeTarget (winNetNat N) := by
  rw [← altDen_insert hn hT]
  have h (q) (hq : q ∈ insert (altLeftPoint N) T) : WinLabel q := by
    rcases Finset.mem_insert.mp hq with rfl|ht
    · exact winNetNat_good hn _ (altLeft_mem hn)
    exact (hT _ ht).1
  obtain ⟨hl,C,hC⟩ := altCut_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget h
  obtain ⟨_,_,hD⟩ := altCut_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget (T := T) (fun q hq => (hT q hq).1)
  have hh := (hC _ hl).1.mpr le_rfl
  exact (hD _ hl).2.mp ⟨C,hh.1,hh.2.1,hh.2.2.1,fun q hq =>
    hh.2.2.2 q (Finset.mem_insert_of_mem hq)⟩

end QuantumCommon
