import QuantumCommon.AltExtremal
import QuantumCommon.AltFirst
import QuantumCommon.AltRate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real

theorem altDen_fails {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q) {c : ℝ} (hc : 1 ≤ c) :
    AltFails altEdgeSource altEdgeTarget c T ↔ c < altCut altEdgeSource altEdgeTarget T := by
  obtain ⟨_,_,h⟩ := altCut_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget hT
  rw [altFails_iff (altEdgePair_state 0).1 (altEdgeTarget_state 0).1,← not_exists,
    (h c hc).2,not_le]

/-- Even an arbitrary finite mixture of interior denominators is no
    stronger than the single leftmost point at the largest denominator. -/
theorem altDen_iff {N : ℕ} (hn : 2 ≤ N) {c : ℝ} (hc : 1 ≤ c) :
    (∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) ∧
      AltFails altEdgeSource altEdgeTarget c T) ↔
      AltFails altEdgeSource altEdgeTarget c {altLeftPoint N} := by
  have hh : ∀ q ∈ ({altLeftPoint N} : Finset ℚ), WinLabel q ∧ q.den ≤ N := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact ⟨winNetNat_good hn _ (altLeft_mem hn),(altLeft_den hn).le⟩
  refine ⟨?_,fun h => ⟨_,hh,h⟩⟩
  rintro ⟨T,hT,h⟩
  rw [altDen_fails (T := {altLeftPoint N}) (fun q hq => (hh q hq).1) hc,altDen_single hn]
  exact ((altDen_fails (T := T) (fun q hq => (hT q hq).1) hc).mp h).trans_le
    (altDen_extremal hn hT)

theorem altFirst_optimal {c : ℝ} (hc : 1 ≤ c) (hd : c < 2) :
    IsLeast {N : ℕ | 2 ≤ N ∧ ∃ T : Finset ℚ,
      (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) ∧ AltFails altEdgeSource altEdgeTarget c T}
      (altFirst c) := by
  have hs := altFirst_min hc hd
  have he (N : ℕ) (hn : 2 ≤ N) :
      (∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) ∧
        AltFails altEdgeSource altEdgeTarget c T) ↔
        AltFails altEdgeSource altEdgeTarget c (winNetNat N) := by
    have hp : ∀ q ∈ ({altLeftPoint N} : Finset ℚ), WinLabel q := by
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      exact winNetNat_good hn _ (altLeft_mem hn)
    rw [altDen_iff hn hc,altDen_fails hp hc,altDen_single hn,
      altDen_fails (winNetNat_good hn) hc]
  exact ⟨⟨hs.1.1,(he _ hs.1.1).mpr hs.1.2⟩,fun N h => hs.2 ⟨h.1,(he N h.1).mp h.2⟩⟩

end QuantumCommon
