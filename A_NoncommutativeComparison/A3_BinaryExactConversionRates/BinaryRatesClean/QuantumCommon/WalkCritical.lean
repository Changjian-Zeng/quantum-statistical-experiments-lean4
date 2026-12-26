import QuantumCommon.WalkShift
import QuantumCommon.MaskWalk
import QuantumCommon.EdgeWalk
import QuantumCommon.SingularPairWalk
import QuantumCommon.CrossSpectrum

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

theorem critical_no_exact {m : ℕ} (hm : 0 < m) :
    ¬ sharedBlocks (crossPair (4/5) (4/5)) (binaryRows criticalA criticalB) m m := by
  rintro ⟨κ,f,d,K,L,hk,hl,hh,h⟩
  let g := fun (n : ℕ) (j : ℤ) =>
    walkMass (tpow criticalA n ⊗ₖ K) (tpow criticalB n ⊗ₖ L) j
  have h₀ (j : ℤ) : g 0 j = walkMass K L j := walk_empty K L j
  obtain ⟨hp,hb⟩ := walk_initial hk hl hh
  refine walk_impossible g (by rw [h₀]; exact hp)
    (fun j => by rw [h₀]; exact hb j) ?_ hm (fun j => by
      rw [h₀]; exact walk_fixed_lower hk hl h j)
  intro n j
  change walkMass ((criticalA ⊗ₖ tpow criticalA n) ⊗ₖ K)
    ((criticalB ⊗ₖ tpow criticalB n) ⊗ₖ L) j ≤ _
  rw [walk_assoc]
  exact walk_step ((tpow_psd criticalA_state.1 n).kronecker hk.1)
    ((tpow_psd criticalB_state.1 n).kronecker hl.1) j

theorem critical_rates :
    let X := crossPair (4/5) (4/5)
    let Y := binaryRows criticalA criticalB
    eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
    eventualRates (sharedBlocks X Y) = Set.Ico 0 1 := by
  have hx : (4/5:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := cross_spectrum hx hx criticalA_state criticalB_state 1 zero_le_one
  have ht : ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg (4/5) (4/5) s ≤
      commonProfile criticalA criticalB s ^ (1:ℝ) := by
    intro s hs
    simpa [edgeSeg] using critical_lower hs
  have hu {r : ℝ} (h' : EventuallyFloor (sharedBlocks (crossPair (4/5) (4/5))
      (binaryRows criticalA criticalB)) r) : r < 1 := by
    by_contra! hr
    obtain ⟨N,hN⟩ := h'
    let n := N+1
    obtain ⟨κ,f,d,K,L,hk,hl,hh,hf⟩ := hN n (Nat.le_succ N)
    have hn : n ≤ ⌊r * n⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) hr)
    have htarg : ∀ i, (binaryRows criticalA criticalB i).trace = 1 := by
      intro i
      fin_cases i
      · exact criticalA_state.2
      · exact criticalB_state.2
    have hsrc : ∀ i, (crossPair (4/5) (4/5) i).trace = 1 := by
      intro i
      fin_cases i
      · exact (crossLeft_state (x:=4/5) (by constructor <;> norm_num)).2
      · exact (crossRight_state (x:=4/5) (by constructor <;> norm_num)).2
    exact critical_no_exact (Nat.succ_pos N)
      ⟨κ,f,d,K,L,hk,hl,hh,(fixed_stable _ _ _ hsrc htarg).down hf hn⟩
  constructor
  · ext r
    refine ⟨fun hr => ⟨hr.1,hu ?_⟩,fun hr => ⟨hr.1,h.1.mp ht r hr.1 hr.2⟩⟩
    obtain ⟨N,hN⟩ := hr.2
    exact ⟨N,fun n hn => ordinary_shared (hN n hn)⟩
  · ext r
    exact ⟨fun hr => ⟨hr.1,hu hr.2⟩,fun hr => ⟨hr.1,h.2.mp ht r hr.1 hr.2⟩⟩

end QuantumCommon
