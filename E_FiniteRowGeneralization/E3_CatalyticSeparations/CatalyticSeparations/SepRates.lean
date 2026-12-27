import SepChannel
import SbBlock
import SuUpper
import SuCycle
import ConsecutiveBlocks
import QuantumCommon.BinarySelect

namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

open CatalystCenterPetz
variable {k : ℕ}

theorem two_to_many (hk : 2 ≤ k) (b : Bool) :
    plainBlocks (src k) (dst k b) 2 (2*k) := by
  obtain ⟨D, hd, row⟩ := residual hk
  obtain ⟨H, hh, e⟩ := row false 1 (.inl rfl)
  obtain ⟨L, hl, f⟩ := row b 2 (.inr rfl)
  simp only [one_mul] at e
  have hv := tensorPowerMat_isQuantumState center_state (2*k)
  obtain ⟨Φ,hΦ⟩ := prepare_pair k _ D H L hv hd hh hl
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · exact hΦ 0
  · exact (hΦ 1).trans e.symm
  · exact (hΦ 2).trans f.symm

theorem stable (hk : 2 ≤ k) (b : Bool) : BlockStable (plainBlocks (src k) (dst k b)) :=
  plain_stable _ _ (fun i => (src_state hk i).2) (fun i => (dst_state hk b i).2)

theorem all_lengths (hk : 2 ≤ k) (b : Bool) (n : ℕ) (hn : 2 ≤ n) :
    plainBlocks (src k) (dst k b) n n := by
  have hs := stable hk b
  have h := two_to_many hk b
  have h₂ := hs.down h (show 2 ≤ 2*k by omega)
  have h₃ : plainBlocks (src k) (dst k b) 3 3 :=
    prepared_pad (src_state hk) (hs.down h (show 3 ≤ 2*k by omega)) (by decide)
  simpa only [Nat.mul_one] using proportional_blocks_of_consecutive (n := 2)
    (a := 1) (b := 1) hs (by decide) h₂ h₃ n hn

theorem rates (hk : 2 ≤ k) (b : Bool) :
    asymptoticRateOf (plainBlocks (src k) (dst k b)) = (k : ℝ≥0∞) ∧
    freeRate (src k) (dst k b) = (k : ℝ≥0∞) := by
  have low : (k : ℝ≥0∞) ≤ asymptoticRateOf (plainBlocks (src k) (dst k b)) := by
    rw [rate_eq_blocks (stable hk b)]
    refine le_sSup ⟨(k : ℝ),⟨2,2*k,by decide,two_to_many hk b,?_⟩,?_⟩
    · push_cast
      ring
    · simp
  have mid : asymptoticRateOf (plainBlocks (src k) (dst k b)) ≤
      freeRate (src k) (dst k b) := by
    apply le_iInf
    intro ε
    refine le_iSup_of_le ⟨dst k b,⟨dst_state hk b,trivial⟩,fun i => ?_⟩ le_rfl
    simp only [sub_self,halfTrace,CFC.abs_zero,trace_zero,Complex.zero_re,zero_div]
    exact ε.2
  exact ⟨le_antisymm (mid.trans (upper hk b)) low, le_antisymm (upper hk b) (low.trans mid)⟩

end CatSep
