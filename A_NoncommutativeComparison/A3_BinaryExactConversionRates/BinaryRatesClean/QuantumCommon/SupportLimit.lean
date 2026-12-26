import QuantumCommon.SupportGap
import QuantumCommon.CoveredLimit

namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
open scoped ComplexOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem shared_covered {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J} (hx : ∀ i, (X i).trace = 1)
    (hy : ∀ i, (Y i).trace = 1) : coveredByStable (sharedBlocks X Y) := by
  refine ⟨fun n => ordinary_shared ((plain_stable X Y hx hy).empty n), ?_⟩
  rintro n m ⟨κ,f,d,K,L,hk,hl,hs,hf⟩
  exact ⟨_,fixed_stable X Y (binaryRows K L) hx hy,hf,
    fun _ _ h => ⟨κ,f,d,K,L,hk,hl,hs,h⟩⟩

theorem shared_gap_limit :
    let F := sharedBlocks gapSource gapTarget
    let R := sSup (blockSlopes F)
    Tendsto (QRate.best F) atTop (nhds R) ∧ sSup (eventualRates F) = R ∧
    sSup (blockSlopes (plainBlocks gapSource gapTarget)) ≤ R ∧
    R ≤ traceSlope betterP (1241/10000) ∧ R < 1/532 := by
  have hx : ∀ i, (gapSource i).trace = 1 := by
    intro i
    fin_cases i
    · exact leftR_valid.2
    · exact leftS_valid.2
  have hy : ∀ i, (gapTarget i).trace = 1 := by
    intro i
    fin_cases i
    · exact rightR_valid.2
    · exact rightS_valid.2
  have h := shared_covered hx hy
  have hn : (blockSlopes (sharedBlocks gapSource gapTarget)).Nonempty :=
    ⟨_,1,0,by decide,h.1 1,rfl⟩
  have hb := shared_strict_gap.2.2.1
  have hu := csSup_le hn hb
  have hh := covered_limit h ⟨_,hb⟩
  refine ⟨hh.1,hh.2,?_,hu,hu.trans_lt shared_strict_gap.1⟩
  apply (block_sup_lub gap_stable ⟨massSlope,gap_upper⟩).2
  rintro _ ⟨n,m,hn,hf,rfl⟩
  exact le_csSup ⟨_,hb⟩ ⟨n,m,hn,ordinary_shared hf,rfl⟩

end QuantumCommon
