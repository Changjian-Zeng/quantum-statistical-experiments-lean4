import NestCompactChannel
import NestCompactSignal
import PhaseRatePath
import WeakAll

noncomputable section
namespace NestCompact
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
set_option maxHeartbeats 1700000
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B H K : Sq I} {a d : ℝ}


open ArcRates

theorem signal_prepared (hb : IsQuantumState B) (ha : IsQuantumState A)
    (ne : B ≠ A) (l : 0 < a) (u : a < 1/2) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      Exact (fun i => tensorPowerMat (mixedTarget B A d i) c) (signal a) := by
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have m : mixedTarget B A (1/2) 0 ≠ mixedTarget B A (1/2) 1 := firstMix_distinct ne h
  obtain ⟨c,p,q⟩ := signal_supply (mixed_state hb ha h) m l u
  refine ⟨c,p,?_⟩
  have e := (firstMix_limit B A).eventually (corrects_all hb ha _ h)
  filter_upwards [e,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d hd ht
  exact exact_trans (exact_power (hd (firstMix_state hb ha ht)) c) q

theorem signal_blocks {m c : ℕ}
    (p : Exact (fun i => tensorPowerMat (mixedTarget B A d i) c) (signal a))
    (Φ Ψ : CPTPMap (Fin m → I) (Fin m → I))
    (b : (1-a) • Φ.apply (tensorPowerMat (firstMix B A d) m) +
      a • Ψ.apply (tensorPowerMat (firstMix B A d) m) = tensorPowerMat B m)
    (e : a • Φ.apply (tensorPowerMat A m) +
      (1-a) • Ψ.apply (tensorPowerMat A m) = tensorPowerMat A m) :
    plainBlocks (mixedTarget B A d) (binaryRows B A) (c+m) m := by
  apply signal_split _ _ p
  obtain ⟨T,h⟩ := signal_control Φ Ψ _ _ _ _ b e
  refine ⟨T,fun i => ?_⟩
  fin_cases i
  · exact h 0
  · exact h 1

end NestCompact
#print axioms NestCompact.signal_prepared
#print axioms NestCompact.signal_blocks
