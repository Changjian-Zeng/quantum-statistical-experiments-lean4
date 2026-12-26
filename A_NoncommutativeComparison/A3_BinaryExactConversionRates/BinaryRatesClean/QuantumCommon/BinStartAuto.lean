import QuantumCommon.BinStartCount
import QuantumCommon.BinFlagProjection

/-! Optimal one-sided binary tests for the auxiliary preparation protocol. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem binStart_auto {X : Fin 2 → Sq I} (N : ℕ) (hx : ∀ i, IsQuantumState (X i))
    (hu : binMiss (X 0) (X 1) < 1) :
    Exact (fun i => tensorPowerMat (X i) (binStartCount N (binMiss (X 0) (X 1))))
      ![realDiag (binAux N), vecProj (binAnchor N)] := by
  obtain ⟨he,hz,ht,hq,_⟩ := binMiss_data (Z := X 1) (hx 0)
  have h := binStart_min N (hx 0) (hx 1) he hz ht hq hu
  have hr : ![X 0,X 1] = X := by funext i; fin_cases i <;> rfl
  rw [hr] at h
  exact h

theorem binStart_joint {X Z : Sq I} (N p : ℕ) (hx : IsQuantumState X)
    (hz : IsQuantumState Z) :
    (∃ D : Sq (Fin p → I), BinaryEffect D ∧ (D * tensorPowerMat Z p).trace = 0 ∧
      Exact (flagSingle (1 - ((1-D) * tensorPowerMat X p).trace.re))
        ![realDiag (binAux N), vecProj (binAnchor N)]) ↔
      binMiss X Z ^ p ≤ 1 / (binNorm N * (3/2)^N) := by
  constructor
  · rintro ⟨D, hd, he, ht⟩
    obtain ⟨hl,hu⟩ := hd.compl.prob (tensorPowerMat_isQuantumState hx p)
    exact (binMiss_optimal p hx hz hd he).trans ((binStart_flag_iff N hl hu).mp ht)
  · intro h
    obtain ⟨he,hz'⟩ := binFlagProj_joint p Z
    refine ⟨_,he,hz',?_⟩
    rw [sub_sub_cancel,binMiss_power p hx,Complex.ofReal_re]
    obtain ⟨_,_,_,hl,hu⟩ := binMiss_data (Z := Z) hx
    exact (binStart_flag_iff N (pow_nonneg hl p) (pow_le_one₀ hl hu)).mpr h

end QuantumCommon
