import QuantumCommon.JdActInstrument
import QuantumCommon.JdDelivery

/-! Physical meaning of the read hypothesis. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {R : Fin 2 → Sq K}
  {p : Fin 2 → ℝ}

/-- Trace normalization on the two target sectors suffices to recover the
    probability bounds for the given weights. -/
theorem jdAct_probability (hz : ∀ i, (Z i).PosSemidef)
    (hy : ∀ i, (Y i).trace = 1) (hr : ∀ i, (R i).trace = 1)
    (h : Exact Z (fun i => fromBlocks ((p i : ℂ) • Y i) 0 0 (((1-p i : ℝ) : ℂ) • R i)))
    (i : Fin 2) : 0 ≤ p i ∧ p i ≤ 1 := by
  obtain ⟨P,Q,_,hw⟩ := jdAct_flags_iff.mp h
  have hs := (Complex.nonneg_iff.mp (P.apply_posSemidef (hz i)).trace_nonneg).1
  have hf := (Complex.nonneg_iff.mp (Q.apply_posSemidef (hz i)).trace_nonneg).1
  rw [(hw i).1, trace_smul, smul_eq_mul, hy, mul_one, Complex.ofReal_re] at hs
  rw [(hw i).2, trace_smul, smul_eq_mul, hr, mul_one, Complex.ofReal_re] at hf
  exact ⟨hs, sub_nonneg.mp hf⟩

/-- The read assumption is equivalent to one normalized pair of physical
    operations on both input states, with possibly different success rates. -/
theorem jdAct_physical_iff (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : ∀ i, IsQuantumState (R i)) :
    JdRead Z Y R ↔
      ∃ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∃ P : CPMap I J, ∃ Q : CPMap I K, P.krausSum + Q.krausSum = 1 ∧
          ∀ i, P.apply (Z i) = (p i : ℂ) • Y i ∧
            Q.apply (Z i) = ((1-p i : ℝ) : ℂ) • R i := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, jdAct_probability (fun i => (hz i).1) (fun i => (hy i).2)
      (fun i => (hr i).2) h, jdAct_flags_iff.mp h⟩
  · rintro ⟨p,_,h⟩
    exact ⟨p, jdAct_flags_iff.mpr h⟩

end QuantumCommon
