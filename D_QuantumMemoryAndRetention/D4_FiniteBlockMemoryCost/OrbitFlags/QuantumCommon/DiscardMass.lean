import QuantumCommon.ParallelData
import QuantumCommon.Discard

/-! Discard the returned tensor factor using one channel for both rows.
All parameters here are local to a single input and output block. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder Kronecker

variable {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
  [DecidableEq J] [DecidableEq κ] {A B : Sq I} {C D : Sq J} {K L : Sq κ}

/-- Positive trace preservation suffices on the joint system. -/
theorem kept_mass_upper_ptp (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) (tk : K.trace = 1) (tl : L.trace = 1)
    (h : PositiveExact (binaryRows (A ⊗ₖ K) (B ⊗ₖ L))
      (binaryRows (C ⊗ₖ K) (D ⊗ₖ L))) :
    sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) ≤ sSup (commonTraces C D) := by
  have hdrop : Exact (binaryRows (C ⊗ₖ K) (D ⊗ₖ L)) (binaryRows C D) := by
    rw [binary_tensor_rows]
    apply exact_drop
    intro i
    fin_cases i
    · exact tk
    · exact tl
  exact common_sup_mono (ha.kronecker hk) (hb.kronecker hl)
    (positive_exact_trans h (exact_positive hdrop))

theorem kept_mass_upper [DecidableEq I] (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) (tk : K.trace = 1) (tl : L.trace = 1)
    (h : Exact (binaryRows (A ⊗ₖ K) (B ⊗ₖ L))
      (binaryRows (C ⊗ₖ K) (D ⊗ₖ L))) :
    sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) ≤ sSup (commonTraces C D) :=
  kept_mass_upper_ptp ha hb hk hl tk tl (exact_positive h)

end QuantumCommon
