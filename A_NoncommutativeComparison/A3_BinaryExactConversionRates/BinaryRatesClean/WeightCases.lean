import OneNegative
import NormalizeSign
import SlopeOrder

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable [Fintype L] [DecidableEq L]

def PositiveWeights (w p : L → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧
    let d := ∑ i, p i / w i
    1 ≤ d ∧ (∀ i, 0 ≤ (p i / w i) / d) ∧ ∑ i, (p i / w i) / d = 1

def NegativeWeights (w p : L → ℝ) (j : L) : Prop :=
  w j < 0 ∧ (∀ i, i ≠ j → 0 < w i) ∧ (∑ i, p i / w i) ≤ 0 ∧
    let d := p j / (-w j)
    0 < d ∧ ∃ q : L → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      (∀ i, i ≠ j → q i = (p i / w i) / d) ∧
      q j = 1 - ∑ i ∈ Finset.univ.erase j, q i

theorem weight_cases (hw : OpenPowers w) (r : Reading w f)
    (hp : ∀ i, 0 < coeff w f i) :
    PositiveWeights w (coeff w f) ∨ ∃ j, NegativeWeights w (coeff w f) j := by
  by_cases h : ∀ i, 0 < w i
  · exact Or.inl ⟨h,normalized_positive hw (coeff_nonneg hw r)
      (fun i hi => ((h i).not_ge hi.le).elim) (coeff_sum hw r)⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have neg := lt_of_le_of_ne hj (hw j).2.2
  have pos (i : L) (ne : i ≠ j) : 0 < w i := by
    rcases lt_or_gt_of_ne (hw i).2.2 with hi|hi
    · exact (ne (negative_unique hw r hi neg (hp i) (hp j))).elim
    · exact hi
  have bound := signed_slope hw r neg (hp j)
  exact Or.inr ⟨j,neg,pos,bound,normalized_negative hw (coeff_nonneg hw r)
    neg (hp j) (fun i ne hi => ((pos i ne).not_ge hi.le).elim) bound⟩

end SingleSign
#print axioms SingleSign.PositiveWeights
#print axioms SingleSign.NegativeWeights
#print axioms SingleSign.weight_cases
