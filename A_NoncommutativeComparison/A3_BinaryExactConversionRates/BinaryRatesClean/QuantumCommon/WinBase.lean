import BinomialTransfer

noncomputable section
namespace QuantumCommon

def WinBand (K : ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ z α β : ℝ, 1/2 ≤ z ∧ z ≤ 2 ∧ 0 < β ∧
    ∀ i : ℕ, i ≤ K → α + β * binSum z i < F i ∧ F i < α + β * binSum z (i+1)

end QuantumCommon
