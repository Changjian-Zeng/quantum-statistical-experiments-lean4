import TraceCharacter
import ExteriorRows

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
set_option maxHeartbeats 1600000

variable {L : Type} {v : L → ℝ} {g : Packet L → ℝ}

theorem exterior_value [Fintype L] (r : Ordinary v g) (X : Packet L) [Nonempty X.D]
    {A : ℕ → Packet L} (h : Exterior X A) (n : ℕ) :
    altValue (characterOf r X) n = entries g X A n := by
  obtain ⟨U, i, p, u⟩ := h n
  rw [entries, ← evaluate_frame r u i p, altValue]
  simp only [characterOf, readPerm, words_value r, Complex.ofReal_pow, evaluate, altMean,
    Fintype.card_perm, Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum, ← mul_div_assoc, ← Finset.sum_div]

end TraceStates
#print axioms TraceStates.exterior_value
