import QuantumCommon.JdGramPairInput
import QuantumCommon.WinPsiStack

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {I K P H D : Type}

def jdGramCut [Fintype P] [DecidableEq D] (J : Matrix D P ℂ) : Sq D := 1 - J * Jᴴ

variable [Fintype P] [Fintype D] [DecidableEq D] [DecidableEq P]

theorem jdGram_cut_sq {J : Matrix D P ℂ} (hj : Jᴴ * J = 1) :
    jdGramCut J * jdGramCut J = jdGramCut J := by
  rw [jdGramCut, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc J, hj, Matrix.mul_one, sub_self, Matrix.zero_mul, sub_zero]

theorem jdGram_tight [Fintype K] {J : Matrix D P ℂ} {L : Matrix K D ℂ}
    (hj : Jᴴ * J = 1) (hl : (1 - Lᴴ * L).PosSemidef)
    (hk : (L * J)ᴴ * (L * J) = 1) : Lᴴ * L * J = J := by
  have he : Jᴴ * (1 - Lᴴ * L) * J = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hj, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ L J, ← conjTranspose_mul, hk, sub_self]
  have hz := QuantumErasure.kill_of_no_error J hl (by rw [QuantumErasure.outcome_trace, he, trace_zero])
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
  exact hz.symm

variable {δ : Fin 2 → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [Fintype I] [Fintype K]

theorem jdGram_private (A : (i : Fin 2) → Matrix I (δ i) ℂ)
    (L : (i : Fin 2) → Matrix K (δ i) ℂ) (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (ha : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hl : ∀ i, (1 - (L i)ᴴ * L i).PosSemidef)
    (hk : ∀ i, (L i * J i)ᴴ * (L i * J i) = 1)
    (hu : ∀ i j, A i * J i = A j * J j) (hv : ∀ i j, L i * J i = L j * J j)
    (i j : Fin 2) :
    (jdGramCut (J i))ᴴ * ((A i)ᴴ * A j - (L i)ᴴ * L j) * jdGramCut (J j) =
      (A i)ᴴ * A j - (L i)ᴴ * L j := by
  have h (a b : Fin 2) :
      ((A a)ᴴ * A b - (L a)ᴴ * L b) * jdGramCut (J b) = (A a)ᴴ * A b - (L a)ᴴ * L b := by
    rw [jdGramCut, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ (J b),
      Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc (L a)ᴴ, hu b a, hv b a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc (L a)ᴴ, ha, Matrix.one_mul,
      jdGram_tight (hj a) (hl a) (hk a), sub_self, Matrix.zero_mul, sub_zero]
  rw [Matrix.mul_assoc, h]
  simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose]
    using congrArg Matrix.conjTranspose (h j i)

end QuantumCommon
