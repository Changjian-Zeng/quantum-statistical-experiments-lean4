import QuantumCommon.JdGramSeed
import QuantumCommon.JdGramTensor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {D H I P : Type} [Fintype D] [Fintype H] [Fintype P] [Fintype I]
  [DecidableEq D] [DecidableEq H] [DecidableEq P]

theorem jdGram_cut_pos {J : Matrix D P ℂ} (hj : Jᴴ * J = 1) :
    (1 - J * Jᴴ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (jdGramCut J)
  rw [jdGram_cut_adjoint, jdGram_cut_sq hj] at h
  exact h

omit [Fintype D] in
theorem jdGram_overlap_effect {A : Matrix I H ℂ} {B : Matrix I D ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) : (1 - (Aᴴ * B)ᴴ * (Aᴴ * B)).PosSemidef := by
  let _ : DecidableEq I := Classical.decEq I
  have h := (jdGram_cut_pos ha).conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hb] at h
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- The original single-copy overlap bound works without deterioration at
every word length, for different row dimensions and a shared isometry. -/
theorem jdGram_all_words {A : Matrix I H ℂ} {B : Matrix I D ℂ}
    {U : Matrix H P ℂ} {J : Matrix D P ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1)
    (he : A * U = B * J) {ρ : ℝ} (hr : 0 ≤ ρ) (ht : ρ ≤ 1)
    (hc : ∀ x, jdGramSize (((jdGramCut U)ᴴ * (Aᴴ*B) * jdGramCut J) *ᵥ x) ≤
      ρ * jdGramSize x)
    (n : ℕ) (x : (Fin n → D) → ℂ) :
    jdGramSize (((jdGramCut (jdGramTensor U n))ᴴ *
      ((jdGramTensor A n)ᴴ * jdGramTensor B n) * jdGramCut (jdGramTensor J n)) *ᵥ x) ≤
      ρ * jdGramSize x := by
  let C := Aᴴ * B
  have h₁ : Cᴴ * U = J := by
    rw [show C = Aᴴ * B from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, he, ← Matrix.mul_assoc, hb, Matrix.one_mul]
  have h₂ : C * J = U := by
    rw [show C = Aᴴ * B from rfl, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, ha, Matrix.one_mul]
  have hs := jdGram_seed hr ht C J hj (by rw [Matrix.mul_assoc, h₂, h₁])
    (fun y => by rw [← jdGram_remove_left C J U hj h₁]; exact hc y)
  have hp : (J * Jᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Jᴴ
  refine jdGram_word_cross hr hp (jdGram_cut_pos hj) (posSemidef_conjTranspose_mul_self C)
    (jdGram_overlap_effect ha hb) hs n (jdGramTensor J n) _
    (jdGram_tensor_iso hj n) ?_ ?_ (jdGramTensor U n) (jdGram_tensor_iso hu n) x
  · rw [jdGram_tensor_star, jdGram_tensor_mul]
    rfl
  · rw [jdGram_tensor_star, jdGram_tensor_mul, jdGram_tensor_star, jdGram_tensor_mul]
    rfl

end QuantumCommon
