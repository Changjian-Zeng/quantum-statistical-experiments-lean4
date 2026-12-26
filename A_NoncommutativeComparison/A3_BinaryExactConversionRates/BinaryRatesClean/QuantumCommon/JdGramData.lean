import QuantumCommon.JdGramInput
import QuantumCommon.Parallel

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {I H P : Type} {δ : Fin 2 → Type}

def jdGramWordCols (A : (i : Fin 2) → Matrix I (δ i) ℂ) (n : ℕ) :
    Matrix (Fin n → I) (Σ i, Fin n → δ i) ℂ :=
  assemble (δ := fun i => Fin n → δ i) (fun i => jdGramTensor (A i) n)

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] [Fintype P] [DecidableEq P]

omit [∀ i, DecidableEq (δ i)] in
/-- Lift a single physical preprocessing map to the same tensor coordinates
as the geometric and weighted estimates. -/
theorem jdGram_pre {Z : Fin 2 → Sq H}
    (A : (i : Fin 2) → Matrix I (δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (hpre : Exact Z (fun i => A i * X i * (A i)ᴴ)) (n : ℕ) :
    Exact (fcBlock Z n) (fun i => columns (jdGramWordCols A n) i * tensorPowerMat (X i) n *
      (columns (jdGramWordCols A n) i)ᴴ) := by
  have he (i : Fin 2) : columns (jdGramWordCols A n) i * tensorPowerMat (X i) n *
      (columns (jdGramWordCols A n) i)ᴴ = tensorPowerMat (A i * X i * (A i)ᴴ) n := by
    change jdGramTensor (A i) n * jdGramTensor (X i) n * (jdGramTensor (A i) n)ᴴ =
      jdGramTensor (A i * X i * (A i)ᴴ) n
    rw [jdGram_tensor_star, jdGram_tensor_mul, jdGram_tensor_mul]
  simpa only [he, fcBlock] using exact_power hpre n

/-- Inputs for the compressed screen. No new block-level geometric assumptions. -/
theorem jdGram_word_data {Z : Fin 2 → Sq H}
    (A : (i : Fin 2) → Matrix I (δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (hX : ∀ i, IsQuantumState (X i))
    (hpre : Exact Z (fun i => A i * X i * (A i)ᴴ))
    (hD : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hu : ∀ i j, A i * J i = A j * J j) {ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ 1)
    (hc : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (n : ℕ) :
    let D := columns (jdGramWordCols A n)
    let U := fun i => jdGramTensor (J i) n
    let Q := fun i => jdGramCut (U i)
    (∀ i, IsQuantumState (tensorPowerMat (X i) n)) ∧
    Exact (fcBlock Z n) (fun i => D i * tensorPowerMat (X i) n * (D i)ᴴ) ∧
    (∀ i, (D i)ᴴ * D i = 1) ∧
    (∀ i, (U i)ᴴ * U i = 1) ∧
    (∀ i j, D i * U i = D j * U j) ∧
    (∀ y, jdGramSize (((Q 0)ᴴ * ((D 0)ᴴ * D 1) * Q 1) *ᵥ y) ≤ ρ * jdGramSize y) :=
  ⟨fun i => tensorPowerMat_isQuantumState (hX i) n, jdGram_pre A X hpre n,
    fun i => jdGram_tensor_iso (hD i) n, fun i => jdGram_tensor_iso (hj i) n,
    fun i j => jdGram_tensor_agree (hu i j) n,
    jdGram_all_words (hD 0) (hD 1) (hj 0) (hj 1) (hu 0 1) hρ ht hc n⟩

end QuantumCommon
