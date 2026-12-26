import QuantumCommon.JdGramAllWords
import QuantumCommon.JdGramExplicit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

/-- A physical, unmarked tensor block. Only the success columns are chosen
at length n. The input overlap bound and the two rays are fixed at one copy. -/
theorem jdGram_word_input {I O P E : Type} {δ : Fin 2 → Type}
    [Fintype I] [Fintype O] [Fintype P] [DecidableEq P] [Fintype E]
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {Z : Fin 2 → Sq I} {S : Fin 2 → Sq O}
    (A : (i : Fin 2) → Matrix I (δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (hX : ∀ i, (X i).PosSemidef)
    (ha : ∀ i, A i * X i * (A i)ᴴ = Z i)
    (hD : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hu : ∀ i j, A i * J i = A j * J j)
    {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ < 1) (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (hc : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (n : ℕ) (L : E → Matrix O (Σ i, Fin n → δ i) ℂ)
    (hs : ∀ i, (∑ e, columns (L e) i * tensorPowerMat (X i) n * (columns (L e) i)ᴴ) = S i) :
    let K := columns (winPsiStack L)
    let U := fun i => jdGramTensor (J i) n
    (∀ i, (1 - (K i)ᴴ * K i).PosSemidef) →
    (∀ i, (K i * U i)ᴴ * (K i * U i) = 1) →
    (∀ i j, K i * U i = K j * U j) →
    (∀ i x, jdGramSize ((K i * jdGramCut (U i)) *ᵥ x) ≤ ξ * jdGramSize x) →
    JdGramInput (fcBlock Z n) S (jdGramRays ((1+ρ)/2)) := by
  intro K U hl hk hv hL
  let D := assemble (δ := fun i => Fin n → δ i) (fun i => jdGramTensor (A i) n)
  have he (i) : columns D i * tensorPowerMat (X i) n * (columns D i)ᴴ = fcBlock Z n i := by
    change jdGramTensor (A i) n * jdGramTensor (X i) n * (jdGramTensor (A i) n)ᴴ =
      jdGramTensor (Z i) n
    rw [jdGram_tensor_star, jdGram_tensor_mul, jdGram_tensor_mul, ha]
  exact jdGram_geometry D (fun i => tensorPowerMat (X i) n) L U
    (fun i => tensorPowerMat_posSemidef (hX i) n) he hs hρ hξ (jdGram_rays hρ ht).2.1
    (fun i => jdGram_tensor_iso (hD i) n) (fun i => jdGram_tensor_iso (hj i) n)
    hl hk (fun i j => jdGram_tensor_agree (hu i j) n) hv hL
    (jdGram_all_words (hD 0) (hD 1) (hj 0) (hj 1) (hu 0 1) hρ ht.le hc n)

end QuantumCommon
