import QuantumCommon.JdGramCut

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {I O E P F : Type} {δ : Fin 2 → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [Fintype I] [Fintype O] [Fintype E] [Fintype P] [DecidableEq P] [Fintype F]

omit [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] in
theorem jdGram_piece (A : Matrix I (Σ i, δ i) ℂ) (L : E → Matrix O (Σ i, δ i) ℂ)
    (i j : Fin 2) :
    jdGramPart (Aᴴ * A - ∑ e, (L e)ᴴ * L e) i j =
      (columns A i)ᴴ * columns A j -
      (columns (winPsiStack L) i)ᴴ * columns (winPsiStack L) j := by
  rw [← winPsiStack_gram]
  ext a b : 1
  simp [jdGramPart, columns, Matrix.mul_apply]

/-- Common isometries remove the entire shared part. The two remaining
norm estimates are Euclidean operator bounds, with no choice of private bases. -/
theorem jdGram_geometry {Z : Fin 2 → Sq I} {S : Fin 2 → Sq O} {z : Fin 2 → F → ℂ}
    (A : Matrix I (Σ i, δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (L : E → Matrix O (Σ i, δ i) ℂ) (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (hX : ∀ i, (X i).PosSemidef)
    (ha : ∀ i, columns A i * X i * (columns A i)ᴴ = Z i)
    (hs : ∀ i, (∑ e, columns (L e) i * X i * (columns (L e) i)ᴴ) = S i)
    {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (hz : ∀ i j, star (z i) ⬝ᵥ z j = ((if i = j then 1 else (1+ρ)/2 : ℝ) : ℂ)) :
    let D := columns A
    let K := columns (winPsiStack L)
    let Q := fun i => jdGramCut (J i)
    (∀ i, (D i)ᴴ * D i = 1) →
    (∀ i, (J i)ᴴ * J i = 1) →
    (∀ i, (1 - (K i)ᴴ * K i).PosSemidef) →
    (∀ i, (K i * J i)ᴴ * (K i * J i) = 1) →
    (∀ i j, D i * J i = D j * J j) →
    (∀ i j, K i * J i = K j * J j) →
    (∀ i x, jdGramSize ((K i * Q i) *ᵥ x) ≤ ξ * jdGramSize x) →
    (∀ y, jdGramSize (((Q 0)ᴴ * ((D 0)ᴴ * D 1) * Q 1) *ᵥ y) ≤ ρ * jdGramSize y) →
    JdGramInput Z S z := by
  intro D K Q hD hj hl hk hu hv hL hC
  have eq (i j) (x : δ i → ℂ) (y : δ j → ℂ) :
      star x ⬝ᵥ (jdGramPart (Aᴴ * A - ∑ e, (L e)ᴴ * L e) i j *ᵥ y) =
        star (Q i *ᵥ x) ⬝ᵥ (((D i)ᴴ * D j - (K i)ᴴ * K j) *ᵥ (Q j *ᵥ y)) := by
    rw [jdGram_piece, ← jdGram_compress]
    exact congrArg (fun M => star x ⬝ᵥ (M *ᵥ y))
      (jdGram_private D K J hD hj hl hk hu hv i j).symm
  have hb i := jdGram_cut_norm (hj i) (K i) (hL i)
  refine jdGram_pair_input A X L _ hX ha hs rfl hρ hξ
    (fun i x => jdGramSize (Q i *ᵥ x)) ?_ ?_ hz
  · intro i x
    rw [eq, hD]
    exact jdGram_diag_bound _ _ (hb i x)
  · intro x y
    rw [eq]
    exact jdGram_off_bound _ _ _ _ _ (hb 0 x) (hb 1 y)
      (jdGram_cut_cross (hj 0) (hj 1) _ hC x y)

end QuantumCommon
