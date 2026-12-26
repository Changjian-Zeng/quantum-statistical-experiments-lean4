import QuantumCommon.JdGramAux
import QuantumCommon.JdGramFactor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I O F E τ : Type} {δ : τ → Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype E]
  [Fintype τ] [∀ i, Fintype (δ i)]

/-- Prescribed success columns and one positive completion on the entire input.
No injectivity, overlap or lower bound on a branch probability is required. -/
theorem jdGram_exact
    (A : Matrix I (Σ i, δ i) ℂ) (X : (i : τ) → Matrix (δ i) (δ i) ℂ)
    (L : E → Matrix O (Σ i, δ i) ℂ) (z : τ → F → ℂ)
    (B : Matrix (Σ i, δ i) (Σ i, δ i) ℂ)
    (hX : ∀ i, (X i).PosSemidef)
    (htr : ∀ i, (columns A i * X i * (columns A i)ᴴ).trace = 1)
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (hB : B.PosSemidef)
    (hg : ∀ x y, (star (z x.1) ⬝ᵥ z y.1) * B x y = (Aᴴ * A - ∑ e, (L e)ᴴ * L e) x y) :
    let S := fun i => ∑ e, columns (L e) i * X i * (columns (L e) i)ᴴ
    Exact (fun i => columns A i * X i * (columns A i)ᴴ)
      (fun i => fromBlocks (S i) 0 0 (((1 - (S i).trace.re : ℝ) : ℂ) • vecProj (z i))) := by
  classical
  intro S
  obtain ⟨W,hW⟩ := (jdGram_factor z (Aᴴ * A - ∑ e, (L e)ᴴ * L e)).mp ⟨B,hB,hg⟩
  have he := jdGram_join A (fun i => insertCol (δ := δ) i * X i * (insertCol (δ := δ) i)ᴴ)
    L (jdGramLoss z W) (by rw [hW, add_comm, sub_add_cancel])
  have hS (i) : (S i).PosSemidef :=
    posSemidef_sum _ (fun e _ => (hX i).mul_mul_conjTranspose_same (columns (L e) i))
  apply jdGram_normalize htr hS (R := fun i => vecProj (z i))
    (fun i => (jdGram_ray_state (hz i)).2)
    (fun i => (columns W i * X i * (columns W i)ᴴ).trace)
  simpa only [S, jdGram_restrict, jdGram_loss_output] using he

end QuantumCommon
