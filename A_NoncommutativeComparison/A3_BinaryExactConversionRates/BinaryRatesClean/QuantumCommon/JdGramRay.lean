import QuantumCommon.Joint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {F H τ : Type} {δ : τ → Type}

def jdGramLoss (z : τ → F → ℂ) (W : Matrix H (Σ i, δ i) ℂ) (b : H) :
    Matrix F (Σ i, δ i) ℂ :=
  Matrix.of fun a x => z x.1 a * W b x

theorem jdGram_loss [Fintype F] [Fintype H]
    (z : τ → F → ℂ) (W : Matrix H (Σ i, δ i) ℂ) (x y : Σ i, δ i) :
    (∑ b, (jdGramLoss z W b)ᴴ * jdGramLoss z W b) x y =
      (star (z x.1) ⬝ᵥ z y.1) * (Wᴴ * W) x y := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, jdGramLoss,
    Matrix.of_apply, star_mul, dotProduct, Pi.star_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem jdGram_loss_output [Fintype H] [∀ i, Fintype (δ i)]
    (z : τ → F → ℂ) (W : Matrix H (Σ i, δ i) ℂ) (i : τ) (X : Matrix (δ i) (δ i) ℂ) :
    (∑ b, columns (jdGramLoss z W b) i * X * (columns (jdGramLoss z W b) i)ᴴ) =
      (columns W i * X * (columns W i)ᴴ).trace • vecProj (z i) := by
  ext a c : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply,
    vecProj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columns, submatrix_apply,
    id_eq, jdGramLoss, Matrix.of_apply, star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem jdGram_ray_state [Fintype F] {z : F → ℂ} (h : star z ⬝ᵥ z = 1) :
    IsQuantumState (vecProj z) := by
  refine ⟨vecProj_posSemidef z, ?_⟩
  rw [vecProj, trace_vecMulVec, dotProduct_comm, h]

end QuantumCommon
