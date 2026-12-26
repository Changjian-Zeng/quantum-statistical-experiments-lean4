import QuantumCommon.Core

/-! Recovering the normalization and the entire action from the Choi entries. -/
noncomputable section
namespace QuantumCommon
open Matrix

def spinChoi {G H : Type} (L : Matrix H G ℂ) : (G × H × G × H) → ℂ :=
  fun i => L i.2.1 i.1 * star (L i.2.2.2 i.2.2.1)

theorem spin_choi {G H : Type} [Fintype G] [Fintype H] {r s : ℕ}
    (M : Fin r → Matrix H G ℂ) (L : Fin s → Matrix H G ℂ)
    (h : (∑ j, spinChoi (M j)) = ∑ j, spinChoi (L j)) :
    (∑ j, (M j)ᴴ * M j) = ∑ j, (L j)ᴴ * L j ∧
      ∀ X : Matrix G G ℂ, (∑ j, M j * X * (M j)ᴴ) = ∑ j, L j * X * (L j)ᴴ := by
  have he (a : G) (i : H) (b : G) (k : H) :
      ∑ j, M j i a * star (M j k b) = ∑ j, L j i a * star (L j k b) := by
    simpa only [Finset.sum_apply, spinChoi] using congrFun h (a,i,b,k)
  constructor
  · ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [mul_comm] using he b i a i
  · intro X
    ext i k
    have aux {n : ℕ} (A : Fin n → Matrix H G ℂ) :
        (∑ j, A j * X * (A j)ᴴ) i k =
          ∑ b, ∑ a, (∑ j, A j i a * star (A j k b)) * X a b := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
    simp only [aux, he]

end QuantumCommon
