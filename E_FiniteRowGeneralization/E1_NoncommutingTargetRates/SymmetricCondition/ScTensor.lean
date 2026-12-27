import Mathlib

namespace SymmetricCondition
open Finset Matrix
variable {I : Type}

scoped notation "Tens" => (fun {ι : Type} (n : ℕ) (A : Matrix ι ι ℂ) =>
  Matrix.of fun x y : Fin n → ι => ∏ l, A (x l) (y l))

theorem tens_apply (n : ℕ) (A : Matrix I I ℂ) (x y : Fin n → I) :
    Tens n A x y = ∏ l, A (x l) (y l) := rfl

theorem tens_mul [Fintype I] (n : ℕ) (A B : Matrix I I ℂ) :
    Tens n (A * B) = Tens n A * Tens n B := by
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem tens_star (n : ℕ) (A : Matrix I I ℂ) :
    Tens n Aᴴ = (Tens n A)ᴴ := by
  ext x y
  simp [star_prod]

end SymmetricCondition
