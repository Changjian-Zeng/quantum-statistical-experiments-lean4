import NcLayer
import NcPathFrame

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O R : Type} [Fintype D] [Fintype I] [Fintype O] [Fintype R]
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq R]


scoped notation "BoxMat" => (fun {D U I R : Type} {m : ℕ}
    (F : Fin m → Matrix D U ℂ) (A : Matrix I R ℂ) =>
  Matrix.of fun (x : Space m D I) (y : Space m U R) =>
    A (Prod.snd x) (Prod.snd y) * ∏ j, F j (Prod.fst x j) (Prod.fst y j))
scoped notation "FrameMat" => (fun {D U : Type} (m : ℕ) (I : Type) [DecidableEq I]
   (V : Matrix D U ℂ) => BoxMat (fun _ : Fin m => V) (1 : Sq I))

omit [Fintype D] [Fintype I] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq U]
    [DecidableEq Q] [DecidableEq I] [DecidableEq O] [DecidableEq R] in
theorem box_mul (F : Fin m → Matrix D U ℂ) (G : Fin m → Matrix U Q ℂ)
    (A : Matrix I O ℂ) (Z : Matrix O R ℂ) :
    BoxMat F A * BoxMat G Z = BoxMat (fun j => F j * G j) (A * Z) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [of_apply,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Fintype D] [Fintype U] [DecidableEq D] [DecidableEq U] in
theorem frame_star (m : ℕ) (I : Type) [DecidableEq I] (V : Matrix D U ℂ) :
    (FrameMat m I V)ᴴ = FrameMat m I Vᴴ := by
  ext x y
  simp [conjTranspose_apply,Matrix.one_apply,eq_comm]
  split <;> simp

omit [Fintype D] [DecidableEq D] [DecidableEq U] in
theorem frame_conj (V : Matrix D U ℂ) (F : Fin m → Sq U) (P : Sq I) :
    FrameMat m I V * FloorTensor F P * (FrameMat m I V)ᴴ =
      FloorTensor (fun j => V * F j * Vᴴ) P := by
  change FrameMat m I V * BoxMat F P * (FrameMat m I V)ᴴ =
    BoxMat (fun j => V * F j * Vᴴ) P
  rw [frame_star,box_mul,box_mul,Matrix.one_mul,Matrix.mul_one]

end NoncommutingTargetRates
