import QuantumFlags.Source

/-! Embedding a system along one auxiliary vector, with the auxiliary on
the right at input and on the left at output. The formulas hold for
arbitrary vectors and do not require a complete orthonormal basis. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped Kronecker

variable {H J : Type*}

def rayInner [Fintype H] (x y : H → ℂ) : ℂ :=
  ∑ h, star (x h) * y h

def rayIn (I : Type*) [DecidableEq I] (x : H → ℂ) : Matrix (I × H) I ℂ :=
  Matrix.of fun a i => if a.1 = i then x a.2 else 0

def rayOut (O : Type*) [DecidableEq O] (x : H → ℂ) : Matrix (H × O) O ℂ :=
  Matrix.of fun a i => if a.2 = i then x a.1 else 0

def rayState [Fintype J] (a : J → ℝ) (x : J → H → ℂ) : Matrix H H ℂ :=
  ∑ j, a j • vecMulVec (x j) (star (x j))

theorem rayIn_inner [Fintype H] (I : Type*) [Fintype I] [DecidableEq I] (x y : H → ℂ) :
    (rayIn I x)ᴴ * rayIn I y = rayInner x y • (1 : Matrix I I ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ h
    simp [rayIn, h])]
  by_cases h : i = j <;> simp [rayIn, rayInner, h]

theorem rayOut_inner [Fintype H] (O : Type*) [Fintype O] [DecidableEq O] (x y : H → ℂ) :
    (rayOut O x)ᴴ * rayOut O y = rayInner x y • (1 : Matrix O O ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ h
    simp [rayOut, h])]
  by_cases h : i = j <;> simp [rayOut, rayInner, h]

theorem rayIn_state {I : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix I I ℂ) (a : J → ℝ) (x : J → H → ℂ) :
    X ⊗ₖ rayState a x = ∑ j, a j • (rayIn I (x j) * X * (rayIn I (x j))ᴴ) := by
  ext ⟨i,h⟩ ⟨k,g⟩
  simp only [Matrix.kronecker_apply, rayState, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, rayIn, ite_mul, mul_ite, apply_ite star]
  ring

theorem rayOut_state {O : Type*} [Fintype O] [DecidableEq O] [Fintype J]
    (U : Matrix O O ℂ) (a : J → ℝ) (x : J → H → ℂ) :
    rayState a x ⊗ₖ U = ∑ j, a j • (rayOut O (x j) * U * (rayOut O (x j))ᴴ) := by
  ext ⟨h,i⟩ ⟨g,k⟩
  simp only [Matrix.kronecker_apply, rayState, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, rayOut, ite_mul, mul_ite, apply_ite star]
  ring

end QuantumFlags
