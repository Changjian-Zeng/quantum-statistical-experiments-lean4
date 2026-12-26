import QuantumFlags.Source

/-! Restriction to physical output frames. Zero-weight labels need not
carry isometric frames. Support identities suffice for the two Gram sums. -/
namespace QuantumFlags
open Matrix

variable {H O I J R : Type*} [Fintype H] [Fintype O] [Fintype J] [Fintype R]

/-- Compress an output identity onto one label. -/
theorem frame_output [Fintype I] [DecidableEq J] [DecidableEq O]
    (a : J → ℝ) (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (B : J → Matrix H O ℂ) (T : J → R → Matrix H I ℂ)
    (ha : ∀ j, 0 ≤ a j)
    (orth : ∀ k l, 0 < a l → (B k)ᴴ * B l = if k = l then 1 else 0)
    (out : ∑ j, a j • (∑ r, T j r * X * (T j r)ᴴ) =
      ∑ k, a k • (B k * U * (B k)ᴴ)) (k : J) :
    ∑ j, a j • (∑ r, ((B k)ᴴ * T j r) * X * ((B k)ᴴ * T j r)ᴴ) = a k • U := by
  calc
    _ = (B k)ᴴ * (∑ j, a j • (∑ r, T j r * X * (T j r)ᴴ)) * B k := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by
      rw [out, Matrix.mul_sum, Matrix.sum_mul]
      have term (l : J) :
          (B k)ᴴ * (a l • (B l * U * (B l)ᴴ)) * B k =
          if k = l then a l • U else 0 := by
        rcases (ha l).eq_or_lt with e | e
        · simp [← e]
        have gram := orth k l e
        have dual := congrArg Matrix.conjTranspose gram
        by_cases eq : k = l <;>
          simp only [eq, ite_true, ite_false, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
            Matrix.conjTranspose_zero] at gram dual ⊢ <;>
          rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            gram, Matrix.mul_assoc, dual] <;> simp
      simp_rw [term]
      simp

omit [Fintype R] in
/-- Expand the left supported vector, with no assumption on the right one. -/
private theorem frame_inner (B : J → Matrix H O ℂ) (T W : Matrix H I ℂ)
    (left : (∑ k, B k * (B k)ᴴ) * T = T) :
    (∑ k, ((B k)ᴴ * T)ᴴ * ((B k)ᴴ * W)) = Tᴴ * W := by
  have h := congrArg (fun A : Matrix H I ℂ => Aᴴ * W) left
  simpa only [Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- No normalization of the individual frames is required. -/
theorem frame_tp (B : J → Matrix H O ℂ) (T : R → Matrix H I ℂ)
    (left : ∀ r, (∑ k, B k * (B k)ᴴ) * T r = T r) :
    (∑ k, ∑ r, ((B k)ᴴ * T r)ᴴ * ((B k)ᴴ * T r)) = ∑ r, (T r)ᴴ * T r := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => frame_inner B (T r) (T r) (left r)

/-- The scalar is the overlap of the left frame with the right frame,
in that order. -/
theorem frame_cross [DecidableEq J] [DecidableEq O] (B C : J → Matrix H O ℂ)
    (T W : R → Matrix H I ℂ) (d : J → ℂ)
    (orth : ∀ k l, (B k)ᴴ * C l = if k = l then d k • (1 : Matrix O O ℂ) else 0)
    (left : ∀ r, (∑ k, B k * (B k)ᴴ) * T r = T r)
    (right : ∀ r, (∑ k, C k * (C k)ᴴ) * W r = W r) :
    (∑ k, ∑ r, d k • (((B k)ᴴ * T r)ᴴ * ((C k)ᴴ * W r))) = ∑ r, (T r)ᴴ * W r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← frame_inner B (T r) (W r) (left r)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have proj : (B k)ᴴ * W r = d k • ((C k)ᴴ * W r) := by
    calc
      _ = (B k)ᴴ * ((∑ l, C l * (C l)ᴴ) * W r) := by rw [right]
      _ = _ := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_assoc, orth]
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
          intro l _ hl
          simp [Ne.symm hl])]
        simp [Matrix.smul_mul]
  rw [proj, Matrix.mul_smul]

end QuantumFlags
