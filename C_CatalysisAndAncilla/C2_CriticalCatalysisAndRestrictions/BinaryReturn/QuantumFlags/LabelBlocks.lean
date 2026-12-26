import QuantumFlags.Source

/-! A joint measurement on a quantum system and a classical register
restricts to a measurement for each label. The same restrictions work
simultaneously for all input matrices and all label weights. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I J M : Type*} [DecidableEq J]

def labelState (a : J → ℝ) : Matrix J J ℂ := diagonal (fun j => (a j : ℂ))

def labelEffect (E : I → Matrix (M × J) (M × J) ℂ) (j : J) (i : I) :
    Matrix M M ℂ :=
  (E i).submatrix (fun x => (x,j)) (fun x => (x,j))

variable [Fintype J] [Fintype M]

theorem label_trace (E : I → Matrix (M × J) (M × J) ℂ)
    (X : Matrix M M ℂ) (a : J → ℝ) (i : I) :
    trace ((X ⊗ₖ labelState a) * E i) =
      ∑ j, (a j : ℂ) * trace (X * labelEffect E j i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, labelState, Matrix.diagonal_apply, labelEffect, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro k _ h
    rw [ite_eq_right (Ne.symm h), mul_zero, zero_mul])]
  rw [ite_eq_left rfl]
  ring

theorem label_measurement [Fintype I] [DecidableEq M]
    (E : I → Matrix (M × J) (M × J) ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    (∀ j i, (labelEffect E j i).PosSemidef) ∧
    (∀ j, ∑ i, labelEffect E j i = 1) ∧
    ∀ (X : Matrix M M ℂ) (a : J → ℝ) (i : I),
      ((X ⊗ₖ labelState a) * E i).trace.re = ∑ j, a j * (X * labelEffect E j i).trace.re := by
  refine ⟨fun j i => (hp i).submatrix (fun x => (x,j)), ?_, ?_⟩
  · intro j
    ext x y
    simp only [Matrix.sum_apply, labelEffect, Matrix.submatrix_apply]
    rw [← Matrix.sum_apply, hs]
    simp [Matrix.one_apply]
  · intro X a i
    simp [label_trace, Complex.re_sum, Complex.mul_re]

theorem label_blocks [Fintype I] (E : I → Matrix (SourceSpace × J) (SourceSpace × J) ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    ∃ G : J → I → Matrix SourceSpace SourceSpace ℂ,
      (∀ j i, (G j i).PosSemidef) ∧ (∀ j, ∑ i, G j i = 1) ∧
      ∀ (X : Matrix SourceSpace SourceSpace ℂ) (a : J → ℝ) (i : I),
        ((X ⊗ₖ labelState a) * E i).trace.re = ∑ j, a j * (X * G j i).trace.re :=
  ⟨labelEffect E, label_measurement E hp hs⟩

end QuantumFlags
