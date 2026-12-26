import QuantumSpectral.DensityStability

/-! The coefficient two is attained by two orthogonal pure states. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem density_sharp (δ : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ (A : Fin 2 → Space 2) (C : Space 2) (w : Fin 2 → ℝ),
      (∀ i, (A i).PosSemidef) ∧ C.PosSemidef ∧
      (∀ i, (A i).trace = 1) ∧ C.trace = 1 ∧ Prior w ∧
      (∀ n : ℕ, (1-δ) • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n) ∧
      (∑ i, w i * sq (A i - C)) = 2*δ := by
  let X : Space 2 := diagonal ![1,0]
  let Y : Space 2 := diagonal ![0,1]
  have hx : X.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> simp)
  have hy : Y.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> simp)
  have tx : X.trace = 1 := by simp [X,trace,Fin.sum_univ_two]
  have ty : Y.trace = 1 := by simp [Y,trace,Fin.sum_univ_two]
  have dist : sq (Y-X) = 2 := by
    norm_num [sq,Y,X,trace,Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply]
  refine ⟨![X,Y],X,![1-δ,δ],?_,hx,?_,tx,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · intro i
    fin_cases i
    · exact tx
    · exact ty
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr hu
    · exact hd
  · simp [Fin.sum_univ_two]
  · intro n
    rw [Fin.sum_univ_two]
    exact le_add_of_nonneg_right ((tensor_positive hy n).smul hd).nonneg
  · have zero : sq (X-X) = 0 := by simp [sq]
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,zero,dist,
      mul_zero,zero_add,mul_comm δ 2]

end QuantumSpectral
