import QuantumSpectral.DominanceOrder

/-! Restriction of a weighted domination bound to shorter tensor blocks. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {I : Type} [Fintype I] {A : I → Space m} {C : Space m}
    {w : I → ℝ} {c : ℝ}

theorem density_step (ta : ∀ i, (A i).trace = 1) (tc : C.trace = 1)
    (h : c • matTensorPow C (n+1) ≤ ∑ i, w i • matTensorPow (A i) (n+1)) :
    c • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n := by
  rw [Matrix.le_iff] at h ⊢
  let idx (j : Fin m) (x : Fin (m^n)) : Fin (m^(n+1)) := finProdFinEquiv (x,j)
  have pos := sum_psd _ (fun j => h.submatrix (idx j))
  have entry (Z : Space m) (j : Fin m) (x y : Fin (m^n)) :
      matTensorPow Z (n+1) (idx j x) (idx j y) = matTensorPow Z n x y * Z j j := by
    simp only [idx, matTensorPow, matTensor_apply, Equiv.symm_apply_apply]
  have diag (i : I) : ∑ j, A i j j = 1 := ta i
  have dc : ∑ j, C j j = 1 := tc
  convert pos using 1
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, submatrix_apply,
    entry, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.mul_sum, diag, dc, mul_one]

theorem density_restrict (ta : ∀ i, (A i).trace = 1) (tc : C.trace = 1)
    (h : c • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n)
    {k : ℕ} (hk : k ≤ n) :
    c • matTensorPow C k ≤ ∑ i, w i • matTensorPow (A i) k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact h
  | succ d ih => exact ih (density_step ta tc h)

theorem density_marginal (ta : ∀ i, (A i).trace = 1) (tc : C.trace = 1)
    (h : c • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n) (hn : 1 ≤ n) :
    c • C ≤ ∑ i, w i • A i := by
  let idx (x : Fin m) := (tupleEquivPow m 1).symm (fun _ => x)
  have pos := (Matrix.le_iff.mp (density_restrict ta tc h hn)).submatrix idx
  rw [Matrix.le_iff]
  convert pos using 1
  ext a b
  simp only [idx,submatrix_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    matTensorPow_apply_tuple,Fin.prod_univ_one]

end QuantumSpectral
