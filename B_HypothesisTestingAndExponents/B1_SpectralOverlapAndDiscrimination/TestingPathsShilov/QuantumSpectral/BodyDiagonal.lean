import QuantumSpectral.OneBody

/-! A scalar logarithmic estimate on the diagonal of a tensor power. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

private theorem diagonal_data (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∃ P S : Fin (m^n) → ℝ,
      matTensorPow (diagonal (fun i => (d i : ℂ))) n = diagonal (fun i => (P i : ℂ)) ∧
      body (diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))) n = diagonal (fun i => (S i : ℂ)) ∧
      ∀ i, 0 < P i ∧ (n:ℝ) - Real.log (P i) ≤ S i := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 0,?_,?_,by simp⟩
    · simp only [Complex.ofReal_one]
      exact Matrix.diagonal_one.symm
    · simp only [Complex.ofReal_zero]
      exact Matrix.diagonal_zero.symm
  | succ n ih =>
    obtain ⟨P,S,hp,hs,h⟩ := ih
    let e : Fin (m^n * m) → Fin (m^n) × Fin m := finProdFinEquiv.symm
    refine ⟨fun i => P (e i).1 * d (e i).2,fun i => S (e i).1 + (d (e i).2)⁻¹,?_,?_,?_⟩
    · rw [matTensorPow,hp,matTensor_diagonal]
      simp only [Complex.ofReal_mul,e]
      rfl
    · rw [body,hs,← diagonal_one,← diagonal_one,matTensor_diagonal,matTensor_diagonal,
        diagonal_add]
      simp only [e,Complex.ofReal_add,mul_one,one_mul]
      rfl
    · intro i
      have u := (h (e i).1).1
      have v := hd (e i).2
      refine ⟨mul_pos u v,?_⟩
      rw [Real.log_mul u.ne' v.ne',Nat.cast_succ]
      have log := Real.log_le_sub_one_of_pos (inv_pos.mpr v)
      rw [Real.log_inv] at log
      linarith only [log,(h (e i).1).2]

theorem body_diagonal (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ((n:ℝ)+1) • (1 : Space (m^n)) ≤
      matTensorPow (diagonal (fun i => (d i : ℂ))) n +
        body (diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))) n := by
  obtain ⟨P,S,hp,hs,h⟩ := diagonal_data d hd n
  rw [hp,hs,Matrix.le_iff,diagonal_add,← diagonal_one,← diagonal_smul,diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  change 0 ≤ (P i : ℂ) + (S i : ℂ) - ((n:ℝ)+1) • (1:ℂ)
  rw [Complex.real_smul,mul_one,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.zero_le_real]
  linarith only [(h i).2, Real.log_le_sub_one_of_pos (h i).1]

end QuantumSpectral
