import QuantumFlags.Source
import QuantumFlags.EffectRows

/-! Compress each source effect to a fixed classical label. Independent of
which row is measured, the resulting family is one qubit measurement. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I : Type*}

def blockE (E : I → Matrix SourceSpace SourceSpace ℂ) (j : Fin 5) (i : I) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (E i).submatrix (fun a => (a,j)) (fun a => (a,j))

theorem block_trace (E : I → Matrix SourceSpace SourceSpace ℂ) (i : I)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 4 → ℝ) :
    trace ((A ⊗ₖ sourceFlag u) * E i) =
      ∑ j, (sourceWeight u j : ℂ) * trace (A * blockE E j i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, sourceFlag, Matrix.diagonal_apply, blockE, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro k _ h
    rw [ite_eq_right (Ne.symm h), mul_zero, zero_mul])]
  rw [ite_eq_left rfl]
  ring

theorem block_trace_re (E : I → Matrix SourceSpace SourceSpace ℂ) (i : I)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 4 → ℝ) :
    (trace ((A ⊗ₖ sourceFlag u) * E i)).re =
      ∑ j, sourceWeight u j * (trace (A * blockE E j i)).re := by
  simp [block_trace, Complex.re_sum, Complex.mul_re]

theorem block_rows [Fintype I] (E : I → Matrix SourceSpace SourceSpace ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    (∀ j i, (blockE E j i).PosSemidef) ∧
    (∀ j, ∑ i, blockE E j i = 1) ∧
    (∀ i, (sourceLeft * E i).trace.re = ∑ j, sourceWeight P j * (rho * blockE E j i).trace.re) ∧
    (∀ i, (sourceRight * E i).trace.re = ∑ j, sourceWeight Q j * (sigma * blockE E j i).trace.re) := by
  refine ⟨fun j i => (hp i).submatrix (fun a => (a,j)), ?_,
    fun i => block_trace_re E i rho P, fun i => block_trace_re E i sigma Q⟩
  intro j
  ext a b
  simp only [Matrix.sum_apply, blockE, Matrix.submatrix_apply]
  rw [← Matrix.sum_apply, hs]
  simp [Matrix.one_apply]

/-- Every nonzero positive effect has positive probability on a faithful state. -/
theorem trace_positive_effect {J : Type*} [Fintype J] [DecidableEq J]
    {R A : Matrix J J ℂ} (hr : R.PosDef) (ha : A.PosSemidef) (hne : A ≠ 0) :
    0 < (R * A).trace.re := by
  let S := CFC.sqrt A
  have hs : S * S = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hadj : Sᴴ = S := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hex : ∃ j : J, (fun i => S i j) ≠ 0 := by
    by_contra! h
    have hz : S = 0 := by
      ext i j
      exact congrFun (h j) i
    exact hne (by rw [← hs, hz, Matrix.zero_mul])
  have he : (R * A).trace = (Sᴴ * (R * S)).trace := by
    rw [hadj, Matrix.trace_mul_comm S, Matrix.mul_assoc, hs]
  rw [he, Matrix.trace, Complex.re_sum]
  change 0 < ∑ j : J, (star (fun i => S i j) ⬝ᵥ (R *ᵥ fun i => S i j)).re
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun _ _ => hr.posSemidef.re_dotProduct_nonneg _)
    ⟨j, Finset.mem_univ j, hr.re_dotProduct_pos hj⟩

theorem effect_support {A : Matrix (Fin 2) (Fin 2) ℂ} (ha : A.PosSemidef) :
    0 ≤ (rho*A).trace.re ∧ 0 ≤ (sigma*A).trace.re ∧
    ((sigma*A).trace.re = 0 → (rho*A).trace.re = 0) := by
  by_cases h : A = 0
  · simp [h]
  have u := trace_positive_effect rho_positive ha h
  have v := trace_positive_effect sigma_positive ha h
  exact ⟨u.le, v.le, fun e => (v.ne' e).elim⟩

end QuantumFlags
