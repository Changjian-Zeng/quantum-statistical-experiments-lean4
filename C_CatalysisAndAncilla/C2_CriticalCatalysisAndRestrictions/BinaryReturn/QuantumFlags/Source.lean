import QuantumFlags.PairStates

/-! A qubit paired with a five-outcome classical register. Both source
states retain the original qubit on the common empty outcome. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

abbrev SourceSpace := Fin 2 × Fin 5

theorem source_dimension : Fintype.card SourceSpace = 10 := by
  simp [SourceSpace]

def sourceWeight (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons (11 / 15) (fun i => 4 / 15 * u i)

def sourceFlag (u : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  diagonal (fun i => (sourceWeight u i : ℂ))

def sourceLeft : Matrix SourceSpace SourceSpace ℂ := rho ⊗ₖ sourceFlag P
def sourceRight : Matrix SourceSpace SourceSpace ℂ := sigma ⊗ₖ sourceFlag Q

theorem source_weight_positive (u : Fin 4 → ℝ) (hu : ∀ i, 0 < u i) (i : Fin 5) :
    0 < sourceWeight u i := by
  cases i using Fin.cases with
  | zero => norm_num [sourceWeight]
  | succ j => exact mul_pos (by norm_num : (0 : ℝ) < 4 / 15) (hu j)

theorem source_mass (u : Fin 4 → ℝ) (hu : ∑ i, u i = 1) :
    ∑ i, sourceWeight u i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [sourceWeight, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hu]
  norm_num

theorem source_flag_positive (u : Fin 4 → ℝ) (hu : ∀ i, 0 < u i) :
    (sourceFlag u).PosDef :=
  PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨source_weight_positive u hu i, rfl⟩

theorem source_flag_trace (u : Fin 4 → ℝ) (hu : ∑ i, u i = 1) :
    (sourceFlag u).trace = 1 := by
  simp [sourceFlag, trace_diagonal, ← Complex.ofReal_sum, source_mass u hu]

theorem source_positive : sourceLeft.PosDef ∧ sourceRight.PosDef :=
  ⟨rho_positive.kronecker (source_flag_positive P P_pos),
    sigma_positive.kronecker (source_flag_positive Q Q_pos)⟩

theorem source_traces : sourceLeft.trace = 1 ∧ sourceRight.trace = 1 := by
  rw [sourceLeft, sourceRight, trace_kronecker, trace_kronecker,
    pair_traces.1, pair_traces.2, source_flag_trace P P_sum, source_flag_trace Q Q_sum]
  simp

/-- Equality of the products on the empty outcome alone would force the
two qubit states to commute. -/
theorem source_noncommuting : sourceLeft * sourceRight ≠ sourceRight * sourceLeft := by
  intro he
  rw [sourceLeft, sourceRight, ← mul_kronecker_mul, ← mul_kronecker_mul] at he
  apply pair_noncommuting
  ext i j
  have row := congrArg (fun M : Matrix SourceSpace SourceSpace ℂ => M (i,0) (j,0)) he
  simp only [sourceFlag, diagonal_mul_diagonal, kronecker_apply, diagonal_apply_eq,
    sourceWeight, Fin.cons_zero] at row
  exact mul_right_cancel₀ (by norm_num : ((11 / 15 : ℝ) : ℂ) * ((11 / 15 : ℝ) : ℂ) ≠ 0) row

theorem source_states :
    sourceLeft.PosDef ∧ sourceLeft.trace = 1 ∧
    sourceRight.PosDef ∧ sourceRight.trace = 1 ∧
    sourceLeft * sourceRight ≠ sourceRight * sourceLeft :=
  ⟨source_positive.1, source_traces.1, source_positive.2, source_traces.2, source_noncommuting⟩

end QuantumFlags
