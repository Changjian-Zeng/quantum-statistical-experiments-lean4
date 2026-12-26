import ProjectionBound
noncomputable section
namespace LieMemory
open Matrix Module MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {d n m e k : ℕ} {A D q δ : ℝ}
  {ο : Type} [Fintype ο] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}

abbrev Sample (e : ℕ) := ℝ × Coordinates (2*e)

def Acceptance.selected (S : Acceptance ο n m e B x₀ δ A D q) (z : Sample e) :
    Matrix ο ο ℂ :=
  ∑ j, (S.event j).indicator (fun _ => S.measurement j) z

theorem Acceptance.selected_bounds (S : Acceptance ο n m e B x₀ δ A D q) (z : Sample e) :
    0 ≤ S.selected z ∧ S.selected z ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    by_cases h : z ∈ S.event i
    · simpa only [Set.indicator_of_mem h] using S.positiveEffect i
    simp [Set.indicator_of_notMem h]
  · rw [← S.complete]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : z ∈ S.event i
    · simp [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h]
    exact S.positiveEffect i

def restrictedTrace (U : Matrix ο (Fin k) ℂ) (N : Matrix ο ο ℂ) :=
  (Uᴴ * N * U).trace.re

theorem Acceptance.trace_event (S : Acceptance ο n m e B x₀ δ A D q)
    (U : Matrix ο (Fin k) ℂ) (z : Sample e) :
    restrictedTrace U (S.selected z) =
      ∑ j, (S.event j).indicator (fun _ => restrictedTrace U (S.measurement j)) z := by
  rw [restrictedTrace,selected,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z ∈ S.event i
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    rfl
  simp [Set.indicator_of_notMem h]

theorem Acceptance.trace_integrable (S : Acceptance ο n m e B x₀ δ A D q)
    (U : Matrix ο (Fin k) ℂ) :
    Integrable (fun z => restrictedTrace U (S.selected z)) (S.ν.prod S.μ) := by
  let _ := S.parameterLaw
  let _ := S.timeLaw
  simp_rw [S.trace_event]
  exact integrable_finsetSum _ fun j _ => (integrable_const _).indicator (S.measurable j)

theorem Acceptance.trace_integral (S : Acceptance ο n m e B x₀ δ A D q)
    (U : Matrix ο (Fin k) ℂ) :
    (∫ z, restrictedTrace U (S.selected z) ∂(S.ν.prod S.μ)) = restrictedTrace U S.effect := by
  let _ := S.parameterLaw
  let _ := S.timeLaw
  simp_rw [S.trace_event]
  rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (S.measurable j))]
  rw [effect,restrictedTrace,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (S.measurable i),Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,Complex.smul_re]
  rfl

end LieMemory
