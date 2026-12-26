import UseShift
noncomputable section
namespace ConsumerGrid
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

/-- The scalar moment used by the tensor replacement route.  The zero parameter is
    defined by its derivative-limit value, so the grid identities include the
    endpoint rather than silently excluding it. -/
def gridMoment (s h : ℝ) (m : ℕ) : ℝ := moment s ((m : ℝ) * h)

theorem moment_add (s x y : ℝ) :
    moment s (x + y) = moment s x + exp (s*x) * moment s y := by
  by_cases hs : s = 0
  · subst s
    simp [moment]
  · simp only [moment, hs, ↓reduceIte]
    field_simp [hs]
    rw [show s * (x + y) = s*x + s*y by ring, exp_add]
    ring

theorem gridMoment_zero (s h : ℝ) : gridMoment s h 0 = 0 := by
  simp [gridMoment, moment]

theorem gridMoment_succ (s h : ℝ) (m : ℕ) :
    gridMoment s h (m+1) =
      gridMoment s h m + exp (s * (m : ℝ) * h) * moment s h := by
  change moment s (((m + 1 : ℕ) : ℝ) * h) = moment s ((m : ℝ) * h) + exp (s * (m : ℝ) * h) * moment s h
  rw [show ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h by push_cast; ring]
  rw [moment_add]
  congr 1
  ring

theorem gridMoment_sum (s h : ℝ) (m : ℕ) :
    gridMoment s h m =
      ∑ i : Fin m, exp (s * (i : ℝ) * h) * moment s h := by
  induction m with
  | zero => simp [gridMoment_zero]
  | succ m ih =>
      rw [gridMoment_succ, ih]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      congr 1

/-- A finite grid of equal spacing is therefore an exact geometric moment sum.
    This is the algebraic core needed before any logistic-envelope estimate. -/
theorem gridMoment_geometric (s h : ℝ) (m : ℕ) :
    gridMoment s h m = moment s h *
      ∑ i : Fin m, exp (s * (i : ℝ) * h) := by
  rw [gridMoment_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end ConsumerGrid
#print axioms ConsumerGrid.gridMoment
#print axioms ConsumerGrid.moment_add
#print axioms ConsumerGrid.gridMoment_zero
#print axioms ConsumerGrid.gridMoment_succ
#print axioms ConsumerGrid.gridMoment_sum
#print axioms ConsumerGrid.gridMoment_geometric




