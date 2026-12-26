import PureInput

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix
open scoped Kronecker

theorem omega_trace {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (A : Sq D) :
    star (omega D) ⬝ᵥ ((A ⊗ₖ (1 : Sq D)) *ᵥ omega D) =
      A.trace / (Fintype.card D : ℂ) := by
  let c : ℂ := Real.sqrt (Fintype.card D)
  have act (i j : D) : ((A ⊗ₖ (1 : Sq D)) *ᵥ omega D) (i, j) = A i j * c⁻¹ := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      omega, c, mul_ite, ite_mul]
  have e : c * c = (Fintype.card D : ℂ) := by
    simpa only [c, Complex.ofReal_mul, Complex.ofReal_natCast] using
      congrArg Complex.ofReal (Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card D)))
  have z : star c = c := by simp [c]
  rw [dotProduct, Fintype.sum_prod_type, Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · change star (omega D (i, i)) * _ = _
    rw [act, show omega D (i, i) = c⁻¹ by simp [omega, c], star_inv₀, z,
      div_eq_mul_inv, ← e, mul_inv]
    exact mul_left_comm _ _ _
  · intro j _ h
    simp [omega, Ne.symm h]
  · simp

theorem omega_unit (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    star (omega D) ⬝ᵥ omega D = 1 := by
  have h := omega_trace (1 : Sq D)
  rw [one_kronecker_one, one_mulVec, Matrix.trace_one,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')] at h
  exact h

end ExteriorPowers

#print axioms ExteriorPowers.omega_trace
#print axioms ExteriorPowers.omega_unit
