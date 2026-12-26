import QuantumCommon.SharedWeight

/-! Positive rescaling preserves the intersection of the two supports.
In particular the formula includes both endpoints and allows zero overlap. -/
namespace QuantumCommon
open QCert Matrix
variable {I : Type} [Fintype I]

theorem scaled_pressure (u a b : I → ℝ) (s t : ℝ) :
    pressure (sharedWeight u a (fun i => Real.exp t * b i))
      (sharedRatio a (fun i => Real.exp t * b i)) s =
    Real.exp (s*t) * pressure (sharedWeight u a b) (sharedRatio a b) s := by
  unfold pressure
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : 0 < Real.exp t * b i ↔ 0 < b i := mul_pos_iff_of_pos_left (Real.exp_pos t)
  simp only [sharedWeight, sharedRatio, he]
  by_cases h : 0 < a i ∧ 0 < b i
  · simp only [ite_eq_left h]
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_pos h.2 h.1).ne',
      Real.log_exp, mul_add, Real.exp_add]
    ring
  · simp [h]

theorem scaled_diag [DecidableEq I] {V B : Sq I} {b : I → ℝ}
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) (t : ℝ) :
    (Real.exp t : ℂ) • B =
      V * diagonal (fun i => ((Real.exp t * b i : ℝ) : ℂ)) * Vᴴ := by
  rw [eb, ← Matrix.smul_mul, ← Matrix.mul_smul]
  have he : (Real.exp t : ℂ) • diagonal (fun i => (b i : ℂ)) =
      diagonal (fun i => ((Real.exp t * b i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [he]

end QuantumCommon