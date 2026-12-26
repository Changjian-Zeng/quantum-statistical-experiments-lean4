import QuantumCommon.MeanTrace
import QuantumCommon.PressureStrict

/-! Positive exponential sums representing the operational profile of a faithful pair. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}

/-- A constant log ratio forces a normalized pair to coincide. -/
theorem equal_of_constant_log_ratio (ta : A.trace = 1) (tb : B.trace = 1)
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    (h : ∀ i j, Real.log (d i) = Real.log (d j)) : A = B := by
  obtain ⟨hw, hw'⟩ := colMass_sums ta tb ea eb
  apply (congruence_equal_iff hv ea eb).mpr
  intro i
  calc
    d i = (∑ j, colMass V j) * d i := by rw [hw, one_mul]
    _ = ∑ j, colMass V j * d j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := congrArg Real.exp (h i j)
      rw [Real.exp_log (hd i), Real.exp_log (hd j)] at e
      rw [e]
    _ = 1 := hw'

/-- The same positive coefficients and real frequencies work on the entire closed
interval. Different normalized states have at least two distinct frequencies. -/
theorem profile_index_frame (ha : A.PosDef) (hb : B.PosDef)
    (ta : A.trace = 1) (tb : B.trace = 1) :
    ∃ w a : I → ℝ, (∀ i, 0 < w i) ∧ (A ≠ B → ∃ i j, a i ≠ a j) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s = ∑ i, w i * Real.exp (a i * s) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha hb
  refine ⟨colMass V, fun i => Real.log (d i), colMass_pos hv, ?_, ?_⟩
  · intro hne
    by_contra! h
    exact hne (equal_of_constant_log_ratio ta tb hv hd ea eb h)
  · intro s hs
    have e : A = V * diagonal (fun _ : I => ((1:ℝ):ℂ)) * Vᴴ := by simp [ea]
    rw [profile_eq hv (fun _ => zero_le_one) (fun i => (hd i).le) e eb hs, pressure]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sharedWeight, sharedRatio, hd i, mul_comm s]

end QuantumCommon
