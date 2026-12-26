import QuantumCommon.IndexEntireFrameGap
import QuantumCommon.IndexEntireFrameHalf

/-! The same exponential sum represents the profile and the maximal quadratic trace. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}

theorem indexQuadratic_coordinates (ha : A.PosDef) (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    indexQuadratic A B = ∑ i, colMass V i * Real.exp (Real.log (d i) * 2) := by
  let P := mpow A (-1/2)
  have h : A * (P * P) = 1 := by
    calc
      _ = mpow A (1 + (-1/2 + -1/2)) := by rw [mpow_add ha, mpow_add ha, mpow_one ha]
      _ = 1 := by norm_num; exact frame_mpow_zero ha
  have e : Vᴴ * (P * P) * V = 1 := by
    apply hv.mul_left_cancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ea, h, Matrix.one_mul, Matrix.mul_one]
  have f : B * (P * P) * B = V * realDiag (fun i => d i * d i) * Vᴴ := by
    change B = V * realDiag d * Vᴴ at eb
    calc
      _ = V * realDiag d * (Vᴴ * (P * P) * V) * realDiag d * Vᴴ := by
        rw [eb]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_one, Matrix.mul_assoc V (realDiag d), realDiag_mul]
  change (B * (P * P) * B).trace.re = _
  rw [f, realDiag, trace_congruence]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_two, Real.exp_add, Real.exp_log (hd i), colMass]

/-- A single representation on the physical interval whose evaluation at two
detects whether the two states commute. -/
theorem profile_index_frame_square (ha : State A) (hb : State B) :
    ∃ w a : I → ℝ, (∀ i, 0 < w i) ∧ (A ≠ B → ∃ i j, a i ≠ a j) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s = ∑ i, w i * Real.exp (a i * s)) ∧
      meanPair A B B ≤ (∑ i, w i * Real.exp (a i * 2)) ∧
      (meanPair A B B = (∑ i, w i * Real.exp (a i * 2)) ↔ Commute A B) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  refine ⟨colMass V, fun i => Real.log (d i), colMass_pos hv, ?_, ?_, ?_⟩
  · intro hne
    by_contra! h
    exact hne (equal_of_constant_log_ratio ha.2 hb.2 hv hd ea eb h)
  · intro s hs
    rw [profile_faithful_coordinates hv hd ea eb hs, pressure]
    simp only [mul_comm s]
  · rw [← indexQuadratic_coordinates ha.1 hv hd ea eb]
    exact indexQuadratic_comparison ha.1 hb.1.1

end QuantumCommon
