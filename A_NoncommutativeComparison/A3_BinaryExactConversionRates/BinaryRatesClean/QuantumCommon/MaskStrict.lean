import QuantumCommon.SharedWeight
import QuantumCommon.CommonCompare

/-! At the half order the discarded letters contribute zero to overlap
but still contribute to the squared distance of the square roots. -/
namespace QuantumCommon
open Matrix QCert
variable {I : Type} {a b : I → ℝ}

theorem shared_half_letter (u : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i : I) :
    sharedWeight u a b i * Real.exp (1/2 * Real.log (sharedRatio a b i)) =
      u i * Real.sqrt (a i) * Real.sqrt (b i) := by
  rcases (ha i).eq_or_lt with h | h
  · simp [sharedWeight, ← h]
  rcases (hb i).eq_or_lt with g | g
  · simp [sharedWeight, ← g]
  rw [sharedWeight, sharedRatio, ite_eq_left ⟨h,g⟩, ite_eq_left ⟨h,g⟩]
  have he : Real.exp (1/2 * Real.log (b i / a i)) = Real.sqrt (b i / a i) := by
    have hs : (Real.exp (1/2 * Real.log (b i / a i)))^2 = b i/a i := by
      rw [sq, ← Real.exp_add, show 1/2 * Real.log (b i/a i) + 1/2 * Real.log (b i/a i) =
        Real.log (b i/a i) by ring, Real.exp_log (div_pos g h)]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt hs)
  rw [he, Real.sqrt_div g.le]
  have hp := Real.sqrt_pos.mpr h
  rw [← Real.sq_sqrt h.le, Real.sqrt_sq hp.le]
  field_simp

variable [Fintype I] [DecidableEq I] {A B V : Sq I}

theorem mask_deficit (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    (ta : A.trace = 1) (tb : B.trace = 1) :
    2 * (1 - pressure (sharedWeight (colMass V) a b) (sharedRatio a b) (1/2)) =
      ∑ i, colMass V i * (Real.sqrt (a i) - Real.sqrt (b i))^2 := by
  have hs : ∑ i, colMass V i * a i = 1 := by
    rw [← show A.trace.re = 1 by rw [ta, Complex.one_re], ea, trace_congruence]
    rfl
  have ht : ∑ i, colMass V i * b i = 1 := by
    rw [← show B.trace.re = 1 by rw [tb, Complex.one_re], eb, trace_congruence]
    rfl
  have he (i : I) : colMass V i * (Real.sqrt (a i) - Real.sqrt (b i))^2 =
      colMass V i * a i + colMass V i * b i -
        2 * (sharedWeight (colMass V) a b i * Real.exp (1/2 * Real.log (sharedRatio a b i))) := by
    rw [shared_half_letter _ ha hb, sub_sq, Real.sq_sqrt (ha i), Real.sq_sqrt (hb i)]
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs, ht,
    pressure]
  ring

theorem mask_pressure_strict (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    (ta : A.trace = 1) (tb : B.trace = 1) (hne : A ≠ B) :
    pressure (sharedWeight (colMass V) a b) (sharedRatio a b) (1/2) < 1 := by
  have h : a ≠ b := by
    intro he
    apply hne
    rw [ea, eb, he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hw : Real.sqrt (a i) - Real.sqrt (b i) ≠ 0 := by
    intro he
    apply hi
    rw [← Real.sq_sqrt (ha i), ← Real.sq_sqrt (hb i), sub_eq_zero.mp he]
  have hp : 0 < 2 * (1 - pressure (sharedWeight (colMass V) a b) (sharedRatio a b) (1/2)) := by
    rw [mask_deficit ha hb ea eb ta tb]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (colMass_pos hv j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (colMass_pos hv i) (sq_pos_of_ne_zero hw)⟩
  linarith

end QuantumCommon
