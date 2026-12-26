import QuantumCommon.PressureMin
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Closed-interval pressure minimization. No normalization is needed.
The endpoint conditions use the derivative from the admissible side. -/
namespace QuantumCommon
open Filter Set
open scoped Topology

theorem edge_deriv_sign {f : ℝ → ℝ} {s v : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, f s ≤ f t) (hv : HasDerivAt f v s) :
    s * v ≤ 0 ∧ 0 ≤ (1-s) * v := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hv
  constructor
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h, zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hs.1
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with t ht hpos
    have hts : t < s := ht
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hmin t ⟨le_of_lt hpos, hts.le.trans hs.2⟩)) (sub_nonpos.mpr hts.le)
  · rcases hs.2.eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]
    apply mul_nonneg (sub_nonneg.mpr hs.2)
    apply ge_of_tendsto hr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with t ht hlt
    have hst : s < t := ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin t ⟨hs.1.trans hst.le, le_of_lt hlt⟩))
      (sub_nonneg.mpr hst.le)

theorem edge_pressure_min {I : Type} [Fintype I] (p d : I → ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, (∀ t ∈ Icc (0:ℝ) 1, pressure p d s ≤ pressure p d t) ∧
      let v := ∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i)
      s * v ≤ 0 ∧ 0 ≤ (1-s)*v := by
  have hc : ContinuousOn (pressure p d) (Icc 0 1) :=
    fun x _ => (pressure_deriv p d x).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨s, hs, hm, edge_deriv_sign hs hm (pressure_deriv p d s)⟩

end QuantumCommon

