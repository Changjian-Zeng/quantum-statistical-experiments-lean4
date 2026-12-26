import SpectralOverlap

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]


variable {X : I → Mat H} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

def retainedFrame (t : ℝ) := sourceColumns (rowBasis hx) (rowLevels hx w) t

def retainedGram (t : ℝ) := (retainedFrame hx w t)ᴴ * retainedFrame hx w t

def retainedProjector (t : ℝ) :=
  groupProjection (retainedFrame hx w t) (sourceGroup (rowLevels hx w) t)

theorem spectral_overlap (t : ℝ) :
    deviation (retainedGram hx w t)^2 =
      ∑ i, ∑ j, if i = j then 0 else
        (retainedProjector hx w t i * retainedProjector hx w t j).trace.re :=
  deviation_trace (source_grouped (basis_normal hx) (rowLevels hx w) t)

theorem spectral_pairs (t : ℝ) :
    deviation (retainedGram hx w t)^2 =
      2 * ∑ e : Edge I, (retainedProjector hx w t e.val.1 *
        retainedProjector hx w t e.val.2).trace.re := by
  let P := retainedProjector hx w t
  let k := fun i j => if i < j then (P i * P j).trace.re else 0
  have hs : (∑ e : Edge I, (P e.val.1 * P e.val.2).trace.re) =
      ∑ i, ∑ j, k i j := by
    have h := subset_sum (fun p : I × I => p.1 < p.2)
      (fun p => (P p.1 * P p.2).trace.re)
    rw [Fintype.sum_prod_type] at h
    exact h
  have he (i j : I) : (if i = j then 0 else (P i * P j).trace.re) = k i j + k j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [k,h,h.ne,not_lt.mpr h.le]
    · simp [k,h]
    simp [k,h,h.ne',not_lt.mpr h.le,trace_mul_comm (P i) (P j)]
  rw [spectral_overlap]
  change (∑ i, ∑ j, if i = j then 0 else (P i * P j).trace.re) =
    2 * ∑ e : Edge I, (P e.val.1 * P e.val.2).trace.re
  simp only [he,Finset.sum_add_distrib,hs]
  rw [Finset.sum_comm (f := fun i j => k j i),two_mul]

theorem spectral_additivity (hw : ∀ i, 0 ≤ w i) (hc : 2 ≤ Fintype.card I)
    {t : ℝ} (ht : 0 < t) (hd : deviation (retainedGram hx w t) < 1/4) :
    |optimum (weighted w) (error X) - pairSum X w| ≤
      17*deviation (retainedGram hx w t) *
        gramSum (retainedGram hx w t) (sourceMass (rowLevels hx w) t) +
      ((Fintype.card I : ℝ)-1) * ((Fintype.card I : ℝ) * Fintype.card H * t) := by
  refine (truncated_additivity (spectral_retains hx w hw ht) hc hd).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (removed_total (basis_normal hx) (rowLevels hx w) ht)
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Fintype.card I by omega))))

end MultipleDecisions
