import Base
import QuantumCommon.Core

/-! Under entrywise increase in transition traces, preservation of
the total second moment detects equality in every pair. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {I J τ : Type} [Fintype I] [Fintype J] [Fintype τ] [DecidableEq I] [DecidableEq J]
    {P : τ → Sq I} {Q : τ → Sq J}

theorem projection_moment_iff (h : ∀ i j, (P i * P j).trace ≤ (Q i * Q j).trace) :
    ((∑ i, P i)^2).trace = ((∑ i, Q i)^2).trace ↔
    ∀ i j, (P i * P j).trace = (Q i * Q j).trace := by
  simp only [sq,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  constructor
  · intro e
    have z : ∑ i, ∑ j, ((Q i * Q j).trace - (P i * P j).trace) = 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_sub_distrib,e,sub_self]
    have hn (i : τ) (j : τ) : 0 ≤ (Q i * Q j).trace - (P i * P j).trace :=
      sub_nonneg.mpr (h i j)
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j)).mp z i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hn i j)).mp hi j (Finset.mem_univ j))).symm
  · intro e
    simp only [e]

end QuantumCommon