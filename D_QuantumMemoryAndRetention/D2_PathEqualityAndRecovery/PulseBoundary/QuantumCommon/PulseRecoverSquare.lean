import QuantumCommon.PulseRecoverLift
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem pulse_recover_square (A : ι → ι → Matrix ι ι ℂ) :
    0 ≤ ∑ i, ∑ j, ∑ k, trace (single i j (1 : ℂ) * ((A k j)ᴴ * A k i)) := by
  have hm (i j k : ι) :
      trace (single i j (1 : ℂ) * ((A k j)ᴴ * A k i)) =
      ∑ l, star (A k j l j) * A k i l i := by
    rw [Matrix.trace_mul_comm,Matrix.trace_mul_single]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hs (k l : ι) : 0 ≤ ∑ i, ∑ j, star (A k j l j) * A k i l i := by
    simpa only [star_sum, Finset.mul_sum, Finset.sum_mul] using
      star_mul_self_nonneg (∑ i, A k i l i)
  simp only [hm]
  let f := fun (p q : ι × ι) => star (A q.1 p.2 q.2 p.2) * A q.1 p.1 q.2 p.1
  have h : 0 ≤ ∑ q, ∑ p, f p q := by
    refine Finset.sum_nonneg fun q _ => ?_
    rw [Fintype.sum_prod_type]
    exact hs q.1 q.2
  rw [Finset.sum_comm] at h
  simpa only [f,Fintype.sum_prod_type] using h

end QuantumCommon
