import QuantumCommon.EnergyMask

/-! Traces of blocks on sets of spectral positions. -/
namespace QuantumCommon
open Matrix

variable {Y : Type} [Fintype Y]

theorem spin_trace_columns (p : ℝ) (n b : ℕ) (C : Matrix Y (Fin (n-2*b+1)) ℂ)
    (S : Finset ℕ) (P : Matrix Y Y ℂ) (hu : Cᴴ * C = 1)
    (hi : ∀ i ∈ S, i ≤ n-2*b)
    (hc : P * C = C * diagonal (fun i : Fin (n-2*b+1) =>
      if i.val ∈ S then (1 : ℂ) else 0)) :
    (P * spinBlock p n b C).trace.re = ∑ i ∈ S, spinWeight p n b i := by
  rw [spinBlock, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc C,
    diagonal_mul_diagonal, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    trace_diagonal, Complex.re_sum]
  simp only [ite_mul, one_mul, zero_mul, apply_ite Complex.re, Complex.ofReal_re,
    Complex.zero_re, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · exact fun i h => ⟨⟨i, Nat.lt_succ_of_le (hi i h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · exact fun _ _ => rfl

theorem spin_trace_mask (p : ℝ) (n b : ℕ) (C : Matrix Y (Fin (n-2*b+1)) ℂ)
    (S : Finset ℕ) (hu : Cᴴ * C = 1) (hi : ∀ i ∈ S, i ≤ n-2*b) :
    (spinMask C S * spinBlock p n b C).trace.re = ∑ i ∈ S, spinWeight p n b i :=
  spin_trace_columns p n b C S _ hu hi (spin_mask_columns C S hu)

end QuantumCommon
