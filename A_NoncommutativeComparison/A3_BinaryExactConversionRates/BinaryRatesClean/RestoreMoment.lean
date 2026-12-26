import SlotCharacter

noncomputable section
namespace TraceStates

theorem restore_moment (z : ℝ) (hz : 0 < z) (a : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ)
    (h : ((n : ℂ) + 1) * ((a (n + 1) : ℂ) / (z : ℂ) ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), u (k + 1) * ((a (n - k) : ℂ) / (z : ℂ) ^ (n - k))) :
    ((n : ℝ) + 1) * a (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((z : ℂ) ^ (k + 1) * u (k + 1)).re * a (n - k) := by
  have ne (m : ℕ) : (z : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz.ne')
  have eq : ((n : ℂ) + 1) * a (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((z : ℂ) ^ (k + 1) * u (k + 1)) * a (n - k) := by
    have b := congrArg (fun x : ℂ => x * (z : ℂ) ^ (n + 1)) h
    rw [mul_assoc, div_mul_cancel₀ _ (ne _), Finset.sum_mul] at b
    refine b.trans (Finset.sum_congr rfl ?_)
    intro k hk
    have le := Finset.mem_range.mp hk
    have split : (z : ℂ) ^ (n + 1) = (z : ℂ) ^ (n - k) * (z : ℂ) ^ (k + 1) := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
    rw [split, ← mul_assoc, mul_assoc (u (k + 1)), div_mul_cancel₀ _ (ne _)]
    ring
  simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.add_re, Complex.natCast_re,
    Complex.one_re] using congrArg Complex.re eq

end TraceStates
#print axioms TraceStates.restore_moment
