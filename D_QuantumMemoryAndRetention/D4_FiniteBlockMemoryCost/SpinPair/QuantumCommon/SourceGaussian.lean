import QuantumCommon.SourceLattice

/-! Uniform mass bounds for Gaussian weights with a moving real centre. -/
noncomputable section
namespace QuantumCommon
open Real

variable {c B : ℝ}

def sourceGaussian (c B z : ℝ) {N : ℕ} (i : Fin N) : ℝ :=
  exp (-c * (((i.val:ℝ)-z)/B)^2)

theorem source_gaussian_mem (z B : ℝ) {N : ℕ} (i : Fin N) (hc : 0 ≤ c) :
    sourceGaussian c B z i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))⟩

private theorem source_gaussian_point (x : ℝ) (hc : 0 < c) (hB : 0 < B) :
    exp (-c * (x/B)^2) ≤ exp (1/(4*c)) * exp (-|x|/B) := by
  rw [← exp_add, exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have hs := sq_nonneg (2*c*|x/B|-1)
  rw [sub_sq, mul_pow _ |x/B|, sq_abs, abs_div, abs_of_pos hB] at hs
  rw [neg_div]
  linear_combination hs

theorem source_gaussian_sum (N : ℕ) (z : ℝ) (hc : 0 < c) (hB : 0 < B) :
    (∑ i : Fin N, sourceGaussian c B z i) ≤ 2*exp (1/(4*c))*(1+B) := by
  unfold sourceGaussian
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => exp (-c * (((i:ℝ)-z)/B)^2))]
  refine le_trans (Finset.sum_le_sum fun i _ => source_gaussian_point ((i:ℝ)-z) hc hB) ?_
  rw [← Finset.mul_sum, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (source_lattice _ z hB) (exp_pos _).le

theorem source_gaussian_linear (N : ℕ) (z : ℝ) (hc : 0 < c) (hB : 1 ≤ B) :
    (∑ i : Fin N, sourceGaussian c B z i) ≤ 4*exp (1/(4*c))*B := by
  refine (source_gaussian_sum N z hc (lt_of_lt_of_le zero_lt_one hB)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hB (exp_pos (1/(4*c))).le]

theorem source_gaussian_spin (m : ℕ) (z : ℝ) {w : ℝ} (hc : 0 < c)
    (hw : 1 ≤ (m:ℝ)*w) :
    (∑ i : Fin (m/2+1), exp (-c * ((i.val:ℝ)-z)^2 / ((m:ℝ)*w))) ≤
      4*exp (1/(4*c))*√((m:ℝ)*w) := by
  have hs : 1 ≤ √((m:ℝ)*w) := by simpa using Real.sqrt_le_sqrt hw
  refine le_trans ?_ (source_gaussian_linear (m/2+1) z hc hs)
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  rw [sourceGaussian, div_pow, Real.sq_sqrt (zero_le_one.trans hw), ← mul_div_assoc]

end QuantumCommon
