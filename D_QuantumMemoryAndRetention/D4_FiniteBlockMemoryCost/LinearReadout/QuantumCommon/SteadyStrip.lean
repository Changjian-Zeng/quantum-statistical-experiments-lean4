import QuantumCommon.Core
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Three lines and a boundary derivative for finite scalar exponential sums. -/
noncomputable section
namespace QuantumCommon
open Complex.HadamardThreeLines Filter
open scoped Topology

variable {I : Type} [Fintype I]

def stripScalar (a : I → ℂ) (l : I → ℝ) (z : ℂ) : ℂ :=
  ∑ i, a i * Complex.exp ((l i : ℂ) * z)

theorem strip_scalar_deriv (a : I → ℂ) (l : I → ℝ) (z : ℂ) :
    HasDerivAt (stripScalar a l)
      (∑ i, a i * (Complex.exp ((l i : ℂ) * z) * (l i : ℂ))) z := by
  unfold stripScalar
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (l i : ℂ)).cexp.const_mul (a i))

private theorem strip_scalar_bound (a : I → ℂ) (l : I → ℝ) :
    BddAbove ((norm ∘ stripScalar a l) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ i, ‖a i‖ * Real.exp |l i|, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hz.2)

theorem steady_strip (a : I → ℂ) (l : I → ℝ)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖stripScalar a l z‖ ≤ 1)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖stripScalar a l z‖ ≤ 1)
    (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) : ‖stripScalar a l z‖ ≤ 1 := by
  have hd : Differentiable ℂ (stripScalar a l) := fun w => (strip_scalar_deriv a l w).differentiableAt
  simpa using norm_le_interp_of_mem_verticalClosedStrip₀₁' (stripScalar a l)
    (z := z) (a := 1) (b := 1) ⟨hz,hz'⟩ hd.diffContOnCl (strip_scalar_bound a l) h0 h1

/-- At a boundary point with value one, the derivative into the strip has
nonpositive real part. -/
theorem steady_strip_deriv (a : I → ℂ) (l : I → ℝ)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖stripScalar a l z‖ ≤ 1)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖stripScalar a l z‖ ≤ 1)
    (he : stripScalar a l 0 = 1) :
    HasDerivAt (stripScalar a l) (∑ i, a i * (l i : ℂ)) 0 ∧
      (∑ i, a i * (l i : ℂ)).re ≤ 0 := by
  have hd : HasDerivAt (stripScalar a l) (∑ i, a i * (l i : ℂ)) ((0 : ℝ) : ℂ) := by
    simpa using strip_scalar_deriv a l 0
  refine ⟨by simpa using hd, le_of_tendsto hd.real_of_complex.tendsto_slope_zero_right ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have hp : 0 < t := ht
  have hq : t < 1 := ht'
  have hr := (Complex.re_le_norm _).trans (steady_strip a l h0 h1 t hp.le hq.le)
  simpa only [smul_eq_mul, zero_add, Complex.ofReal_zero, he, Complex.one_re] using
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr hr)

end QuantumCommon
