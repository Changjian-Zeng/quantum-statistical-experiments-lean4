import KernelSize
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace LieMemory
open Filter Topology MeasureTheory
variable {τ : ℝ} {g f u : ℝ → ℝ} {a : ℝ}

def LeftComparison (g u : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → 2*x ≤ 1 →
    (∫ t in Set.Icc (-1:ℝ) 1, leftKernel x t * g t) ≤ u x

theorem left_continuous {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) : Continuous (leftKernel x) := by
  have b : Continuous (fun t : ℝ =>
      2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * x))) := by fun_prop
  exact continuous_const.div b (fun t =>
    (mul_pos (show (0:ℝ) < 2 by norm_num) (kernel_denominator hx hx' t)).ne')

theorem left_restricted (hg : Continuous g) (hn : ∀ t, 0 ≤ g t)
    (p : LeftComparison g u) (ht : 0 < τ) (h2 : 2*τ ≤ 1)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ τ) :
    (∫ t in Set.Icc τ (2*τ), leftKernel x t * g t) ≤ u x := by
  have a : 2*x ≤ 1 := by linarith
  have b : Continuous (fun t => leftKernel x t * g t) := by
    exact (left_continuous hx a).mul hg
  exact (integral_mono_measure (Measure.restrict_mono
      (Set.Icc_subset_Icc (show (-1:ℝ) ≤ τ by linarith) h2) le_rfl)
    (Filter.Eventually.of_forall fun t => mul_nonneg (kernel_nonneg hx a t) (hn t))
    b.integrableOn_Icc).trans (p x hx a)

theorem left_average (hg : Continuous g) (hn : ∀ t, 0 ≤ g t)
    (p : LeftComparison g u) (ht : 0 < τ) (h2 : 2*τ ≤ 1)
    (zero : u 0 = 0) (deriv : HasDerivAt u a 0) :
    (∫ t in Set.Icc τ (2*τ), g t) ≤ (kernelSize * τ^2) * a := by
  have lim := deriv.tendsto_slope_zero_right.const_mul (kernelSize * τ^2)
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with x hx hx'
  change 0 < x at hx
  change x < τ at hx'
  have small : 2*x ≤ 1 := by linarith
  have hk := left_continuous hx small
  have comp : ∀ᵐ t ∂volume.restrict (Set.Icc τ (2*τ)),
      x*g t ≤ kernelSize*τ^2 * (leftKernel x t * g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_lower hx hx'.le h2 h) (hn t)
  have b := integral_mono_ae
    (hg.integrableOn_Icc.const_mul x)
    ((hk.mul hg).integrableOn_Icc.const_mul (kernelSize * τ^2)) comp
  rw [integral_const_mul,integral_const_mul] at b
  have c := b.trans (mul_le_mul_of_nonneg_left
    (left_restricted hg hn p ht h2 hx hx'.le)
    (mul_nonneg kernelSize_positive.le (sq_nonneg τ)))
  simp only [zero,zero_add,sub_zero,smul_eq_mul]
  rw [mul_left_comm,le_inv_mul_iff₀ hx]
  exact c

theorem normalized_left {η : Measure ℝ} (hg : Continuous g) (hn : ∀ t, 0 ≤ g t)
    (p : LeftComparison g u) (ht : 0 < τ) (h2 : 2*τ ≤ 1)
    (zero : u 0 = 0) (deriv : HasDerivAt u a 0)
    (law : η = ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc τ (2*τ))) :
    (∫ t, g t ∂η) ≤ kernelSize * τ * a := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (left_average hg hn p ht h2 zero deriv)
    (inv_nonneg.mpr ht.le)).trans_eq ?_
  field_simp

end LieMemory
