import WordWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

theorem near_zero {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) (h : 0 < f 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), exp (-d*ε) * f d < f 0 := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually_lt_const (mul_pos he h),
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)] with d hd dp
  rw [smul_eq_mul,zero_add,inv_mul_lt_iff₀ dp] at hd
  rw [neg_mul,exp_neg,inv_mul_lt_iff₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (d*ε)) h.le]

omit [DecidableEq H] in
theorem strict_shifts {a b : H → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    {s ε : ℝ} (hs : 0 < s) (hs' : s < 1) (he : 0 < ε)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, moment a b s ≤ moment a b t) (hp : 0 < moment a b s) :
    ∃ d > 0, exp (-d*ε) * moment a b (s+d) < moment a b s ∧
      exp (-d*ε) * moment a b (s-d) < moment a b s := by
  have hd : DifferentiableAt ℝ (moment a b) s := by
    unfold moment
    apply DifferentiableAt.fun_sum
    intro x _
    exact (differentiableAt_const _ |>.rpow differentiableAt_id (ha x).ne').mul
      ((differentiableAt_const _).rpow ((differentiableAt_const _).sub differentiableAt_id)
        (hb x).ne')
  have localMin : IsLocalMin (moment a b) s :=
    Filter.eventually_of_mem (Icc_mem_nhds hs hs') (fun t h => hm t h)
  have hz := hd.hasDerivAt
  rw [localMin.deriv_eq_zero] at hz
  have z1 : HasDerivAt (fun x => moment a b (s+x)) 0 0 := by
    have g : HasDerivAt (fun x => s + x) 1 (0:ℝ) := (hasDerivAt_id' _).const_add _
    have z : HasDerivAt (moment a b) 0 (s+0) := by simpa using hz
    simpa [Function.comp_def] using z.comp 0 g
  have z2 : HasDerivAt (fun x => moment a b (s-x)) 0 0 := by
    have g : HasDerivAt (fun x => s - x) (-1) (0:ℝ) := (hasDerivAt_id' _).const_sub _
    have z : HasDerivAt (moment a b) 0 (s-0) := by simpa using hz
    simpa [Function.comp_def] using z.comp 0 g
  have e1 := near_zero z1 (by simpa using hp) he
  have e2 := near_zero z2 (by simpa using hp) he
  simp only [add_zero,sub_zero] at e1 e2
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (e1.and e2)).exists

theorem powers_small {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, a^n ≤ b^n / 4 := by
  have hb := ha.trans_lt h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).mpr h)
  filter_upwards [t.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with n hn
  rw [div_pow, div_lt_iff₀ (pow_pos hb _)] at hn
  linarith

end MultipleDecisions
