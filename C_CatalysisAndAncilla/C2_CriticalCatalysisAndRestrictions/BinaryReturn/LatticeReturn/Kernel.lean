import LatticeReturn.Moments
import RadiusValue
noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius
set_option maxHeartbeats 1200000

def kernelConst : ℝ := (∑' q : ℤ, exp (-|(q:ℝ)| / 2)) / √(2*π)

theorem grid_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun q : ℤ => exp (-|(q:ℝ)| / c)) := by
  have a := summable_geometric_of_lt_one (exp_pos (-1/c)).le
    (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc))
  have b : Summable (fun n : ℕ => exp (-(n:ℝ)/c)) := by
    apply a.congr
    intro n
    rw [← exp_nat_mul]
    congr 1
    ring
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa,by simpa⟩

theorem kernel_pos : 0 < kernelConst :=
  div_pos ((grid_sum (c:=2) (by norm_num)).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _))
    (by positivity)

namespace Step
variable (E : Step)
theorem word_exp {n : ℕ} (w : Fin n → E.I) (t : ℝ) :
    (∏ j, E.prob t (w j)) =
      (∏ j, E.p (w j)) * exp (t * (E.value w : ℝ) - (n : ℝ) * E.G t) := by
  simp only [prob,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_sub,exp_nat_mul,
    G,exp_log (E.Z_pos _),value,Int.cast_sum,Finset.mul_sum,mul_div_assoc]

theorem kernel_series (n : ℕ) (a : ℤ) (t : ℝ) :
    √(n:ℝ) * exp (t * a - (n:ℝ)*E.G t) * E.W n a =
      ∑' q : ℤ, √(n:ℝ) * E.mass t n (a+q) * exp (-t*q - |(q:ℝ)|/2) := by
  unfold W
  rw [Finset.mul_sum]
  symm
  let f := fun (w : Fin n → E.I) (q : ℤ) =>
    √(n:ℝ) * (if E.value w = a+q then ∏ j, E.prob t (w j) else 0) *
      exp (-t*q - |(q:ℝ)|/2)
  have he : (fun q : ℤ => √(n:ℝ) * E.mass t n (a+q) * exp (-t*q - |(q:ℝ)|/2)) =
      (fun q => ∑ w, f w q) := by
    funext q
    simp only [mass,f,Finset.mul_sum,Finset.sum_mul]
  rw [he]
  apply HasSum.tsum_eq
  apply hasSum_sum
  intro w _
  apply hasSum_ite_eq (E.value w-a) _ |>.congr_fun
  intro q
  dsimp [f]
  split_ifs with h k k
  · subst q
    rw [E.word_exp,Int.cast_sub]
    simp only [mul_assoc]
    rw [← mul_assoc (exp _),mul_comm (exp _) (∏ _ : Fin n, _)]
    simp only [mul_assoc,← exp_add]
    ring_nf
  · omega
  · omega
  · ring

theorem kernel_limit (lc : E.LocalLimit) (bd : E.LocalBound)
    (N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ) (x : ℝ) (hn : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (ha : Tendsto (fun n => ((a n : ℝ) - (N n : ℝ) * E.mu (t n)) / √(N n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => √(N n:ℝ) * exp (t n*a n - (N n:ℝ)*E.G (t n)) * E.W (N n) (a n))
      atTop (𝓝 (kernelConst * curve (E.variance 0) x)) := by
  obtain ⟨B,hB,b⟩ := bd N t 0 hn ht
  let v := E.variance 0
  have hv : 0 < v := E.variance_pos _
  let c := exp (-(x^2) / (2 * v)) / √(2 * π * v)
  let f := fun (n : ℕ) (q : ℤ) =>
    √(N n:ℝ) * E.mass (t n) (N n) (a n + q) * exp (-t n*q - |(q:ℝ)|/2)
  have lim (q : ℤ) : Tendsto (fun n => f n q) atTop (𝓝 (c * exp (-|(q:ℝ)|/2))) := by
    have r := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hq := ha.add ((tendsto_const_nhds (x := (q:ℝ))).div_atTop r)
    have u := lc N t (fun n => a n + q) 0 x hn ht (by
      rw [add_zero] at hq
      refine hq.congr fun n => ?_
      simp only [Function.comp_apply,Int.cast_add]
      ring)
    have w := (((ht.neg.mul_const (q:ℝ)).sub_const (|(q:ℝ)|/2))).rexp
    rw [neg_zero,zero_mul,zero_sub,← neg_div] at w
    exact u.mul w
  have dom : ∀ᶠ n in atTop, ∀ q : ℤ, ‖f n q‖ ≤ B * exp (-|(q:ℝ)|/4) := by
    filter_upwards [b,(ht.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4)))] with n bn tn
    intro q
    have h₁ : -t n*(q:ℝ) ≤ 1/4 * |(q:ℝ)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_right (le_of_lt tn) (abs_nonneg _)
    have h₂ := E.mass_nonneg (t n) (N n) (a n+q)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f n q by unfold f; positivity)]
    exact mul_le_mul (bn _) (exp_le_exp.mpr (by linarith)) (exp_pos _).le hB.le
  have h := tendsto_tsum_of_dominated_convergence
    ((grid_sum (c:=4) (by norm_num)).mul_left B) lim dom
  rw [tsum_mul_left] at h
  simp only [kernel_series]
  convert h using 2
  unfold kernelConst curve
  change _ * exp (-log v / 2 - x^2 / (2 * v)) = _
  dsimp [c]
  have eq : exp (log v / 2) = √v := by
    rw [← Real.log_sqrt hv.le, exp_log (sqrt_pos_of_pos hv)]
  rw [sub_eq_add_neg,exp_add,neg_div,exp_neg,eq,Real.sqrt_mul (by positivity : 0 ≤ 2*π), neg_div]
  ring

end Step
end LatticeReturn
