import LatticeReturn.LocalOscillation
import LatticeReturn.Moments

noncomputable section
namespace LatticeReturn
open Real Filter Set Topology
open scoped ComplexConjugate

private theorem cos_quadratic {z : ℝ} (hz : |z| ≤ π) :
    2 * (z^2 / π^2) ≤ 1 - Real.cos z := by
  have h := Real.mul_le_sin (show 0 ≤ |z|/2 by positivity)
    (div_le_div_of_nonneg_right hz (by norm_num))
  have hq := pow_le_pow_left₀ (by positivity) h 2
  have e : (2/π*(|z|/2))^2 = z^2/π^2 := by
    rw [show (2/π*(|z|/2)) = |z|/π by ring,div_pow,sq_abs]
  rw [e] at hq
  have hc := Real.cos_two_mul' (|z|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs] at hc
  linarith [Real.sin_sq_add_cos_sq (|z|/2)]

namespace Step
variable (E : Step)

def damping (t : ℝ) := E.prob t E.zero.choose * E.prob t E.one.choose / π^2

theorem damping_pos (t : ℝ) : 0 < E.damping t :=
  div_pos (mul_pos (E.prob_pos _ _) (E.prob_pos _ _)) (by positivity)

theorem damping_cont : Continuous E.damping :=
  ((E.prob_continuous _).mul (E.prob_continuous _)).div_const _

theorem char_loss (t z : ℝ) :
    1 - ‖E.char t z‖^2 =
      ∑ i, ∑ j, E.prob t i * E.prob t j *
        (1 - Real.cos (((E.l i:ℝ) - E.l j)*z)) := by
  have ht : (∑ i, ∑ j, E.prob t i * E.prob t j) = 1 := by
    simp only [← Finset.mul_sum,E.prob_sum,mul_one]
  have hu : ‖E.char t z‖^2 =
      ∑ i, ∑ j, E.prob t i * E.prob t j * Real.cos (((E.l i:ℝ) - E.l j)*z) := by
    have he : ‖E.char t z‖^2 = (E.char t z * conj (E.char t z)).re := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [he,char,map_sum,Finset.sum_mul,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,Complex.conj_ofReal,osc_conj,mul_mul_mul_comm,osc_mul,← Complex.ofReal_mul,
      Complex.re_ofReal_mul,osc_re,sub_eq_add_neg]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,ht,← hu]

theorem char_decay (t : ℝ) {z : ℝ} (hz : |z| ≤ π) :
    ‖E.char t z‖ ≤ exp (-E.damping t * z^2) := by
  let F := fun i j => E.prob t i * E.prob t j *
    (1 - Real.cos (((E.l i:ℝ) - E.l j)*z))
  have hp (i j) : 0 ≤ F i j :=
    mul_nonneg (mul_pos (E.prob_pos _ _) (E.prob_pos _ _)).le (sub_nonneg.mpr (cos_le_one _))
  have he : F E.zero.choose E.one.choose ≤ 1 - ‖E.char t z‖^2 := by
    rw [char_loss]
    exact (Finset.single_le_sum (f := F E.zero.choose) (fun _ _ => hp _ _)
      (Finset.mem_univ E.one.choose)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, F i j) (fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _)
        (Finset.mem_univ E.zero.choose))
  have hbase : 2 * E.damping t * z^2 ≤ F E.zero.choose E.one.choose := by
    unfold F damping
    rw [E.zero.choose_spec,E.one.choose_spec,Int.cast_zero,Int.cast_one,zero_sub,
      neg_one_mul,Real.cos_neg]
    convert mul_le_mul_of_nonneg_left (cos_quadratic hz)
      (mul_pos (E.prob_pos t E.zero.choose) (E.prob_pos t E.one.choose)).le using 1
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp
  rw [sq (exp _),← Real.exp_add]
  exact le_trans (by linarith [hbase.trans he]) (Real.add_one_le_exp _)

theorem kernel_decay (t : ℝ) {n : ℕ} (hn : 0 < n) (a : ℤ) (y : ℝ)
    (hy : |y / √(n:ℝ)| ≤ π) :
    ‖E.kernel t n a (y / √(n:ℝ))‖ ≤ exp (-E.damping t * y^2) := by
  rw [kernel,norm_mul,osc_norm,one_mul,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (E.char_decay t hy) n).trans
  rw [← Real.exp_nat_mul,div_pow,Real.sq_sqrt (by positivity),mul_left_comm,
    mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

end Step
end LatticeReturn
