import FoldedBoth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace MultipleDecisions
open Matrix Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

open Filter Topology

theorem tail_vanishes (L : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => L * (((n:ℝ)+1)^k) * exp (-b*(n:ℝ))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).comp hc).const_mul
    (L * exp b)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Real.rpow_natCast]
  rw [mul_mul_mul_comm L (exp b),← Real.exp_add]
  congr 2
  ring

theorem folded_cutoff_small (m d : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop,
      (m:ℝ)^4 * (((n:ℝ)+1)^(d^2)) * exp (-g*(n:ℝ)) < (1/4:ℝ)^4 ∧
      (((n:ℝ)+1)^(d^2)) * exp (-g*(n:ℝ)) ≤ 1 := by
  filter_upwards [(tail_vanishes ((m:ℝ)^4) (d^2) hg).eventually
    (gt_mem_nhds (show (0:ℝ) < (1/4:ℝ)^4 by norm_num)),
    (tail_vanishes 1 (d^2) hg).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n hn he
  rw [one_mul] at he
  exact ⟨hn,he.le⟩

theorem absorb_power (L : ℝ) (k : ℕ) {a b : ℝ} (h : b < a) :
    ∀ᶠ n : ℕ in atTop,
      L * (((n:ℝ)+1)^k) * exp (-a*(n:ℝ)) ≤ exp (-b*(n:ℝ)) := by
  filter_upwards [(tail_vanishes L k (sub_pos.mpr h)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  apply le_of_mul_le_mul_right _ (Real.exp_pos (b*(n:ℝ)))
  rw [mul_assoc,← Real.exp_add,← Real.exp_add,
    show -a*(n:ℝ)+b*(n:ℝ) = -(a-b)*(n:ℝ) by ring,
    show -b*(n:ℝ)+b*(n:ℝ) = 0 by ring,Real.exp_zero]
  exact hn.le

theorem decay_coefficient (m d : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
      r^4 ≤ (m:ℝ)^4 * (((n:ℝ)+1)^(d^2)) * exp (-g*(n:ℝ)) →
      r < 1/4 ∧ lossCoefficient r ≤ exp (-(g/8)*(n:ℝ)) := by
  filter_upwards [folded_cutoff_small m d hg,absorb_power
    (32^4 * (m:ℝ)^4) (d^2) (show g/2 < g by linarith)] with n hs ha r hr he
  have hb : r < 1/4 := by
    by_contra! ht
    exact (not_le_of_gt (he.trans_lt hs.1)) (pow_le_pow_left₀ (by norm_num) ht _)
  have hp : 32*r ≤ exp (-(g/8)*(n:ℝ)) := by
    by_contra! hh
    have q := pow_lt_pow_left₀ hh (Real.exp_pos _).le (show 4 ≠ (0:ℕ) by decide)
    rw [← Real.exp_nat_mul,mul_pow,show (4:ℕ)*( -(g/8)*(n:ℝ)) = -(g/2)*(n:ℝ) by push_cast; ring] at q
    nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 32^4 by norm_num)]
  refine ⟨hb,le_trans ?_ hp⟩
  rw [lossCoefficient,div_le_iff₀ (by linarith)]
  nlinarith

end MultipleDecisions
