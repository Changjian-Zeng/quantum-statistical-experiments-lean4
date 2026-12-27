import ChebyshevSelector
import NonorthogonalBalancing
import NcDimEntropy

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

scoped notation "AlphaGrowth" => (fun (d : ℕ) (r : ℝ) =>
  Real.binEntropy r + 2 * Real.binEntropy (2*r) + 5*r*Real.log d)

theorem alpha_recursion (d : ℕ) (hp : 0 < ρ) (ha : 0 < α) (hu : 0 < μ) :
    ∃ r : ℝ, 0 < r ∧ r < ρ/16 ∧ r < 1/4 ∧ AlphaGrowth d r < μ*α/128 := by
  have hc : ContinuousAt (fun x => AlphaGrowth d x) (0:ℝ) := by fun_prop
  obtain ⟨t,ht,h⟩ := Metric.continuousAt_iff.mp hc (μ*α/128) (by positivity)
  let r := min (min t (ρ/16)) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have hs := half_lt_self hr
  have hm : r ≤ min t (ρ/16) := min_le_left _ _
  refine ⟨r/2,half_pos hr,hs.trans_le (hm.trans (min_le_right _ _)),
    hs.trans_le (min_le_right _ _),?_⟩
  have hz : r/2 < t := hs.trans_le (hm.trans (min_le_left _ _))
  have hc' := h (x := r/2) (by rwa [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)])
  rw [Real.dist_eq] at hc'
  exact lt_of_le_of_lt (le_abs_self _) (by simpa using hc')

theorem alpha_entropy_counts (hd : 0 < d) (hn : n ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hg : (g:ℝ) ≤ r*m) :
    (slotCount n g d:ℝ) ≤ exp (m*(binEntropy r + 2*r*log d)) ∧
    (maskCount n g:ℝ) ≤ exp (m*binEntropy (2*r)) := by
  have hc : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hg' : (g:ℝ) ≤ m*r := hg.trans_eq (mul_comm _ _)
  have hg'' : ((2*g:ℕ):ℝ) ≤ m*(2*r) := by push_cast; linarith only [hg']
  constructor
  · have he := dim_entropy (one_le_pow₀ hc (n:=2)) hr
      (by linarith only [hr'] : r ≤ 1/2) hg'
    rw [log_pow] at he
    norm_num at he
    rw [show 2*r*log d = r*(2*log d) by ring]
    refine le_trans ?_ he
    simp only [slotCount,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,pow_mul]
    refine sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose j hn))
      (by positivity)
  have he := dim_entropy (le_refl (1:ℝ)) (by positivity : 0 ≤ 2*r)
    (by linarith only [hr'] : 2*r ≤ 1/2) hg''
  simp only [log_one,mul_zero,add_zero,one_pow,mul_one] at he
  refine le_trans ?_ he
  simp only [maskCount,Nat.cast_sum]
  exact sum_le_sum fun j _ => Nat.cast_le.mpr (Nat.choose_le_choose j hn)

theorem alpha_entropy (hd : 0 < d) (hn : n ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hg : (g:ℝ) ≤ r*m) (hb : (b:ℝ) ≤ r*m) (hB : B ≤ d^b) :
    (B:ℝ) * slotCount n g d * (maskCount n g:ℝ)^2 * (d:ℝ)^(2*g) ≤
      exp (m * AlphaGrowth d r) := by
  obtain ⟨hs,ht⟩ := alpha_entropy_counts hd hn hr hr' hg
  have hc : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' := zero_lt_one.trans_le hc
  have hB' : (B:ℝ) ≤ exp (r*m*log d) := by
    have hz : (B:ℝ) ≤ (d:ℝ)^b := by exact_mod_cast hB
    refine hz.trans ?_
    rw [← log_le_log_iff (pow_pos hd' b) (exp_pos _),log_pow,log_exp]
    exact mul_le_mul_of_nonneg_right hb (log_nonneg hc)
  have hg' : (d:ℝ)^(2*g) ≤ exp (2*(r*m)*log d) := by
    rw [← log_le_log_iff (pow_pos hd' _) (exp_pos _),log_pow,log_exp]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num))
      (log_nonneg hc)
  have hz := mul_le_mul hB' hs (Nat.cast_nonneg _) (exp_pos _).le
  have hx := mul_le_mul hz (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
    (sq_nonneg _) (by positivity)
  refine (mul_le_mul hx hg' (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

end NoncommutingTargetRates
