import Tables

noncomputable section
namespace AngleCircle
open Real Polynomial MeasureTheory
open Complex (I)

def wave (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k:ℂ)*I*t)

theorem wave_integral (k : ℤ) :
    (∫ t : ℝ in -π..π, wave k t) = if k = 0 then 2*(π:ℂ) else 0 := by
  by_cases h : k = 0
  · subst k
    simp [wave,intervalIntegral.integral_const,Complex.real_smul]
    ring
  have c : (k:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  unfold wave
  rw [ite_eq_right h,integral_exp_mul_complex c]
  have e : (k:ℂ)*I*π = (k:ℂ)*(2*π*I) + (k:ℂ)*I*((-π:ℝ):ℂ) := by
    push_cast
    ring
  rw [e, Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul,sub_self,zero_div]

def term (p : ℝ[X]) (r : ℝ) (i k : ℕ) (t : ℝ) :=
  ((p.coeff k : ℂ) * (r : ℂ)^k) * wave ((k:ℤ)-i) t

def position (r t : ℝ) : ℂ := r * Complex.exp ((t:ℂ)*I)

def mode (p : ℝ[X]) (r : ℝ) (i : ℕ) (t : ℝ) :=
  p.eval₂ Complex.ofRealHom (position r t) * wave (-(i:ℤ)) t

theorem expand (p : ℝ[X]) (r : ℝ) (i : ℕ) (t : ℝ) :
    mode p r i t = ∑ k ∈ Finset.range (p.natDegree+1), term p r i k t := by
  rw [mode,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (p.coeff k:ℂ) * (position r t)^k * _ = _
  rw [position,term,mul_pow, ← Complex.exp_nat_mul,← mul_assoc, mul_assoc]
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem filter_mode (p : ℝ[X]) (r : ℝ) (i : ℕ) :
    (∫ t : ℝ in -π..π, mode p r i t) = ((p.coeff i : ℂ) * (r : ℂ)^i) * (2 * (π:ℂ)) := by
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (f := term p r i) (by
    intro k _
    have h : Continuous (term p r i k) := by unfold term wave; fun_prop
    exact h.intervalIntegrable _ _)]
  rw [Finset.sum_eq_single i]
  · simp only [term,intervalIntegral.integral_const_mul,wave_integral,sub_self,ite_true]
  · intro k _ ne
    have e : (k:ℤ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    simp only [term,intervalIntegral.integral_const_mul,wave_integral,ite_eq_right e,mul_zero]
  · intro hi
    have h : p.natDegree < i := by simp at hi; omega
    simp [term,Polynomial.coeff_eq_zero_of_natDegree_lt h]

end AngleCircle
