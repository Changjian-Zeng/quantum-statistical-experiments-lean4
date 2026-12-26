import LatticeReturn.Core

noncomputable section
namespace LatticeReturn
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate

def osc (a z : ℝ) := Complex.exp (Complex.I * (a:ℂ) * (z:ℂ))

theorem osc_mul (a b z : ℝ) : osc a z * osc b z = osc (a+b) z := by
  unfold osc
  rw [← Complex.exp_add,Complex.ofReal_add,mul_add,add_mul]

theorem osc_pow (a z : ℝ) (n : ℕ) : (osc a z)^n = osc ((n:ℝ)*a) z := by
  unfold osc
  rw [← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

theorem osc_norm (a z : ℝ) : ‖osc a z‖ = 1 := by
  unfold osc
  rw [mul_assoc,← Complex.ofReal_mul,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem osc_conj (a z : ℝ) : conj (osc a z) = osc (-a) z := by
  unfold osc
  rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem osc_re (a z : ℝ) : (osc a z).re = Real.cos (a*z) := by
  unfold osc
  rw [mul_assoc,← Complex.ofReal_mul,mul_comm,Complex.exp_ofReal_mul_I_re]

theorem osc_integral (k : ℤ) :
    (∫ z : ℝ in -π..π, osc k z) = if k = 0 then (2*π:ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [osc,Int.cast_zero,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,
      ite_true,intervalIntegral.integral_const,Complex.real_smul,Complex.ofReal_sub,
      Complex.ofReal_neg]
    ring
  let c : ℂ := Complex.I * (k:ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => osc k z / c) (osc k x) x := by
    have df : HasDerivAt (fun z : ℝ => c * (z:ℂ)) c x := by
      simpa only [Complex.ofReal_one,mul_one] using (((hasDerivAt_id' x).ofReal_comp).const_mul c)
    have ht := df.cexp.div_const c
    rw [mul_div_cancel_right₀ _ hc] at ht
    simpa only [osc,Complex.ofReal_intCast,c] using ht
  have ep : osc k π = osc k (-π) := by
    have e : Complex.I * ((k:ℝ):ℂ) * (π:ℂ) =
        Complex.I * ((k:ℝ):ℂ) * ((-π:ℝ):ℂ) + k * (2 * (π:ℂ) * Complex.I) := by
      push_cast
      ring
    rw [osc,osc,e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hs : Continuous (osc k) := by unfold osc; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (hs.intervalIntegrable _ _),ep,sub_self]
  simp [hk]

namespace Step
variable (E : Step)

def char (t z : ℝ) := ∑ i, (E.prob t i : ℂ) * osc (E.l i) z

def kernel (t : ℝ) (n : ℕ) (a : ℤ) (z : ℝ) :=
  osc (-(a:ℝ)) z * E.char t z ^ n

theorem kernel_cont (t : ℝ) (n : ℕ) (a : ℤ) : Continuous (E.kernel t n a) := by
  unfold kernel char osc
  fun_prop

theorem kernel_expand (t : ℝ) (n : ℕ) (a : ℤ) (z : ℝ) :
    E.kernel t n a z =
      ∑ w : Fin n → E.I, ((∏ j, E.prob t (w j) : ℝ):ℂ) * osc (E.value w - a : ℤ) z := by
  have hp (w : Fin n → E.I) : ∏ j, osc (E.l (w j)) z = osc (E.value w) z := by
    unfold osc value
    rw [← Complex.exp_sum,Int.cast_sum,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  have he : E.char t z ^ n =
      ∏ _ : Fin n, ∑ i, (E.prob t i : ℂ) * osc (E.l i) z := by
    simp [char]
  rw [kernel,he,Fintype.prod_sum (κ := fun _ : Fin n => E.I),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,hp,mul_left_comm,osc_mul,Complex.ofReal_prod,Int.cast_sub,
    sub_eq_neg_add]

theorem kernel_integral (t : ℝ) (n : ℕ) (a : ℤ) :
    (∫ z : ℝ in -π..π, E.kernel t n a z) = (2*π:ℂ) * E.mass t n a := by
  simp_rw [kernel_expand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mass,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [intervalIntegral.integral_const_mul,osc_integral]
    by_cases h : E.value w = a <;> simp [sub_eq_zero,h,mul_comm]
  · intro w _
    apply Continuous.intervalIntegrable
    unfold osc
    fun_prop

end Step
end LatticeReturn
