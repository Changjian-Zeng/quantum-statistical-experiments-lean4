import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum

/-! Truncated geometric sums give a polynomial which vanishes at prescribed phases.
On the outer circle each untruncated factor has constant norm. -/
noncomputable section
namespace QuantumSpectral
open Filter Polynomial
open scoped ComplexConjugate

private theorem radial_power {k : ℕ} (hk : 0 < k) :
    (1 + 1 / (8*(k:ℝ)))^k < 2 := by
  let a := 1 / (8*(k:ℝ))
  have hp : 0 < a := by unfold a; positivity
  have he : (k:ℝ) * a = 1/8 := by
    unfold a
    field_simp
  have ht : 0 ≤ 1-a := by
    have hb : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith
  have lo : 7/8 ≤ (1-a)^k := by
    rw [sub_eq_add_neg]
    have hb := one_add_mul_le_pow (show -(2:ℝ) ≤ -a by linarith) k
    rw [mul_neg,he] at hb
    linarith
  have hi : ((1+a)*(1-a))^k ≤ 1 :=
    pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg a])
  rw [mul_pow] at hi
  change (1+a)^k < 2
  nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ (1+a)^k by positivity)]

private theorem radial_factor {R : ℝ} (hR : 0 < R) (v : ℂ) (hv : ‖v‖ = R) (L : ℕ) :
    ‖(1-v) * ∑ j ∈ Finset.range L, (v / (R:ℂ)^2)^j‖ ≤ R*(1+(R⁻¹)^L) := by
  let u := v / (R:ℂ)^2
  have hu : ‖u‖ = R⁻¹ := by
    unfold u
    rw [norm_div,hv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le]
    field_simp
  have eq : v * conj (1-u) = v-1 := by
    unfold u
    rw [map_sub,map_one,map_div₀,map_pow,Complex.conj_ofReal,mul_sub,mul_one,
      ← mul_div_assoc,Complex.mul_conj',hv,
      div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne'))]
  have hv' : ‖1-v‖ = R * ‖1-u‖ := by
    rw [norm_sub_rev,← eq,norm_mul,hv,Complex.norm_conj]
  change ‖(1-v) * ∑ j ∈ Finset.range L, u^j‖ ≤ _
  rw [norm_mul,hv',mul_assoc,← norm_mul,mul_comm (1-u),geom_sum_mul_neg]
  apply mul_le_mul_of_nonneg_left _ hR.le
  simpa only [norm_one,norm_pow,hu] using norm_sub_le (1:ℂ) (u^L)

private def zeroFactor (p : Circle) (R : ℝ) (L : ℕ) : Polynomial ℂ :=
  let v := X * C (p:ℂ)⁻¹
  (1 - v) * ∑ j ∈ Finset.range L, (v * C ((R:ℂ)^2)⁻¹)^j

private theorem zeroFactor_eval (p : Circle) (R : ℝ) (L : ℕ) (z : ℂ) :
    (zeroFactor p R L).eval z =
      (1-z/(p:ℂ)) * ∑ j ∈ Finset.range L, (z/(p:ℂ)/(R:ℂ)^2)^j := by
  simp only [zeroFactor,eval_mul,eval_sub,eval_one,eval_X,eval_C,
    eval_finsetSum,eval_pow,div_eq_mul_inv]

theorem phase_zeros {k : ℕ} (hk : 0 < k) (p : Fin k → Circle) :
    ∃ f : Polynomial ℂ, f.eval 0 = 1 ∧ (∀ i, f.eval (p i : ℂ) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 + 1 / (8*(k:ℝ)) → ‖f.eval z‖ ≤ 2 := by
  let R := 1 + 1 / (8*(k:ℝ))
  have hR : 1 < R := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  have hr : 0 < R := zero_lt_one.trans hR
  have td := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr.le)
    (inv_lt_one_of_one_lt₀ hR)
  have ev : ∀ᶠ L : ℕ in atTop, (R*(1+(R⁻¹)^L))^k < 2 :=
    ((tendsto_const_nhds (x := R) |>.mul
      ((tendsto_const_nhds (x := (1:ℝ))).add td)).pow k).eventually
      (gt_mem_nhds (by simpa only [add_zero,mul_one] using radial_power hk))
  obtain ⟨L,hL,lt⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨∏ i, zeroFactor (p i) R L,?_,?_,?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [zeroFactor_eval,zero_div,zero_div,sub_zero,one_mul,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hL),pow_zero]
    exact fun j _ hj => zero_pow hj
  · intro i
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [zeroFactor_eval,div_self (p i).coe_ne_zero,sub_self,zero_mul]
  · intro z hz
    rw [eval_prod,norm_prod]
    calc
      _ ≤ ∏ _i : Fin k, R*(1+(R⁻¹)^L) := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        rw [zeroFactor_eval]
        exact radial_factor hr _ (by rw [norm_div,Circle.norm_coe,div_one]; exact hz) _
      _ ≤ 2 := by simpa using lt.le

end QuantumSpectral
