import QuantumSpectral.BernsteinKernel
import QuantumSpectral.ShearRate

/-! Iterated radial derivative estimates via finite phase interpolation. -/
namespace QuantumSpectral
open Finset ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem row_shift (l j : ℕ) (a z : ℂ) :
    a * (j.choose l : ℂ) * z^(j-l) * ((j-l : ℕ) : ℂ) =
      ((l+1 : ℕ) : ℂ) * z * (a * (j.choose (l+1) : ℂ) * z^(j-(l+1))) := by
  by_cases hj : l+1 ≤ j
  · have e : (j.choose (l+1) : ℂ) * ((l+1 : ℕ) : ℂ) =
        (j.choose l : ℂ) * ((j-l : ℕ) : ℂ) := by exact_mod_cast Nat.choose_succ_right_eq j l
    calc
      _ = a * ((j.choose l : ℂ) * ((j-l : ℕ) : ℂ)) * z^(j-l) := by ring
      _ = _ := by
        rw [← e, show j-l = j-(l+1)+1 by omega, pow_succ]
        ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj), Nat.sub_eq_zero_of_le (show j ≤ l by omega)]

theorem jet_step {D l : ℕ} (q : ℕ → ℂ) (z : Circle) {B : ℝ}
    (h : ∀ x : Circle, ‖rowJet D l q x‖ ≤ B) :
    ((l+1 : ℕ) : ℝ) * ‖rowJet D (l+1) q z‖ ≤ B * ((D-l : ℕ) : ℝ) := by
  obtain ⟨p,w,hw,mom⟩ := phase_grid (2*(D-l))
  let N := 2*(D-l)+1
  let f (i : Fin N) := rowJet D l q (z * p i : Circle) * radialKernel (D-l) (p i)
  have eq : (∑ i, w i • f i) = ((l+1 : ℕ) : ℂ) * z * rowJet D (l+1) q z := by
    simp only [f, rowJet, Circle.coe_mul, mul_pow, sum_mul, smul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hv : j-l ≤ D-l := Nat.sub_le_sub_right (Nat.le_of_lt_succ (mem_range.mp hj)) l
    rw [← row_shift]
    refine Eq.trans ?_ (congrArg (fun b : ℂ => q j * (j.choose l : ℂ) * (z:ℂ)^(j-l) * b)
      (kernel_value hw mom (j-l) hv))
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm]; congr 1; ring
  calc
    _ = ‖∑ i, w i • f i‖ := by rw [eq, norm_mul, norm_mul, Complex.norm_natCast]; simp
    _ ≤ ∑ i, ‖w i • f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, B * (w i * ‖radialKernel (D-l) (p i)‖) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
      unfold f
      rw [norm_mul, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)) (hw.1 i)
    _ = _ := by rw [← mul_sum, kernel_mass hw mom]

theorem finite_bernstein {D : ℕ} {q : ℕ → ℂ} {B : ℝ}
    (h : ∀ x : Circle, ‖rowJet D 0 q x‖ ≤ B) (l : ℕ) (z : Circle) :
    ‖rowJet D l q z‖ ≤ B * (D.choose l : ℝ) := by
  induction l generalizing z with
  | zero => simpa using h z
  | succ l ih =>
    have pos : (0:ℝ) < ((l+1 : ℕ) : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ pos
    apply (jet_step q z ih).trans
    have e : (D.choose (l+1) : ℝ) * ((l+1 : ℕ) : ℝ) =
        (D.choose l : ℝ) * ((D-l : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq D l
    rw [mul_assoc, ← e]
    exact le_of_eq (by ring)

theorem shear_rate_of_uniform {k : ℕ} (hk : 0 < k) (p : Fin k → Circle) (w : Fin k → ℝ)
    (hw : Prior w) {t : ℝ} (ht : 0 ≤ t)
    (hdom : t^(2^18*k^2) • (1 : Space (2^(2^18*k^2))) ≤
      ∑ i, w i • matTensorPow (shearFamily (p i)) (2^18*k^2))
    (q : ℕ → ℂ) (hq : q 0 = 1) (h0 : ∀ i, ‖rowJet (64*k) 0 q (p i)‖ ≤ 1/4)
    (h : ∀ z : Circle, ‖rowJet (64*k) 0 q z‖ ≤ 3 * Real.sqrt 2) :
    1/((2:ℝ)^19*k^2) ≤ 1-t := by
  apply shear_rate_of_coeff hk p w hw ht hdom q hq h0
  intro i l _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (finite_bernstein h l (p i)) 2).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by ring)

end QuantumSpectral
