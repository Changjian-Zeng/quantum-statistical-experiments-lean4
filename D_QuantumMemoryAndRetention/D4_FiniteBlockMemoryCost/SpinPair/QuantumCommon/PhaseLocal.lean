import QuantumCommon.PhaseCentered
import QuantumCommon.PhaseStationary

noncomputable section
namespace QuantumCommon
open Real
open Complex (I)

private theorem phase_mul_error {z w : ℂ} {x y : ℝ}
    (hz : ‖z-1‖ ≤ exp x - 1) (hw : ‖w-1‖ ≤ exp y - 1) :
    ‖z*w-1‖ ≤ exp (x+y)-1 := by
  have hn : ‖z‖ ≤ exp x := by
    have h := norm_add_le (z-1) 1
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,hz]
  rw [show z*w-1 = z*(w-1)+(z-1) by ring, exp_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul hn hw (norm_nonneg _) (exp_pos _).le) hz).trans_eq (by ring)

private theorem phase_pow_error {z : ℂ} {x : ℝ} (hz : ‖z-1‖ ≤ x) (k : ℕ) :
    ‖z^k-1‖ ≤ exp (k*x) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact phase_mul_error ih (by linarith only [hz, add_one_le_exp x])

def phaseRemainder (c s r : ℝ) (h j : ℕ) : ℝ :=
  ((h-j:ℕ):ℝ) * phaseCubic (s*r/(c+s*r)) + j * phaseCubic (-(c*r)/(s-c*r))

private theorem phase_factor_cancel {a b : ℝ} (ha : 0 < a+b) (t : ℝ) :
    (((a+b:ℝ):ℂ) * phaseTilt (b/(a+b)) t) =
    ((a:ℂ) + b * Complex.exp (I*t)) * Complex.exp (phaseCenter (b/(a+b)) t) := by
  rw [phaseTilt, ← mul_assoc]
  congr 1
  have h : ((a+b:ℝ):ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [mul_add, mul_one, ← mul_assoc, Complex.ofReal_div, mul_div_cancel₀ _ h, Complex.ofReal_add]
  ring

private theorem phase_sum_center {c s r : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i) (t : ℝ) :
    (((h-j:ℕ):ℂ) * phaseCenter (s*r/(c+s*r)) t + j * phaseCenter (-(c*r)/(s-c*r)) t) =
    -(i:ℂ) * (I*t) + ((phaseCurvature c s r h j * t^2/2:ℝ):ℂ) := by
  let x := s*r/(c+s*r)
  let y := -(c*r)/(s-c*r)
  have hx : x*(1-x) = c*s*r/(c+s*r)^2 := by unfold x; field_simp; ring
  have hy : y*(1-y) = -c*s*r/(s-c*r)^2 := by unfold y; field_simp; ring
  have he : ((h-j:ℕ):ℝ) * (x*(1-x)) + j * (y*(1-y)) = phaseCurvature c s r h j := by
    rw [hx,hy,phaseCurvature]; ring
  have h' : (((h-j:ℕ):ℝ)*x+j*y) = i := hi
  rw [← he, show (i:ℂ) = ((i:ℝ):ℂ) by simp, ← h']
  change ((h-j:ℕ):ℂ) * phaseCenter x t + j * phaseCenter y t = _
  unfold phaseCenter
  push_cast
  ring

theorem phase_local_identity {c s r : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i) (t : ℝ) :
    (phaseHeight c s r h j : ℂ) *
      (phaseTilt (s*r/(c+s*r)) t ^ (h-j) * phaseTilt (-(c*r)/(s-c*r)) t ^ j) =
    phaseProduct c s r h j i t * (exp (phaseCurvature c s r h j * t^2/2):ℂ) := by
  have h₂ := phase_factor_cancel (a := s) (b := -(c*r)) (by linarith) t
  rw [← sub_eq_add_neg, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
    Complex.ofReal_mul, mul_assoc] at h₂
  have h₁ := phase_factor_cancel ha t
  rw [Complex.ofReal_mul s r, mul_assoc (s:ℂ)] at h₁
  rw [phaseHeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    mul_mul_mul_comm, ← mul_pow, ← mul_pow, h₁,h₂,mul_pow,mul_pow,mul_mul_mul_comm,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, phase_sum_center ha hb hi,
    Complex.exp_add, ← Complex.ofReal_exp, ← mul_assoc, phaseProduct]

theorem phase_local_error {c s r t : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i) (ht : |t| ≤ 1) :
    ‖phaseProduct c s r h j i t * (exp (phaseCurvature c s r h j * t^2/2):ℂ) -
      (phaseHeight c s r h j : ℂ)‖ ≤ phaseHeight c s r h j *
        (exp (phaseRemainder c s r h j * |t|^3) - 1) := by
  rw [← phase_local_identity ha hb hi, ← mul_sub_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold phaseHeight; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by unfold phaseHeight; positivity)
  rw [phaseRemainder, add_mul, mul_assoc, mul_assoc (j:ℝ)]
  exact phase_mul_error (phase_pow_error (phase_tilt_error _ _ ht) _)
    (phase_pow_error (phase_tilt_error _ _ ht) _)

end QuantumCommon
