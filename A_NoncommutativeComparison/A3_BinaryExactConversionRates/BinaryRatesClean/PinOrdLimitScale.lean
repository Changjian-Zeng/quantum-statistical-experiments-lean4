import PinOrdLimitTilt

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real

theorem poly_scale (k : ℕ) (c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c * ((n:ℝ)+1)^k ≤ exp (δ*n) := by
  let a := exp (-δ)
  have h : Tendsto (fun n : ℕ => (n:ℝ)^k * a^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one _ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
  have g := (h.comp (tendsto_add_atTop_nat 1)).const_mul c
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds (exp_pos (-δ)))] with n u
  change c * ((↑(n+1):ℝ)^k * exp (-δ)^(n+1)) < exp (-δ) at u
  rw [pow_succ,← mul_assoc,← mul_assoc,Nat.cast_add,Nat.cast_one,← Real.exp_nat_mul,
    mul_comm (n:ℝ),neg_mul,Real.exp_neg (δ*n),← div_eq_mul_inv] at u
  exact ((div_lt_iff₀ (exp_pos _)).mp (lt_of_mul_lt_mul_right
    (show _ < 1 * exp (-δ) by rwa [one_mul]) (exp_pos _).le)).le.trans_eq (one_mul _)

theorem rank_scale (k : ℕ) (H : ℝ) {β : ℝ} (hb : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, exp ((-H-β/2)*n) / 2 * t ≤ ((n:ℝ)+1)^k →
      t ≤ exp ((H+2*β)*n) := by
  filter_upwards [poly_scale k 2 (show 0 < 3*β/2 by linarith)] with n g t u
  have e : exp ((3*β/2)*n) = exp ((-H-β/2)*n) * exp ((H+2*β)*n) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e] at g
  apply le_of_mul_le_mul_left _ (exp_pos ((-H-β/2)*n))
  linarith

theorem mass_scale (k : ℕ) {β r s : ℝ} (hb : 0 < β) (hr : 0 < r) (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      exp (-r*n) + exp (-s*n) + exp (-(β/2)*n) * ((n:ℝ)+1)^k ≤ exp (-ε*n) := by
  let ε := min (min r s) (β/2) / 2
  have h : 0 < ε := by unfold ε; positivity
  refine ⟨ε,h,?_⟩
  filter_upwards [poly_scale k 3 h] with n g
  have f (a : ℝ) (w : min (min r s) (β/2) ≤ a) :
      exp (-a*n) ≤ exp (-(2*ε)*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold ε; linarith) (Nat.cast_nonneg _))
  let t := ((n:ℝ)+1)^k
  have tn : 1 ≤ t := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have e : exp (-ε*n) = exp (-(2*ε)*n) * exp (ε*n) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e]
  have j : exp (-(2*ε)*n) ≤ exp (-(2*ε)*n) * t := le_mul_of_one_le_right (exp_pos _).le tn
  have z := f r ((min_le_left _ _).trans (min_le_left _ _))
  have y := f s ((min_le_left _ _).trans (min_le_right _ _))
  have a := mul_le_mul_of_nonneg_right (f (β/2) (min_le_right _ _)) (show 0 ≤ t by linarith)
  have b := mul_le_mul_of_nonneg_left g (exp_pos (-(2*ε)*n)).le
  unfold t at *
  linarith

end PinOrd
#print axioms PinOrd.poly_scale
#print axioms PinOrd.rank_scale
#print axioms PinOrd.mass_scale
