import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace QuantumSpectral
open Polynomial Finset Metric

def partPoly (N : ℕ) (q : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ range (N+1), C (q j) * X^j

theorem part_eval (N : ℕ) (q : ℕ → ℂ) (z : ℂ) :
    (partPoly N q).eval z = ∑ j ∈ range (N+1), q j * z^j := by
  simp [partPoly, eval_finsetSum]

theorem part_coeff (N : ℕ) (q : ℕ → ℂ) (j : ℕ) (hj : j ≤ N) :
    (partPoly N q).coeff j = q j := by
  simp [partPoly, Nat.lt_succ_of_le hj]

theorem disk_cap (f : Polynomial ℂ) {R M : ℝ} (hr : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖f.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) : ‖f.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := R))
    (f.differentiable.diffContOnCl) ?_ ?_
  · intro w hw
    rw [frontier_ball _ hr.ne', mem_sphere, dist_zero_right] at hw
    exact h w hw
  · rwa [closure_ball _ hr.ne', mem_closedBall, dist_zero_right]

theorem disk_gap {k : ℕ} (hk : 0 < k) (f : Polynomial ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1+1/(8*(k:ℝ)) → ‖f.eval z‖ ≤ 6)
    (van : ∀ j < 32*k, f.coeff j = 0) (z : Circle) : ‖f.eval (z:ℂ)‖ ≤ 1/4 := by
  let R := 1+1/(8*(k:ℝ))
  have hr : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have hr' := one_pos.trans_le hr
  have hk' : 0 < (k:ℝ) := by positivity
  have growth : 24 ≤ R^(32*k) := by
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(8*(k:ℝ)) by
      linarith [show 0 < 1/(8*(k:ℝ)) by positivity]) k
    have e : (9/8:ℝ) ≤ R^k := le_trans (by field_simp; linarith) b
    rw [Nat.mul_comm,pow_mul]
    exact le_trans (by norm_num : (24:ℝ) ≤ (9/8)^32) (pow_le_pow_left₀ (by norm_num) e _)
  obtain ⟨g,eq⟩ := X_pow_dvd_iff.mpr van
  have cg : ∀ w : ℂ, ‖w‖ = R → ‖g.eval w‖ ≤ 1/4 := by
    intro w hw
    have step := h w hw
    rw [eq,eval_mul,eval_pow,eval_X,norm_mul,norm_pow,hw] at step
    exact le_of_mul_le_mul_left (step.trans (by linarith only [growth])) (pow_pos hr' (32*k))
  rw [eq,eval_mul,eval_pow,eval_X,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  exact disk_cap g hr' cg (by simpa using hr)

end QuantumSpectral