import AngleTurning

noncomputable section
namespace AngleVertical
open Real AngleContact AngleTurning AngleCircle AngleArc

structure Row where
  c : ℝ
  s : ℝ
  R : ℝ
  N : ℕ
  i : ℕ
  j : ℕ
  lam : ℝ
  interior : Interior c s R
  side : j ≤ N
  size : 0 < N
  positive : 0 < lam

def Row.M (p : Row) := center p.c p.s p.R p.N p.j
def Row.value (p : Row) (a : ℝ) := arc p.c p.s p.R p.N p.i p.j a
def Row.profile (p : Row) (v : ℝ) :=
  (orbit p.c p.s p.R p.N p.i p.j (p.lam*v)).re / p.M

theorem Row.M_pos (p : Row) : 0 < p.M :=
  center_pos p.interior.plus p.interior.minus _ _

theorem Row.profile_continuous (p : Row) : Continuous p.profile := by
  have c := continuous_orbit p.c p.s p.R p.N p.i p.j
  unfold profile
  fun_prop

theorem Row.decay (p : Row) (hc : 1 ≤ curve p.c p.s p.R p.N p.j * p.lam^2)
    {v : ℝ} (hv : |p.lam*v| ≤ π) :
    2/π^2*v^2 ≤ curve p.c p.s p.R p.N p.j * loss (p.lam*v) := by
  have h : 0 ≤ curve p.c p.s p.R p.N p.j :=
    (pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hc) (sq_nonneg _)).le
  have e := loss_lower (abs_nonneg _) hv
  rw [sq_abs,loss,Real.cos_abs,mul_pow] at e
  rw [loss]
  apply le_trans _ (mul_le_mul_of_nonneg_left e h)
  linarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 2/π^2*v^2 by positivity)]

theorem Row.profile_bound (p : Row) (hc : 1 ≤ curve p.c p.s p.R p.N p.j * p.lam^2)
    {v : ℝ} (hv : |p.lam*v| ≤ π) : ‖p.profile v‖ ≤ exp (-(2/π^2)*v^2) := by
  rw [profile,Real.norm_eq_abs,abs_div,abs_of_pos p.M_pos,div_le_iff₀ p.M_pos,
    neg_mul,mul_comm _ p.M]
  apply (Complex.abs_re_le_norm _).trans
  apply (circle_norm p.interior.plus p.interior.minus _ _ _ _).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (p.decay hc hv))) p.M_pos.le

end AngleVertical