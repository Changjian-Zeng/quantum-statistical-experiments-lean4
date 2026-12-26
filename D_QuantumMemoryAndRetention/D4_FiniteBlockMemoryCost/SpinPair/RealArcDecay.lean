import AngleCubic
import AngleVertical

noncomputable section
namespace AngleReal
open Real AngleContact AngleArc AngleCircle AngleLocal AngleCubic

variable {c s R H x y t a b : ℝ}

theorem edge_change (h : 0 < a+b) (n : edge a b t ≠ 0) :
    Real.log ‖edge a b t‖ - Real.log ‖edge a b 0‖ ≤ -(bend a b * loss t) := by
  have p := Real.log_le_log (norm_pos_iff.mpr n) (edge_estimate h t)
  have z : ‖edge a b 0‖ = a+b := by
    have v : edge a b 0 = ((a+b:ℝ):ℂ) := by simp [edge]
    rw [v, Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  rw [Real.log_mul h.ne' (Real.exp_pos _).ne', Real.log_exp] at p
  rw [z]
  linarith only [p]

theorem edge_left (c s R t : ℝ) : leftArg c s R t = edge c (s*R) t := by
  simp only [leftArg,edge,position,Complex.ofReal_mul,mul_assoc]

theorem edge_right (c s R t : ℝ) : rightArg c s R t = edge s (-(c*R)) t := by
  simp only [rightArg,edge,position,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul,
    mul_assoc,sub_eq_add_neg]

theorem phase_real (c s R H x y t : ℝ) :
    (AngleLocal.phase c s R H (H*x) (H*y) t).re =
    (H-H*y) * Real.log ‖edge c (s*R) t‖ + (H*y) * Real.log ‖edge s (-(c*R)) t‖ -
      (H*x) * Real.log R := by
  simp only [AngleLocal.phase,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,
    Complex.log_re,edge_left,edge_right]

theorem norm_delta (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (ht : |t| < π/2) (x : ℝ) :
    ‖Complex.exp (delta c s R H x y t)‖ ≤ Real.exp (-(H*d₂ c s y R*loss t)) := by
  obtain ⟨p,q⟩ := branch e.left e.right e.radius e.inside ht
  rw [edge_left] at p
  rw [edge_right] at q
  have u := edge_change e.plus (Complex.slitPlane_ne_zero p)
  have v := edge_change (show 0 < s + -(c*R) by rw [← sub_eq_add_neg]; exact e.minus)
    (Complex.slitPlane_ne_zero q)
  have a := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (mul_le_of_le_one_right hh.le up))
  have b := mul_le_mul_of_nonneg_left v (mul_nonneg hh.le lo)
  rw [Complex.norm_exp,Real.exp_le_exp,delta,Complex.sub_re,phase_real,phase_real]
  have eq : H*d₂ c s y R =
      (H-H*y)*bend c (s*R) + (H*y)*bend s (-(c*R)) := by
    rw [d₂,P_eq e,Q_eq e,bend,bend,sub_eq_add_neg s]
    ring
  rw [eq]
  linarith only [a,b]

theorem scaled_decay {u v : ℝ} (e : Interior c s R) (hh : 0 < H)
    (lo : 0 ≤ y) (up : y ≤ 1) (curv : 1 ≤ H*d₂ c s y R*u^2)
    (hv : |u*v| < π/2) (x : ℝ) :
    ‖(Complex.exp (delta c s R H x y (u*v))).re‖ ≤ AngleVertical.majorant v := by
  have h := (pos_of_mul_pos_left (zero_lt_one.trans_le curv) (sq_nonneg _)).le
  have w := AngleTurning.loss_lower (abs_nonneg _) (show |u*v| ≤ π by linarith [Real.pi_pos])
  rw [sq_abs,loss,Real.cos_abs,mul_pow] at w
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_delta e hh lo up hv x).trans
  rw [AngleVertical.majorant,Real.exp_le_exp,neg_mul,neg_le_neg_iff,loss]
  apply le_trans _ (mul_le_mul_of_nonneg_left w h)
  linarith only [mul_le_mul_of_nonneg_right curv (show 0 ≤ 2/π^2*v^2 by positivity)]

end AngleReal