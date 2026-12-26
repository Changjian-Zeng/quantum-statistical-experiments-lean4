import TransportQuadratic

noncomputable section
namespace AngleTaylor
open AngleContact AngleCircle AngleLocal AngleJets Real

variable {c s r L t H y : ℝ}

def cubicBound (L : ℝ) := L*(1+L)*(1+2*L)
def errorBound (L : ℝ) := cubicBound L / 2

theorem rate_bounds (e : Interior c s r) (left : s*r/c ≤ L) (right : c*r/(s-c*r) ≤ L)
    (ht : |t| < π/2) : ‖leftRate c s r t‖ ≤ L ∧ ‖rightRate c s r t‖ ≤ L := by
  have u : c ≤ ‖leftArg c s r t‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [leftArg,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,position_re]
    have a := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
    exact le_add_of_nonneg_right (mul_nonneg e.right.le (mul_nonneg e.radius.le a.le))
  have v : s-c*r ≤ ‖rightArg c s r t‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [rightArg,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,position_re]
    rw [← mul_assoc]
    exact sub_le_sub_left (mul_le_of_le_one_right (mul_pos e.left e.radius).le
      (Real.cos_le_one t)) _
  have p : ‖position r t‖ = r := by
    rw [position,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos e.radius]
  unfold leftRate rightRate
  simp only [norm_div,norm_mul,p,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos e.left,abs_of_pos e.right]
  exact ⟨(div_le_div_of_nonneg_left (mul_pos e.right e.radius).le e.left u).trans left,
    (div_le_div_of_nonneg_left (mul_pos e.left e.radius).le e.minus v).trans right⟩

theorem left_term {z : ℂ} (b : ‖z‖ ≤ L) :
    ‖z*(1-z)*(1-2*z)‖ ≤ cubicBound L := by
  have p : 0 ≤ L := (norm_nonneg _).trans b
  have a : ‖1-z‖ ≤ 1+L := (norm_sub_le _ _).trans (by rw [norm_one]; gcongr)
  have d : ‖1-2*z‖ ≤ 1+2*L := (norm_sub_le _ _).trans (by
    rw [norm_one,norm_mul,Complex.norm_ofNat]; gcongr)
  rw [norm_mul,norm_mul,cubicBound]
  gcongr

theorem right_term {z : ℂ} (b : ‖z‖ ≤ L) :
    ‖z*(1+z)*(1+2*z)‖ ≤ cubicBound L := by
  have p : 0 ≤ L := (norm_nonneg _).trans b
  have a : ‖1+z‖ ≤ 1+L := (norm_add_le _ _).trans (by rw [norm_one]; gcongr)
  have d : ‖1+2*z‖ ≤ 1+2*L := (norm_add_le _ _).trans (by
    rw [norm_one,norm_mul,Complex.norm_ofNat]; gcongr)
  rw [norm_mul,norm_mul,cubicBound]
  gcongr

theorem turn_bound (e : Interior c s r) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*r/c ≤ L) (right : c*r/(s-c*r) ≤ L) (ht : |t| < π/2) :
    ‖turn c s r H y t‖ ≤ cubicBound L * H := by
  obtain ⟨p,q⟩ := rate_bounds e left right ht
  have a := left_term p
  have b := right_term q
  rw [turn,norm_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_comm (cubicBound L)]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (norm_sub_le _ _).trans ?_
  rw [mul_assoc,mul_assoc (y:ℂ),norm_mul,norm_mul (y:ℂ),← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr up),abs_of_nonneg lo]
  unfold leftBend rightBend
  exact (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr up))
    (mul_le_mul_of_nonneg_left b lo)).trans_eq (by ring)

end AngleTaylor