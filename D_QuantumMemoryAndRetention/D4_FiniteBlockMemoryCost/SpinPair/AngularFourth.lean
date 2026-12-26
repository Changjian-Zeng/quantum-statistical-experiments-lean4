import TransportCubic

noncomputable section
namespace AngleQuartic
open AngleContact AngleJets AngleTaylor Real Topology Filter
open Complex (I)

def cubicTerm (z : ℂ) := z*(1-z)*(1-2*z)
def fourthTerm (z : ℂ) := z*(1-z)*(1-6*z+6*z^2)
def fourth (c s R H y t : ℝ) :=
  Complex.I ^ 3 * H * ((1-(y:ℂ))*(I * fourthTerm (leftRate c s R t)) +
    (y:ℂ)*(I * fourthTerm (-rightRate c s R t)))

def fourthBound (L : ℝ) := L*(1+L)*(1+6*L+6*L^2)
def errorBound (L : ℝ) := fourthBound L / 6

variable {c s R H y t L : ℝ}

theorem cubic_deriv {f : ℝ → ℂ} (h : HasDerivAt f (I*(f t*(1-f t))) t) :
    HasDerivAt (fun u => cubicTerm (f u)) (I * fourthTerm (f t)) t := by
  have a := h.fun_mul (h.const_sub 1)
  have b := (h.const_mul 2).const_sub 1
  convert! a.fun_mul b using 1
  unfold fourthTerm
  ring

theorem turn_eq (c s R H y : ℝ) :
    turn c s R H y = fun u => Complex.I ^ 3 * H *
      ((1-(y:ℂ))*cubicTerm (leftRate c s R u) + (y:ℂ)*cubicTerm (-rightRate c s R u)) := by
  funext u
  unfold turn cubicTerm leftBend rightBend
  ring

theorem turn_deriv (e : Interior c s R) (ht : |t| < π/2) (H y : ℝ) :
    HasDerivAt (turn c s R H y) (fourth c s R H y t) t := by
  have d : HasDerivAt (fun u => -rightRate c s R u)
      (I * ((-rightRate c s R t)*(1- -rightRate c s R t))) t := by
    convert! (right_rate e ht).neg using 1
    unfold rightBend
    ring
  have a := (cubic_deriv (left_rate e ht)).const_mul (1-(y:ℂ))
  have b := (cubic_deriv d).const_mul (y:ℂ)
  rw [turn_eq]
  exact (a.add b).const_mul (Complex.I ^ 3*H)

theorem angular_fourth (e : Interior c s R) (ht : |t| < π/2) (H x y : ℝ) :
    HasDerivAt (deriv (deriv (deriv (AngleLocal.phase c s R H (H*x) (H*y)))))
      (fourth c s R H y t) t := by
  apply (turn_deriv e ht H y).congr_of_eventuallyEq
  filter_upwards [arc_near ht] with u hu
  exact (angular_third e hu H x y).deriv

theorem term_bound {z : ℂ} (b : ‖z‖ ≤ L) : ‖fourthTerm z‖ ≤ fourthBound L := by
  have p := (norm_nonneg _).trans b
  have a : ‖1-z‖ ≤ 1+L := (norm_sub_le _ _).trans (by rw [norm_one]; gcongr)
  have d : ‖1-6*z‖ ≤ 1+6*L := (norm_sub_le _ _).trans (by
    rw [norm_one,norm_mul,Complex.norm_ofNat]; gcongr)
  have m : ‖1-6*z+6*z^2‖ ≤ 1+6*L+6*L^2 := (norm_add_le _ _).trans (by
    rw [norm_mul,Complex.norm_ofNat,norm_pow]; gcongr)
  rw [fourthTerm,norm_mul,norm_mul,fourthBound]
  gcongr

theorem fourth_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*R/c ≤ L) (right : c*R/(s-c*R) ≤ L) (ht : |t| < π/2) :
    ‖fourth c s R H y t‖ ≤ fourthBound L * H := by
  obtain ⟨p,q⟩ := rate_bounds e left right ht
  have a := term_bound p
  have b := term_bound (z := -rightRate c s R t) (L := L) (by rwa [norm_neg])
  rw [fourth,norm_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_comm (fourthBound L)]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr up),abs_of_nonneg lo]
  exact (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr up))
    (mul_le_mul_of_nonneg_left b lo)).trans_eq (by ring)

end AngleQuartic