import Mathlib
import DiagonalLaw

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} {q : (D → ℂ) → ℝ}

def cross (q : (D → ℂ) → ℝ) (x y : D → ℂ) : ℂ :=
  ⟨crossReal q x y,crossReal q (Complex.I • x) y⟩

theorem cross_swap (h : SquareLaw q) (x y : D → ℂ) :
    star (cross q y x) = cross q x y := by
  have s := cross_rot h y (Complex.I • x)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,cross_symm h (-x) _] at s
  have t := cross_real h x (Complex.I • y) (-1)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_one_mul] at t
  apply Complex.ext
  · exact cross_symm h x y
  · exact (congrArg Neg.neg (cross_symm h x (Complex.I • y))).trans
      ((t.symm.trans s).trans (cross_symm h _ _))

theorem cross_sum (h : SquareLaw q) (x y z : D → ℂ) :
    cross q (x+y) z = cross q x z + cross q y z := by
  apply Complex.ext <;> simp [cross,smul_add,cross_add h]

theorem cross_mul (h : SquareLaw q) (x y : D → ℂ) (a : ℂ) :
    cross q (a • x) y = star a * cross q x y := by
  have r (b : ℝ) (v : D → ℂ) : cross q ((b : ℂ) • v) y = (b : ℂ) * cross q v y := by
    apply Complex.ext <;> simp only [cross,smul_comm Complex.I (b:ℂ),cross_real h,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  have i : cross q (Complex.I • x) y = -Complex.I * cross q x y := by
    have t := cross_real h x y (-1)
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_one_mul] at t
    apply Complex.ext <;> simp [cross,smul_smul,t]
  rw [← Complex.re_add_im a,add_smul,cross_sum h,r,mul_smul,r,i]
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem cross_diag (h : SquareLaw q) (x : D → ℂ) : (cross q x x).re = q x := by
  have z := h.mul 0 x
  simp at z
  have t := h.pair x x
  simp only [sub_self,z] at t
  change (q (x+x) - q (x-x))/4 = q x
  rw [sub_self,z]
  linarith

end CircleRead
#print axioms CircleRead.cross
#print axioms CircleRead.cross_swap
#print axioms CircleRead.cross_sum
#print axioms CircleRead.cross_mul
#print axioms CircleRead.cross_diag
