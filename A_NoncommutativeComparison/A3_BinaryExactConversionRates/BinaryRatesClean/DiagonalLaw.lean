import Mathlib

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} {q : (D → ℂ) → ℝ}

structure SquareLaw (q : (D → ℂ) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ q x
  mul : ∀ (r : ℂ) x, q (r • x) = ‖r‖ ^ 2 * q x
  pair : ∀ x y, q (x+y) + q (x-y) = 2 * q x + 2 * q y

def crossReal (q : (D → ℂ) → ℝ) (x y : D → ℂ) : ℝ := (q (x+y) - q (x-y))/4

theorem cross_add (h : SquareLaw q) (x y z : D → ℂ) :
    crossReal q (x+y) z = crossReal q x z + crossReal q y z := by
  have a := h.pair (x+y+z) (x-z)
  have b := h.pair (x+y-z) (x+z)
  have c := h.pair (y+z) z
  have d := h.pair (y-z) z
  unfold crossReal
  rw [show x+y+z+(x-z) = x+y-z+(x+z) by abel, show x+y+z-(x-z) = y+z+z by abel] at a
  rw [show x+y-z-(x+z) = y-z-z by abel] at b
  rw [add_sub_cancel_right] at c
  rw [sub_add_cancel] at d
  linarith

theorem cross_real (h : SquareLaw q) (x y : D → ℂ) (r : ℝ) :
    crossReal q ((r : ℂ) • x) y = r * crossReal q x y := by
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t : ℝ => crossReal q ((t : ℂ) • x) y)
    fun a b => by simp only [Complex.ofReal_add, add_smul, cross_add h]
  have c : Continuous f := by
    refine f.continuous_of_isBounded_nhds_zero (Icc_mem_nhds (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1)) (isCompact_Icc.isBounded.subset (t := Icc (-(q x+q y)) (q x+q y)) ?_)
    rintro _ ⟨t,⟨l,u⟩,rfl⟩
    have ne : t^2 ≤ 1 := by nlinarith
    have j := h.pair ((t:ℂ) • x) y
    rw [h.mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at j
    have k := mul_le_of_le_one_left (h.nonneg x) ne
    change crossReal q ((t:ℂ) • x) y ∈ Icc _ _
    unfold crossReal
    have o := h.nonneg ((t:ℂ) • x + y)
    have p := h.nonneg ((t:ℂ) • x - y)
    constructor <;> linarith
  have e : f (r • (1:ℝ)) = r • f 1 := (f.toRealLinearMap c).map_smul r 1
  simpa [f] using e

theorem cross_symm (h : SquareLaw q) (x y : D → ℂ) : crossReal q y x = crossReal q x y := by
  have n := h.mul (-1) (x-y)
  simp only [neg_one_smul,neg_sub,norm_neg,norm_one,one_pow,one_mul] at n
  rw [crossReal,crossReal,add_comm y,n]

theorem cross_rot (h : SquareLaw q) (x y : D → ℂ) :
    crossReal q (Complex.I • x) (Complex.I • y) = crossReal q x y := by
  simp only [crossReal,← smul_add,← smul_sub,h.mul,Complex.norm_I,one_pow,one_mul]

end CircleRead
#print axioms CircleRead.SquareLaw
#print axioms CircleRead.crossReal
#print axioms CircleRead.cross_add
#print axioms CircleRead.cross_real
#print axioms CircleRead.cross_symm
#print axioms CircleRead.cross_rot
