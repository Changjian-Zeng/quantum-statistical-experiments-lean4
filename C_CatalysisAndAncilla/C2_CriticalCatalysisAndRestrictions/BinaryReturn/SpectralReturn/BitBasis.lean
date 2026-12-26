import SpectralReturn.Law

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn

namespace Bit
def angle : ℂ := ↑(√(1/2 : ℝ))
def turn : Matrix (Fin 2) (Fin 2) ℂ := !![angle, -angle; angle, angle]

@[simp] theorem angle_star : starRingEnd ℂ angle = angle := by simp [angle]
@[simp] theorem angle_mul : angle * angle = 1/2 := by
  rw [angle, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem turn_left : turnᴴ * turn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, turn, Matrix.one_apply]

theorem turn_right : turn * turnᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, turn, Matrix.one_apply]

def level (i : Fin 2) : ℤ := if i = 0 then 1 else 0
def eigen (z : ℝ) (i : Fin 2) : ℝ := exp (z * level i) / (exp z + 1)
theorem eigen_pos (z : ℝ) (i : Fin 2) : 0 < eigen z i :=
  div_pos (exp_pos _) (by positivity)

def weight (z : ℝ) (x : Fin 2 × Fin 2) : ℝ := √(eigen z x.1) * √(eigen z x.2) * (1/2)
def total (z : ℝ) := ∑ i, weight z i

theorem weight_pos (z : ℝ) (x : Fin 2 × Fin 2) : 0 < weight z x :=
  mul_pos (mul_pos (sqrt_pos.mpr (eigen_pos _ _)) (sqrt_pos.mpr (eigen_pos _ _))) (by norm_num)
theorem total_pos (z : ℝ) : 0 < total z :=
  Finset.sum_pos (fun i _ => weight_pos z i) Finset.univ_nonempty

end Bit

open Bit

def bit (z : ℝ) (i : Fin 2) : Spec (Fin 2) where
  U := if i = 0 then 1 else turn
  left := by split <;> simp [turn_left]
  right := by split <;> simp [turn_right]
  val := eigen z
  nn j := (eigen_pos z j).le

def lawBit (z : ℝ) : Step where
  I := Fin 2 × Fin 2
  p x := weight z x / total z
  l x := level x.1 - level x.2
  pos x := div_pos (weight_pos z x) (total_pos z)
  total := by rw [← Finset.sum_div]; exact div_self (total_pos z).ne'
  zero := ⟨(0,0), sub_self _⟩
  one := ⟨(0,1), by norm_num [level]⟩
  symm := Equiv.prodComm _ _
  symm_l x := by simp
  symm_p x := by simp [weight, mul_comm]

def bitCost (z : ℝ) : ℝ := -log (total z)

end SpectralReturn
