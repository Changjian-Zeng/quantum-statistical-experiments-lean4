import CenterEntropy

noncomputable section
namespace AngleCenter
open Real AngleContact

def coefficient (c s r a : ℝ) :=
  (1+beta c s r)*|a| + (2+beta c s r) +
    (a^2 * q c s r / (B c s r)^2) / (Y c s r*(1-Y c s r))/2

variable {c s r t y H a : ℝ}

theorem deviation (h : Interior c s r) (hn : H*q c s r*t^3 = 1)
    (ha : H*t*B c s r*(Y c s r-y) = a) :
    Y c s r-y = a*(q c s r/B c s r)*t^2 := by
  rw [← ha]
  have b := B_pos h
  field_simp
  linear_combination -(Y c s r-y) * hn

theorem scaled_square (h : Interior c s r) (hn : H*q c s r*t^3 = 1)
    (ha : H*t*B c s r*(Y c s r-y) = a) :
    H*(Y c s r-y)^2 = (a^2*q c s r/(B c s r)^2)*t := by
  rw [deviation h hn ha]
  have b := B_pos h
  field_simp
  linear_combination a^2*q c s r*t*hn

theorem size_pos (h : Interior c s r) (ht : 0 < t) (hn : H*q c s r*t^3 = 1) : 0 < H := by
  apply pos_of_mul_pos_left _ (mul_pos (q_pos h) (pow_pos ht 3)).le
  rw [← mul_assoc,hn]
  exact zero_lt_one

theorem scaled_error (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hy : 0 < y ∧ y < 1) (hn : H*q c s r*t^3 = 1)
    (ha : H*t*B c s r*(Y c s r-y) = a) :
    |H * normalized c s (X r) y (log r-t) - (1/3-a)| ≤ coefficient c s r a * t := by
  have p := size_pos h ht hn
  have e : H * normalized c s (X r) y (log r-t) - (1/3-a) =
      H * (normalized c s (X r) y (log r-t) + B c s r*(Y c s r-y)*t - q c s r*t^3/3) := by
    linarith only [hn,ha]
  rw [e,abs_mul,abs_of_pos p]
  apply (mul_le_mul_of_nonneg_left (normalized_error h ht ht' hy) p.le).trans_eq
  have ab : |a| = H*t*B c s r*|Y c s r-y| := by
    rw [← ha,abs_mul,abs_of_pos (mul_pos (mul_pos p ht) (B_pos h))]
  have k := scaled_square h hn ha
  rw [coefficient,ab]
  linear_combination ((2+beta c s r)*t)*hn + (1/(Y c s r*(1-Y c s r))/2)*k

end AngleCenter