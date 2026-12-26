import QuantumCommon.ArcIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_div_upper (hz : 0 < z) (hz' : z < 1) (hr : 0 < r) (hr' : r < 1) :
    spinDiv z r ≤ (r*(1-r))⁻¹*(z-r)^2 := by
  have ht := log_le_sub_one_of_pos (div_pos hz hr)
  have hh := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hz') (sub_pos.mpr hr'))
  have hr₁ := sub_pos.mpr hr'
  calc
    _ ≤ z*(z/r-1) + (1-z)*((1-z)/(1-r)-1) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hz.le)
        (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz'.le))
    _ = _ := by field_simp; ring

theorem arc_energy_shift (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hr' : r < 1/2)
    (hz : 0 < z) (hz' : z < 1/2) (u i : ℝ) :
    arcEnergy p z i - arcEnergy p r u = spinDiv z r +
      (z-r)*(spinSlope p-spinSlope r-2*spinSlope p*u^2) +
      (1-2*z)*spinSlope p*(i^2-u^2) := by
  unfold arcEnergy
  rw [arc_div_shift hz (by linarith) hp (by linarith) hr (by linarith),
      arc_div_shift hr (by linarith) hp (by linarith) hr (by linarith)]
  have hd : spinDiv r r=0 := by
    unfold spinDiv
    rw [div_self hr.ne',div_self (by linarith : 1-r ≠ 0),log_one]
    ring
  rw [hd]
  ring

theorem arc_cross_bound (hu : 0 < u) (hv : 0 < v) (ht : u^2+v^2=1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i^2+j^2=1) :
    min u v * |u*j-v*i| ≤ |i^2-u^2| := by
  have hl : 1 ≤ i+j := by nlinarith [mul_nonneg hi hj]
  have hx : min u v ≤ u*j+v*i := calc
    _ ≤ min u v * (j+i) := le_mul_of_one_le_right (le_min hu.le hv.le) (by linarith)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hj)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hi)
  have he : i^2-u^2 = -(u*j+v*i)*(u*j-v*i) := by
    linear_combination u^2*hij - i^2*ht
  rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ u*j+v*i)]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end QuantumCommon
