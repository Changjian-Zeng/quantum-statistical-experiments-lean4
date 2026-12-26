import QuantumCommon.SourceBinomial

/-! A quadratic block separation valid even at the two boundary labels. -/
namespace QuantumCommon
open Real

variable {p q r a b e ℓ x : ℝ} {m j : ℕ}

private theorem source_energy_difference (hj : 2*j ≤ m)
    (hr : 0 < r) (hr' : r < 1/2) (hx : 0 < x) (hx' : x < 1/2) :
    spinEnergy r m j - spinEnergy x m j =
      -(((m:ℝ)-j)*log ((1-r)/(1-x)) + j*log (r/x)) := by
  have ht : 0 < 1-r := by linarith
  have hu : 0 < 1-x := by linarith
  have hv := spin_mult_pos hj
  rw [spinEnergy, spinEnergy, spinWeight, spinWeight, Nat.add_zero, Nat.sub_zero,
    Real.log_mul (mul_pos hv (pow_pos ht _)).ne' (pow_pos hr _).ne',
    Real.log_mul (mul_pos hv (pow_pos hu _)).ne' (pow_pos hx _).ne',
    Real.log_mul hv.ne' (pow_pos ht _).ne', Real.log_mul hv.ne' (pow_pos hu _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : j ≤ m),
    Real.log_div ht.ne' hu.ne', Real.log_div hr.ne' hx.ne']
  ring

private theorem source_midpoint (hm : 0 < m) (hj : 2*j ≤ m)
    (hr : 0 < r) (hr' : r < 1/2) (hx : 0 < x) (hx' : x < 1/2)
    (he : x = ((j:ℝ)/m+r)/2) :
    ((j:ℝ)-m*r)^2/m ≤ spinEnergy r m j - spinEnergy x m j := by
  have ht : 0 < 1-r := by linarith
  have hu : 0 < 1-x := by linarith
  have hv : 0 ≤ (m:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast (show j ≤ m by omega))
  have hs : 4*x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (2*x-1)]
  rw [source_energy_difference hj hr hr' hx hx']
  calc
    _ ≤ ((j:ℝ)-m*r)^2 / ((m:ℝ)*(4*x*(1-x))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_of_le_one_right (by positivity) hs)
    _ = -(((m:ℝ)-j)*((1-r)/(1-x)-1) + j*(r/x-1)) := by
      field_simp
      rw [he]
      field_simp
      ring
    _ ≤ _ := neg_le_neg (add_le_add
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hu)) hv)
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hx))
        (Nat.cast_nonneg _)))

theorem source_energy_quadratic (hm : 0 < m) (hj : 2*j ≤ m)
    (hr : 0 < r) (hr' : r < 1/2) :
    ((j:ℝ)-m*r)^2/m - log (√(π/8)/√(r/4)) ≤ spinEnergy r m j := by
  let x := ((j:ℝ)/m+r)/2
  have hm' : 0 < (m:ℝ) := by positivity
  have hy : (j:ℝ)/m ≤ 1/2 := (div_le_iff₀ hm').mpr (by
    linarith only [show 2*(j:ℝ) ≤ m by exact_mod_cast hj])
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1/2 := by unfold x; linarith
  have ht : r/2 ≤ x := by
    unfold x
    linarith only [div_nonneg (Nat.cast_nonneg j) hm'.le]
  have hu : r/4 ≤ x*(1-x) :=
    (show r/4 = r/2*(1/2) by ring).le.trans
      (mul_le_mul ht (by linarith) (by norm_num) hx.le)
  have hd : 0 < x*(1-x) := (by positivity : 0 < r/4).trans_le hu
  have hk := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
    (Real.sqrt_nonneg (π/8)) (by positivity) (Real.sqrt_le_sqrt hu))
  linarith only [source_midpoint hm hj hr hr' hx hx' rfl,
    source_binomial_floor hm hj hx hx',hk]

theorem source_tilt_quadratic (hm : 0 < m) (hj : 2*j ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e) :
    (m:ℝ)*sourceLine p q r a b e +
      (a+b)*(((j:ℝ)-m*r)^2/m - log (√(π/8)/√(r/4))) ≤
      a*spinEnergy p m j + b*spinEnergy q m j + e*((m-2*j:ℕ):ℝ) := by
  rw [source_tilt_identity hj hp hp' hq hq' hr hr' hx hy hz]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (source_energy_quadratic hm hj hr hr')
    (add_pos ha hb).le)

end QuantumCommon
