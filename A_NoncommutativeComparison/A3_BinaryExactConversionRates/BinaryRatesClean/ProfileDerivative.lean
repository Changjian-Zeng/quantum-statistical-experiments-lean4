import ShearData

noncomputable section

namespace SphereCalculus

set_option maxHeartbeats 1600000

def profileOne (a : ℕ) (g p b r : ℝ) : ℝ :=
  -((a : ℝ) * (g - Real.log (den p b r)) + 1) * (b + 2 * p * r) /
    den p b r ^ (a + 1)

def profileTwo (a : ℕ) (g p b r : ℝ) : ℝ :=
  ((a : ℝ) * (a + 1) * (g - Real.log (den p b r)) + 2 * a + 1) *
    (b + 2 * p * r) ^ 2 / den p b r ^ (a + 2) -
    ((a : ℝ) * (g - Real.log (den p b r)) + 1) * (2 * p) / den p b r ^ (a + 1)

theorem den_deriv (p b r : ℝ) : HasDerivAt (den p b) (b + 2 * p * r) r := by
  convert (((hasDerivAt_id' r).const_mul b).const_add 1).add
    (((hasDerivAt_id' r).pow 2).const_mul p) using 1
  · rfl
  · norm_num
    ring

theorem profile_deriv (a : ℕ) (g p b r : ℝ) (h : 0 < den p b r) :
    HasDerivAt (fun s => profile a g (den p b s)) (profileOne a g p b r) r := by
  have d := den_deriv p b r
  have e : HasDerivAt (fun s => g - Real.log (den p b s))
      (-(b + 2 * p * r) / den p b r) r := by
    rw [neg_div]
    exact (d.log h.ne').const_sub g
  convert e.div (d.pow a) (pow_ne_zero a h.ne') using 1
  · rfl
  simp only [profileOne, Pi.pow_apply]
  cases a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, one_pow, pow_zero, pow_one, mul_zero,
      mul_one, sub_zero, div_one, neg_mul, one_mul]
  | succ a =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp
    ring

theorem profile_second (a : ℕ) (g p b r : ℝ) (h : 0 < den p b r) :
    HasDerivAt (profileOne a g p b) (profileTwo a g p b r) r := by
  have d := den_deriv p b r
  have e : HasDerivAt (fun s => -((a : ℝ) * (g - Real.log (den p b s)) + 1))
      (-((a : ℝ) * (-((b + 2 * p * r) / den p b r)))) r :=
    ((((d.log h.ne').const_sub g).const_mul (a : ℝ)).add_const 1).neg
  have l : HasDerivAt (fun s => b + 2 * p * s) (2 * p) r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (2 * p)).const_add b
  convert (e.mul l).div (d.pow (a + 1)) (pow_ne_zero (a + 1) h.ne') using 1
  · rfl
  simp only [profileTwo, Pi.pow_apply, Pi.mul_apply, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp
  ring

theorem profile_origin (a : ℕ) (g p b : ℝ) :
    profileTwo a g p b 0 =
      ((a : ℝ) * (a + 1) * g + 2 * a + 1) * b ^ 2 - (a * g + 1) * 2 * p := by
  simp [profileTwo, den, mul_assoc]

end SphereCalculus

#print axioms SphereCalculus.profileOne
#print axioms SphereCalculus.profileTwo
#print axioms SphereCalculus.den_deriv
#print axioms SphereCalculus.profile_deriv
#print axioms SphereCalculus.profile_second
#print axioms SphereCalculus.profile_origin
