import QuantumCommon.EnergyWeight

/-! Energy normalization and the parameter-independent shift from binary relative entropy. -/
noncomputable section
namespace QuantumCommon

def spinEnergy (p : ℝ) (n b : ℕ) : ℝ :=
  -Real.log (spinWeight p n b 0) - Real.log (Real.sqrt n)

def spinDiv (x p : ℝ) : ℝ :=
  x * Real.log (x/p) + (1-x) * Real.log ((1-x)/(1-p))

variable {p x : ℝ} {n b i : ℕ}

theorem spin_weight_energy (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hb : 2*b ≤ n) (hi : i ≤ n-2*b) :
    spinWeight p n b i =
      Real.exp (-(spinEnergy p n b + spinSlope p * (i : ℝ))) / Real.sqrt n := by
  have hw := spin_weight_pos hp hq hb (Nat.zero_le _)
  have hs : 0 < Real.sqrt n := by positivity
  rw [spin_weight_exp hp hq hb hi, spinEnergy, eq_div_iff hs.ne',
    show -(-Real.log (spinWeight p n b 0) - Real.log (Real.sqrt n) + spinSlope p * (i : ℝ)) =
      Real.log (spinWeight p n b 0) + -spinSlope p * i + Real.log (Real.sqrt n) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hw, Real.exp_log hs]

private theorem spin_log_zero (hx : x < 1) (hb : 2*b ≤ n) (hz : x = 0 → b = 0) :
    Real.log (spinWeight x n b 0) =
      Real.log ((n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ))) +
        ((n-b : ℕ) : ℝ) * Real.log (1-x) + (b : ℝ) * Real.log x := by
  have h₁ := spin_mult_pos hb
  have h₂ := pow_pos (sub_pos.mpr hx) (n-b)
  have h₃ : x^b ≠ 0 := by
    by_cases h : x = 0
    · rw [hz h, pow_zero]
      exact one_ne_zero
    exact pow_ne_zero _ h
  rw [spinWeight, Nat.add_zero, Nat.sub_zero, Real.log_mul (mul_pos h₁ h₂).ne' h₃,
    Real.log_mul h₁.ne' h₂.ne', Real.log_pow, Real.log_pow]

theorem spin_energy_shift (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hb : 2*b ≤ n) :
    spinEnergy p n b = (n : ℝ) * spinDiv ((b : ℝ)/n) p + spinEnergy ((b : ℝ)/n) n b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let z := (b : ℝ)/n
  have hz : z < 1 := (div_lt_one hn').mpr (by exact_mod_cast (show b < n by omega))
  have hv : (n : ℝ) * z = b := mul_div_cancel₀ _ hn'.ne'
  have hz0 : z = 0 → b = 0 := fun h => by
    rw [h, mul_zero] at hv
    exact_mod_cast hv.symm
  have hd : (n : ℝ) * (1-z) = ((n-b : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hv, Nat.cast_sub (by omega : b ≤ n)]
  have ha : z * Real.log (z/p) = z * (Real.log z - Real.log p) := by
    by_cases h : z = 0
    · simp only [h, zero_mul]
    rw [Real.log_div h hp.ne']
  change spinEnergy p n b = (n : ℝ) * spinDiv z p + spinEnergy z n b
  unfold spinEnergy spinDiv
  rw [spin_log_zero (by linarith : p < 1) hb (fun h => (hp.ne' h).elim),
    spin_log_zero hz hb hz0, ha, Real.log_div (sub_pos.mpr hz).ne'
      (by linarith : 1-p ≠ 0), mul_add, ← mul_assoc (n : ℝ), hv,
      ← mul_assoc (n : ℝ), hd]
  ring

end QuantumCommon
