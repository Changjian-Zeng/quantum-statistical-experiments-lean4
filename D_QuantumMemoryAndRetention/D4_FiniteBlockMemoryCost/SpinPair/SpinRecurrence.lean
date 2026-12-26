import SpinScaling

noncomputable section
namespace SpinLattice
open Real Polynomial
set_option maxHeartbeats 1500000

def waveCoeff (c s : ℝ) (h j i : ℕ) := (AngleCircle.angular c s h j).coeff i
def waveRatio (c s : ℝ) (h j i : ℕ) :=
  (i:ℝ)*waveCoeff c s h j i / ((h:ℝ)*waveCoeff c s h j (i-1))
def stepRatio (c s : ℝ) (h j i : ℕ) := waveRatio c s h j (i+1)
def waveDrift (c s t y : ℝ) := (s^2-y-(s^2-c^2)*t)/(s*c)

variable {c s : ℝ} {h i j : ℕ}

theorem wave_zero (c s : ℝ) (h j : ℕ) : waveCoeff c s h j 0 = c^(h-j)*s^j := by
  rw [waveCoeff,coeff_zero_eq_eval_zero]
  simp [AngleCircle.angular]

theorem derivative_power_product (P : ℝ[X]) (n : ℕ) :
    derivative (P^n)*P = C (n:ℝ) * P^n * derivative P := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.add_sub_cancel,pow_succ]
    ring

theorem wave_derivative (hu : c^2+s^2 = 1) (hj : j ≤ h) :
    let P := AngleCircle.angular c s h j
    C (s*c)*derivative P + C (s^2-c^2)*(derivative P*X) -
      C (s*c)*(derivative P*X*X) =
    C ((h:ℝ)*s^2-j)*P - C ((h:ℝ)*s*c)*(P*X) := by
  let A : ℝ[X] := C c + C s * X
  let B : ℝ[X] := C s - C c * X
  have da : derivative A = C s := by simp [A]
  have db : derivative B = -C c := by simp [B]
  have u := congrArg (C : ℝ →+* ℝ[X]) hu
  rw [map_add,map_pow,map_pow,map_one] at u
  have g : derivative (A^(h-j)*B^j)*A*B =
      C ((h:ℝ)*s^2-j)*(A^(h-j)*B^j) - C ((h:ℝ)*s*c)*(A^(h-j)*B^j*X) := by
    rw [derivative_mul]
    rw [show (derivative (A^(h-j))*B^j + A^(h-j)*derivative (B^j))*A*B =
      derivative (A^(h-j))*A*B^j*B + derivative (B^j)*B*A^(h-j)*A by ring]
    rw [derivative_power_product,derivative_power_product,da,db,Nat.cast_sub hj]
    simp only [map_sub,map_mul,map_pow]
    linear_combination -(C (j:ℝ)*A^(h-j)*B^j)*u
  dsimp only [AngleCircle.angular]
  rw [← g]
  simp only [map_mul,map_sub,map_pow,A,B]
  ring

theorem coeff_times_X (P : ℝ[X]) (i : ℕ) :
    (derivative P*X).coeff i = (i:ℝ) * P.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

theorem wave_linear (hu : c^2+s^2 = 1) (hj : j ≤ h) :
    s*c * waveCoeff c s h j 1 = ((h:ℝ)*s^2-j)*waveCoeff c s h j 0 := by
  have e := congrArg (fun P : ℝ[X] => P.coeff 0) (wave_derivative hu hj)
  simpa only [waveCoeff,coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_zero,coeff_derivative,
    Nat.cast_zero,zero_add,mul_one,mul_zero,add_zero,sub_zero] using e

theorem wave_recurrence (hu : c^2+s^2 = 1) (hj : j ≤ h) (hi : 0 < i) :
    s*c*((i:ℝ)+1)*waveCoeff c s h j (i+1) =
      ((h:ℝ)*s^2-j-(s^2-c^2)*i)*waveCoeff c s h j i -
      s*c*((h:ℝ)-i+1)*waveCoeff c s h j (i-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have e := congrArg (fun P : ℝ[X] => P.coeff (r+1)) (wave_derivative hu hj)
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X,coeff_derivative,coeff_times_X,
    Nat.cast_succ] at e
  simp only [waveCoeff,Nat.cast_succ,Nat.succ_eq_add_one,Nat.add_sub_cancel]
  linarith only [e]

theorem wave_first (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hh : 0 < h) (hj : j ≤ h) :
    waveRatio c s h j 1 = waveDrift c s 0 ((j:ℝ)/h) := by
  have e : 0 < waveCoeff c s h j 0 := by rw [wave_zero]; positivity
  rw [waveRatio,Nat.cast_one,Nat.sub_self,waveDrift]
  field_simp
  linarith only [wave_linear hu hj]

theorem wave_step (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hh : 0 < h) (hj : j ≤ h)
    (hi : 0 < i) (hb : waveCoeff c s h j i ≠ 0) :
    waveRatio c s h j (i+1) = waveDrift c s ((i:ℝ)/h) ((j:ℝ)/h) -
      ((i:ℝ)/h)*(1-(i:ℝ)/h+1/(h:ℝ)) / waveRatio c s h j i := by
  rw [waveRatio,Nat.add_sub_cancel,Nat.cast_succ,waveRatio,waveDrift]
  field_simp
  linarith only [wave_recurrence hu hj hi]

theorem step_first (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hh : 0 < h) (hj : j ≤ h) :
    stepRatio c s h j 0 = waveDrift c s 0 ((j:ℝ)/h) :=
  wave_first hc hs hu hh hj

theorem step_next (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hh : 0 < h) (hj : j ≤ h)
    (hr : stepRatio c s h j i ≠ 0) :
    stepRatio c s h j (i+1) = waveDrift c s (((i+1:ℕ):ℝ)/h) ((j:ℝ)/h) -
      (((i+1:ℕ):ℝ)/h)*(1-((i+1:ℕ):ℝ)/h+1/(h:ℝ)) / stepRatio c s h j i := by
  rw [stepRatio,waveRatio,div_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at hr
  exact wave_step hc hs hu hh hj (Nat.succ_pos i) hr.1.2

theorem norm_step (hi : i < h) (hj : j ≤ h) :
    AngleCircle.normFactor h (i+1) j * Real.sqrt ((((i+1:ℕ):ℝ)/h)*(1-(i:ℝ)/h)) =
      AngleCircle.normFactor h i j * (((i+1:ℕ):ℝ)/h) := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hu : 0 < 1-(i:ℝ)/h := sub_pos.mpr ((div_lt_one hh).mpr (by exact_mod_cast hi))
  have hp : 0 < (h.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi.le
  have hq : 0 < (h.choose (i+1):ℝ) := by exact_mod_cast Nat.choose_pos hi
  have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq h i)
  simp only [Nat.cast_mul,Nat.cast_sub hi.le] at e
  have t : 0 ≤ (((i+1:ℕ):ℝ)/h)*(1-(i:ℝ)/h) := by positivity
  apply (sq_eq_sq₀ (mul_nonneg (AngleCircle.normFactor_pos hi hj).le (sqrt_nonneg _))
    (mul_nonneg (AngleCircle.normFactor_pos hi.le hj).le (by positivity))).mp
  rw [mul_pow,mul_pow,AngleCircle.normFactor,AngleCircle.normFactor,sq_sqrt t,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  linarith only [congrArg (fun r : ℝ => (h.choose j:ℝ)*r) e]

theorem entry_step (hi : i < h) (hj : j ≤ h) :
    AngleCircle.entry c s h (i+1) j / AngleCircle.entry c s h i j =
      stepRatio c s h j i / Real.sqrt ((((i+1:ℕ):ℝ)/h)*(1-(i:ℝ)/h)) := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hu : 0 < 1-(i:ℝ)/h := sub_pos.mpr ((div_lt_one hh).mpr (by exact_mod_cast hi))
  have u : 0 < Real.sqrt ((((i+1:ℕ):ℝ)/h)*(1-(i:ℝ)/h)) := by positivity
  rw [AngleCircle.entry,AngleCircle.entry,stepRatio,waveRatio,Nat.add_sub_cancel,
    waveCoeff,waveCoeff,eq_div_iff u.ne',div_mul_eq_mul_div,mul_right_comm,
    norm_step hi hj]
  have v := (AngleCircle.normFactor_pos hi.le hj).ne'
  rw [mul_assoc,mul_div_mul_left _ _ v]
  ring

theorem wave_succ (hh : 0 < h) (h0 : waveCoeff c s h j i ≠ 0) :
    waveCoeff c s h j (i+1) =
      (h:ℝ) * stepRatio c s h j i * waveCoeff c s h j i / ((i+1:ℕ):ℝ) := by
  rw [stepRatio,waveRatio,Nat.add_sub_cancel]
  field_simp

theorem wave_positive (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hr : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t) :
    0 < waveCoeff c s h j i := by
  induction i with
  | zero => rw [wave_zero]; positivity
  | succ i ih =>
    have hp := ih fun t ht => hr t (by omega)
    rw [wave_succ hh hp.ne']
    exact div_pos (mul_pos (mul_pos (by positivity) (hr _ (by omega))) hp) (by positivity)

theorem entry_positive (hc : 0 < c) (hs : 0 < s) (hh : 0 < h) (hi : i ≤ h) (hj : j ≤ h)
    (hr : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t) :
    0 < AngleCircle.entry c s h i j :=
  mul_pos (AngleCircle.normFactor_pos hi hj) (wave_positive hc hs hh hr)

end SpinLattice
