import Tables

noncomputable section
namespace FactorialRemainder
open Set

def correction (x : ℝ) : ℝ :=
  2*x/(x+2) + x^3/(6*(x+1)*(x+2)) - Real.log (x+1)

def slopeTerm (x : ℝ) : ℝ := x^4 / (6*(x+1)^2*(x+2)^2)

theorem correction_zero : correction 0 = 0 := by
  simp [correction]

theorem correction_deriv {x : ℝ} (h : 0 ≤ x) :
    HasDerivAt correction (slopeTerm x) x := by
  have d := hasDerivAt_id' x
  have a := d.add_const 1
  have b := d.add_const 2
  have p : 0 < x+1 := by positivity
  have q : 0 < x+2 := by positivity
  have e := (d.const_mul 2).div b q.ne'
  have f := (d.pow 3).div ((a.const_mul 6).mul b) (by change 6*(x+1)*(x+2) ≠ 0; positivity)
  have g := (e.add f).sub (a.log p.ne')
  convert g using 1
  · funext y
    rfl
  simp only [slopeTerm,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem slope_bounds {t x : ℝ} (ht : 0 < t) (hx : t < x) :
    0 ≤ slopeTerm t ∧ slopeTerm t ≤ x^4/24 := by
  have a : (1:ℝ)^2 ≤ (t+1)^2 := pow_le_pow_left₀ zero_le_one (by linarith) 2
  have b : (2:ℝ)^2 ≤ (t+2)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have d : 24 ≤ 6 * (t+1)^2 * (t+2)^2 := by
    calc
      (24:ℝ) = 6*1^2*2^2 := by norm_num
      _ ≤ _ := by gcongr
  unfold slopeTerm
  exact ⟨by positivity, div_le_div₀ (by positivity) (pow_le_pow_left₀ ht.le hx.le 4)
    (by norm_num) d⟩

theorem correction_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ correction x ∧ correction x ≤ x^5/24 := by
  obtain ⟨t,ht,p⟩ := exists_hasDerivAt_eq_slope correction slopeTerm hx
    (fun _ hs => (correction_deriv hs.1).continuousAt.continuousWithinAt)
    (fun _ hs => correction_deriv hs.1.le)
  rw [sub_zero,correction_zero,sub_zero] at p
  rw [← (eq_div_iff hx.ne').mp p]
  have h := slope_bounds ht.1 ht.2
  exact ⟨mul_nonneg h.1 hx.le, (mul_le_mul_of_nonneg_right h.2 hx.le).trans_eq (by ring)⟩

end FactorialRemainder