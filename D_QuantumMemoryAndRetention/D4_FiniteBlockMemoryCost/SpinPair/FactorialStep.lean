import LogIncrement

noncomputable section
namespace FactorialRemainder

def mainTerm (x : ℝ) := (x+1/2)*Real.log x - x + 1/(12*x)

def remainder (n : ℕ) : ℝ := Real.log (n.factorial : ℝ) - mainTerm n

theorem shifted_log {x : ℝ} (h : 0 < x) :
    Real.log (1/x + 1) = Real.log (x+1) - Real.log x := by
  rw [← Real.log_div (by positivity) h.ne']
  congr 1
  field_simp
  ring

theorem main_step {x : ℝ} (h : 0 < x) :
    Real.log (x+1) - mainTerm (x+1) + mainTerm x = (x+1/2) * correction (1/x) := by
  unfold correction mainTerm
  rw [shifted_log h]
  field_simp
  ring

theorem remainder_step {n : ℕ} (hn : 0 < n) :
    remainder (n+1) - remainder n = ((n:ℝ)+1/2) * correction (1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  unfold remainder
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.log_mul (by positivity) hf.ne',← main_step hn']
  ring

theorem adjacent_bound {n : ℕ} (hn : 0 < n) :
    0 ≤ remainder (n+1) - remainder n ∧
    remainder (n+1) - remainder n ≤ 1/(16*(n:ℝ)^4) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h
  obtain ⟨l,r⟩ := correction_bounds (x := 1/(n:ℝ)) (by positivity)
  rw [remainder_step hn]
  refine ⟨mul_nonneg (by positivity) l,?_⟩
  calc
    _ ≤ (3/2*(n:ℝ))*((1/(n:ℝ))^5/24) :=
      mul_le_mul (by linarith) r l (by positivity)
    _ = _ := by field_simp; ring

theorem cubic_drop {x : ℝ} (hx : 1 ≤ x) :
    1/(16*x^4) ≤ 1/(8*x^3) - 1/(8*(x+1)^3) := by
  have h : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ 1/(8*x^3) - 1/(8*x^2*(x+1)) := by
      field_simp
      linarith
    _ ≤ _ := by
      apply sub_le_sub_left
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg x]

end FactorialRemainder