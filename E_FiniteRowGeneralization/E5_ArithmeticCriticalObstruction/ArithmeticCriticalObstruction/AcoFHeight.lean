import AcoLog

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


variable {u v : ℝ}

theorem f_link (hu : 1 < u) (hv : 0 < v) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) {x y : Site} (he : level u v x * r = level u v y * s) :
    pos (Real.log v / Real.log u) x.1 + (if x.2 then Real.log 5 / Real.log u else 0) +
      (-Real.log r / Real.log u) =
    pos (Real.log v / Real.log u) y.1 + (if y.2 then Real.log 5 / Real.log u else 0) +
      (-Real.log s / Real.log u) := by
  have hu' : 0 < u := zero_lt_one.trans hu
  have hl := congrArg Real.log he
  rw [Real.log_mul (level_pos hu' hv _).ne' hr.ne',
    Real.log_mul (level_pos hu' hv _).ne' hs.ne',log_level hu' hv hu,log_level hu' hv hu] at hl
  apply mul_left_cancel₀ (Real.log_pos hu).ne'
  rw [mul_add,mul_add (Real.log u) (_+_),mul_div_cancel₀ _ (Real.log_pos hu).ne',
    mul_div_cancel₀ _ (Real.log_pos hu).ne']
  linarith

theorem f_height {t H i j a b : ℝ} {x y : Site} (h : 0 < H)
    (he : (basic false) x y ≠ 0) (hmax : b-a ≤ j-i)
    (h₁ : t+i = pos t x.1 + (if x.2 then H else 0)+a)
    (h₂ : t+H+j = pos t y.1 + (if y.2 then H else 0)+b) :
    b-a = j-i ∧ (a-i = t ∨ a-i = t-1 ∨ a-i = -1) := by
  have hx : x.1 = y.1 := by
    by_contra e
    exact he (by simp [basic,e])
  rw [← hx] at h₂
  have hz : x.2 = false ∧ y.2 = true := by
    cases ha : x.2 <;> cases hb : y.2 <;> simp [ha,hb] at h₁ h₂ ⊢ <;> linarith
  have hn : x.1 ≠ special := by
    intro h'
    exact he (by simp [basic,← hx,h',hz.1,hz.2,chip,amp])
  simp only [hz.1,hz.2,Bool.false_eq_true,ite_false,ite_true,add_zero] at h₁ h₂
  refine ⟨by linarith,?_⟩
  rcases x with ⟨⟨c,d⟩,e⟩
  cases c <;> cases d <;> simp [pos,special] at hn h₁
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (by linarith))

end ArithmeticCriticalObstruction
