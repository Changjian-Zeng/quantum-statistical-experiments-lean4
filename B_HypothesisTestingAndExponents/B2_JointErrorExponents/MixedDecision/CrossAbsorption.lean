import JointCross

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {T A : I → Mat (Fin m)} {F : WordFold d n}
  {C K g ε t r η : ℝ} {w : I → ℝ}

theorem cross_absorption (d m : ℕ) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, ∀ F : WordFold d n, ∀ x : ℝ,
      x^2 ≤ (m:ℝ)^4 * ((F.size:ℝ) * exp (-g*n)) →
      (m:ℝ) * (√(F.size:ℝ) * √x) ≤ exp (-(g/8)*n) := by
  filter_upwards [absorb_power ((m:ℝ)^8) (d^2*3) (show g/2 < g by linarith)] with n b F x h
  have u : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2) := by exact_mod_cast F.bound
  have s : (√x)^4 ≤ x^2 := by
    rcases le_total 0 x with a|a
    · rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt a]
    rw [Real.sqrt_eq_zero_of_nonpos a,zero_pow (by decide : 4 ≠ 0)]
    exact sq_nonneg _
  have k : (√(F.size:ℝ))^4 = (F.size:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
  by_contra! v
  have t := pow_lt_pow_left₀ v (exp_pos _).le (show 4 ≠ (0:ℕ) by decide)
  rw [← exp_nat_mul,show (4:ℕ)*( -(g/8)*(n:ℝ)) = -(g/2)*(n:ℝ) by push_cast; ring,
    mul_pow,mul_pow,k] at t
  apply t.not_ge
  calc
    _ ≤ (m:ℝ)^4 * ((F.size:ℝ)^2 * ((m:ℝ)^4 * ((F.size:ℝ) * exp (-g*n)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.trans h) (sq_nonneg _))
        (by positivity)
    _ = (m:ℝ)^8 * (F.size:ℝ)^3 * exp (-g*n) := by ring
    _ ≤ (m:ℝ)^8 * ((n:ℝ)+1)^(d^2*3) * exp (-g*n) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) u _) (by positivity)) (by positivity)
    _ ≤ _ := b

theorem cross_rate (d m : ℕ) (hg : 0 < g) (hk : 0 < K) (small : 16*K*ε < g) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : WordFold d n, ∀ η : ℝ, η ≤ ε → ∀ x : ℝ,
      x^2 ≤ (m:ℝ)^4 * ((F.size:ℝ) * exp (-g*n)) →
      (m:ℝ) * (exp (-(C-K*η)*n) * √(F.size:ℝ) * √x) ≤ exp (-(C+g/16)*n) := by
  filter_upwards [cross_absorption d m hg] with n b F η he x h
  calc
    _ = exp (-(C-K*η)*n) * ((m:ℝ) * (√(F.size:ℝ) * √x)) := by ring
    _ ≤ exp (-(C-K*η)*n) * exp (-(g/8)*n) :=
      mul_le_mul_of_nonneg_left (b F x h) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left he hk.le]) (Nat.cast_nonneg _)

end MultipleDecisions
