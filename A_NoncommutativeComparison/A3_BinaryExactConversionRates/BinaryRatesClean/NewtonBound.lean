import NewtonMajorant

namespace CongruentForms
set_option maxHeartbeats 800000

theorem recurrence_compare {d : ℕ} {p : ℝ} {a b : ℕ → ℝ} (hp : 0 ≤ p)
    (hz : a 0 = 1) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ k, p^(k+1) ≤ b (k+1) ∧ b (k+1) ≤ (d:ℝ)*p^(k+1))
    (rec : ∀ n : ℕ, ((n:ℝ)+1)*a (n+1) =
      ∑ k ∈ Finset.range (n+1), b (k+1)*a (n-k)) (u : ℕ → ℝ) (hu : u 0 = 1)
    (step : ∀ m : ℕ, (∑ k ∈ Finset.range (m+1), (d:ℝ)*u (m-k)) ≤
      ((m:ℝ)+1)*u (m+1)) (n : ℕ) :
    p^n ≤ a n ∧ a n ≤ u n * p^n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [hz,hu]
    | succ m =>
      have q : 0 < (m:ℝ) + 1 := by positivity
      have e (k : ℕ) (hk : k ∈ Finset.range (m+1)) :
          p^(k+1)*p^(m-k) = p^(m+1) := by
        rw [← pow_add]
        have t := Finset.mem_range.mp hk
        congr 1
        omega
      constructor
      · apply (mul_le_mul_iff_right₀ q).mp
        rw [rec]
        calc
          _ = ∑ _k ∈ Finset.range (m+1), p^(m+1) := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          _ ≤ _ := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [← e k hk]
            exact mul_le_mul (hb k).1 (ih (m-k) (by omega)).1 (pow_nonneg hp _)
              ((pow_nonneg hp _).trans (hb k).1)
      · apply (mul_le_mul_iff_right₀ q).mp
        rw [rec,← mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (step m) (pow_nonneg hp (m+1)))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        calc
          _ ≤ (d:ℝ)*p^(k+1) * (u (m-k)*p^(m-k)) :=
            mul_le_mul (hb k).2 (ih (m-k) (by omega)).2 (ha _) (by positivity)
          _ = _ := by rw [mul_mul_mul_comm,e k hk]

theorem recurrence_bound {d : ℕ} {p : ℝ} {a b : ℕ → ℝ} (hp : 0 ≤ p)
    (hz : a 0 = 1) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ k, p^(k+1) ≤ b (k+1) ∧ b (k+1) ≤ (d:ℝ)*p^(k+1))
    (rec : ∀ n : ℕ, ((n:ℝ)+1)*a (n+1) =
      ∑ k ∈ Finset.range (n+1), b (k+1)*a (n-k)) (n : ℕ) :
    p^n ≤ a n ∧ a n ≤ ((n:ℝ)+1)^d * p^n := by
  have e := recurrence_compare hp hz ha hb rec (ladder d) (ladder_zero d) (ladder_step d) n
  exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (ladder_bound d n) (pow_nonneg hp n))⟩

end CongruentForms
#print axioms CongruentForms.recurrence_compare
#print axioms CongruentForms.recurrence_bound