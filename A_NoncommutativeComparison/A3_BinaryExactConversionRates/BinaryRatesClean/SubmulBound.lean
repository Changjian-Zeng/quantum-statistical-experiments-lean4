import ReadingConclusion

namespace CongruentForms

theorem submul_bound {a : ℕ → ℝ} (hn : ∀ n, 0 ≤ a n) (hz : a 0 = 1)
    (hs : ∀ m n, a (m+n) ≤ a m * a n) {b : ℝ} (hb : 0 < b)
    (hlt : ∃ m : ℕ, 0<m ∧ a m < b^m) :
    ∃ k : ℕ, ∀ n : ℕ, a n ≤ ((n:ℝ)+1)^k * b^n := by
  obtain ⟨m,hm,lt⟩ := hlt
  have blocks (q : ℕ) : a (m*q) ≤ b^(m*q) := by
    induction q with
    | zero => simp [hz]
    | succ q ih =>
      rw [Nat.mul_succ,pow_add]
      exact (hs _ _).trans (mul_le_mul ih lt.le (hn _) (pow_nonneg hb.le _))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (∑ i ∈ Finset.range m, a i / b^i) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,fun n => ?_⟩
  by_cases h : n = 0
  · simp [h,hz]
  have le : (2:ℝ) ≤ n+1 := by
    have nn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    linarith
  have rem : a (n%m) ≤ ((n:ℝ)+1)^k * b^(n%m) := by
    apply (div_le_iff₀ (pow_pos hb _)).mp
    have t : a (n%m) / b^(n%m) ≤ ∑ i ∈ Finset.range m, a i / b^i :=
      Finset.single_le_sum (f := fun i => a i / b^i)
        (fun i _ => div_nonneg (hn i) (pow_nonneg hb.le i)) (Finset.mem_range.mpr (Nat.mod_lt n hm))
    exact (t.trans hk.le).trans (pow_le_pow_left₀ (by norm_num) le k)
  calc
    a n = a (n%m + m*(n/m)) := congrArg a (Nat.mod_add_div n m).symm
    _ ≤ a (n%m) * a (m*(n/m)) := hs _ _
    _ ≤ (((n:ℝ)+1)^k * b^(n%m)) * b^(m*(n/m)) :=
      mul_le_mul rem (blocks _) (hn _) (by positivity)
    _ = ((n:ℝ)+1)^k * b^n := by rw [mul_assoc,← pow_add,Nat.mod_add_div]

end CongruentForms
#print axioms CongruentForms.submul_bound
