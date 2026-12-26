import CircleDensity

noncomputable section
namespace SphereCalculus
open Matrix Polynomial

theorem shift_density (g : (Unit → ℂ) → ℝ) (b : Continuous g) (ε : ℝ) (e : 0 < ε) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧
      ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
        ‖P.eval (w ()) - (g w : ℂ) * w () ^ n‖ < ε := by
  obtain ⟨d,a,j,k,t⟩ := circle_density g b ε e
  refine ⟨Finset.univ.sup k + 1, fun n hn => ?_⟩
  have p (i : Fin d) : k i < n := lt_of_le_of_lt
    (Finset.le_sup (f := k) (Finset.mem_univ i)) hn
  let P : Polynomial ℂ := ∑ i, monomial (j i + (n - k i)) (a i)
  refine ⟨P, ?_, fun w u => ?_⟩
  · unfold P
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [eval_monomial, zero_pow (by have := p i; omega), mul_zero]
  · have c : star (w ()) * w () = 1 := by simpa [dotProduct] using u
    have q : ‖w ()‖ = 1 := by
      have q' : ‖w ()‖ * ‖w ()‖ = 1 := by
        simpa only [norm_mul, norm_star, norm_one] using congrArg norm c
      nlinarith [norm_nonneg (w ())]
    have v (i : Fin d) : star (w ()) ^ k i * w () ^ n = w () ^ (n - k i) := by
      calc
        _ = star (w ()) ^ k i * w () ^ (k i + (n - k i)) := by rw [Nat.add_sub_of_le (p i).le]
        _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow, c, one_pow, one_mul]
    have r : P.eval (w ()) = (∑ i, a i * w () ^ j i * star (w ()) ^ k i) * w () ^ n := by
      unfold P
      rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, pow_add, mul_assoc _ (star (w ()) ^ k i), v, mul_assoc]
    rw [r, ← sub_mul, norm_mul, norm_pow, q, one_pow, mul_one]
    exact t w u

theorem finite_shift {I : Type*} (s : Finset I) (g : I → (Unit → ℂ) → ℝ)
    (b : ∀ i, Continuous (g i)) (ε : ℝ) (e : 0 < ε) :
    ∃ n : ℕ, ∃ P : I → Polynomial ℂ, (∀ i, (P i).eval 0 = 0) ∧
      ∀ i ∈ s, ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
        ‖(P i).eval (w ()) - (g i w : ℂ) * w () ^ n‖ < ε := by
  classical
  choose m h using fun i => shift_density (g i) (b i) ε e
  let n := s.sup m
  have v (i : I) : ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧
      (i ∈ s → ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
        ‖P.eval (w ()) - (g i w : ℂ) * w () ^ n‖ < ε) := by
    by_cases p : i ∈ s
    · obtain ⟨P,r,a⟩ := h i n (Finset.le_sup (f := m) p)
      exact ⟨P,r,fun _ => a⟩
    · exact ⟨0, eval_zero, fun a => False.elim (p a)⟩
  choose P r a using v
  exact ⟨n,P,r,a⟩

end SphereCalculus

#print axioms SphereCalculus.shift_density
#print axioms SphereCalculus.finite_shift
