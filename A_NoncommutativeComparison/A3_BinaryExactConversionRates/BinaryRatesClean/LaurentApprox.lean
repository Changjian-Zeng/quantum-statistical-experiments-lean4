import PairCircle

noncomputable section
namespace CircleRead
open Matrix SphereCalculus

theorem laurent_term (a : ℂ) (j k : ℕ) :
    ∃ P Q : Polynomial ℂ, P.eval 0 = 0 ∧ ∀ z : ℂ, star z * z = 1 →
      P.eval z + star (Q.eval z) = a * z ^ j * star z ^ k := by
  by_cases h : k < j
  · refine ⟨Polynomial.monomial (j-k) a, 0, ?_, fun z u => ?_⟩
    · rw [Polynomial.eval_monomial, zero_pow (by omega), mul_zero]
    · have eq : z ^ j * star z ^ k = z ^ (j-k) := by
        calc
          _ = z ^ (j-k+k) * star z ^ k := by rw [Nat.sub_add_cancel h.le]
          _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, mul_comm z, u, one_pow, mul_one]
      rw [Polynomial.eval_monomial, Polynomial.eval_zero, star_zero, add_zero, mul_assoc a, eq]
  · refine ⟨0, Polynomial.monomial (k-j) (star a), Polynomial.eval_zero, fun z u => ?_⟩
    have eq : z ^ j * star z ^ k = star z ^ (k-j) := by
      calc
        _ = z ^ j * star z ^ (j+(k-j)) := by rw [Nat.add_sub_of_le (le_of_not_gt h)]
        _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm z, u, one_pow, one_mul]
    rw [Polynomial.eval_zero, zero_add, Polynomial.eval_monomial, star_mul, star_pow,
      star_star, mul_assoc a, eq, mul_comm]

theorem laurent_sum {n : ℕ} (a : Fin n → ℂ) (j k : Fin n → ℕ) :
    ∃ P Q : Polynomial ℂ, P.eval 0 = 0 ∧ ∀ z : ℂ, star z * z = 1 →
      P.eval z + star (Q.eval z) = ∑ i, a i * z ^ j i * star z ^ k i := by
  choose P Q t q using fun i => laurent_term (a i) (j i) (k i)
  refine ⟨∑ i, P i, ∑ i, Q i, ?_, fun z u => ?_⟩
  · rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun i _ => t i
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, star_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => q i z u

theorem complex_laurent (f : (Unit → ℂ) → ℂ) (h : Continuous f) (ε : ℝ) (e : 0 < ε) :
    ∃ P Q : Polynomial ℂ, P.eval 0 = 0 ∧ ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      ‖f w - (P.eval (w ()) + star (Q.eval (w ())))‖ < ε := by
  let s := Metric.sphere (0 : ℂ) 1
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let G : C(s, ℂ) := ⟨fun z => f (fun _ => z.val),
    h.comp (continuous_pi fun _ => continuous_subtype_val)⟩
  have d : G ∈ closure ((polynomialFunctions s).starClosure : Set C(s, ℂ)) := by
    change G ∈ (polynomialFunctions s).starClosure.topologicalClosure
    rw [polynomialFunctions.starClosure_topologicalClosure]
    trivial
  obtain ⟨g, hg, t⟩ := Metric.mem_closure_iff.mp d ε e
  obtain ⟨V, hv⟩ := circle_poly hg
  obtain ⟨n, a, j, k, r⟩ := circle_sum V
  obtain ⟨P,Q,p,q⟩ := laurent_sum a j k
  refine ⟨P,Q,p,fun w u => ?_⟩
  have c : star (w ()) * w () = 1 := by simpa [dotProduct] using u
  have m : w () ∈ s := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact shift_unit_norm u
  let z : s := ⟨w (), m⟩
  have rG : G z = f w := by
    exact congrArg f (show (fun _ : Unit => z.val) = w by funext i; cases i; rfl)
  rw [q _ c, r, hv z, ← rG, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist z).trans_lt t

end CircleRead

#print axioms CircleRead.laurent_term
#print axioms CircleRead.laurent_sum
#print axioms CircleRead.complex_laurent
