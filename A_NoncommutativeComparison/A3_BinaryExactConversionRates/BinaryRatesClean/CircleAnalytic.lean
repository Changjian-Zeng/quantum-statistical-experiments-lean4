import ShearData
import PowerOrthogonal

noncomputable section
namespace SphereCalculus
open Matrix Polynomial SphereMoments MeasureTheory

theorem circle_monomial (a : ℂ) (j k : ℕ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, star z * z = 1 →
      (P.eval z).re = (a * z ^ j * (star z) ^ k).re := by
  rcases le_total k j with h | h
  · refine ⟨monomial (j-k) a, fun z u => ?_⟩
    have e : z ^ j * (star z) ^ k = z ^ (j-k) := by
      calc
        _ = z ^ (j-k+k) * (star z) ^ k := by rw [Nat.sub_add_cancel h]
        _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, mul_comm z, u, one_pow, mul_one]
    rw [eval_monomial, mul_assoc a, e]
  · refine ⟨monomial (k-j) (star a), fun z u => ?_⟩
    have e : z ^ j * (star z) ^ k = (star z) ^ (k-j) := by
      calc
        _ = z ^ j * (star z) ^ (j+(k-j)) := by rw [Nat.add_sub_of_le h]
        _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm z, u, one_pow, one_mul]
    rw [eval_monomial, mul_assoc a, e]
    have r : star a * z ^ (k-j) = star (a * (star z) ^ (k-j)) := by
      rw [star_mul, star_pow, star_star, mul_comm]
    rw [r, Complex.star_def, Complex.conj_re]

theorem circle_analytic {n : ℕ} (a : Fin n → ℂ) (j k : Fin n → ℕ) :
    ∃ P : Polynomial ℂ, ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      (P.eval (w ())).re = (∑ i, a i * w () ^ j i * (star (w ())) ^ k i).re := by
  choose P hp using fun i => circle_monomial (a i) (j i) (k i)
  refine ⟨∑ i, P i, fun w u => ?_⟩
  have h : star (w ()) * w () = 1 := by simpa [dotProduct] using u
  rw [eval_finsetSum, Complex.re_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => hp i _ h

theorem circle_center (P : Polynomial ℂ) :
    (∫ w : Unit → ℂ, (P.eval (w ())).re ∂directions Unit) = (P.eval 0).re := by
  let _ := directions_prob Unit
  have i (Q : Polynomial ℂ) : Integrable (fun w : Unit → ℂ => Q.eval (w ()))
      (directions Unit) :=
    shell_int fun _ _ => (Q.continuous.comp (continuous_apply ())).continuousAt
  refine (integral_re (i P)).trans (congrArg Complex.re ?_)
  induction P using Polynomial.induction_on' with
  | add P Q h k =>
    simp only [eval_add]
    rw [integral_add (i P) (i Q), h, k]
  | monomial n a =>
    simp only [eval_monomial, integral_const_mul]
    cases n with
    | zero => simp [integral_const, probReal_univ]
    | succ n =>
      have h : (∫ w : Unit → ℂ, w () ^ (n+1) ∂directions Unit) = 0 := by
        simpa [powerPair] using power_orthogonal (fun _ : Unit => n+1) (fun _ => 0) (by simp)
      rw [h, zero_pow (Nat.succ_ne_zero n)]

end SphereCalculus

#print axioms SphereCalculus.circle_monomial
#print axioms SphereCalculus.circle_analytic
#print axioms SphereCalculus.circle_center
