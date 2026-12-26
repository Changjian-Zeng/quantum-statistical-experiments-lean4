import ReadMatrix

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments Matrix MeasureTheory Polynomial

theorem circle_center_complex (P : Polynomial ℂ) :
    (∫ w : Unit → ℂ, P.eval (w ()) ∂directions Unit) = P.eval 0 := by
  let _ := directions_prob Unit
  have i (Q : Polynomial ℂ) : Integrable (fun w : Unit → ℂ => Q.eval (w ()))
      (directions Unit) :=
    shell_int fun _ _ => (Q.continuous.comp (continuous_apply ())).continuousAt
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

variable {D : Type} [Fintype D]

theorem integrable_pair (P Q : D → Polynomial ℂ) :
    Integrable (fun w : Unit → ℂ => (vecAt P (w ()) ⬝ᵥ vecAt Q (w ())).re) (directions Unit) :=
  shell_int fun _ _ => (Complex.continuous_re.comp
    (((vec_cont P).dotProduct (vec_cont Q)).comp (continuous_apply ()))).continuousAt

theorem pair_center (P Q : D → Polynomial ℂ) :
    (∫ w : Unit → ℂ, (vecAt P (w ()) ⬝ᵥ vecAt Q (w ())).re ∂directions Unit) =
      (vecAt P 0 ⬝ᵥ vecAt Q 0).re := by
  simpa only [vecAt, dotProduct, eval_finsetSum, eval_mul] using
    circle_center (∑ i, P i * Q i)

theorem pair_point (x y : D → ℂ) :
    (star (x + star y) ⬝ᵥ (x + star y)).re =
      (star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re + 2 * (x ⬝ᵥ y).re := by
  rw [star_add, star_star, add_dotProduct, dotProduct_add, dotProduct_add,
    star_dotProduct x (star y), star_star, dotProduct_comm y x, dotProduct_comm y (star y),
    Complex.star_def, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem integrable_vec_norm (P : D → Polynomial ℂ) :
    Integrable (fun w : Unit → ℂ => (star (vecAt P (w ())) ⬝ᵥ vecAt P (w ())).re)
      (directions Unit) :=
  shell_int fun _ _ => (Complex.continuous_re.comp
    (((vec_cont P).star.dotProduct (vec_cont P)).comp (continuous_apply ()))).continuousAt

theorem integrable_pair_norm (P Q : D → Polynomial ℂ) :
    Integrable (fun w : Unit → ℂ =>
      (star (vecAt P (w ()) + star (vecAt Q (w ()))) ⬝ᵥ
        (vecAt P (w ()) + star (vecAt Q (w ())))).re) (directions Unit) := by
  simp_rw [pair_point]
  exact ((integrable_vec_norm P).add (integrable_vec_norm Q)).add
    ((integrable_pair P Q).const_mul 2)

theorem pair_norm (P Q : D → Polynomial ℂ) (e : vecAt P 0 = 0) :
    (∫ w : Unit → ℂ, (star (vecAt P (w ()) + star (vecAt Q (w ()))) ⬝ᵥ
      (vecAt P (w ()) + star (vecAt Q (w ())))).re ∂directions Unit) =
      (∫ w : Unit → ℂ, (star (vecAt P (w ())) ⬝ᵥ vecAt P (w ())).re ∂directions Unit) +
        ∫ w : Unit → ℂ, (star (vecAt Q (w ())) ⬝ᵥ vecAt Q (w ())).re ∂directions Unit := by
  simp_rw [pair_point]
  have t := integral_add ((integrable_vec_norm P).add (integrable_vec_norm Q))
    ((integrable_pair P Q).const_mul 2)
  simp only [Pi.add_apply] at t
  refine t.trans ?_
  rw [integral_const_mul, pair_center, e, zero_dotProduct, Complex.zero_re, mul_zero, add_zero]
  exact integral_add (integrable_vec_norm P) (integrable_vec_norm Q)

end CircleRead

#print axioms CircleRead.circle_center_complex
#print axioms CircleRead.integrable_pair
#print axioms CircleRead.pair_center
#print axioms CircleRead.pair_point
#print axioms CircleRead.integrable_vec_norm
#print axioms CircleRead.integrable_pair_norm
#print axioms CircleRead.pair_norm
