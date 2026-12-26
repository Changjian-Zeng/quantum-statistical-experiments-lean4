import ReadCriterion
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Algebra.Order.Archimedean

noncomputable section
namespace CircleRead
open Real
set_option maxHeartbeats 1000000

theorem label_exponential {L : Type} [Fintype L] (p y : L → ℝ) (f : ℝ → ℝ)
    (pos : ∀ t, 0 < f t) (mul : ∀ a b, f (a+b) = f a * f b)
    (le : ∀ t, f t ≤ ∑ i, p i * exp (t * y i)) (t : ℝ) :
    exp (t * log (f 1)) ≤ ∑ i, p i * exp (t * y i) := by
  have add (a b : ℝ) : log (f (a+b)) = log (f a) + log (f b) := by
    rw [mul, log_mul (pos a).ne' (pos b).ne']
  let h : ℝ →+ ℝ := {
    toFun := fun x => log (f x)
    map_zero' := by
      have e := add 0 0
      rw [zero_add] at e
      linarith
    map_add' := add }
  refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
    (p := fun r => exp (r * log (f 1)) ≤ ∑ i, p i * exp (r * y i)) t ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro q
  have e : log (f (q : ℝ)) = (q : ℝ) * log (f 1) := by
    change h (q : ℝ) = (q : ℝ) * h 1
    simpa only [smul_eq_mul, mul_one] using map_ratCast_smul h ℝ ℝ q 1
  rw [← e, exp_log (pos _)]
  exact le _

theorem label_slope {L : Type} [Fintype L] (p y : L → ℝ) (hs : ∑ i, p i = 1)
    (f : ℝ → ℝ) (pos : ∀ t, 0 < f t) (mul : ∀ a b, f (a+b) = f a * f b)
    (le : ∀ t, f t ≤ ∑ i, p i * exp (t * y i)) :
    f 1 = exp (CircleLimits.slope p y) := by
  have d (a : ℝ) : HasDerivAt (fun t => exp (t * a)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp
  have h : HasDerivAt (fun t => ∑ i, p i * exp (t * y i)) (CircleLimits.slope p y) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => p i * exp (t * y i))
      (A' := fun i => p i * y i) fun i _ => (d _).const_mul _
  have v : IsLocalMin (fun t => (∑ i, p i * exp (t * y i)) - exp (t * log (f 1))) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [zero_mul, exp_zero, mul_one, hs, sub_self]
    exact sub_nonneg.mpr (label_exponential p y f pos mul le t)
  have e := sub_eq_zero.mp (v.hasDerivAt_eq_zero (h.sub (d (log (f 1)))))
  rw [e, exp_log (pos _)]

end CircleRead
#print axioms CircleRead.label_exponential
#print axioms CircleRead.label_slope
