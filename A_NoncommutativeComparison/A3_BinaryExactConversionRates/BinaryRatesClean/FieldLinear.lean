import FieldOps
import AdjointComm

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

theorem tang_sum {I : Type*} (i : D) (s : Finset I) (f : I → Poly D) :
    tang i (∑ j ∈ s, f j) = ∑ j ∈ s, tang i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tang, db, rb]
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,tang_add,ih]

theorem tang_scale (i : D) (c : ℂ) (f : Poly D) :
    tang i (C c * f) = C c * tang i f := by
  rw [tang_mul, show tang i (C c : Poly D) = 0 by simp [tang,db,rb],zero_mul,zero_add]

theorem tangL_scale (i : D) (c : ℂ) (f : Poly D) :
    tangL i (C c * f) = C c * tangL i f := by
  rw [tangL_mul, show tangL i (C c : Poly D) = 0 by simp [tangL,dz,rz],zero_mul,zero_add]

omit [Fintype D] in
theorem real_of_conj {P : Poly D} (h : conjPoly P = P) : RealSymbol P := by
  intro z
  have a := ev_conj z P
  rw [h,Complex.star_def] at a
  have k := congrArg Complex.im a
  rw [Complex.conj_im] at k
  linarith

omit [Fintype D] in
theorem exponent_conj {P : Poly D} (h : conjPoly P = P) (m : ℕ) (t : ℝ) :
    conjPoly (exponent P m t) = exponent P m t := by
  rw [exponent, map_mul, h, conjPoly_C]
  simp [mul_comm]

omit [Fintype D] in
theorem ev_X (z : D → ℂ) (i : D) : ev z (X (.inl i)) = z i := by
  rw [ev,eval_X]; rfl

omit [Fintype D] in
theorem ev_Xbar (z : D → ℂ) (i : D) : ev z (X (.inr i)) = star (z i) := by
  rw [ev,eval_X]; rfl

omit [Fintype D] in
theorem ev_C (z : D → ℂ) (c : ℂ) : ev z (C c) = c := eval_C c

end SphereCalculus
#print axioms SphereCalculus.tang_sum
#print axioms SphereCalculus.tang_scale
#print axioms SphereCalculus.tangL_scale
#print axioms SphereCalculus.real_of_conj
#print axioms SphereCalculus.exponent_conj
#print axioms SphereCalculus.ev_X
#print axioms SphereCalculus.ev_Xbar
#print axioms SphereCalculus.ev_C
