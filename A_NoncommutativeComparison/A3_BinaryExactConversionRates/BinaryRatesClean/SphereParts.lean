import MonoIntegral
import PolyMean

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D]

theorem mean_int (f : Poly D) : Integrable (fun z => ev z f) (directions D) :=
  shell_int fun _ _ => (ev_continuous f).continuousAt

theorem mean_add (f g : Poly D) : sphereMean (f+g) = sphereMean f + sphereMean g := by
  simp only [sphereMean,map_add]
  exact integral_add (mean_int f) (mean_int g)

theorem mean_sub (f g : Poly D) : sphereMean (f-g) = sphereMean f - sphereMean g := by
  simp only [sphereMean,map_sub]
  exact integral_sub (mean_int f) (mean_int g)

theorem sphere_parts (i : D) (f : Poly D) :
    sphereMean (tang i f) = ((Fintype.card D - 1 : ℕ) : ℂ) * sphereMean (X (.inl i) * f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [tang,mean_sub,mono_step,rb_mono,
      mul_left_comm (X (Sum.inl i) : Poly D),mean_mul_nat]
    ring
  | add f g h k => rw [tang_add,mean_add,h,k,mul_add,mean_add,mul_add]

theorem weighted_parts (i : D) (P f : Poly D) :
    weightedMean P ((((Fintype.card D - 1 : ℕ) : Poly D) * X (.inl i)) * f - tang i f) =
      weightedMean P (tang i P * f) := by
  let A : Poly D := ((Fintype.card D - 1 : ℕ) : Poly D) * X (.inl i)
  have vanish (g : Poly D) : sphereMean (A * g - tang i g) = 0 := by
    unfold A
    rw [mean_sub,mul_assoc,mean_mul_nat,sphere_parts,sub_self]
  refine weighted_recurrence _ _ _ (ev_continuous P) (ev_continuous (A*f - tang i f))
    (ev_continuous (tang i P * f)) ?_ (vanish f)
  intro n
  have h := vanish (P^(n+1)*f)
  rw [tang_mul,tang_pow,
    show A * (P ^ (n + 1) * f) - (((n+1:ℕ):Poly D) * P ^ n * tang i P * f +
        P ^ (n + 1) * tang i f) =
      P^(n+1) * (A*f - tang i f) - ((n+1:ℕ) : Poly D) * (P^n * (tang i P * f)) by ring,
      mean_sub,mean_mul_nat, sub_eq_zero] at h
  simpa only [sphereMean,map_mul,map_pow] using h

theorem adjoint_parts {P : Poly D} (p : conjPoly P = P) (i : D) (f g : Poly D) :
    weightedMean P (conjPoly (dualTerm i P f) * g) =
      weightedMean P (conjPoly f * tang i g) := by
  have q := weighted_parts i P (conjPoly f * g)
  rw [tang_mul, ← sub_eq_zero, ← weighted_sub] at q
  rw [← sub_eq_zero, ← weighted_sub]
  refine Eq.trans ?_ q
  congr 1
  rw [dualTerm, map_sub, map_add, map_neg, map_mul, map_mul, map_natCast, conjPoly_X,
    map_mul, ← tang_conj, ← tang_conj, p]
  simp only [Sum.swap_inr]
  ring

end SphereCalculus
#print axioms SphereCalculus.mean_int
#print axioms SphereCalculus.mean_add
#print axioms SphereCalculus.mean_sub
#print axioms SphereCalculus.sphere_parts
#print axioms SphereCalculus.weighted_parts
#print axioms SphereCalculus.adjoint_parts
