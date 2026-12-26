import PowerOrthogonal
import FactorStep
import TangentRules

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

theorem mono_ev (s : D ⊕ D →₀ ℕ) (c : ℂ) (z : D → ℂ) :
    ev z (monomial s c) = c * powerPair (fun i => s (Sum.inl i)) (fun i => s (Sum.inr i)) z := by
  rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp [powerPair]

theorem sphere_mono (s : D ⊕ D →₀ ℕ) (c : ℂ) :
    sphereMean (monomial s c) = c * ∫ z, powerPair (fun i => s (Sum.inl i))
      (fun i => s (Sum.inr i)) z ∂directions D := by
  unfold sphereMean
  simp_rw [mono_ev]
  exact integral_const_mul _ _

theorem rb_mono (s : D ⊕ D →₀ ℕ) (c : ℂ) :
    rb (monomial s c) = ((∑ i, s (Sum.inr i) : ℕ) : Poly D) * monomial s c := by
  simp only [rb,db,X_mul_pderiv_monomial,nsmul_eq_mul,Nat.cast_sum,Finset.sum_mul]

theorem mean_mul_nat (k : ℕ) (f : Poly D) :
    sphereMean ((k : Poly D) * f) = (k : ℂ) * sphereMean f := by
  simp only [sphereMean,map_mul,map_natCast,integral_const_mul]

variable [DecidableEq D] [Nonempty D]

theorem mono_step (i : D) (s : D ⊕ D →₀ ℕ) (c : ℂ) :
    sphereMean (db i (monomial s c)) =
    (((Fintype.card D - 1 : ℕ) : ℂ) + ((∑ j, s (Sum.inr j) : ℕ) : ℂ)) *
      sphereMean (X (Sum.inl i) * monomial s c) := by
  let a : D → ℕ := fun j => s (Sum.inl j)
  let b : D → ℕ := fun j => s (Sum.inr j)
  have q := factorial_step a b i power_orthogonal
  have e : X (Sum.inl i) * monomial s c = monomial (s + Finsupp.single (Sum.inl i) 1) c := by
    rw [monomial_add_single, pow_one, mul_comm]
  rw [db,pderiv_monomial,e,sphere_mono,sphere_mono]
  have a₁ : (fun j => (s - Finsupp.single (Sum.inr i) 1 : D ⊕ D →₀ ℕ) (Sum.inl j)) = a := by
    ext j; simp [a]
  have b₁ : (fun j => (s - Finsupp.single (Sum.inr i) 1 : D ⊕ D →₀ ℕ) (Sum.inr j)) = b - Pi.single i 1 := by
    ext j; simp [b,Finsupp.single_apply,Pi.single_apply,eq_comm]
  have a₂ : (fun j => (s + Finsupp.single (Sum.inl i) 1 : D ⊕ D →₀ ℕ) (Sum.inl j)) = a + Pi.single i 1 := by
    ext j; simp [a,Finsupp.single_apply,Pi.single_apply,eq_comm]
  have b₂ : (fun j => (s + Finsupp.single (Sum.inl i) 1 : D ⊕ D →₀ ℕ) (Sum.inr j)) = b := by
    ext j; simp [b]
  rw [a₁,b₁,a₂,b₂,mul_assoc,show s (Sum.inr i) = b i from rfl,q]
  unfold b
  ring

end SphereCalculus
#print axioms SphereCalculus.mono_ev
#print axioms SphereCalculus.sphere_mono
#print axioms SphereCalculus.rb_mono
#print axioms SphereCalculus.mean_mul_nat
#print axioms SphereCalculus.mono_step
