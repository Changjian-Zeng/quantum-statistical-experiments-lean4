import PolyConjugate
import TangentRules
import ExpIntegral

noncomputable section

namespace SphereCalculus

open SphereMoments CircleLimits MeasureTheory MvPolynomial

variable {D : Type} [Fintype D]

def weightedMean (P f : Poly D) : ℂ :=
  ∫ z, Complex.exp (ev z P) * ev z f ∂directions D

theorem tang_conj (i : D) (f : Poly D) : tang i (conjPoly f) = conjPoly (tangL i f) := by
  simp only [tang, tangL, rb, rz, db_conj, map_sub, map_sum, map_mul, conjPoly_X,
    Sum.swap_inr, Sum.swap_inl]

variable [Nonempty D]

theorem weighted_int (P f : Poly D) :
    Integrable (fun z => Complex.exp (ev z P) * ev z f) (directions D) :=
  shell_int fun _ _ => ((Complex.continuous_exp.comp (ev_continuous P)).mul
    (ev_continuous f)).continuousAt

theorem weighted_add (P f g : Poly D) :
    weightedMean P (f + g) = weightedMean P f + weightedMean P g := by
  simp only [weightedMean, map_add, mul_add]
  exact integral_add (weighted_int P f) (weighted_int P g)

theorem weighted_sub (P f g : Poly D) :
    weightedMean P (f - g) = weightedMean P f - weightedMean P g := by
  simp only [weightedMean, map_sub, mul_sub]
  exact integral_sub (weighted_int P f) (weighted_int P g)

theorem weighted_sum {I : Type*} (P : Poly D) (s : Finset I) (f : I → Poly D) :
    weightedMean P (∑ i ∈ s, f i) = ∑ i ∈ s, weightedMean P (f i) := by
  simp only [weightedMean, map_sum, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => weighted_int P (f i)

end SphereCalculus

#print axioms SphereCalculus.weightedMean
#print axioms SphereCalculus.tang_conj
#print axioms SphereCalculus.weighted_int
#print axioms SphereCalculus.weighted_add
#print axioms SphereCalculus.weighted_sub
#print axioms SphereCalculus.weighted_sum
