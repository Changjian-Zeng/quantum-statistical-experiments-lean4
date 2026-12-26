import PolyMean

noncomputable section

namespace SphereCalculus

open SphereMoments MeasureTheory MvPolynomial

variable {D : Type}

def field (f : Poly D) : FieldSpace D :=
  ⟨fun z => ev z f, ev_continuous f⟩

def realWeight (P : Poly D) (z : D → ℂ) : ℝ := Real.exp (ev z P).re

def RealSymbol (P : Poly D) : Prop := ∀ z, (ev z P).im = 0

def exponent (P : Poly D) (m : ℕ) (t : ℝ) : Poly D := C (-((m : ℂ) * (t : ℂ))) * P

theorem real_continuous (P : Poly D) : Continuous (realWeight P) :=
  (Complex.continuous_re.comp (ev_continuous P)).rexp

theorem real_pos (P : Poly D) (z : D → ℂ) : 0 < realWeight P z := Real.exp_pos _

theorem exp_weight {P : Poly D} (h : RealSymbol P) (m : ℕ) (t : ℝ) (z : D → ℂ) :
    Complex.exp (ev z (exponent P m t)) =
      (((weightPower (realWeight P) t z ^ m)⁻¹ : ℝ) : ℂ) := by
  have r : ((ev z P).re : ℂ) = ev z P := Complex.ext rfl (h z).symm
  have e : ev z (exponent P m t) = -((m : ℂ) * (t : ℂ)) * ev z P := by
    rw [exponent, map_mul, ev, eval_C]
  rw [e, weightPower, realWeight, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_neg,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, r]
  congr 1
  ring

theorem field_pair [Fintype D] [Nonempty D] {P : Poly D} (h : RealSymbol P)
    (m : ℕ) (t : ℝ) (f g : Poly D) :
    pairing (weightPower (realWeight P) t) m (field f) (field g) =
      (weightedMean (exponent P m t) (conjPoly f * g)).re := by
  refine Eq.trans ?_ (integral_re (weighted_int (exponent P m t) (conjPoly f * g)))
  apply integral_congr_ae
  filter_upwards with z
  change (star (ev z f) * ev z g).re / _ =
    (Complex.exp (ev z (exponent P m t)) * ev z (conjPoly f * g)).re
  rw [exp_weight h, map_mul, ev_conj, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]

end SphereCalculus

#print axioms SphereCalculus.field
#print axioms SphereCalculus.realWeight
#print axioms SphereCalculus.RealSymbol
#print axioms SphereCalculus.exponent
#print axioms SphereCalculus.real_continuous
#print axioms SphereCalculus.real_pos
#print axioms SphereCalculus.exp_weight
#print axioms SphereCalculus.field_pair
