import ReadCriterion

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments JointGrid ExteriorPowers Matrix MeasureTheory

variable {D L : Type}

theorem vec_add (P Q : D → Polynomial ℂ) (z : ℂ) :
    vecAt (P + Q) z = vecAt P z + vecAt Q z := by
  funext i
  simp only [vecAt, Pi.add_apply, Polynomial.eval_add]

theorem vec_sub (P Q : D → Polynomial ℂ) (z : ℂ) :
    vecAt (P - Q) z = vecAt P z - vecAt Q z := by
  funext i
  simp only [vecAt, Pi.sub_apply, Polynomial.eval_sub]

theorem vec_smul (r : ℂ) (P : D → Polynomial ℂ) (z : ℂ) :
    vecAt (r • P) z = r • vecAt P z := by
  funext i
  simp only [vecAt, Pi.smul_apply, Polynomial.eval_smul]

theorem label_par (W : Packet L) (l : L) (x y : W.D → ℂ) :
    labelForm W 0 l (x + y) + labelForm W 0 l (x - y) =
      2 * labelForm W 0 l x + 2 * labelForm W 0 l y := by
  simp only [labelForm, inverseForm, star_add, star_sub, mulVec_add, mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, Complex.add_re,
    Complex.sub_re]
  ring

theorem energy_par [Fintype L] (W : Packet L) (k : (Unit → ℂ) → L)
    (m : ∀ l, MeasurableSet {w | k w = l}) (P Q : W.D → Polynomial ℂ) :
    labelEnergy W 0 k (P + Q) + labelEnergy W 0 k (P - Q) =
      2 * labelEnergy W 0 k P + 2 * labelEnergy W 0 k Q := by
  unfold labelEnergy
  rw [← integral_add (label_int W 0 k m (P + Q)) (label_int W 0 k m (P - Q)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((label_int W 0 k m P).const_mul (2 : ℝ))
      ((label_int W 0 k m Q).const_mul (2 : ℝ))]
  simp_rw [vec_add, vec_sub, label_par]

theorem energy_smul (W : Packet L) (k : (Unit → ℂ) → L)
    (_m : ∀ l, MeasurableSet {w | k w = l}) (r : ℂ) (P : W.D → Polynomial ℂ) :
    labelEnergy W 0 k (r • P) = ‖r‖ ^ 2 * labelEnergy W 0 k P := by
  simp only [labelEnergy, vec_smul, labelForm, inverse_norm, Pi.zero_apply,
    Real.exp_zero, one_mul, integral_const_mul]

end CircleRead

#print axioms CircleRead.vec_add
#print axioms CircleRead.vec_sub
#print axioms CircleRead.vec_smul
#print axioms CircleRead.label_par
#print axioms CircleRead.energy_par
#print axioms CircleRead.energy_smul
