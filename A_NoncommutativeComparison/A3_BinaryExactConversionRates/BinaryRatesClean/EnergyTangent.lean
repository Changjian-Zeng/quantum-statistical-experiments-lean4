import EnergyFloor
import LabelSpace

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits ExteriorPowers SphereMoments SphereCalculus MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem energy_tangent {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (a : A.PosDef) (x y : D → ℂ) :
    2 * (star y ⬝ᵥ x).re - (star y ⬝ᵥ A *ᵥ y).re ≤ inverseForm A x := by
  have e : A⁻¹ *ᵥ (A *ᵥ y) = y := by
    rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_isUnit_det A |>.mp a.isUnit), one_mulVec]
  have q : star (A *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ x) = star y ⬝ᵥ x := by
    rw [star_mulVec, a.1.eq, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp a.isUnit), one_mulVec]
  have z : (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
    rw [star_dotProduct x y, Complex.star_def, Complex.conj_re]
  have r : (star (A *ᵥ y) ⬝ᵥ y).re = (star y ⬝ᵥ A *ᵥ y).re := by
    rw [star_mulVec, a.1.eq, ← dotProduct_mulVec]
  have h := (Complex.nonneg_iff.mp (a.inv.posSemidef.dotProduct_mulVec_nonneg
    (x - A *ᵥ y))).1
  rw [mulVec_sub, e, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, q,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, z, r] at h
  unfold inverseForm
  linarith only [h]

theorem energy_linear {L : Type} [Fintype L] (k : PhaseLabel L)
    (W : Packet L) (P : W.D → Polynomial ℂ) (y : W.D → ℂ) :
    2 * (star y ⬝ᵥ vecAt P 0).re -
      (star y ⬝ᵥ (∑ l, freq k l • W.val l) *ᵥ y).re ≤ labelEnergy W 0 k.pick P := by
  let Q := ∑ i, Polynomial.C (star (y i)) * P i
  have q (z : ℂ) : Q.eval z = star y ⬝ᵥ vecAt P z := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      dotProduct, Pi.star_apply, vecAt]
  let f := fun l => (star y ⬝ᵥ W.val l *ᵥ y).re
  have e : (star y ⬝ᵥ (∑ l, freq k l • W.val l) *ᵥ y).re =
      ∫ w, f (k.pick w) ∂directions Unit := by
    rw [integral_freq]
    simp only [Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      Complex.re_sum, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, f]
  have i : Integrable (fun w : Unit → ℂ => (Q.eval (w ())).re) (directions Unit) :=
    shell_int fun _ _ => (Complex.continuous_re.comp
      (Q.continuous.comp (continuous_apply ()))).continuousAt
  have j : Integrable (fun w => f (k.pick w)) (directions Unit) :=
    menu_integrable (f := fun l _ => f l) (fun _ => continuous_const)
      k.pick (Set.toFinite _) k.meas
  rw [e, ← q 0, ← circle_center, ← integral_const_mul, ← integral_sub (i.const_mul _) j]
  refine integral_mono ((i.const_mul _).sub' j) (label_int W 0 k.pick k.meas P) ?_
  intro w
  simp only [labelForm, Pi.zero_apply, Real.exp_zero, one_mul, q]
  exact energy_tangent (W.hp (k.pick w)) (vecAt P (w ())) y

end CircleRead

#print axioms CircleRead.energy_tangent
#print axioms CircleRead.energy_linear
