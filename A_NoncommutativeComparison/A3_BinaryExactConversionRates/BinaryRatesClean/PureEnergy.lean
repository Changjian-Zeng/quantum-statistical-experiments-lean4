import LabelSpace
import EnergyTangent

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid ExteriorPowers SphereCalculus SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem inverse_tangent {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (a : A.PosDef) (x : D → ℂ) :
    ∃ y, inverseForm A x = 2 * (star y ⬝ᵥ x).re - (star y ⬝ᵥ A *ᵥ y).re := by
  refine ⟨A⁻¹ *ᵥ x, ?_⟩
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit),
    one_mulVec, star_mulVec, a.inv.1.eq, ← dotProduct_mulVec, inverseForm]
  ring

variable {L : Type} [Fintype L]

theorem pure_average (l : L) (W : Packet L) :
    (∑ j, freq (pureLabel l) j • W.val j) = W.val l := by
  classical
  let _ := directions_prob Unit
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp [freq, pureLabel, probReal_univ]
  · intro j _ ne
    simp [freq, pureLabel, Ne.symm ne]

theorem pure_energy (l : L) (W : Packet L) (x : W.D → ℂ) :
    IsGLB {a | ∃ P, vecAt P 0 = x ∧ labelEnergy W 0 (pureLabel l).pick P = a}
      (inverseForm (W.val l) x) := by
  let _ := directions_prob Unit
  constructor
  · rintro _ ⟨P, h, rfl⟩
    obtain ⟨y, e⟩ := inverse_tangent (W.hp l) x
    have b := energy_linear (pureLabel l) W P y
    rw [h, pure_average, ← e] at b
    exact b
  · intro r hr
    let P : W.D → Polynomial ℂ := fun i => Polynomial.C (x i)
    have ev (z : ℂ) : vecAt P z = x := by
      funext i
      exact Polynomial.eval_C
    apply hr
    refine ⟨P, ev 0, ?_⟩
    simp only [labelEnergy, ev, pureLabel, labelForm, Pi.zero_apply, Real.exp_zero, one_mul,
      integral_const, probReal_univ, one_smul]

end CircleRead

#print axioms CircleRead.inverse_tangent
#print axioms CircleRead.pure_average
#print axioms CircleRead.pure_energy
